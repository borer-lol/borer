//! Calls into the kernel: `syscall` and `int 0x80`, named by the number
//! the block sets and read with the arguments the entry passes, and the
//! other software interrupts, Windows' fast fail among them.

use super::*;
use crate::analysis::Function;
use crate::analysis::decompile::params::declared_arity;
use crate::analysis::syscalls::{self, Rest, SyscallSite, VariadicCall};
use crate::analysis::utypes::FAST_FAIL;

/// The vector of `int` that enters the Linux i386 kernel.
const LINUX_GATE_VECTOR: u8 = 0x80;

/// The vector of `int` that enters the Windows kernel, which finds the
/// arguments through `edx` in a 32-bit process and where `syscall` does in a
/// 64-bit one.
const WINDOWS_GATE_VECTOR: u8 = 0x2e;

/// The vector of `int` that is Windows' fast fail: the kernel ends the
/// process with the code in [`FAST_FAIL_CODE`], and the instruction never
/// returns.
const FAST_FAIL_VECTOR: u8 = 0x29;

/// The register Windows' fast fail reads the code it ends the process
/// with from.
const FAST_FAIL_CODE: Register = Register::ECX;

/// Tells whether an instruction is Windows' fast fail: `int 0x29` in a PE
/// image.
///
/// It reads [`FAST_FAIL_CODE`], which the instruction does not name
/// ([`implicit_reads`]). Outside a PE image the vector is no fast fail.
///
/// # Arguments
///
/// * `ctx` - The program, for its format.
/// * `instr` - The instruction.
pub(in crate::analysis::decompile) fn is_fast_fail(ctx: &Ctx<'_>, instr: &Instruction) -> bool {
    ctx.program.format == BinaryFormat::Pe
        && instr.code() == Code::Int_imm8
        && instr.immediate8() == FAST_FAIL_VECTOR
}

/// How many arguments a system call takes, as the C library declares the
/// function of its name where that is the kernel's too.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::analysis::decompile) enum KernelArity {
    /// This many.
    Exactly(usize),
    /// A variable list (`openat`, `fcntl`), which does not say how many of
    /// the arguments the kernel's function takes the caller passed.
    Variable {
        /// How many are declared before the list.
        fixed: usize,
        /// The call, for how many the kernel's function takes.
        call: VariadicCall,
    },
}

impl KernelArity {
    /// Returns how many arguments the Linux system call of a name takes,
    /// `None` when neither the kernel's own count is known
    /// ([`syscalls::undeclared_arguments`]) nor the C library declares a
    /// function of that name, or declares one of a variable list
    /// [`VariadicCall`] does not know.
    ///
    /// # Arguments
    ///
    /// * `name` - The call's name.
    pub(in crate::analysis::decompile) fn of(name: &str) -> Option<Self> {
        if let Some(count) = syscalls::undeclared_arguments(name) {
            return Some(Self::Exactly(count));
        }
        let d = crate::analysis::typelib::declared(name, BinaryFormat::Elf)?;
        let fixed = d.params.len();
        Some(if d.variadic {
            let call = VariadicCall::of(name)?;
            Self::Variable { fixed, call }
        } else {
            Self::Exactly(fixed)
        })
    }

    /// Returns how many arguments are declared, less a variable list's.
    pub(in crate::analysis::decompile) fn fixed(self) -> usize {
        match self {
            Self::Exactly(fixed) | Self::Variable { fixed, .. } => fixed,
        }
    }

    /// Returns the most arguments the kernel reads.
    fn most(self) -> usize {
        match self {
            Self::Exactly(count) => count,
            Self::Variable { call, .. } => call.count(),
        }
    }

    /// Returns how many arguments the kernel may read of what the function
    /// was passed, by the one before the variable list
    /// ([`VariadicCall::rest`]).
    ///
    /// Where that one does not say, a function that was passed it hands on
    /// all its caller gave, and one that set it itself passes what it set.
    ///
    /// # Arguments
    ///
    /// * `selector` - The last declared argument.
    pub(in crate::analysis::decompile) fn possible(self, selector: Content) -> usize {
        match (self.rest(selector), selector) {
            (Rest::Read, _) | (Rest::Unknown, Content::Passed) => self.most(),
            (Rest::Unread, _) | (Rest::Unknown, Content::Constant(_) | Content::Computed) => {
                self.fixed()
            }
        }
    }

    /// Tells whether the kernel reads the arguments past those declared
    /// ([`VariadicCall::rest`]); a call of a known count has none.
    ///
    /// # Arguments
    ///
    /// * `selector` - The last declared argument.
    fn rest(self, selector: Content) -> Rest {
        let value = match selector {
            Content::Constant(value) => Some(value),
            Content::Passed | Content::Computed => None,
        };
        match self {
            Self::Exactly(_) => Rest::Unread,
            Self::Variable { call, .. } => call.rest(value),
        }
    }
}

impl Exec<'_, '_> {
    /// Notes the frame addresses a system call is handed
    /// ([`Exec::note_escape`]) and returns how many of its argument registers
    /// the text shows.
    ///
    /// A call of a known count reads as many. One of a variable list may
    /// read as many as the kernel's function takes ([`VariadicCall::count`]),
    /// one of no known arguments all of them. What is passed before the list
    /// may say whether the kernel reads the rest ([`VariadicCall::rest`]):
    /// then all or none of it is shown, wherever it was set. Where nothing
    /// says, those declared are shown and, from there up, those set since
    /// the last call; before the first one a parameter the function was
    /// passed counts as set ([`Written::passes`]) where what is before the
    /// list is one too ([`KernelArity::possible`]).
    ///
    /// # Arguments
    ///
    /// * `arity` - How many it takes, `None` when nothing says.
    /// * `regs` - The argument registers of the entry used, in order.
    pub(in crate::analysis::decompile) fn kernel_arguments(
        &mut self,
        arity: Option<KernelArity>,
        regs: &[Key],
    ) -> usize {
        let most = arity.map_or(regs.len(), KernelArity::most);
        self.note_handed(regs.iter().copied().take(most));
        let fixed = arity.map_or(0, KernelArity::fixed);
        let Some(arity) = arity else {
            let set = |k: &&Key| self.env.fresh.contains(k);
            return regs.iter().take_while(set).count();
        };
        let selector = self.selector(fixed, regs);
        match arity.rest(selector) {
            Rest::Read => most,
            Rest::Unread => fixed,
            Rest::Unknown => {
                let handed = arity.possible(selector) > fixed;
                let fresh = &self.env.fresh;
                let list = regs.iter().take(most).skip(fixed);
                let given = |k: &&Key| fresh.contains(k) || handed && fresh.passes(k);
                fixed + list.take_while(given).count()
            }
        }
    }

    /// Returns what the last declared argument of a system call holds.
    ///
    /// # Arguments
    ///
    /// * `fixed` - How many are declared.
    /// * `regs` - The argument registers of the entry used, in order.
    fn selector(&self, fixed: usize, regs: &[Key]) -> Content {
        let Some((last, k)) = fixed.checked_sub(1).and_then(|l| Some((l, regs.get(l)?))) else {
            return Content::Computed;
        };
        let own = |v: Key| matches!(v, Key::Param(p) if usize::from(p) == last);
        match self.env.vals.get(k) {
            Some(Expr::Const(n)) => Content::Constant(*n),
            Some(v) if v.any_var(&own) => Content::Passed,
            _ if self.env.fresh.contains(k) => Content::Computed,
            _ => Content::Passed,
        }
    }

    /// Lifts `int n`.
    ///
    /// `int 0x80` is a call into the kernel ([`Exec::kernel_call`]).
    /// Windows' fast fail ([`is_fast_fail`]) is written as [`FAST_FAIL`]
    /// with the code [`FAST_FAIL_CODE`] holds: a line that ends the text's
    /// path where the graph ends it. Every other vector, Windows' own entry
    /// into its kernel ([`WINDOWS_GATE_VECTOR`]) among them, is
    /// `__interrupt(n);`, after which the text runs on. The graph ends its
    /// path at every such `int` but `int 0x2d`, which it also runs on past
    /// (`crate::analysis::functions`' walk).
    ///
    /// # Arguments
    ///
    /// * `instr` - The `int`.
    pub(super) fn interrupt(&mut self, instr: &Instruction) {
        let vector = instr.immediate8();
        if vector == LINUX_GATE_VECTOR {
            self.kernel_call(instr, KernelGate::Int80);
            return;
        }
        if vector == WINDOWS_GATE_VECTOR && self.ctx.program.format == BinaryFormat::Pe {
            self.note_handed(NT_ARGS.map(|r| self.canon(r)));
            self.enter_kernel(&[]);
        }
        emit_line!(
            self,
            if is_fast_fail(self.ctx, instr) {
                let code = self.reg_read(FAST_FAIL_CODE).render(&self.names());
                format!("{FAST_FAIL}({code});")
            } else {
                format!("__interrupt({vector});")
            }
        );
        self.record(EffectKind::Unmodeled);
    }

    /// Lifts a call into the kernel as the call it names.
    ///
    /// On Linux the number in `eax` names the call, by the table of the
    /// entry used ([`syscalls::linux_syscall_name`] for `syscall`,
    /// [`syscalls::i386_syscall_name`] for `int 0x80`), and the call reads
    /// its arguments from the entry's registers ([`SYSCALL_ARGS`],
    /// [`INT80_ARGS`]). A named call takes as many as the C library's
    /// function of that name declares, so `mov eax, 1; syscall` is `rax =
    /// write(rdi, rsi, rdx);`, and of a variable list those the kernel reads
    /// or may read as well ([`Exec::kernel_arguments`]). A number no table
    /// names, or one the block does not set, is the C library's
    /// `syscall(nr, ...)` with the registers set since the last call. The
    /// result is in `rax`, so an equality the block starts under of `rax`
    /// ends here ([`Exec::clobber`]). An `int 0x80` of another system takes
    /// its arguments elsewhere (a BSD's on the stack), so it shows its number
    /// alone. The kernel leaves the argument registers as they were, so they
    /// are the call's preserved registers ([`Exec::preserved`]); any
    /// other volatile value is forgotten, as after any call. The kernel sees
    /// the frame through an address it is handed as a callee does, in any of
    /// the registers when the call has no name. An operand that reads memory
    /// or a variable written out for it ([`Exec::before_call`]) is read again
    /// from what is left, so each is what the machine passes: `rdx = local_8;
    /// local_8 = 65; write(1, &local_8, rdx)` for a count read back before the
    /// slot is set again. Any other shows its value, though the register it is
    /// in is written out for a later read.
    ///
    /// Windows numbers its services anew in every build and borer holds no
    /// table of them, so a Windows `syscall` stays `syscall(nr, ...)`. Its
    /// arguments are in `r10`, `rdx`, `r8` and `r9`; inside a native API's
    /// stub (a function named `NtClose` or `ZwClose`, the service the
    /// number stands for) they are as many as the API takes, the first
    /// four of them. What the caller stored where the rest are read stays in
    /// the text ([`Exec::store_kernel_stack`]), as a BSD's arguments do, with
    /// no claim of how many the call takes.
    ///
    /// # Arguments
    ///
    /// * `instr` - The `syscall` or `int 0x80`.
    /// * `gate` - How the kernel is entered.
    pub(super) fn kernel_call(&mut self, instr: &Instruction, gate: KernelGate) {
        let raxk = self.canon(self.rax());
        let nr = match self.env.vals.get(&raxk) {
            Some(Expr::Const(n)) => Some(*n),
            _ => None,
        };
        let KernelEntry { regs, name, arity } =
            KernelEntry::of(self.ctx, &self.ctx.system_calls, instr, gate, nr);
        let keys: Vec<Key> = regs.iter().map(|r| self.canon(*r)).collect();
        let count = self.kernel_arguments(arity, &keys);
        let number = name.is_none().then(|| self.rax());
        let read: Vec<Register> = number
            .into_iter()
            .chain(regs.iter().copied().take(count))
            .collect();
        let operands: Vec<Key> = read.iter().map(|r| self.canon(*r)).collect();
        self.preserved = keys;
        let kept = self.keep_reads(operands.iter().copied());
        self.store_kernel_stack();
        self.release_reads(&kept);
        let mut values: Vec<Expr> = read.iter().map(|r| self.reg_read(*r)).collect();
        let written = self.before_call(Some(0), false, StackWords::default(), &[], &operands);
        for (v, r) in values.iter_mut().zip(&read) {
            if v.mem_dependent() || Self::reads_any(std::iter::once(&*v), &written) {
                *v = self.reg_read(*r);
            }
        }
        let n = self.names();
        let args = printed(self.emit, || {
            let text = |v: &Expr| v.render(&n);
            values.iter().map(text).collect::<Vec<_>>().join(", ")
        });
        self.enter_call(false, &[]);
        self.clobber(raxk);
        self.declare(raxk, self.word_ty());
        let callee = name.unwrap_or("syscall");
        emit_line!(self, format!("{} = {callee}({args});", n.key(raxk)));
        self.record(EffectKind::Unmodeled);
        self.after_call(false, StackWords::default());
        self.preserved.clear();
        self.env.result_in_rax = true;
    }
}

/// The registers x86-64 Linux `syscall` takes its arguments from, in order.
const SYSCALL_ARGS: [Register; 6] = [
    Register::RDI,
    Register::RSI,
    Register::RDX,
    Register::R10,
    Register::R8,
    Register::R9,
];

/// The registers Linux `int 0x80` takes its arguments from, in order.
const INT80_ARGS: [Register; 6] = [
    Register::EBX,
    Register::ECX,
    Register::EDX,
    Register::ESI,
    Register::EDI,
    Register::EBP,
];

/// The registers a Windows `syscall` takes the first four arguments from.
const NT_ARGS: [Register; 4] = [Register::R10, Register::RDX, Register::R8, Register::R9];

/// Returns how many arguments the native API a function's name names
/// takes, when the function is that API's stub.
///
/// `NtClose` and `ZwClose` both name the service `NtClose`, which takes
/// one.
///
/// # Arguments
///
/// * `own` - The function's name.
///
/// # Returns
///
/// The count, or `None` for a name the type library declares no native
/// API by.
fn native_service(own: &str) -> Option<usize> {
    let service = own
        .strip_prefix("Zw")
        .map_or_else(|| own.to_owned(), |rest| format!("Nt{rest}"));
    service
        .starts_with("Nt")
        .then(|| crate::analysis::typelib::declared(&service, BinaryFormat::Pe))
        .flatten()
        .map(|d| d.params.len())
}

/// Returns how many stack words a call of a function passes it.
///
/// The body of a Windows system call stub (`mov r10, rcx; mov eax, nr;
/// syscall; ret`) reads none: the kernel does, above the return address the
/// stub leaves the stack pointer at. The number is then what a declaration
/// states, for the function ([`declared_arity`]) or for the service its name
/// names ([`native_service`]).
///
/// # Arguments
///
/// * `ctx` - The function's context.
/// * `f` - The function.
/// * `code` - Its instructions, block by block.
/// * `stack` - The stack words its signature lists.
///
/// # Returns
///
/// The count, or `None` for a stub nothing declares.
pub(in crate::analysis::decompile) fn stack_passed(
    ctx: &Ctx<'_>,
    f: &Function,
    code: &[Vec<Instruction>],
    stack: u32,
) -> Option<u32> {
    let windows = ctx.program.format == BinaryFormat::Pe && ctx.bitness == 64;
    let body = || code.iter().flatten();
    let stub = windows
        && body().any(|i| i.mnemonic() == Mnemonic::Syscall)
        && body().all(|i| i.flow_control() == FlowControl::Return || keeps_stack(i));
    if !stub || declared_arity(ctx, f, 0).is_some() {
        return Some(stack);
    }
    let words = native_service(&ctx.own_name)?.saturating_sub(NT_ARGS.len());
    u32::try_from(words).ok()
}

/// Tells whether an instruction leaves the stack pointer where it is.
///
/// # Arguments
///
/// * `i` - The instruction.
fn keeps_stack(i: &Instruction) -> bool {
    i.stack_pointer_increment() == 0
        && !(i.op0_kind() == OpKind::Register && i.op0_register().full_register() == Register::RSP)
}

/// The names of the system calls a function makes, each read in the
/// function's own blocks: another function that shares the instruction may
/// set another number for it.
#[derive(Clone)]
pub(in crate::analysis::decompile) struct SystemCalls {
    /// The function's entry.
    entry: u64,
    /// Its calls ([`syscalls::sites_of`]), once one is asked for.
    sites: std::cell::OnceCell<std::sync::Arc<Vec<SyscallSite>>>,
}

impl SystemCalls {
    /// Returns the calls of a function, none read yet.
    ///
    /// # Arguments
    ///
    /// * `entry` - The function's entry.
    pub(in crate::analysis::decompile) fn of(entry: u64) -> Self {
        Self {
            entry,
            sites: std::cell::OnceCell::new(),
        }
    }

    /// Returns the name of the call at an address, `None` when the block it is
    /// in sets no number a table names.
    ///
    /// # Arguments
    ///
    /// * `ctx` - The program and its analysis.
    /// * `at` - The `syscall` or `int 0x80`.
    fn name(&self, ctx: &Ctx<'_>, at: u64) -> Option<&'static str> {
        let sites = self.sites.get_or_init(|| {
            let own = ctx.analysis.function(self.entry);
            own.map_or_else(Default::default, |f| {
                syscalls::sites_of(ctx.program, ctx.analysis, f)
            })
        });
        let at = sites.binary_search_by_key(&at, |s| s.at).ok()?;
        sites.get(at)?.name
    }
}

/// One entry into the kernel: the registers it passes and the call it
/// makes, which the text shows and the liveness reads alike.
struct KernelEntry {
    /// The registers the entry takes its arguments from, in order.
    regs: &'static [Register],
    /// The call's name, `None` for a number no table names or none knows,
    /// which the text then shows itself.
    name: Option<&'static str>,
    /// How many of `regs` it takes, `None` when nothing says.
    arity: Option<KernelArity>,
}

impl KernelEntry {
    /// Reads the entry an instruction makes.
    ///
    /// Its name is the one `held` gives, else that of the number its block
    /// sets ([`SystemCalls`]). Only a program that calls Linux has one, so no
    /// other looks its sites up. In a Windows native API's stub it takes as many arguments as the API
    /// ([`native_service`]).
    ///
    /// # Arguments
    ///
    /// * `ctx` - The program, its analysis and the function's name.
    /// * `calls` - The calls of the function the instruction is read in.
    /// * `instr` - The `syscall` or `int 0x80`.
    /// * `gate` - How the kernel is entered.
    /// * `held` - The number `eax` is known to hold there, if any.
    fn of(
        ctx: &Ctx<'_>,
        calls: &SystemCalls,
        instr: &Instruction,
        gate: KernelGate,
        held: Option<u64>,
    ) -> Self {
        let windows = ctx.program.format == BinaryFormat::Pe;
        let regs: &'static [Register] = match gate {
            KernelGate::Syscall if windows => &NT_ARGS,
            KernelGate::Syscall => &SYSCALL_ARGS,
            KernelGate::Int80 if ctx.program.runs_as_linux() => &INT80_ARGS,
            KernelGate::Int80 => &[],
        };
        let known = || match gate {
            KernelGate::Syscall => syscalls::linux_syscall_name(held?),
            KernelGate::Int80 => syscalls::i386_syscall_name(held?),
        };
        let linux = ctx.program.calls_linux();
        let name = linux
            .then(|| known().or_else(|| calls.name(ctx, instr.ip())))
            .flatten();
        let arity = if windows {
            native_service(&ctx.own_name).map(KernelArity::Exactly)
        } else {
            name.and_then(KernelArity::of)
        };
        Self { regs, name, arity }
    }

    /// Returns the first `count` of the entry's registers.
    ///
    /// # Arguments
    ///
    /// * `count` - How many; all of them when the entry has fewer.
    fn first(&self, count: usize) -> &'static [Register] {
        self.regs.get(..count).unwrap_or(self.regs)
    }
}

/// Returns every register an instruction may read that its operands do not
/// name, for liveness.
///
/// An entry into the kernel may read whatever its text may show
/// ([`Exec::kernel_arguments`]): as many arguments as the kernel's function
/// takes, or every register the entry passes and the number itself when the
/// call has no name. A register it is shown with is so assigned on every
/// path to it. Any other instruction reads what it surely reads
/// ([`implicit_reads`]).
///
/// # Arguments
///
/// * `ctx` - The program, its analysis and the function's name.
/// * `instr` - The instruction.
pub(super) fn possible_reads(ctx: &Ctx<'_>, instr: &Instruction) -> Vec<Register> {
    let Some(gate) = KernelGate::of(instr) else {
        return implicit_reads(ctx, &ctx.system_calls, instr).to_vec();
    };
    let entry = KernelEntry::of(ctx, &ctx.system_calls, instr, gate, None);
    let most = entry.arity.map_or(entry.regs.len(), KernelArity::most);
    let number = entry.name.is_none().then_some(Register::EAX);
    number
        .into_iter()
        .chain(entry.first(most).iter().copied())
        .collect()
}

/// Returns the registers an instruction reads that its operands do not
/// name, whatever its registers hold.
///
/// A `syscall` or `int 0x80` reads the arguments of the call it makes
/// ([`KernelEntry`]): those declared before a variable list, and none for
/// a call its block does not name. Windows' fast fail ([`is_fast_fail`])
/// reads the code in [`FAST_FAIL_CODE`]. Liveness asks for more
/// ([`possible_reads`]), and so do a function's parameters of its own
/// system calls ([`passed_reads`]). What a call or jump hands on
/// (`forwarded_reads`) and a function's parameters (`detect_params`) ask
/// this of the function's own instructions, whose name [`native_service`]
/// reads. A callee's leading reads (`leading_reads`) ask it of the callee's
/// instructions up to its first call, which a `syscall` is to the decoder
/// and an `int 0x80` is not, so for a callee it answers what an `int 0x80`
/// takes and a fast fail's code; a callee of one instruction is read only
/// when that instruction is a fast fail or hands on (`body_reads`).
///
/// # Arguments
///
/// * `ctx` - The program, its analysis and the function's name.
/// * `calls` - The calls of the function the instruction is read in.
/// * `instr` - The instruction.
///
/// # Returns
///
/// The registers as the instruction reads them, not made canonical; none
/// for any other instruction.
pub(in crate::analysis::decompile) fn implicit_reads(
    ctx: &Ctx<'_>,
    calls: &SystemCalls,
    instr: &Instruction,
) -> &'static [Register] {
    if let Some(gate) = KernelGate::of(instr) {
        let entry = KernelEntry::of(ctx, calls, instr, gate, None);
        entry.first(entry.arity.map_or(0, KernelArity::fixed))
    } else if is_fast_fail(ctx, instr) {
        &[FAST_FAIL_CODE]
    } else {
        &[]
    }
}

/// Returns the registers each entry into the kernel reads of what the
/// function was passed, where it wrote none of them.
///
/// The number and what selects a variable list's arguments are followed
/// from block to block ([`visit_held`]). In a wrapper the registers are its
/// caller's, so every argument the kernel may read is one the wrapper takes
/// ([`KernelArity::possible`]): `mov eax, 16; syscall` is `ioctl` of three,
/// and with `mov esi, 0x5451` before it, of the two declared.
/// An i386 caller passes its arguments on the stack, so an `int 0x80` reads
/// those declared, and one of the list only where the kernel surely does.
///
/// # Arguments
///
/// * `ctx` - The program, its analysis and the function's name.
/// * `code` - Each block's instructions.
/// * `succs` - Successor block indices per block.
/// * `entry` - Index of the entry block.
///
/// # Returns
///
/// The registers by the instruction's address, not made canonical.
pub(in crate::analysis::decompile) fn passed_reads(
    ctx: &Ctx<'_>,
    code: &[Vec<Instruction>],
    succs: &[Vec<usize>],
    entry: usize,
) -> BTreeMap<u64, &'static [Register]> {
    let mut reads = BTreeMap::new();
    if !code.iter().flatten().any(|i| KernelGate::of(i).is_some()) {
        return reads;
    }
    let mut factory = InstructionInfoFactory::new();
    let step = |held: &mut Held<Register>, before: Option<&Instruction>, i: &Instruction| {
        follow_constants(&mut factory, held, before, i);
    };
    visit_held(code, succs, entry, step, |held, i| {
        let Some(gate) = KernelGate::of(i) else {
            return;
        };
        let number = held.get(&Register::RAX).copied().flatten();
        let kernel = KernelEntry::of(ctx, &ctx.system_calls, i, gate, number);
        let count = kernel.arity.map_or(0, |arity| {
            let last = arity
                .fixed()
                .checked_sub(1)
                .and_then(|l| kernel.regs.get(l));
            let content = |r: &Register| Content::of(held, &r.full_register());
            let selector = match (gate, last.map_or(Content::Computed, content)) {
                (KernelGate::Int80, Content::Passed) => Content::Computed,
                (_, selector) => selector,
            };
            arity.possible(selector)
        });
        reads.insert(i.ip(), kernel.first(count));
    });
    reads
}

/// Applies an instruction to what the general registers hold, by their
/// 64-bit names.
///
/// A register written from itself (`movsxd rsi, esi`) still holds what the
/// caller passed. A callee may leave any register changed. The kernel leaves
/// its arguments, and its result where the number was.
///
/// # Arguments
///
/// * `factory` - Reads which registers the instruction writes.
/// * `held` - What they hold, changed in place.
/// * `before` - The instruction before it in its block.
/// * `i` - The instruction.
fn follow_constants(
    factory: &mut InstructionInfoFactory,
    held: &mut Held<Register>,
    before: Option<&Instruction>,
    i: &Instruction,
) {
    if KernelGate::of(i).is_some() {
        held.insert(Register::RAX, None);
    } else if matches!(
        i.flow_control(),
        FlowControl::Call | FlowControl::IndirectCall
    ) {
        held.values_mut().for_each(|value| *value = None);
    }
    let used = factory.info(i).used_registers();
    for written in used.iter().filter(|u| access_writes(u.access())) {
        let r = written.register().full_register();
        let kept = used
            .iter()
            .any(|u| access_reads(u.access()) && u.register().full_register() == r);
        if !kept || held.contains_key(&r) {
            held.insert(r, None);
        }
    }
    let set = syscalls::constant_set(i, before.and_then(syscalls::pushed_constant));
    held.extend(set.map(|(r, value)| (r, Some(value))));
}

/// How a program enters the kernel, which says where the call's number
/// and arguments are and which table names it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum KernelGate {
    /// x86-64 `syscall`: the number in `rax`, the x86-64 table.
    Syscall,
    /// `int 0x80`: the number in `eax`, the i386 table.
    Int80,
}

impl KernelGate {
    /// Returns how an instruction enters the kernel, `None` when it does
    /// not.
    ///
    /// # Arguments
    ///
    /// * `instr` - The instruction.
    fn of(instr: &Instruction) -> Option<Self> {
        match instr.code() {
            Code::Syscall => Some(Self::Syscall),
            Code::Int_imm8 if instr.immediate8() == LINUX_GATE_VECTOR => Some(Self::Int80),
            _ => None,
        }
    }
}

#[cfg(test)]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
mod tests {
    use std::collections::BTreeMap;

    use super::KernelArity;
    use crate::analysis::syscalls::{arm_syscall_name, i386_syscall_name, linux_syscall_name};
    use crate::analysis::typelib::declared;
    use crate::emulate::a64::a64_syscall_name;
    use crate::program::BinaryFormat;

    /// Every call of the Linux tables that the C library declares has a count,
    /// and it is the one of the kernel's own function.
    ///
    /// The counts are those of `include/linux/syscalls.h` in the Linux source.
    #[test]
    fn a_declared_system_call_takes_what_the_kernel_reads() {
        /// One past the highest number looked up.
        const NUMBERS_END: u64 = 1024;
        let kernel: [(usize, &[&str]); 7] = [
            (0, &["fork", "getpid", "getppid", "getuid"]),
            (1, &["close", "exit", "old_mmap", "unlink"]),
            (
                2,
                &[
                    "access",
                    "chmod",
                    "clock_gettime",
                    "dup2",
                    "fstat",
                    "getcwd",
                    "gettimeofday",
                    "kill",
                    "listen",
                    "mkdir",
                    "munmap",
                    "nanosleep",
                    "pipe2",
                    "rename",
                    "socketcall",
                    "stat",
                ],
            ),
            (
                3,
                &[
                    "accept", "bind", "connect", "dup3", "execve", "fcntl", "ioctl", "lseek",
                    "mprotect", "open", "read", "socket", "syslog", "waitpid", "write",
                ],
            ),
            (4, &["openat", "pread64", "prlimit64", "ptrace"]),
            (5, &["prctl"]),
            (6, &["mmap", "recvfrom", "sendto"]),
        ];
        let expected: BTreeMap<&str, Option<usize>> = kernel
            .iter()
            .flat_map(|(count, names)| names.iter().map(move |name| (*name, Some(*count))))
            .collect();
        let tables = [
            linux_syscall_name,
            i386_syscall_name,
            arm_syscall_name,
            a64_syscall_name,
        ];
        let counted: BTreeMap<&str, Option<usize>> = tables
            .iter()
            .flat_map(|table| (0..NUMBERS_END).filter_map(table))
            .map(|name| (name, KernelArity::of(name).map(KernelArity::most)))
            .filter(|(name, count)| count.is_some() || declared(name, BinaryFormat::Elf).is_some())
            .collect();
        assert_eq!(counted, expected);
    }
}
