//! Calls into the kernel, and writes of registers that change how the machine
//! runs.
//!
//! `syscall` and `int 0x80` are named by the number the block sets and read
//! with the arguments the entry passes. The other software interrupts are here
//! too, Windows' fast fail among them.

use super::*;
use crate::analysis::Function;
use crate::analysis::decompile::params::declared_arity;
use crate::analysis::utypes::FAST_FAIL;

/// The vector of `int` that enters the Linux i386 kernel.
const LINUX_GATE_VECTOR: u8 = 0x80;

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

/// Returns an instruction's assembly.
///
/// # Arguments
///
/// * `instr` - The instruction.
pub(super) fn assembly(instr: &Instruction) -> String {
    let mut text = String::new();
    NasmFormatter::new().format(instr, &mut text);
    text
}

/// Tells whether a register only holds a value: a general, vector, mask or
/// x87 one.
///
/// A write of any other (`cr3`, `dr7`, `gs`) does something to the machine,
/// read back or not.
///
/// # Arguments
///
/// * `r` - The register.
fn holds_data(r: Register) -> bool {
    r.is_gpr() || r.is_vector_register() || r.is_k() || r.is_st() || r.is_mm()
}

impl Exec<'_, '_> {
    /// Writes an instruction whose first operand is a system register it writes
    /// as its assembly: the text has no words for what the write does, and no
    /// later read of the register says it was made.
    ///
    /// The write may change what an address means (`mov cr3, rax`), so every
    /// value read from memory is written out before it, and so is every one that
    /// names the register. A segment register has a model besides, its selector,
    /// which the caller lifts.
    ///
    /// # Arguments
    ///
    /// * `instr` - The instruction.
    ///
    /// # Returns
    ///
    /// Whether the instruction is lifted.
    pub(super) fn system_write(&mut self, instr: &Instruction) -> bool {
        let r = instr.op0_register();
        if instr.op0_kind() != OpKind::Register
            || r == Register::None
            || holds_data(r)
            || !access_writes(self.info.info(instr).op0_access())
        {
            return false;
        }
        let reads = self.kept_registers(instr);
        let kept = self.keep_reads(reads.iter().copied());
        self.protect_memory();
        if r.is_segment_register() {
            self.settle_reads(instr);
            self.show_reads(&reads, &kept);
            self.clobber(Key::Reg(r));
            self.asm_line(|| assembly(instr), reads);
            return false;
        }
        self.unmodeled(instr);
        self.release_reads(&kept);
        true
    }

    /// Lifts `int n`.
    ///
    /// `int 0x80` is a call into the kernel ([`Exec::kernel_call`]).
    /// Windows' fast fail ([`is_fast_fail`]) is written as [`FAST_FAIL`]
    /// with the code [`FAST_FAIL_CODE`] holds: a line that ends the text's
    /// path where the graph ends it. Every other vector is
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
            self.kernel_call(KernelGate::Int80);
            return;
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
    /// entry used ([`crate::analysis::syscalls::linux_syscall_name`] for `syscall`,
    /// [`crate::analysis::syscalls::i386_syscall_name`] for `int 0x80`),
    /// and the call reads its arguments from the entry's registers: `rdi`,
    /// `rsi`, `rdx`, `r10`, `r8`, `r9` for `syscall`, `ebx`, `ecx`, `edx`,
    /// `esi`, `edi`, `ebp` for `int 0x80`. A named call takes as many as
    /// the C library's function of that name declares, so `mov eax, 1;
    /// syscall` is `rax = write(rdi, rsi, rdx);`. A number no table names,
    /// or one the block does not set, is the C library's `syscall(nr,
    /// ...)` with the registers set since the last call. The result is in
    /// `rax`, so an equality the block starts under of `rax` ends here
    /// ([`Exec::clobber`]). An `int 0x80` of another system takes its
    /// arguments elsewhere (a BSD's on the stack), so it shows its number
    /// alone. The kernel leaves the argument registers as they were, so
    /// they are the call's preserved registers ([`Exec::preserved`]); any
    /// other volatile value is forgotten, as after any call.
    ///
    /// Windows numbers its services anew in every build and borer holds no
    /// table of them, so a Windows `syscall` stays `syscall(nr, ...)`. Its
    /// arguments are in `r10`, `rdx`, `r8` and `r9`; inside a native API's
    /// stub (a function named `NtClose` or `ZwClose`, the service the
    /// number stands for) they are as many as the API takes, the first
    /// four of them.
    ///
    /// # Arguments
    ///
    /// * `gate` - How the kernel is entered.
    pub(super) fn kernel_call(&mut self, gate: KernelGate) {
        const INT80_ARGS: [Register; 6] = [
            Register::EBX,
            Register::ECX,
            Register::EDX,
            Register::ESI,
            Register::EDI,
            Register::EBP,
        ];
        let windows = self.ctx.program.format == BinaryFormat::Pe;
        let regs: &[Register] = match gate {
            KernelGate::Syscall if windows => &NT_ARGS,
            KernelGate::Syscall => &SYSCALL_ARGS,
            KernelGate::Int80 if self.ctx.program.runs_as_linux() => &INT80_ARGS,
            KernelGate::Int80 => &[],
        };
        let raxk = self.canon(self.rax());
        let nr = match self.env.vals.get(&raxk) {
            Some(Expr::Const(n)) => Some(*n),
            _ => None,
        };
        let linux = self.ctx.program.calls_linux();
        let name = nr.filter(|_| linux).and_then(|n| match gate {
            KernelGate::Syscall => crate::analysis::syscalls::linux_syscall_name(n),
            KernelGate::Int80 => crate::analysis::syscalls::i386_syscall_name(n),
        });
        let arity = if windows {
            native_service(&self.ctx.own_name)
        } else {
            name.and_then(|n| crate::analysis::typelib::declared(n, BinaryFormat::Elf))
                .map(|d| d.params.len())
        };
        let (n, emit) = (self.names(), self.emit);
        let text = |e: &Expr| printed(emit, || e.render(&n));
        let mut args = Vec::new();
        let mut values = Vec::new();
        if name.is_none() {
            args.push(text(&self.reg_read(self.rax())));
        }
        for (i, r) in regs.iter().enumerate() {
            let k = self.canon(*r);
            let value = match arity {
                Some(a) if i < a => self.reg_read(*r),
                Some(_) => break,
                None if self.env.fresh.contains(&k) => self.reg_read(*r),
                None => break,
            };
            args.push(text(&value));
            if emit {
                values.push((ArgAt::Reg(*r), value));
            }
        }
        self.preserved = regs.iter().map(|r| self.canon(*r)).collect();
        self.before_call(Some(0), false, StackWords::default(), &values, &[]);
        self.enter_call(false, &[]);
        self.clobber(raxk);
        self.declare(raxk, self.word_ty());
        let callee = name.unwrap_or("syscall");
        emit_line!(
            self,
            format!("{} = {callee}({});", n.key(raxk), args.join(", "))
        );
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

/// Returns the argument registers a Linux `syscall` reads.
///
/// They are known when its block sets a number the table names and the C
/// library declares a function of that name: `mov eax, 1; syscall` reads
/// `rdi`, `rsi` and `rdx` for `write`. In a Windows native API's stub
/// they are the registers of as many of the API's arguments as the
/// registers carry ([`native_service`]).
///
/// # Arguments
///
/// * `ctx` - The program and its analysis.
/// * `instr` - The `syscall`.
///
/// # Returns
///
/// The registers in argument order; none for a number not named, or one
/// its block does not set.
fn kernel_reads(ctx: &Ctx<'_>, instr: &Instruction) -> &'static [Register] {
    if ctx.program.format == BinaryFormat::Pe {
        let arity = native_service(&ctx.own_name).unwrap_or(0);
        return NT_ARGS.get(..arity).unwrap_or(&NT_ARGS);
    }
    let arity = crate::analysis::syscalls::declared_at(ctx.program, ctx.analysis, instr.ip())
        .map_or(0, |(_, d)| d.params.len());
    SYSCALL_ARGS.get(..arity).unwrap_or(&SYSCALL_ARGS)
}

/// Returns the registers an instruction reads that its operands do not
/// name.
///
/// A `syscall` reads the arguments of the call it makes
/// ([`kernel_reads`]), and Windows' fast fail ([`is_fast_fail`]) the code
/// in [`FAST_FAIL_CODE`]. Liveness (`reg_effects`), what a call or jump
/// hands on (`forwarded_reads`) and a function's parameters
/// (`detect_params`) ask this of the function's own instructions, whose
/// name [`kernel_reads`] reads. A callee's leading reads (`leading_reads`)
/// ask it of the callee's instructions up to its first call, which a
/// `syscall` is to the decoder, so for a callee it only ever answers a
/// fast fail's code; a callee of one instruction is read only when that
/// instruction is a fast fail or hands on (`body_reads`).
///
/// # Arguments
///
/// * `ctx` - The program, its analysis and the function's name.
/// * `instr` - The instruction.
///
/// # Returns
///
/// The registers as the instruction reads them, not made canonical; none
/// for any other instruction.
pub(in crate::analysis::decompile) fn implicit_reads(
    ctx: &Ctx<'_>,
    instr: &Instruction,
) -> &'static [Register] {
    if instr.mnemonic() == Mnemonic::Syscall {
        kernel_reads(ctx, instr)
    } else if is_fast_fail(ctx, instr) {
        &[FAST_FAIL_CODE]
    } else {
        &[]
    }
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
