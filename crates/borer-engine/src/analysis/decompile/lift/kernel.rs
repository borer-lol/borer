//! Calls into the kernel: `syscall` and `int 0x80`, named by the number
//! the block sets and read with the arguments the entry passes, and the
//! other software interrupts, Windows' fast fail among them.

use super::*;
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

impl Exec<'_, '_> {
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
        let line = if is_fast_fail(self.ctx, instr) {
            let code = self.reg_read(FAST_FAIL_CODE).render(&self.names());
            format!("{FAST_FAIL}({code});")
        } else {
            format!("__interrupt({vector});")
        };
        emit_line!(self, line);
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
    /// ([`Exec::clobber`]). The kernel leaves the argument registers as they were, so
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
            KernelGate::Int80 => &INT80_ARGS,
        };
        let raxk = self.canon(self.rax());
        let nr = match self.env.vals.get(&raxk) {
            Some(Expr::Const(n)) => Some(*n),
            _ => None,
        };
        let linux = self.ctx.program.format == BinaryFormat::Elf;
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
        let n = self.names();
        let mut args = Vec::new();
        let mut values = Vec::new();
        if name.is_none() {
            args.push(self.reg_read(self.rax()).render(&n));
        }
        for (i, r) in regs.iter().enumerate() {
            let k = self.canon(*r);
            let value = match arity {
                Some(a) if i < a => self.reg_read(*r),
                Some(_) => break,
                None if self.env.fresh.contains(&k) => self.reg_read(*r),
                None => break,
            };
            args.push(value.render(&n));
            if self.emit {
                values.push((ArgAt::Reg(*r), value));
            }
        }
        self.preserved = regs.iter().map(|r| self.canon(*r)).collect();
        self.before_call(Some(0), false, 0, &values, &[]);
        self.enter_call(false, &[]);
        self.clobber(raxk);
        self.declare(raxk, self.word_ty());
        let callee = name.unwrap_or("syscall");
        let shown = n.key(raxk);
        emit_line!(self, format!("{shown} = {callee}({});", args.join(", ")));
        self.record(EffectKind::Unmodeled);
        self.after_call(false);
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
        return first(&NT_ARGS, native_service(&ctx.own_name).unwrap_or(0));
    }
    let sites = crate::analysis::syscalls::syscall_sites(ctx.program, ctx.analysis);
    let arity = sites
        .binary_search_by_key(&instr.ip(), |s| s.at)
        .ok()
        .and_then(|k| sites.get(k)?.name)
        .and_then(|n| crate::analysis::typelib::declared(n, BinaryFormat::Elf))
        .map_or(0, |d| d.params.len());
    first(&SYSCALL_ARGS, arity)
}

/// Returns the first `n` of `regs`, all of them when `n` is more.
///
/// # Arguments
///
/// * `regs` - The registers in argument order.
/// * `n` - How many arguments.
fn first(regs: &'static [Register], n: usize) -> &'static [Register] {
    regs.get(..n.min(regs.len())).unwrap_or_default()
}

/// Returns the registers an instruction reads that its operands do not
/// name.
///
/// A `syscall` reads the arguments of the call it makes
/// ([`kernel_reads`]), and Windows' fast fail ([`is_fast_fail`]) the code
/// in [`FAST_FAIL_CODE`]. Liveness (`reg_effects`), what a call or jump
/// hands on (`forwarded_reads`) and a function's parameters
/// (`detect_params`) ask this of every instruction. A callee's leading
/// reads (`leading_reads`) stop at its first call, which a `syscall` is
/// to the decoder, so they see a fast fail's read and never a `syscall`'s.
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
