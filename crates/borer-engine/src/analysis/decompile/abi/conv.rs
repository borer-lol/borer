//! Calling conventions: the argument, volatile and callee-saved registers
//! of each x86 target, and the convention a program or one function takes.

use crate::analysis::prototypes::Positions;
use crate::isa::Isa;
use crate::isa::rv::Xlen;
use crate::isa::x86::Register;
use crate::program::{BinaryFormat, Program};

/// Calling-convention facts the lifter needs.
///
/// Two conventions are told apart by value, never by the address of the
/// constant one came from: a `const` has no address of its own, and each
/// use may promote it to a different one.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Conv {
    /// Argument registers in order.
    pub args: &'static [Register],
    /// Registers carrying a floating-point argument: in the same slot as
    /// [`Conv::args`] on Microsoft x64, where the second argument travels
    /// in `rdx` or `xmm1` and never both, or as a sequence of their own on
    /// System V, where the first floating argument takes `xmm0` however
    /// many integer arguments came before it ([`Conv::float_seq`]).
    pub float_args: &'static [Register],
    /// Whether the convention counts its floating arguments as a sequence
    /// of their own (System V) instead of by their position among all the
    /// arguments (Microsoft x64): a call decodes which register a position
    /// holds from its float positions alone ([`Conv::arg_reg`]), so the two
    /// orders never meet.
    pub float_seq: bool,
    /// Registers a call may clobber (caller-saved), vector registers included.
    pub volatile: &'static [Register],
    /// Registers a function must preserve; their prologue saves are not shown.
    pub callee_saved: &'static [Register],
    /// Stack word size in bytes.
    pub word: i64,
    /// Bytes of callee-owned shadow space above the return address.
    pub shadow: i64,
    /// Whether every parameter is an object of its own, since the convention
    /// passes by address what a word does not hold: the address of one reaches
    /// no other. The others pass a structure of several words by value.
    pub lone_params: bool,
    /// The most bytes of a structure passed in argument registers when the
    /// rest of it is passed on the stack. The function stores them right below
    /// its stack parameters, so the address of one reaches the other.
    pub split_bytes: i64,
}

/// Microsoft x64: four register arguments, 32 bytes of shadow space.
pub(in crate::analysis::decompile) const MS_X64: Conv = Conv {
    args: &[Register::RCX, Register::RDX, Register::R8, Register::R9],
    float_args: &[
        Register::XMM0,
        Register::XMM1,
        Register::XMM2,
        Register::XMM3,
    ],
    callee_saved: &[
        Register::RBX,
        Register::RBP,
        Register::RDI,
        Register::RSI,
        Register::R12,
        Register::R13,
        Register::R14,
        Register::R15,
        Register::XMM6,
        Register::XMM7,
        Register::XMM8,
        Register::XMM9,
        Register::XMM10,
        Register::XMM11,
        Register::XMM12,
        Register::XMM13,
        Register::XMM14,
        Register::XMM15,
    ],
    volatile: &[
        Register::RAX,
        Register::RCX,
        Register::RDX,
        Register::R8,
        Register::R9,
        Register::R10,
        Register::R11,
        Register::XMM0,
        Register::XMM1,
        Register::XMM2,
        Register::XMM3,
        Register::XMM4,
        Register::XMM5,
    ],
    word: 8,
    shadow: 0x20,
    lone_params: true,
    split_bytes: 0,
    float_seq: false,
};

/// System V x86-64: six register arguments, no shadow space, all xmm volatile.
pub(in crate::analysis::decompile) const SYSV_X64: Conv = Conv {
    float_args: &[
        Register::XMM0,
        Register::XMM1,
        Register::XMM2,
        Register::XMM3,
        Register::XMM4,
        Register::XMM5,
        Register::XMM6,
        Register::XMM7,
    ],
    callee_saved: &[
        Register::RBX,
        Register::RBP,
        Register::R12,
        Register::R13,
        Register::R14,
        Register::R15,
    ],
    args: &[
        Register::RDI,
        Register::RSI,
        Register::RDX,
        Register::RCX,
        Register::R8,
        Register::R9,
    ],
    volatile: &[
        Register::RAX,
        Register::RCX,
        Register::RDX,
        Register::RSI,
        Register::RDI,
        Register::R8,
        Register::R9,
        Register::R10,
        Register::R11,
        Register::XMM0,
        Register::XMM1,
        Register::XMM2,
        Register::XMM3,
        Register::XMM4,
        Register::XMM5,
        Register::XMM6,
        Register::XMM7,
        Register::XMM8,
        Register::XMM9,
        Register::XMM10,
        Register::XMM11,
        Register::XMM12,
        Register::XMM13,
        Register::XMM14,
        Register::XMM15,
    ],
    word: 8,
    shadow: 0,
    lone_params: false,
    split_bytes: 0,
    float_seq: true,
};

/// 32-bit cdecl: every argument on the stack, eax/ecx/edx and the vector
/// registers volatile.
pub(in crate::analysis::decompile) const CDECL_X86: Conv = Conv {
    args: &[],
    float_args: &[],
    callee_saved: &[Register::EBX, Register::EBP, Register::ESI, Register::EDI],
    volatile: &[
        Register::EAX,
        Register::ECX,
        Register::EDX,
        Register::XMM0,
        Register::XMM1,
        Register::XMM2,
        Register::XMM3,
        Register::XMM4,
        Register::XMM5,
        Register::XMM6,
        Register::XMM7,
    ],
    word: 4,
    shadow: 0,
    lone_params: false,
    split_bytes: 0,
    float_seq: false,
};

/// 32-bit thiscall: `this` in ecx, the rest on the stack.
pub(in crate::analysis::decompile) const THISCALL_X86: Conv = Conv {
    args: &[Register::ECX],
    ..CDECL_X86
};

/// 32-bit fastcall: the first two arguments in ecx and edx, the rest on the stack.
///
/// Also the register set a 32-bit callee is scanned for, whatever its
/// caller's convention: a callee reading `ecx` first takes `this`.
pub(in crate::analysis::decompile) const FASTCALL_X86: Conv = Conv {
    args: &[Register::ECX, Register::EDX],
    ..CDECL_X86
};

/// Go's register ABI on amd64 (`ABIInternal`, Go 1.17 on).
///
/// Nine integer argument registers and fifteen floating ones, each counted
/// on its own, no shadow space, and every register the callee's to clobber
/// but the frame pointer, `r14` (the goroutine) and `r15`.
///
/// SPEC: Go's src/cmd/compile/abi-internal.md, amd64 architecture.
pub(in crate::analysis::decompile) const GO_X64: Conv = Conv {
    args: &[
        Register::RAX,
        Register::RBX,
        Register::RCX,
        Register::RDI,
        Register::RSI,
        Register::R8,
        Register::R9,
        Register::R10,
        Register::R11,
    ],
    float_args: &[
        Register::XMM0,
        Register::XMM1,
        Register::XMM2,
        Register::XMM3,
        Register::XMM4,
        Register::XMM5,
        Register::XMM6,
        Register::XMM7,
        Register::XMM8,
        Register::XMM9,
        Register::XMM10,
        Register::XMM11,
        Register::XMM12,
        Register::XMM13,
        Register::XMM14,
    ],
    callee_saved: &[Register::RBP, Register::R14, Register::R15],
    volatile: &[
        Register::RAX,
        Register::RBX,
        Register::RCX,
        Register::RDX,
        Register::RSI,
        Register::RDI,
        Register::R8,
        Register::R9,
        Register::R10,
        Register::R11,
        Register::R12,
        Register::R13,
        Register::XMM0,
        Register::XMM1,
        Register::XMM2,
        Register::XMM3,
        Register::XMM4,
        Register::XMM5,
        Register::XMM6,
        Register::XMM7,
        Register::XMM8,
        Register::XMM9,
        Register::XMM10,
        Register::XMM11,
        Register::XMM12,
        Register::XMM13,
        Register::XMM14,
    ],
    word: 8,
    shadow: 0,
    lone_params: false,
    split_bytes: 0,
    float_seq: true,
};

/// The arm64 procedure call standard (AAPCS64), as far as the shared
/// executor reads a convention.
///
/// That is an eight-byte word and no shadow space. Its registers are arm64
/// ones, which the arm64 lifter names
/// ([`crate::analysis::decompile::lift_a64`]), so the x86 register lists
/// are empty.
pub(crate) const AAPCS64: Conv = Conv {
    args: &[],
    float_args: &[],
    float_seq: true,
    volatile: &[],
    callee_saved: &[],
    word: 8,
    shadow: 0,
    lone_params: false,
    split_bytes: 0,
};

/// The ARM32 procedure call standard (AAPCS, hard-float).
///
/// As far as the shared executor reads a convention, it is a four-byte
/// word and no shadow space. Its registers are ARM32 ones, which the ARM32
/// lifter names ([`crate::analysis::decompile::lift_a32`]), so the x86
/// lists are empty.
pub(crate) const AAPCS32: Conv = Conv {
    args: &[],
    float_args: &[],
    float_seq: true,
    volatile: &[],
    callee_saved: &[],
    word: 4,
    shadow: 0,
    lone_params: false,
    split_bytes: 16,
};

/// The RISC-V LP64D convention (RV64).
///
/// As far as the shared executor reads a convention, it is an eight-byte
/// word and no shadow space. Its
/// registers are RISC-V ones, which the RISC-V lifter names
/// ([`crate::analysis::decompile::lift_rv`]), so the x86 lists are empty.
pub(crate) const RISCV_LP64: Conv = Conv {
    args: &[],
    float_args: &[],
    float_seq: true,
    volatile: &[],
    callee_saved: &[],
    word: 8,
    shadow: 0,
    lone_params: false,
    split_bytes: 8,
};

/// The RISC-V ILP32D convention (RV32): [`RISCV_LP64`] with a four-byte
/// word.
pub(crate) const RISCV_ILP32: Conv = Conv {
    args: &[],
    float_args: &[],
    float_seq: true,
    volatile: &[],
    callee_saved: &[],
    word: 4,
    shadow: 0,
    lone_params: false,
    split_bytes: 4,
};

impl Conv {
    /// The argument slot a register carries, if it carries one.
    ///
    /// # Arguments
    ///
    /// * `r` - A canonical register.
    ///
    /// # Returns
    ///
    /// Its rank among the argument registers: the position among the
    /// integer ones or, on Microsoft x64, among the floating ones either
    /// way, and past all the integer slots on System V, whose arguments a
    /// signature places by [`Conv::param_pos`] instead.
    pub(crate) fn slot(&self, r: Register) -> Option<usize> {
        self.args.iter().position(|a| *a == r).or_else(|| {
            self.float_args.iter().position(|a| *a == r).map(|j| {
                if self.float_seq {
                    self.args.len() + j
                } else {
                    j
                }
            })
        })
    }

    /// The register carrying argument position `i`, as the float positions
    /// spell the signature.
    ///
    /// On Microsoft x64 the register follows the position outright. On
    /// System V the two banks count their own arguments: a floating
    /// position holds the next floating register in order and an integer
    /// one the next integer register, however the two sequences
    /// interleave.
    ///
    /// # Arguments
    ///
    /// * `i` - The argument position, as the signature lists it.
    /// * `floats` - The argument positions that are floating point.
    ///
    /// # Returns
    ///
    /// The register, or `None` when the convention has no such slot.
    pub(crate) fn arg_reg(&self, i: usize, floats: Positions) -> Option<Register> {
        if !self.float_seq {
            return if floats.at(i) {
                self.float_args.get(i).copied()
            } else {
                self.args.get(i).copied()
            };
        }
        let prior_floats = floats.before(i);
        if floats.at(i) {
            self.float_args.get(prior_floats).copied()
        } else {
            self.args.get(i - prior_floats).copied()
        }
    }

    /// Returns the registers carrying a signature's positions, in order.
    ///
    /// # Arguments
    ///
    /// * `count` - How many positions the signature lists.
    /// * `floats` - The positions that are floating point.
    pub(crate) fn arg_regs(
        &self,
        count: usize,
        floats: Positions,
    ) -> impl Iterator<Item = Register> {
        (0..count.min(Positions::COVERED)).filter_map(move |i| self.arg_reg(i, floats))
    }

    /// Returns the positions a register holds, the others being the stack's
    /// words in order.
    ///
    /// # Arguments
    ///
    /// * `floats` - The positions that are floating point.
    pub(crate) fn held(&self, floats: Positions) -> Positions {
        (0..Positions::COVERED)
            .map(|i| self.arg_reg(i, floats).is_some())
            .collect()
    }

    /// Counts the positions a signature lists up to the last register a body
    /// reads.
    ///
    /// # Arguments
    ///
    /// * `params` - The registers the body reads as parameters.
    /// * `floats` - The positions that are floating point.
    /// * `unlisted` - The count a register at no position asks for.
    pub(crate) fn reach(&self, params: &[Register], floats: Positions, unlisted: usize) -> usize {
        (params.iter())
            .map(|r| self.param_pos(*r, floats).map_or(unlisted, |p| p + 1))
            .max()
            .unwrap_or(0)
    }

    /// Counts the positions a signature lists up to its last stack word, none
    /// without one.
    ///
    /// # Arguments
    ///
    /// * `stack` - The stack words.
    /// * `floats` - The positions that are floating point.
    pub(crate) fn stack_reach(&self, stack: u32, floats: Positions) -> usize {
        let last = usize::try_from(stack).ok().and_then(|n| n.checked_sub(1));
        last.map_or(0, |n| self.held(floats).nth_other(n) + 1)
    }

    /// Counts the stack words the positions past the registers take.
    ///
    /// Where the vector registers count apart, a float leaves the integers'
    /// registers alone. A signature longer than they reach ([`Conv::masks`])
    /// counts as all integers, which is the most words it may take.
    ///
    /// # Arguments
    ///
    /// * `count` - How many positions the signature lists.
    /// * `floats` - The positions that are floating point.
    pub(crate) fn stack_words(&self, count: usize, floats: Positions) -> u32 {
        let vectors = if self.float_seq && self.masks(count) {
            floats.before(count)
        } else {
            0
        };
        let past = (count - vectors).saturating_sub(self.args.len())
            + vectors.saturating_sub(self.float_args.len());
        u32::try_from(past).unwrap_or(u32::MAX)
    }

    /// Tells whether float positions say in which registers `count` positions
    /// pass: those of a signature no longer than they reach, and any where the
    /// position alone names the register.
    ///
    /// # Arguments
    ///
    /// * `count` - How many positions the signature lists.
    pub(crate) fn masks(&self, count: usize) -> bool {
        !self.float_seq || count <= Positions::COVERED
    }

    /// The signature position a parameter register holds: the one
    /// [`Conv::arg_reg`] names it for.
    ///
    /// # Arguments
    ///
    /// * `r` - A parameter register.
    /// * `floats` - The argument positions that are floating point.
    ///
    /// # Returns
    ///
    /// Its position, or `None` when the register carries no argument.
    pub(crate) fn param_pos(&self, r: Register, floats: Positions) -> Option<usize> {
        if !self.float_seq {
            return self.slot(r);
        }
        (0..Positions::COVERED).find(|&i| self.arg_reg(i, floats) == Some(r))
    }

    /// Returns the positions a body's floating parameters take on a convention
    /// that counts its two sequences separately.
    ///
    /// A register alone cannot say where among the integers a compiler placed a
    /// float, so the signature lists the integer parameters in their register
    /// order, up to the last one read or, before a stack word, all of them,
    /// the floating ones after them and the stack words last. Where the
    /// position names the register there are none to tell.
    ///
    /// # Arguments
    ///
    /// * `params` - The registers the body reads as parameters.
    /// * `stack` - The stack words it takes.
    pub(crate) fn body_floats(&self, params: &[Register], stack: u32) -> Positions {
        if !self.float_seq {
            return Positions::default();
        }
        let base = if stack > 0 {
            self.args.len()
        } else {
            self.float_base(params)
        };
        let last = self.float_args.iter().rposition(|r| params.contains(r));
        (base..base + last.map_or(0, |n| n + 1)).fold(Positions::default(), Positions::with)
    }

    /// One past the last integer position a body's parameters list: where
    /// the floating parameters' positions start on a convention that counts
    /// its two sequences separately.
    ///
    /// # Arguments
    ///
    /// * `params` - The registers the body reads as parameters.
    pub(crate) fn float_base(&self, params: &[Register]) -> usize {
        params
            .iter()
            .filter(|r| self.args.contains(r))
            .filter_map(|r| self.slot(*r))
            .max()
            .map_or(0, |p| p + 1)
    }

    /// The argument positions a call's registers can reach: the integer
    /// slots, and past them the floating ones on a convention that counts
    /// its two sequences separately.
    pub(crate) fn reg_args(&self) -> usize {
        self.args.len()
            + if self.float_seq {
                self.float_args.len()
            } else {
                0
            }
    }
}

/// Picks the calling convention for a program.
///
/// Raw images default to the Microsoft x64 convention (borer is PE-first);
/// arm64 code follows [`AAPCS64`], ARM32 code [`AAPCS32`] and RISC-V code
/// [`RISCV_LP64`] or [`RISCV_ILP32`] in every format.
///
/// # Arguments
///
/// * `program` - The loaded image; its format selects the convention.
/// * `bitness` - `32` selects cdecl regardless of format.
pub(crate) fn conv(program: &Program, bitness: u32) -> &'static Conv {
    match program.arch.isa() {
        Some(Isa::A64) => return &AAPCS64,
        Some(Isa::A32) => return &AAPCS32,
        Some(Isa::Rv(Xlen::X64)) => return &RISCV_LP64,
        Some(Isa::Rv(Xlen::X32)) => return &RISCV_ILP32,
        Some(Isa::X86 { .. }) | None => {}
    }
    if bitness == 32 {
        return &CDECL_X86;
    }
    match program.format {
        BinaryFormat::Pe | BinaryFormat::Raw | BinaryFormat::Archive => &MS_X64,
        BinaryFormat::Elf | BinaryFormat::MachO => &SYSV_X64,
    }
}

/// Picks the calling convention of one function.
///
/// A function the Go function table lists takes Go's register ABI
/// ([`GO_X64`]) on x86-64, when the table's layout says the releases that
/// wrote it pass arguments in registers; every other function takes the
/// program's ([`conv()`]).
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `entry` - The function's entry.
/// * `bitness` - `32` or `64`.
pub(crate) fn conv_at(program: &Program, entry: u64, bitness: u32) -> &'static Conv {
    if takes_go_registers(program, entry) {
        &GO_X64
    } else {
        conv(program, bitness)
    }
}

/// Whether a function takes Go's register ABI: x86-64 code the Go function
/// table lists, written by releases that pass arguments in registers.
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `entry` - The function's entry.
pub(crate) fn takes_go_registers(program: &Program, entry: u64) -> bool {
    program.arch == crate::program::Arch::X86_64
        && program
            .go
            .as_ref()
            .is_some_and(|g| g.version.register_abi() && g.lists(entry))
}

#[cfg(test)]
mod tests {
    use super::{CDECL_X86, FASTCALL_X86, MS_X64, SYSV_X64, THISCALL_X86, conv};
    use crate::analysis::prototypes::Positions;
    use crate::isa::x86::Register;
    use crate::program::{Arch, BinaryFormat, Program};

    /// Conventions compare by value: the one a program picks equals the
    /// constant it came from wherever that constant was promoted, and two
    /// conventions that pass arguments differently never compare equal.
    ///
    /// The thiscall promotion compared the addresses of `CDECL_X86` and
    /// `THISCALL_X86`, which a `const` does not guarantee to keep.
    ///
    /// # Panics
    ///
    /// When a convention differs from itself or equals another.
    #[test]
    fn conventions_compare_by_value() {
        let mut p = Program::raw(vec![0xc3], Arch::X86, 0, None, Vec::new());
        assert_eq!(conv(&p, 32), &CDECL_X86);
        p.format = BinaryFormat::Elf;
        assert_eq!(conv(&p, 64), &SYSV_X64);
        let all = [&MS_X64, &SYSV_X64, &CDECL_X86, &THISCALL_X86, &FASTCALL_X86];
        for (i, a) in all.iter().enumerate() {
            for (j, b) in all.iter().enumerate() {
                assert_eq!(i == j, a == b, "{i} against {j}");
            }
        }
    }

    /// Six doubles and a format take no stack word on System V, whose vector
    /// registers count apart, and three on Microsoft x64.
    ///
    /// # Panics
    ///
    /// When a count differs.
    #[test]
    fn the_stack_words_of_a_signature_count_each_bank_apart() {
        let at = |r: std::ops::Range<usize>| r.fold(Positions::default(), Positions::with);
        assert_eq!(SYSV_X64.stack_words(7, at(1..7)), 0);
        assert_eq!(SYSV_X64.stack_words(8, at(7..8)), 1);
        assert_eq!(SYSV_X64.stack_words(8, at(0..0)), 2);
        assert_eq!(SYSV_X64.stack_words(9, at(1..2)), 2);
        assert_eq!(SYSV_X64.stack_words(14, at(6..14)), 0);
        assert_eq!(SYSV_X64.stack_words(9, at(0..9)), 1);
        assert_eq!(SYSV_X64.stack_words(33, at(0..8)), 27);
        assert_eq!(MS_X64.stack_words(7, at(1..7)), 3);
        assert_eq!(MS_X64.stack_words(4, at(0..4)), 0);
    }

    /// A register's position is the one the call names it for, and the stack
    /// words take the positions no register holds, in order.
    ///
    /// # Panics
    ///
    /// When a register or a stack word has another position.
    #[test]
    fn registers_and_stack_words_share_no_position() {
        let floats = Positions::default().with(1).with(8);
        assert_eq!(SYSV_X64.param_pos(Register::RSI, floats), Some(2));
        assert_eq!(SYSV_X64.param_pos(Register::XMM1, floats), Some(8));
        assert_eq!(SYSV_X64.param_pos(Register::XMM2, floats), None);
        let held = SYSV_X64.held(floats);
        assert_eq!([held.nth_other(0), held.nth_other(1)], [7, 9]);
        assert_eq!(held.nth_other(30), 38);
        assert_eq!(MS_X64.param_pos(Register::XMM1, floats), Some(1));
        assert_eq!(MS_X64.held(floats), Positions::up_to(4));
        let body = SYSV_X64.body_floats(&[Register::RSI, Register::XMM1], 0);
        assert_eq!(body, Positions::default().with(2).with(3));
    }

    /// System V passes fourteen positions in registers, each bank in its own
    /// order whichever comes first, and none past them.
    ///
    /// # Panics
    ///
    /// When a position names another register.
    #[test]
    fn system_v_places_fourteen_positions_in_registers() {
        use Register::{
            R8, R9, RCX, RDI, RDX, RSI, XMM0, XMM1, XMM2, XMM3, XMM4, XMM5, XMM6, XMM7,
        };
        let ints = [RDI, RSI, RDX, RCX, R8, R9].map(Some);
        let vectors = [XMM0, XMM1, XMM2, XMM3, XMM4, XMM5, XMM6, XMM7].map(Some);
        let none = &[None][..];
        for (floats, expected) in [
            (6..14, [&ints[..], &vectors, none].concat()),
            (0..8, [&vectors[..], &ints, none].concat()),
        ] {
            let floats = floats.fold(Positions::default(), Positions::with);
            let placed: Vec<_> = (0..15).map(|i| SYSV_X64.arg_reg(i, floats)).collect();
            assert_eq!(placed, expected);
        }
    }
}
