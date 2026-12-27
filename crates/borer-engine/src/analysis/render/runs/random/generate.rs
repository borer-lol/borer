//! Functions drawn from a seed, and the inputs they run on.

use super::super::Arg;
use super::super::vectors::{EDGES, cut};
use crate::analysis::decompile::verify::Rng;
use crate::isa::x86::{
    Code, Instruction, InstructionInfoFactory, Mnemonic, OpAccess, OpCodeOperandKind, OpKind,
    Register, sized_register,
};
use crate::num::{from_usize, lo8, lo32};
use crate::program::Arch;
use std::fmt::Write as _;

/// Inputs each function runs on.
pub(super) const INPUTS: usize = 24;

/// Most pieces a function's outermost body has.
const PIECES_MAX: usize = 6;

/// Draws spent on each piece before a body stays shorter: a piece that
/// reads a register or a flag nothing set is drawn again.
const TRIES: usize = 16;

/// Where the function is assembled.
pub(super) const ENTRY: u64 = 0x1000;

/// Bytes the pointer argument points at.
const BUFFER: usize = 64;

/// Bytes of that buffer an access may start in: the rest is room for the
/// loop counter, at most [`COUNT_MAX`], and the widest access.
const BUFFER_STARTS: usize = 40;

/// Most turns a loop takes.
const COUNT_MAX: u8 = 8;

/// The bits of a parameter a loop takes its turns from, at most
/// [`COUNT_MAX`] of them.
const TURNS_MASK: i32 = 7;

/// The registers the drawn instructions compute in, all lost to a call.
/// The first three are drawn twice as often in 64-bit code: the others need
/// a longer encoding, and `r9` on start unset.
const POOL: &[Register] = &[
    Register::RAX,
    Register::RCX,
    Register::RDX,
    Register::RAX,
    Register::RCX,
    Register::RDX,
    Register::R8,
    Register::R9,
    Register::R10,
    Register::R11,
];

/// The immediates an instruction takes besides random ones.
const IMMEDIATES: [i32; 8] = [1, -1, 2, 7, 0x10, 0x7f, -0x80, 0x55];

/// The conditional jumps, for x64 and for x86.
const JUMPS: [(Code, Code); 10] = [
    (Code::Je_rel8_64, Code::Je_rel8_32),
    (Code::Jne_rel8_64, Code::Jne_rel8_32),
    (Code::Jb_rel8_64, Code::Jb_rel8_32),
    (Code::Jae_rel8_64, Code::Jae_rel8_32),
    (Code::Ja_rel8_64, Code::Ja_rel8_32),
    (Code::Jl_rel8_64, Code::Jl_rel8_32),
    (Code::Jge_rel8_64, Code::Jge_rel8_32),
    (Code::Jg_rel8_64, Code::Jg_rel8_32),
    (Code::Js_rel8_64, Code::Js_rel8_32),
    (Code::Jns_rel8_64, Code::Jns_rel8_32),
];

/// The instructions a function is drawn from. What operands one takes, and
/// whether 32-bit code has it, is the assembler's own table's to say.
pub(super) const SHAPES: &[Code] = &[
    Code::Add_r8_rm8,
    Code::Add_rm8_r8,
    Code::Add_rm16_r16,
    Code::Add_rm16_imm8,
    Code::Add_r32_rm32,
    Code::Add_rm32_r32,
    Code::Add_rm32_imm8,
    Code::Add_r64_rm64,
    Code::Add_rm64_imm8,
    Code::Add_rm64_imm32,
    Code::Sub_r8_rm8,
    Code::Sub_r16_rm16,
    Code::Sub_r32_rm32,
    Code::Sub_rm32_imm8,
    Code::Sub_rm64_r64,
    Code::Adc_r8_rm8,
    Code::Adc_r32_rm32,
    Code::Adc_rm32_imm8,
    Code::Adc_r64_rm64,
    Code::Sbb_r8_rm8,
    Code::Sbb_r32_rm32,
    Code::Sbb_rm32_imm8,
    Code::Sbb_r64_rm64,
    Code::And_r8_rm8,
    Code::And_rm16_r16,
    Code::And_r32_rm32,
    Code::And_rm32_imm32,
    Code::And_r64_rm64,
    Code::And_rm64_imm8,
    Code::Or_rm8_imm8,
    Code::Or_r16_rm16,
    Code::Or_r32_rm32,
    Code::Or_rm64_r64,
    Code::Xor_rm8_r8,
    Code::Xor_rm16_imm8,
    Code::Xor_r32_rm32,
    Code::Xor_rm32_imm32,
    Code::Xor_r64_rm64,
    Code::Cmp_r8_rm8,
    Code::Cmp_rm8_imm8,
    Code::Cmp_rm16_r16,
    Code::Cmp_r32_rm32,
    Code::Cmp_rm32_imm8,
    Code::Cmp_r64_rm64,
    Code::Cmp_rm64_imm8,
    Code::Test_rm8_r8,
    Code::Test_rm16_r16,
    Code::Test_rm32_r32,
    Code::Test_rm32_imm32,
    Code::Test_rm64_r64,
    Code::Mov_r8_rm8,
    Code::Mov_rm8_r8,
    Code::Mov_rm8_imm8,
    Code::Mov_r16_rm16,
    Code::Mov_rm16_r16,
    Code::Mov_r32_rm32,
    Code::Mov_rm32_r32,
    Code::Mov_r32_imm32,
    Code::Mov_r64_rm64,
    Code::Mov_rm64_r64,
    Code::Mov_rm64_imm32,
    Code::Movzx_r16_rm8,
    Code::Movzx_r32_rm8,
    Code::Movzx_r32_rm16,
    Code::Movsx_r16_rm8,
    Code::Movsx_r32_rm8,
    Code::Movsx_r32_rm16,
    Code::Movsx_r64_rm8,
    Code::Movsx_r64_rm16,
    Code::Movsxd_r64_rm32,
    Code::Lea_r32_m,
    Code::Lea_r64_m,
    Code::Not_rm8,
    Code::Not_rm16,
    Code::Not_rm32,
    Code::Not_rm64,
    Code::Neg_rm8,
    Code::Neg_rm16,
    Code::Neg_rm32,
    Code::Neg_rm64,
    Code::Inc_rm8,
    Code::Inc_rm32,
    Code::Inc_rm64,
    Code::Dec_rm16,
    Code::Dec_rm32,
    Code::Shl_rm8_imm8,
    Code::Shl_rm16_imm8,
    Code::Shl_rm32_imm8,
    Code::Shl_rm64_imm8,
    Code::Shr_rm8_imm8,
    Code::Shr_rm32_imm8,
    Code::Shr_rm64_imm8,
    Code::Sar_rm16_imm8,
    Code::Sar_rm32_imm8,
    Code::Sar_rm64_imm8,
    Code::Rol_rm16_imm8,
    Code::Rol_rm32_imm8,
    Code::Rol_rm64_imm8,
    Code::Ror_rm8_imm8,
    Code::Ror_rm32_imm8,
    Code::Shl_rm32_CL,
    Code::Shr_rm64_CL,
    Code::Sar_rm32_CL,
    Code::Imul_r16_rm16,
    Code::Imul_r32_rm32,
    Code::Imul_r32_rm32_imm8,
    Code::Imul_r64_rm64,
    Code::Sete_rm8,
    Code::Setb_rm8,
    Code::Seta_rm8,
    Code::Setl_rm8,
    Code::Sets_rm8,
    Code::Cmovne_r16_rm16,
    Code::Cmove_r32_rm32,
    Code::Cmovb_r32_rm32,
    Code::Cmovae_r32_rm32,
    Code::Cmovg_r32_rm32,
    Code::Cmovl_r64_rm64,
    Code::Xchg_rm32_r32,
    Code::Bswap_r32,
    Code::Mul_rm32,
    Code::Mul_rm64,
    Code::Bt_rm32_imm8,
    Code::Bt_rm64_imm8,
    Code::Shld_rm32_r32_imm8,
    Code::Shrd_rm32_r32_imm8,
    Code::Shrd_rm64_r64_imm8,
];

/// What a function is assembled for.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Target {
    /// 64-bit code, its arguments in `rcx`, `rdx` and `r8`.
    X64,
    /// 32-bit code, its arguments on the stack.
    X86,
}

impl Target {
    /// Every target.
    pub(super) const ALL: [Self; 2] = [Self::X64, Self::X86];

    /// The architecture the image states.
    pub(super) fn arch(self) -> Arch {
        match self {
            Self::X64 => Arch::X86_64,
            Self::X86 => Arch::X86,
        }
    }

    /// The width of a register, in bits.
    pub(super) fn bits(self) -> u8 {
        self.arch().word_bits()
    }

    /// The registers of [`POOL`] the target has.
    fn pool(self) -> &'static [Register] {
        match self {
            Self::X64 => POOL,
            Self::X86 => &POOL[..3],
        }
    }

    /// The size of a register, in bytes.
    fn word(self) -> u64 {
        u64::from(self.bits() / 8)
    }

    /// Picks between the two forms of a full-width instruction.
    ///
    /// # Arguments
    ///
    /// * `x64` - The 64-bit form.
    /// * `x86` - The 32-bit form.
    pub(super) fn code(self, x64: Code, x86: Code) -> Code {
        match self {
            Self::X64 => x64,
            Self::X86 => x86,
        }
    }

    /// A register at full width.
    ///
    /// # Arguments
    ///
    /// * `r` - Its 64-bit name.
    pub(super) fn reg(self, r: Register) -> Operand {
        Operand::Reg(sized_register(r, self.bits()))
    }

    /// Memory at a base register and an offset.
    ///
    /// # Arguments
    ///
    /// * `base` - The base's 64-bit name.
    /// * `disp` - The offset in bytes.
    pub(super) fn at(self, base: Register, disp: u64) -> Operand {
        self.indexed(base, None, disp)
    }

    /// Memory at a base register, a scaled index and an offset.
    ///
    /// # Arguments
    ///
    /// * `base` - The base's 64-bit name.
    /// * `index` - The index's 64-bit name and its scale, if any.
    /// * `disp` - The offset in bytes, two's complement.
    fn indexed(self, base: Register, index: Option<(Register, u32)>, disp: u64) -> Operand {
        let (index, scale) = index.unwrap_or((Register::None, 1));
        Operand::Mem {
            base: sized_register(base, self.bits()),
            index: if index == Register::None {
                index
            } else {
                sized_register(index, self.bits())
            },
            scale,
            disp,
        }
    }

    /// A full-width move.
    ///
    /// # Arguments
    ///
    /// * `to` - The destination's 64-bit name.
    /// * `from` - The source.
    pub(super) fn load(self, to: Register, from: Operand) -> Instruction {
        build(
            self.code(Code::Mov_r64_rm64, Code::Mov_r32_rm32),
            &[self.reg(to), from],
        )
    }

    /// A push.
    ///
    /// # Arguments
    ///
    /// * `r` - The register's 64-bit name.
    fn push(self, r: Register) -> Instruction {
        build(self.code(Code::Push_r64, Code::Push_r32), &[self.reg(r)])
    }

    /// A pop.
    ///
    /// # Arguments
    ///
    /// * `r` - The register's 64-bit name.
    fn pop(self, r: Register) -> Instruction {
        build(self.code(Code::Pop_r64, Code::Pop_r32), &[self.reg(r)])
    }

    /// Takes stack.
    ///
    /// # Arguments
    ///
    /// * `bytes` - How much.
    fn take(self, bytes: i32) -> Instruction {
        let code = self.code(Code::Sub_rm64_imm8, Code::Sub_rm32_imm8);
        build(code, &[self.reg(Register::RSP), Operand::Imm(bytes)])
    }

    /// Gives stack back.
    ///
    /// # Arguments
    ///
    /// * `bytes` - How much.
    fn give(self, bytes: i32) -> Instruction {
        let code = self.code(Code::Add_rm64_imm8, Code::Add_rm32_imm8);
        build(code, &[self.reg(Register::RSP), Operand::Imm(bytes)])
    }

    /// Bytes of the two stack slots a function with a frame has.
    fn frame(self) -> i32 {
        match self {
            Self::X64 => 0x10,
            Self::X86 => 8,
        }
    }
}

impl std::fmt::Display for Target {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::X64 => "x64",
            Self::X86 => "x86",
        })
    }
}

/// One operand of an instruction to assemble.
#[derive(Debug, Clone, Copy)]
pub(super) enum Operand {
    /// A register.
    Reg(Register),
    /// A memory operand.
    Mem {
        /// The base register.
        base: Register,
        /// The index register, [`Register::None`] for none.
        index: Register,
        /// What the index is multiplied by.
        scale: u32,
        /// The offset, two's complement.
        disp: u64,
    },
    /// An immediate.
    Imm(i32),
}

/// How many turns a loop takes.
#[derive(Debug, Clone, Copy)]
pub(super) enum Turns {
    /// This many, not zero.
    Fixed(i32),
    /// The low bits of a register ([`TURNS_MASK`]), none at zero.
    Masked(Register),
}

/// One part of a function's body.
#[derive(Debug, Clone)]
pub(super) enum Piece {
    /// One instruction. A slot is addressed from the frame's base; the
    /// emitter adds what the pushes around it moved the stack pointer by.
    Op(Instruction),
    /// A call of the second function on two registers.
    Call(Register, Register),
    /// A push of the first register, the body, and a pop of the second.
    Push(Register, Register, [Vec<Piece>; 1]),
    /// An unsigned division of `rax` by `rcx` at this width, `rdx` cleared
    /// and the lowest bit of `rcx` set first, so it never faults.
    Divide(u8),
    /// The body, run in turns, with those left in `rbx`.
    Loop(Turns, [Vec<Piece>; 1]),
    /// A conditional jump over the first body to the second.
    If(Code, [Vec<Piece>; 2]),
    /// A conditional jump over the body and a return. It stands in no push
    /// and no loop, whose stack it would have to give back.
    Return(Code, [Vec<Piece>; 1]),
}

impl Piece {
    /// The bodies inside.
    pub(super) fn arms(&self) -> &[Vec<Self>] {
        match self {
            Self::Op(_) | Self::Call(..) | Self::Divide(_) => &[],
            Self::Push(_, _, arms) | Self::Loop(_, arms) | Self::Return(_, arms) => arms,
            Self::If(_, arms) => arms,
        }
    }

    /// The bodies inside, to change.
    pub(super) fn arms_mut(&mut self) -> &mut [Vec<Self>] {
        match self {
            Self::Op(_) | Self::Call(..) | Self::Divide(_) => &mut [],
            Self::Push(_, _, arms) | Self::Loop(_, arms) | Self::Return(_, arms) => arms,
            Self::If(_, arms) => arms,
        }
    }

    /// Spells the piece by its shape: each instruction's form, `[]` after
    /// one that touches memory, and a structure's name, bodies and `end`.
    ///
    /// # Arguments
    ///
    /// * `out` - Written with a space before each word.
    fn spell(&self, out: &mut String) {
        let name = match self {
            Self::Op(i) => {
                let memory = if i.memory_base() == Register::None {
                    ""
                } else {
                    "[]"
                };
                let _ = write!(out, " {:?}{memory}", i.code());
                return;
            }
            Self::Call(..) => {
                out.push_str(" call");
                return;
            }
            Self::Divide(_) => {
                out.push_str(" divide");
                return;
            }
            Self::Push(..) => " push",
            Self::Loop(Turns::Fixed(_), _) => " loop",
            Self::Loop(Turns::Masked(_), _) => " count",
            Self::If(..) => " if",
            Self::Return(..) => " return",
        };
        out.push_str(name);
        for (n, arm) in self.arms().iter().enumerate() {
            if n > 0 {
                out.push_str(" else");
            }
            for piece in arm {
                piece.spell(out);
            }
        }
        out.push_str(" end");
    }
}

/// A function to assemble.
#[derive(Debug, Clone)]
pub(super) struct Function {
    /// What it runs on.
    pub(super) target: Target,
    /// Whether its third argument is a pointer, kept in `rsi`; else it is
    /// an integer that starts in `rax`.
    pub(super) pointer: bool,
    /// Whether it has two stack slots, which start as its first two
    /// arguments.
    pub(super) frame: bool,
    /// What it does before it returns `rax`.
    pub(super) body: Vec<Piece>,
}

impl Function {
    /// The function spelled by its target and the shape of each part.
    pub(super) fn shape(&self) -> String {
        let mut out = self.target.to_string();
        for piece in &self.body {
            piece.spell(&mut out);
        }
        out
    }

    /// The function's instructions, its callee's after them.
    ///
    /// # Returns
    ///
    /// The instructions and the width of the result ([`Held::width`]);
    /// `None` when one reads a register, a flag or a slot nothing set,
    /// which no compiler writes and no text can state.
    fn emit(&self) -> Option<(Vec<Instruction>, u8)> {
        let t = self.target;
        let mut e = Emitter::new(self);
        let mut held = 0;
        if self.pointer {
            e.raw(t.push(Register::RSI));
            held += t.word();
        }
        if self.frame {
            e.raw(t.take(t.frame()));
            held += 2 * t.word();
        }
        let third = match t {
            Target::X64 => t.reg(Register::R8),
            Target::X86 => {
                let argument = |k: u64| t.at(Register::RSP, held + (k + 1) * t.word());
                e.raw(t.load(Register::RCX, argument(0)));
                e.raw(t.load(Register::RDX, argument(1)));
                argument(2)
            }
        };
        if self.pointer {
            e.raw(t.load(Register::RSI, third));
            e.raw(t.load(Register::RAX, t.reg(Register::RCX)));
            e.state.regs |= bit(Register::RSI);
        } else {
            e.raw(t.load(Register::RAX, third));
        }
        if self.frame {
            for (k, r) in [(0, Register::RCX), (1, Register::RDX)] {
                let store = t.code(Code::Mov_rm64_r64, Code::Mov_rm32_r32);
                let slot = t.at(Register::RSP, k * t.word());
                e.raw(build(store, &[slot, t.reg(r)]));
            }
        }
        e.body(&self.body);
        e.leave();
        e.finish()
    }

    /// The function's bytes at [`ENTRY`] and the width of its result;
    /// `None` as [`Function::emit`].
    ///
    /// # Panics
    ///
    /// When an instruction the generator built does not encode.
    pub(super) fn assemble(&self) -> Option<(Vec<u8>, u8)> {
        let (code, result) = self.emit()?;
        let bytes = crate::patch::assemble(&code, ENTRY, u32::from(self.target.bits()))
            .expect("the drawn instructions encode");
        Some((bytes, result))
    }
}

/// The bit of a general register in [`State::regs`].
///
/// # Arguments
///
/// * `r` - The register, any width.
fn bit(r: Register) -> u32 {
    1 << r.full_register().number()
}

/// How many low bits a result read from a register needs.
#[derive(Debug, Clone, Copy)]
struct Held {
    /// Those its value takes, on the path where it takes most.
    ///
    /// An argument takes all, an immediate as many as its value does, a copy
    /// as many as what it copies, and a load of a slot none: a compiler
    /// moves a byte or a word in a whole register, so a wide copy says
    /// nothing of its value's width.
    value: u8,
    /// Those the last write covers, on the path where it covers fewest: a
    /// result set by `sete al` is a byte, whatever is left above it.
    written: u8,
}

impl Held {
    /// A value a write of the whole register gives.
    ///
    /// # Arguments
    ///
    /// * `value` - How many low bits it takes.
    fn whole(value: u8) -> Self {
        Self { value, written: 64 }
    }

    /// What the register holds where two paths meet.
    ///
    /// # Arguments
    ///
    /// * `other` - What it holds at the end of the other path.
    fn met(self, other: Self) -> Self {
        Self {
            value: self.value.max(other.value),
            written: self.written.min(other.written),
        }
    }

    /// How many low bits a result read from the register needs.
    fn width(self) -> u8 {
        self.value.min(self.written)
    }

    /// What the register holds after a write of its low bits alone.
    ///
    /// # Arguments
    ///
    /// * `bits` - How many of them the value written takes.
    fn part(bits: u8) -> Self {
        Self {
            value: bits,
            written: bits,
        }
    }
}

/// What holds a value the code so far set.
#[derive(Debug, Clone, Copy)]
struct State {
    /// The registers, a [`bit`] each.
    regs: u32,
    /// The flags, as `rflags_read` numbers them.
    flags: u32,
    /// What each register holds, by number.
    held: [Held; 16],
}

impl State {
    /// What is set where two paths meet.
    ///
    /// # Arguments
    ///
    /// * `other` - What is set at the end of the other path.
    fn met(self, other: Self) -> Self {
        let mut held = self.held;
        for (held, other) in held.iter_mut().zip(other.held) {
            *held = held.met(other);
        }
        Self {
            regs: self.regs & other.regs,
            flags: self.flags & other.flags,
            held,
        }
    }

    /// What a register holds after an instruction writes it.
    ///
    /// # Arguments
    ///
    /// * `i` - The instruction, about to run in this state.
    /// * `n` - Its operand that names the register.
    fn written(&self, i: &Instruction, n: u32) -> Held {
        let to = i.op_register(n);
        let bits = match (to, to.size()) {
            (Register::AH | Register::CH | Register::DH, _) => return Held::part(16),
            (_, 1) => 8,
            (_, 2) => 16,
            (_, 4) => 32,
            _ => 64,
        };
        let copied = |from: u32| match i.op_kind(from) {
            OpKind::Register => self.held[i.op_register(from).full_register().number()],
            OpKind::Memory if i.memory_base().full_register() != Register::RSP => Held::whole(64),
            OpKind::Memory => Held::whole(0),
            _ => Held::whole(least_width(cut(i.immediate(from), bits, false), bits)),
        };
        let from = match i.mnemonic() {
            Mnemonic::Mov => copied(1),
            Mnemonic::Xchg => copied(1 - n),
            Mnemonic::Cmovne
            | Mnemonic::Cmove
            | Mnemonic::Cmovb
            | Mnemonic::Cmovae
            | Mnemonic::Cmovg
            | Mnemonic::Cmovl => copied(0).met(copied(1)),
            _ => Held::whole(64),
        };
        let value = from.width().min(bits);
        if bits < 32 {
            Held::part(value)
        } else {
            Held { value, ..from }
        }
    }
}

/// The fewest of 8, 16, 32 and 64 bits a value is extended from, with zeros
/// or with its sign.
///
/// # Arguments
///
/// * `v` - The value.
/// * `bits` - The width it is extended to.
fn least_width(v: u64, bits: u8) -> u8 {
    [8, 16, 32]
        .into_iter()
        .find(|&least| {
            [false, true]
                .map(|signed| cut(cut(v, least, signed), bits, false))
                .contains(&v)
        })
        .unwrap_or(64)
}

/// Lays a function's instructions out and follows what each may read.
struct Emitter {
    /// What the code runs on.
    target: Target,
    /// Whether the function keeps a pointer in `rsi`.
    pointer: bool,
    /// Whether the function has slots.
    frame: bool,
    /// The instructions, each at an address of its own ([`Emitter::here`])
    /// that a branch names until the encoder places them.
    code: Vec<Instruction>,
    /// Bytes pushed since the frame's base.
    depth: u64,
    /// The calls of the second function, by index.
    calls: Vec<usize>,
    /// What is set here.
    state: State,
    /// What `rax` holds at the returns so far.
    returned: Held,
    /// Whether every read so far was of something set, and every return
    /// outside a push and a loop.
    sound: bool,
    /// Says what registers an instruction reads and writes.
    uses: InstructionInfoFactory,
}

impl Emitter {
    /// Starts a function whose argument registers and `rax` are set.
    ///
    /// # Arguments
    ///
    /// * `f` - The function.
    fn new(f: &Function) -> Self {
        let third = match f.target {
            Target::X64 => bit(Register::R8),
            Target::X86 => 0,
        };
        let regs = [Register::RAX, Register::RCX, Register::RDX, Register::RSP]
            .iter()
            .fold(third, |m, r| m | bit(*r));
        Self {
            target: f.target,
            pointer: f.pointer,
            frame: f.frame,
            code: Vec::new(),
            depth: 0,
            calls: Vec::new(),
            state: State {
                regs,
                flags: 0,
                held: [Held::whole(f.target.bits()); 16],
            },
            returned: Held::whole(0),
            sound: true,
            uses: InstructionInfoFactory::new(),
        }
    }

    /// The address the next instruction gets, from one.
    fn here(&self) -> u64 {
        from_usize(self.code.len()) + 1
    }

    /// Adds an instruction of the scaffolding, whose reads are known good.
    ///
    /// # Arguments
    ///
    /// * `i` - The instruction.
    fn raw(&mut self, mut i: Instruction) {
        i.set_ip(self.here());
        self.code.push(i);
    }

    /// Points a branch at the next instruction.
    ///
    /// # Arguments
    ///
    /// * `at` - The branch's index.
    fn land(&mut self, at: usize) {
        let here = self.here();
        self.code[at].set_near_branch64(here);
    }

    /// Adds an instruction after following what it reads and sets.
    ///
    /// A register written in part stays as set as it was, and a shift by
    /// `cl` leaves no flag set, since a count of zero leaves them all.
    ///
    /// # Arguments
    ///
    /// * `i` - The instruction, a slot addressed from the frame's base.
    fn op(&mut self, mut i: Instruction) {
        if i.memory_base().full_register() == Register::RSP {
            self.sound &= self.frame;
            i.set_memory_displacement64(i.memory_displacement64() + self.depth);
        }
        let (mut reads, mut sets) = (0, 0);
        let mut held = self.state.held;
        let info = self.uses.info(&i);
        for n in 0..i.op_count() {
            let written = !matches!(
                info.op_access(n),
                OpAccess::None | OpAccess::NoMemAccess | OpAccess::Read | OpAccess::CondRead
            );
            if written && i.op_kind(n) == OpKind::Register {
                held[i.op_register(n).full_register().number()] = self.state.written(&i, n);
            }
        }
        if matches!(i.mnemonic(), Mnemonic::Mul | Mnemonic::Div) {
            let bits = general(i.code().op_code().op_kind(0)).map_or(0, |(bits, _)| bits);
            for r in [Register::RAX, Register::RDX] {
                held[r.number()] = Held::whole(bits);
            }
        }
        for used in info.used_registers() {
            let r = used.register();
            if !r.is_gpr() {
                continue;
            }
            match used.access() {
                OpAccess::None | OpAccess::NoMemAccess => {}
                OpAccess::Write if r.size() < 4 => {}
                OpAccess::Write => sets |= bit(r),
                _ => reads |= bit(r),
            }
        }
        self.sound &= reads & !self.state.regs == 0 && i.rflags_read() & !self.state.flags == 0;
        self.state.regs |= sets;
        self.state.held = held;
        self.state.flags = if is_shift(i.code()) && i.op1_register() == Register::CL {
            0
        } else {
            (self.state.flags | i.rflags_modified()) & !i.rflags_undefined()
        };
        self.raw(i);
    }

    /// Adds a body.
    ///
    /// # Arguments
    ///
    /// * `pieces` - Its parts, in order.
    fn body(&mut self, pieces: &[Piece]) {
        let t = self.target;
        for piece in pieces {
            match piece {
                Piece::Op(i) => self.op(*i),
                Piece::Call(first, second) => self.call(*first, *second),
                Piece::Push(from, to, [inner]) => {
                    let pushed = self.state.held[from.number()];
                    self.op(t.push(*from));
                    self.depth += t.word();
                    self.body(inner);
                    self.depth -= t.word();
                    self.op(t.pop(*to));
                    self.state.held[to.number()] = pushed;
                }
                Piece::Divide(bits) => self.divide(*bits),
                Piece::Loop(turns, [inner]) => self.turns(*turns, inner),
                Piece::If(jump, [then, other]) => self.either(*jump, then, other),
                Piece::Return(jump, [inner]) => self.early(*jump, inner),
            }
        }
    }

    /// Adds a division that cannot fault ([`Piece::Divide`]).
    ///
    /// # Arguments
    ///
    /// * `bits` - Its width, 32 or 64.
    fn divide(&mut self, bits: u8) {
        let (or, div) = if bits == 64 {
            (Code::Or_rm64_imm8, Code::Div_rm64)
        } else {
            (Code::Or_rm32_imm8, Code::Div_rm32)
        };
        let divisor = Operand::Reg(sized_register(Register::RCX, bits));
        let edx = Operand::Reg(Register::EDX);
        self.op(build(or, &[divisor, Operand::Imm(1)]));
        self.op(build(Code::Xor_r32_rm32, &[edx, edx]));
        self.op(build(div, &[divisor]));
    }

    /// Gives back what the function took and returns.
    fn leave(&mut self) {
        let t = self.target;
        if self.frame {
            self.raw(t.give(t.frame()));
        }
        if self.pointer {
            self.raw(t.pop(Register::RSI));
        }
        self.raw(ret(t));
        let result = self.state.held[Register::RAX.number()];
        self.returned = self.returned.met(result);
    }

    /// Adds a return some paths jump over.
    ///
    /// # Arguments
    ///
    /// * `jump` - The jump over it.
    /// * `inner` - What runs before it returns.
    fn early(&mut self, jump: Code, inner: &[Piece]) {
        self.sound &= self.depth == 0;
        let over = self.code.len();
        self.op(branch(jump));
        let before = self.state;
        self.body(inner);
        self.leave();
        self.state = before;
        self.land(over);
    }

    /// Adds a call of the second function, which leaves `rax` set and the
    /// rest of [`POOL`] and the flags not.
    ///
    /// # Arguments
    ///
    /// * `first` - The register passed first.
    /// * `second` - The register passed second.
    fn call(&mut self, first: Register, second: Register) {
        let t = self.target;
        let given = match t {
            Target::X64 => {
                self.op(t.load(Register::RDX, t.reg(second)));
                self.op(t.load(Register::RCX, t.reg(first)));
                self.raw(t.take(0x20));
                0x20
            }
            Target::X86 => {
                self.op(t.push(second));
                self.op(t.push(first));
                8
            }
        };
        self.calls.push(self.code.len());
        self.raw(branch(t.code(Code::Call_rel32_64, Code::Call_rel32_32)));
        self.raw(t.give(given));
        self.state.regs &= !POOL.iter().fold(0, |m, r| m | bit(*r));
        self.state.regs |= bit(Register::RAX);
        self.state.flags = 0;
        self.state.held = [Held::whole(0); 16];
        self.state.held[Register::RAX.number()] = Held::whole(32);
    }

    /// Adds a loop that counts `ebx` down to zero.
    ///
    /// The body is laid out twice: the first time says what a turn leaves
    /// set, and only that is set where the next one starts.
    ///
    /// # Arguments
    ///
    /// * `turns` - How many turns.
    /// * `inner` - The body.
    fn turns(&mut self, turns: Turns, inner: &[Piece]) {
        let t = self.target;
        let ebx = Operand::Reg(Register::EBX);
        let outer = self.state.regs;
        self.raw(t.push(Register::RBX));
        self.depth += t.word();
        let none = match turns {
            Turns::Fixed(count) => {
                self.raw(build(Code::Mov_r32_imm32, &[ebx, Operand::Imm(count)]));
                None
            }
            Turns::Masked(r) => {
                let from = Operand::Reg(sized_register(r, 32));
                self.op(build(Code::Mov_r32_rm32, &[ebx, from]));
                self.raw(build(Code::And_rm32_imm8, &[ebx, Operand::Imm(TURNS_MASK)]));
                self.raw(branch(t.code(Code::Je_rel8_64, Code::Je_rel8_32)));
                Some(self.code.len() - 1)
            }
        };
        let (top, target) = (self.code.len(), self.here());
        let start = State {
            regs: outer | bit(Register::RBX),
            flags: 0,
            ..self.state
        };
        self.state = start;
        self.body(inner);
        self.code.truncate(top);
        self.calls.retain(|c| *c < top);
        self.state = self.state.met(start);
        self.body(inner);
        self.raw(build(Code::Dec_rm32, &[ebx]));
        let mut back = branch(t.code(Code::Jne_rel8_64, Code::Jne_rel8_32));
        back.set_near_branch64(target);
        self.raw(back);
        if let Some(none) = none {
            self.land(none);
            self.state = self.state.met(start);
        }
        self.depth -= t.word();
        self.raw(t.pop(Register::RBX));
        self.state.regs &= !bit(Register::RBX) | outer;
        self.state.flags = 0;
    }

    /// Adds an if and its else; only what both leave set is set after.
    ///
    /// # Arguments
    ///
    /// * `jump` - The jump taken to the else.
    /// * `then` - The body it jumps over.
    /// * `other` - The else, empty for none.
    fn either(&mut self, jump: Code, then: &[Piece], other: &[Piece]) {
        let skip = self.code.len();
        self.op(branch(jump));
        let before = self.state;
        self.body(then);
        let after = std::mem::replace(&mut self.state, before);
        let done = self.code.len();
        if !other.is_empty() {
            let jmp = self.target.code(Code::Jmp_rel8_64, Code::Jmp_rel8_32);
            self.raw(branch(jmp));
        }
        self.land(skip);
        if !other.is_empty() {
            self.body(other);
            self.land(done);
        }
        self.state = self.state.met(after);
    }

    /// Adds the second function, which subtracts its second 32-bit argument
    /// from its first, if anything calls it.
    ///
    /// # Returns
    ///
    /// The instructions and the width of the result; `None` when one read
    /// something not set.
    fn finish(mut self) -> Option<(Vec<Instruction>, u8)> {
        let t = self.target;
        if !self.calls.is_empty() {
            for at in std::mem::take(&mut self.calls) {
                self.land(at);
            }
            let (first, second) = match t {
                Target::X64 => (Operand::Reg(Register::ECX), Operand::Reg(Register::EDX)),
                Target::X86 => (t.at(Register::RSP, 4), t.at(Register::RSP, 8)),
            };
            let eax = Operand::Reg(Register::EAX);
            self.raw(build(Code::Mov_r32_rm32, &[eax, first]));
            self.raw(build(Code::Sub_r32_rm32, &[eax, second]));
            self.raw(ret(t));
        }
        self.sound.then_some((self.code, self.returned.width()))
    }
}

/// A return.
///
/// # Arguments
///
/// * `target` - What it runs on.
fn ret(target: Target) -> Instruction {
    build(target.code(Code::Retnq, Code::Retnd), &[])
}

/// A near branch to nowhere yet.
///
/// # Arguments
///
/// * `code` - Its form.
///
/// # Panics
///
/// When the form is no near branch.
fn branch(code: Code) -> Instruction {
    Instruction::with_branch(code, 0).expect("the form is a near branch")
}

/// Builds an instruction.
///
/// # Arguments
///
/// * `code` - Its form.
/// * `operands` - Its operands, as many as the form takes.
pub(super) fn build(code: Code, operands: &[Operand]) -> Instruction {
    let mut i = Instruction::default();
    i.set_code(code);
    for (n, operand) in (0..).zip(operands) {
        match *operand {
            Operand::Reg(r) => {
                i.set_op_kind(n, OpKind::Register);
                i.set_op_register(n, r);
            }
            Operand::Mem {
                base,
                index,
                scale,
                disp,
            } => {
                i.set_op_kind(n, OpKind::Memory);
                i.set_memory_base(base);
                i.set_memory_index(index);
                i.set_memory_index_scale(scale);
                i.set_memory_displ_size(1);
                i.set_memory_displacement64(disp);
            }
            Operand::Imm(v) => {
                i.set_op_kind(n, immediate_kind(code.op_code().op_kind(n)));
                i.set_immediate_i32(n, v);
            }
        }
    }
    i
}

/// How an instruction holds an immediate its form takes.
///
/// # Arguments
///
/// * `kind` - The operand the form states.
///
/// # Panics
///
/// When the generator's table has no form with that operand.
fn immediate_kind(kind: OpCodeOperandKind) -> OpKind {
    match kind {
        OpCodeOperandKind::imm8 => OpKind::Immediate8,
        OpCodeOperandKind::imm8sex16 => OpKind::Immediate8to16,
        OpCodeOperandKind::imm8sex32 => OpKind::Immediate8to32,
        OpCodeOperandKind::imm8sex64 => OpKind::Immediate8to64,
        OpCodeOperandKind::imm32 => OpKind::Immediate32,
        OpCodeOperandKind::imm32sex64 => OpKind::Immediate32to64,
        other => panic!("{other:?} is no immediate the generator draws"),
    }
}

/// Tells a shift or a rotate, whose immediate is a count.
///
/// # Arguments
///
/// * `code` - The instruction's form.
fn is_shift(code: Code) -> bool {
    matches!(
        code.mnemonic(),
        Mnemonic::Shl
            | Mnemonic::Shr
            | Mnemonic::Sar
            | Mnemonic::Rol
            | Mnemonic::Ror
            | Mnemonic::Shld
            | Mnemonic::Shrd
    )
}

/// The width of an operand a form takes from a register, or from a
/// register or memory: its bits, and whether memory will do.
///
/// # Arguments
///
/// * `kind` - The operand the form states.
fn general(kind: OpCodeOperandKind) -> Option<(u8, bool)> {
    match kind {
        OpCodeOperandKind::r8_reg | OpCodeOperandKind::r8_opcode => Some((8, false)),
        OpCodeOperandKind::r16_reg | OpCodeOperandKind::r16_opcode => Some((16, false)),
        OpCodeOperandKind::r32_reg | OpCodeOperandKind::r32_opcode => Some((32, false)),
        OpCodeOperandKind::r64_reg | OpCodeOperandKind::r64_opcode => Some((64, false)),
        OpCodeOperandKind::r8_or_mem => Some((8, true)),
        OpCodeOperandKind::r16_or_mem => Some((16, true)),
        OpCodeOperandKind::r32_or_mem => Some((32, true)),
        OpCodeOperandKind::r64_or_mem => Some((64, true)),
        _ => None,
    }
}

/// Stirs a seed, so near seeds draw nothing alike; never zero for one that
/// is not.
///
/// # Arguments
///
/// * `seed` - The seed, not zero.
fn stirred(seed: u64) -> Rng {
    Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15))
}

/// Draws a function: a body whose every read is of something set.
///
/// A third of the functions are straight lines, a third nest one level
/// deep and a third two.
///
/// # Arguments
///
/// * `target` - What it runs on.
/// * `seed` - The seed, not zero.
pub(super) fn draw(target: Target, seed: u64) -> Function {
    let mut rng = stirred(seed);
    let mut f = Function {
        target,
        pointer: rng.below(3) == 0,
        frame: rng.below(3) == 0,
        body: Vec::new(),
    };
    let (nest, pieces) = (rng.below(3), 1 + rng.below(PIECES_MAX));
    for _ in 0..pieces * TRIES {
        if f.body.len() == pieces {
            break;
        }
        let piece = draw_piece(&mut rng, &f, nest);
        f.body.push(piece);
        if f.emit().is_none() {
            f.body.pop();
        }
    }
    f
}

/// Draws one part of a body, which may read what nothing set.
///
/// # Arguments
///
/// * `rng` - The draws.
/// * `f` - The function it is for.
/// * `nest` - How many levels deep it may go; zero draws an instruction.
fn draw_piece(rng: &mut Rng, f: &Function, nest: usize) -> Piece {
    let kind = if nest == 0 { 6 } else { rng.below(12) };
    let pool = f.target.pool();
    let arm = |rng: &mut Rng| {
        let pieces = 1 + rng.below(3);
        (0..pieces)
            .map(|_| draw_piece(rng, f, nest - 1))
            .collect::<Vec<_>>()
    };
    match kind {
        0 => {
            let (x64, x86) = rng.pick(&JUMPS);
            let then = arm(rng);
            let other = if rng.below(2) == 0 {
                Vec::new()
            } else {
                arm(rng)
            };
            Piece::If(f.target.code(x64, x86), [then, other])
        }
        1 => {
            let turns = if rng.below(2) == 0 {
                Turns::Fixed(draw_count(rng, COUNT_MAX))
            } else {
                Turns::Masked(rng.pick(pool))
            };
            Piece::Loop(turns, [arm(rng)])
        }
        2 => Piece::Push(rng.pick(pool), rng.pick(pool), [arm(rng)]),
        3 => Piece::Call(rng.pick(pool), rng.pick(pool)),
        4 => Piece::Divide(rng.pick(&[32, f.target.bits()])),
        5 => {
            let (x64, x86) = rng.pick(&JUMPS);
            Piece::Return(f.target.code(x64, x86), [arm(rng)])
        }
        _ => Piece::Op(draw_op(rng, f)),
    }
}

/// Draws a count from one.
///
/// # Arguments
///
/// * `rng` - The draws.
/// * `most` - The largest, not zero.
fn draw_count(rng: &mut Rng, most: u8) -> i32 {
    1 + i32::from(lo8(rng.next()) % most)
}

/// Draws one instruction of [`SHAPES`] the target has. Operands that do not
/// go together, as `ah` beside `r8`, do not encode and are drawn again.
///
/// # Arguments
///
/// * `rng` - The draws.
/// * `f` - The function it is for.
fn draw_op(rng: &mut Rng, f: &Function) -> Instruction {
    loop {
        let code = rng.pick(SHAPES);
        if !runs(code, f.target) {
            continue;
        }
        let form = code.op_code();
        let operands: Vec<Operand> = (0..form.op_count())
            .map(|n| draw_operand(rng, f, code, form.op_kind(n)))
            .collect();
        let i = build(code, &operands);
        if crate::patch::assemble(&[i], ENTRY, u32::from(f.target.bits())).is_ok() {
            return i;
        }
    }
}

/// Draws a register of the pool at a width: for a byte of one of the first
/// three, its second byte one time in four.
///
/// # Arguments
///
/// * `rng` - The draws.
/// * `pool` - The registers.
/// * `bits` - The width.
fn draw_register(rng: &mut Rng, pool: &[Register], bits: u8) -> Register {
    let r = rng.pick(pool);
    if bits != 8 {
        return sized_register(r, bits);
    }
    match r {
        Register::RAX if rng.below(4) == 0 => Register::AH,
        Register::RCX if rng.below(4) == 0 => Register::CH,
        Register::RDX if rng.below(4) == 0 => Register::DH,
        Register::R8 => Register::R8L,
        Register::R9 => Register::R9L,
        Register::R10 => Register::R10L,
        Register::R11 => Register::R11L,
        _ => sized_register(r, bits),
    }
}

/// Tells whether a target has an instruction.
///
/// # Arguments
///
/// * `code` - The instruction's form.
/// * `target` - The target.
pub(super) fn runs(code: Code, target: Target) -> bool {
    match target {
        Target::X64 => code.op_code().mode64(),
        Target::X86 => code.op_code().mode32(),
    }
}

/// Draws one operand.
///
/// # Arguments
///
/// * `rng` - The draws.
/// * `f` - The function it is for.
/// * `code` - The instruction's form.
/// * `kind` - The operand the form states.
fn draw_operand(rng: &mut Rng, f: &Function, code: Code, kind: OpCodeOperandKind) -> Operand {
    if let Some((bits, memory)) = general(kind) {
        return match rng.below(8) {
            0..=3 if memory => draw_memory(rng, f, bits),
            _ => None,
        }
        .unwrap_or_else(|| Operand::Reg(draw_register(rng, f.target.pool(), bits)));
    }
    let small = if rng.below(2) == 0 {
        rng.pick(&IMMEDIATES)
    } else {
        i32::from(lo8(rng.next()).cast_signed())
    };
    match kind {
        OpCodeOperandKind::cl => Operand::Reg(Register::CL),
        OpCodeOperandKind::mem => f.target.indexed(
            rng.pick(f.target.pool()),
            Some((rng.pick(f.target.pool()), rng.pick(&[1, 2, 4, 8]))),
            i64::from(small).cast_unsigned(),
        ),
        OpCodeOperandKind::imm8 if is_shift(code) => {
            let width = general(code.op_code().op_kind(0)).map_or(8, |(bits, _)| bits);
            Operand::Imm(draw_count(rng, width - 1))
        }
        OpCodeOperandKind::imm32 | OpCodeOperandKind::imm32sex64 if rng.below(2) == 0 => {
            Operand::Imm(lo32(rng.next()).cast_signed())
        }
        _ => Operand::Imm(small),
    }
}

/// Draws a memory operand the function can reach: the buffer its pointer
/// names, that buffer from a loop's counter, or a slot.
///
/// # Arguments
///
/// * `rng` - The draws.
/// * `f` - The function.
/// * `bits` - The width of the access.
///
/// # Returns
///
/// The operand, `None` when the draw fell on memory the function has not.
fn draw_memory(rng: &mut Rng, f: &Function, bits: u8) -> Option<Operand> {
    let t = f.target;
    let start = from_usize(rng.below(BUFFER_STARTS));
    match rng.below(4) {
        0 if f.pointer => Some(t.at(Register::RSI, start)),
        1 if f.pointer => Some(t.indexed(Register::RSI, Some((Register::RBX, 1)), start)),
        2 | 3 if f.frame => {
            let size = u64::from(bits / 8);
            let lanes = 2 * t.word() / size;
            Some(t.at(Register::RSP, start % lanes * size))
        }
        _ => None,
    }
}

/// Draws the inputs a function runs on: three whole registers each.
///
/// A value is an edge, a small negative number, an edge at the low byte,
/// word or half with junk above it, or junk. One value in eight repeats
/// the first, so equal arguments are seen but rarely.
///
/// # Arguments
///
/// * `f` - The function.
/// * `seed` - The seed, not zero.
pub(super) fn draw_inputs(f: &Function, seed: u64) -> Vec<Vec<Arg>> {
    let mut rng = stirred(seed.rotate_left(32));
    let mut value = |first: Option<u64>| {
        if let Some(first) = first.filter(|_| rng.below(8) == 0) {
            return first;
        }
        let (edge, junk) = (rng.pick(&EDGES), rng.next());
        let v = match rng.below(6) {
            0 => edge,
            1 => (junk % 16).wrapping_neg(),
            2 => (junk & !0xff) | (edge & 0xff),
            3 => (junk & !0xffff) | (edge & 0xffff),
            4 => (junk & !0xffff_ffff) | (edge & 0xffff_ffff),
            _ => junk,
        };
        cut(v, f.target.bits(), false)
    };
    (0..INPUTS)
        .map(|_| {
            let first = value(None);
            let second = value(Some(first));
            let third = if f.pointer {
                Arg::Bytes((0..BUFFER).map(|_| lo8(value(None))).collect())
            } else {
                Arg::Int(value(Some(first)))
            };
            vec![Arg::Int(first), Arg::Int(second), third]
        })
        .collect()
}
