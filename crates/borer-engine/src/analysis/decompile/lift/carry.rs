//! The carry flag apart from the others: `inc` and `dec` set those and keep
//! it, `stc`, `clc` and `cmc` set it and keep those, so the two can come from
//! different instructions.

use super::*;
use crate::analysis::decompile::expr::{Step, Stepped};

/// The flags that say something of a result, the carry left out.
const NOT_CARRY: u32 = RflagsBits::ZF | RflagsBits::SF | RflagsBits::OF | RflagsBits::PF;

/// What a block does with the carry it starts with.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::analysis::decompile) enum CarryUse {
    /// Reads it before setting its own.
    Reads,
    /// Sets its own first.
    Sets,
    /// Leaves it as it was.
    Keeps,
}

/// Tells what a block does with the carry it starts with.
///
/// # Arguments
///
/// * `instrs` - The block's instructions.
pub(in crate::analysis::decompile) fn carry_use(instrs: &[Instruction]) -> CarryUse {
    for i in instrs {
        if i.rflags_read() & RflagsBits::CF != 0 {
            return CarryUse::Reads;
        }
        if flags_always_written(i) & RflagsBits::CF != 0 {
            return CarryUse::Sets;
        }
    }
    CarryUse::Keeps
}

/// What reads the carry an instruction leaves, before it is set again.
#[derive(Debug, Clone, Copy, Default)]
pub(in crate::analysis::decompile) struct CarryRead {
    /// An instruction of the function reads it.
    pub here: bool,
    /// Something reads it whose text does not show its value: a callee, or
    /// an instruction that stays assembly.
    pub unshown: bool,
}

impl CarryRead {
    /// Returns what reads the carry before an instruction, given what reads
    /// it after.
    ///
    /// # Arguments
    ///
    /// * `instr` - The instruction.
    fn before(self, instr: &Instruction) -> Self {
        let sets = flags_always_written(instr) & RflagsBits::CF != 0;
        let reads = instr.rflags_read() & RflagsBits::CF != 0;
        let calls = matches!(
            instr.flow_control(),
            FlowControl::Call | FlowControl::IndirectCall
        );
        let after = if sets { Self::default() } else { self };
        Self {
            here: after.here || reads,
            unshown: after.unshown
                || calls
                || reads && !self.shown_by(instr)
                || after.here && may_lose_carry(instr),
        }
    }

    /// Tells whether the text of an instruction that reads the carry shows
    /// the carry's value, as a lifted one does. A `cmc` shows it only
    /// through the readers after it.
    ///
    /// # Arguments
    ///
    /// * `instr` - The instruction, with `self` what reads the carry after
    ///   it.
    fn shown_by(self, instr: &Instruction) -> bool {
        match instr.mnemonic() {
            Mnemonic::Cmc => self.here && !self.unshown,
            Mnemonic::Adc | Mnemonic::Sbb => !instr.has_lock_prefix(),
            Mnemonic::Rcl | Mnemonic::Rcr => instr.try_immediate(1).is_ok_and(|by| by == 1),
            _ => instr.condition_code() != ConditionCode::None && instr.op_count() <= 2,
        }
    }

    /// Returns what reads the carry a block starts with, given what reads
    /// the one it ends with.
    ///
    /// # Arguments
    ///
    /// * `instrs` - The block's instructions.
    pub(in crate::analysis::decompile) fn before_block(self, instrs: &[Instruction]) -> Self {
        instrs.iter().rev().fold(self, Self::before)
    }
}

/// Tells whether an instruction that leaves the carry as it was, or may,
/// leaves flags that no longer say what it is.
///
/// The lifter forgets its flags at any instruction that changes one, the
/// interrupt flag among them, and at `xgetbv` and `int 0x80`, which change
/// none. The direction flag is held apart, and `inc` and `dec` keep the
/// carry beside their result ([`Exec::keep_carry`]).
///
/// # Arguments
///
/// * `instr` - The instruction.
fn may_lose_carry(instr: &Instruction) -> bool {
    match instr.mnemonic() {
        Mnemonic::Inc | Mnemonic::Dec => false,
        Mnemonic::Xgetbv => true,
        _ => instr.rflags_modified() & !RflagsBits::DF != 0 || kernel::is_linux_gate(instr),
    }
}

/// The flags read after an instruction, before they are set again.
#[derive(Debug, Clone, Copy)]
pub(in crate::analysis::decompile) struct FlagsRead {
    /// Every flag that may be read ([`Exec::flags_needed`]).
    pub(super) needed: u32,
    /// What reads the carry ([`Exec::carry_read`]).
    pub(in crate::analysis::decompile) carry: CarryRead,
}

/// Returns, per instruction, the flags read after it, in the block or past
/// its end.
///
/// # Arguments
///
/// * `instrs` - The block's instructions.
/// * `facts` - Which flags a block after it reads.
pub(in crate::analysis::decompile) fn flags_read_after(
    instrs: &[Instruction],
    facts: &BlockFacts<'_>,
) -> Vec<FlagsRead> {
    let mut read = FlagsRead {
        needed: if facts.flags_out { u32::MAX } else { 0 },
        carry: facts.carry_out,
    };
    let mut after = vec![read; instrs.len()];
    for (slot, instr) in after.iter_mut().zip(instrs).rev() {
        *slot = read;
        let (set, reads) = (flags_always_written(instr), instr.rflags_read());
        read.needed = (read.needed & !set) | reads;
        read.carry = read.carry.before(instr);
    }
    after
}

/// Returns a condition as a value, 0 or 1, in its simplest form.
///
/// # Arguments
///
/// * `cond` - The condition.
fn settled(cond: Cond) -> Expr {
    cond.simplify().unwrap_or(cond).truth()
}

impl Flags {
    /// Returns the carry the flags hold, 0 or 1.
    ///
    /// # Returns
    ///
    /// `None` for flags that leave the carry undecided.
    pub(in crate::analysis::decompile) fn carry(&self) -> Option<Expr> {
        match self {
            Flags::Cmp(..)
            | Flags::Float(..)
            | Flags::Test(..)
            | Flags::Add(..)
            | Flags::Carry(_)
            | Flags::Shift(..)
            | Flags::Truth(_, Cc(ConditionCode::b | ConditionCode::ae)) => {}
            Flags::Step(stepped) => return stepped.carry.clone(),
            Flags::FCmp(..) | Flags::Result(..) | Flags::Truth(..) | Flags::Unknown => return None,
        }
        Some(settled(Cond {
            cc: Cc(ConditionCode::b),
            flags: self.clone(),
        }))
    }

    /// Returns the flags with another carry.
    ///
    /// The zero and the sign flag stay known where an integer operation set
    /// them, and the overflow only after `inc` and `dec`. Beside other flags
    /// all but the carry are lost, and a reader of them is told so.
    ///
    /// # Arguments
    ///
    /// * `carry` - The carry, 0 or 1.
    fn with_carry(self, carry: Expr) -> Flags {
        let integers = |l: &Expr, r: &Expr| !l.is_float() && !r.is_float();
        match self {
            Flags::Step(stepped) => Flags::Step(Stepped {
                carry: Some(carry),
                ..stepped
            }),
            Flags::Result(value, bits) | Flags::Shift(value, bits, _) => {
                Flags::Shift(value, bits, carry)
            }
            Flags::Cmp(l, r, bits) if integers(&l, &r) => {
                Flags::Shift(fold(Op::Sub, l, r, bits), bits, carry)
            }
            Flags::Test(l, r, bits) => Flags::Shift(fold(Op::And, l, r, bits), bits, carry),
            Flags::Add(l, r, bits) => Flags::Shift(fold(Op::Add, l, r, bits), bits, carry),
            Flags::Cmp(..)
            | Flags::Float(..)
            | Flags::FCmp(..)
            | Flags::Carry(_)
            | Flags::Truth(..)
            | Flags::Unknown => Flags::Truth(carry, Cc(ConditionCode::b)),
        }
    }
}

impl Exec<'_, '_> {
    /// Tells whether the carry is the one flag a later reader needs.
    pub(super) fn carry_only(&self) -> bool {
        self.flags_needed & RflagsBits::CF != 0 && self.flags_needed & NOT_CARRY == 0
    }

    /// Lifts `stc`, `clc` and `cmc`, which set, clear and flip the carry and
    /// keep the other flags.
    ///
    /// The instruction's own line stays unless every reader of the carry is
    /// in the function and shows its value: a carry nothing reads may be the
    /// function's answer, a callee gets it without a word in the text, and
    /// an undecided one is flipped by the line alone.
    ///
    /// # Arguments
    ///
    /// * `instr` - The instruction.
    pub(super) fn set_carry(&mut self, instr: &Instruction) {
        let carry = match instr.mnemonic() {
            Mnemonic::Stc => Some(Expr::Const(1)),
            Mnemonic::Clc => Some(Expr::Const(0)),
            _ => self.flags.carry().map(|carry| {
                settled(Cond {
                    cc: Cc(ConditionCode::ae),
                    flags: Flags::Carry(carry),
                })
            }),
        };
        let before = std::mem::replace(&mut self.flags, Flags::Unknown);
        let read = self.carry_read;
        if !read.here || read.unshown || carry.is_none() {
            self.unmodeled(instr);
        }
        self.flags = match carry {
            _ if !read.here => before,
            Some(carry) if self.carry_only() => Flags::Carry(carry),
            Some(carry) => before.with_carry(carry),
            None => Flags::Unknown,
        };
    }

    /// Returns the condition a code asks of the current flags
    /// ([`Flags::asked`]).
    ///
    /// # Arguments
    ///
    /// * `cc` - The code.
    pub(super) fn condition(&self, cc: Cc) -> Cond {
        Cond {
            cc,
            flags: self.flags.clone().asked(cc),
        }
    }

    /// Returns the flags `inc` or `dec` leaves where a later instruction
    /// reads the carry it keeps.
    ///
    /// # Arguments
    ///
    /// * `mn` - `Inc` or `Dec`.
    /// * `value` - The count after it.
    /// * `bits` - Operand width.
    pub(super) fn keep_carry(&self, mn: Mnemonic, value: Expr, bits: u8) -> Flags {
        Flags::Step(Stepped {
            value,
            bits,
            by: if mn == Mnemonic::Inc {
                Step::Up
            } else {
                Step::Down
            },
            carry: self.flags.carry(),
        })
    }
}
