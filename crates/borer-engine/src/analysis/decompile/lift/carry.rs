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

/// The flags read after an instruction, before they are set again.
#[derive(Debug, Clone, Copy)]
pub(in crate::analysis::decompile) struct FlagsRead {
    /// Every flag that may be read ([`Exec::flags_needed`]).
    pub(super) needed: u32,
    /// The carry is read ([`Exec::carry_read`]).
    pub(in crate::analysis::decompile) carry: bool,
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
        read.carry = (read.carry && set & RflagsBits::CF == 0) || reads & RflagsBits::CF != 0;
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

impl Exec<'_, '_> {
    /// Returns the carry the current flags hold, 0 or 1.
    ///
    /// # Returns
    ///
    /// `None` for flags that leave the carry undecided.
    pub(super) fn carry(&self) -> Option<Expr> {
        match &self.flags {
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
        Some(settled(self.condition(Cc(ConditionCode::b))))
    }

    /// Tells whether the carry is the one flag a later reader needs.
    pub(super) fn carry_only(&self) -> bool {
        self.flags_needed & RflagsBits::CF != 0 && self.flags_needed & NOT_CARRY == 0
    }

    /// Lifts `stc`, `clc` and `cmc`, which set, clear and flip the carry and
    /// keep the other flags.
    ///
    /// The others stay known where the flags hold a result. Beside operands
    /// they are lost, and a reader of them is told so.
    ///
    /// # Arguments
    ///
    /// * `mn` - The instruction.
    ///
    /// # Returns
    ///
    /// Whether it was lifted. A carry nothing reads is not: it may be the
    /// function's answer, which only the instruction shows. Nor is the flip
    /// of an undecided one.
    pub(super) fn set_carry(&mut self, mn: Mnemonic) -> bool {
        let carry = match mn {
            _ if !self.carry_read => None,
            Mnemonic::Stc => Some(Expr::Const(1)),
            Mnemonic::Clc => Some(Expr::Const(0)),
            Mnemonic::Cmc => self.carry().map(|carry| {
                settled(Cond {
                    cc: Cc(ConditionCode::ae),
                    flags: Flags::Carry(carry),
                })
            }),
            _ => None,
        };
        let Some(carry) = carry else {
            return false;
        };
        self.flags = match std::mem::replace(&mut self.flags, Flags::Unknown) {
            _ if self.carry_only() => Flags::Carry(carry),
            Flags::Step(stepped) => Flags::Step(Stepped {
                carry: Some(carry),
                ..stepped
            }),
            Flags::Result(value, bits) | Flags::Shift(value, bits, _) => {
                Flags::Shift(value, bits, carry)
            }
            Flags::Cmp(..)
            | Flags::Float(..)
            | Flags::FCmp(..)
            | Flags::Test(..)
            | Flags::Add(..)
            | Flags::Carry(_)
            | Flags::Truth(..)
            | Flags::Unknown => Flags::Truth(carry, Cc(ConditionCode::b)),
        };
        true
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
            carry: self.carry(),
        })
    }
}
