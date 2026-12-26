//! The carry flag apart from the others: `inc` and `dec` set those and keep
//! it, so the two can come from different instructions.

use super::*;
use crate::analysis::decompile::expr::{Step, Stepped};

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
            | Flags::Step(Stepped { carry: Some(_), .. })
            | Flags::Truth(_, Cc(ConditionCode::b | ConditionCode::ae)) => {}
            Flags::FCmp(..)
            | Flags::Result(..)
            | Flags::Step(_)
            | Flags::Truth(..)
            | Flags::Unknown => return None,
        }
        let below = self.condition(Cc(ConditionCode::b));
        Some(below.simplify().unwrap_or(below).truth())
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
