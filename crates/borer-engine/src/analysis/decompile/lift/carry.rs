//! The carry flag apart from the others: `inc` and `dec` set those and keep
//! it, so the two can come from different instructions.

use super::*;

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
            | Flags::Truth(_, Cc(ConditionCode::b | ConditionCode::ae)) => {}
            Flags::FCmp(..) | Flags::Result(..) | Flags::Truth(..) | Flags::Unknown => return None,
        }
        let below = Cond {
            cc: Cc(ConditionCode::b),
            flags: self.flags.clone(),
        };
        Some(below.simplify().unwrap_or(below).truth())
    }

    /// Returns the condition a code asks of the current flags.
    ///
    /// Where `inc` or `dec` kept the carry, the code reads the one source it
    /// needs: the count, or for the overflow the count's step by one.
    ///
    /// # Arguments
    ///
    /// * `cc` - The code.
    pub(super) fn condition(&self, cc: Cc) -> Cond {
        use ConditionCode as C;
        let step = self.flag_src.map(|i| i.mnemonic());
        let flags = match (&self.flags, step, cc.0) {
            (_, _, C::None | C::b | C::ae | C::be | C::a) => self.flags.clone(),
            (
                Flags::Shift(v, bits, _),
                Some(Mnemonic::Inc | Mnemonic::Dec),
                C::e | C::ne | C::s | C::ns | C::p | C::np,
            ) => Flags::Result(v.clone(), *bits),
            (Flags::Shift(v, bits, _), Some(Mnemonic::Inc), _) => {
                let one = Expr::Const(1);
                Flags::Add(fold(Op::Sub, v.clone(), one.clone(), *bits), one, *bits)
            }
            (Flags::Shift(v, bits, _), Some(Mnemonic::Dec), _) => {
                let one = Expr::Const(1);
                Flags::Cmp(fold(Op::Add, v.clone(), one.clone(), *bits), one, *bits)
            }
            _ => self.flags.clone(),
        };
        Cond { cc, flags }
    }

    /// Returns the flags an instruction leaves that sets every flag but the
    /// carry, which a later instruction reads.
    ///
    /// # Arguments
    ///
    /// * `v` - The result, which the other flags are read from, the overflow
    ///   by [`Exec::condition`].
    /// * `bits` - Operand width.
    pub(super) fn keep_carry(&self, v: Expr, bits: u8) -> Flags {
        match self.carry() {
            Some(carry) => Flags::Shift(v, bits, carry),
            None => Flags::Result(v, bits),
        }
    }
}
