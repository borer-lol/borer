//! The carry flag as a value, for the instructions that take it in.

use super::*;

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
            | Flags::Truth(_, Cc(ConditionCode::b)) => {}
            Flags::FCmp(..) | Flags::Result(..) | Flags::Truth(..) | Flags::Unknown => return None,
        }
        let below = Cond {
            cc: Cc(ConditionCode::b),
            flags: self.flags.clone(),
        };
        Some(below.truth())
    }
}
