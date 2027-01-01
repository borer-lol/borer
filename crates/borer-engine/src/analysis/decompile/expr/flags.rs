//! What the flags hold, rewritten and read back as a value.

use super::{Cond, Expr, Flags};

impl Flags {
    /// Replaces every subtree equal to `from` with `to` in the operands.
    ///
    /// # Arguments
    ///
    /// * `from` - The subtree to find.
    /// * `to` - Its replacement.
    pub(in crate::analysis::decompile) fn subst(&self, from: &Expr, to: &Expr) -> Flags {
        let swap = |e: &Expr| e.subst(from, to);
        match self {
            Flags::Cmp(l, r, b) => Flags::Cmp(swap(l), swap(r), *b),
            Flags::Float(l, r, b) => Flags::Float(swap(l), swap(r), *b),
            Flags::FCmp(p, l, r, b) => Flags::FCmp(*p, swap(l), swap(r), *b),
            Flags::Test(l, r, b) => Flags::Test(swap(l), swap(r), *b),
            Flags::Result(e, b) => Flags::Result(swap(e), *b),
            Flags::Add(l, r, b) => Flags::Add(swap(l), swap(r), *b),
            Flags::Carry(e) => Flags::Carry(swap(e)),
            Flags::Shift(e, b, c) => Flags::Shift(swap(e), *b, swap(c)),
            Flags::Truth(e, cc) => Flags::Truth(swap(e), *cc),
            Flags::Unknown => Flags::Unknown,
        }
    }
}

impl Cond {
    /// Returns the condition as a value, 0 or 1: the constant it is where
    /// the flags decide it ([`Cond::eval`]).
    pub(in crate::analysis::decompile) fn truth(self) -> Expr {
        match self.eval() {
            Some(holds) => Expr::Const(u64::from(holds)),
            None => Expr::Cond(Box::new(self)),
        }
    }
}
