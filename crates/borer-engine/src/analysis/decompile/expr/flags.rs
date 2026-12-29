//! What the flags hold, rewritten and read back as a value.

use super::{Cc, Cond, ConditionCode, Expr, Flags, Op, fold};

/// Which way a count went by one.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::analysis::decompile) enum Step {
    /// Up, as `inc` goes.
    Up,
    /// Down, as `dec` goes.
    Down,
}

/// The two sources of the flags after `inc` or `dec`: the count, which every
/// flag but the carry comes from, and the carry from before.
#[derive(Debug, Clone, PartialEq)]
pub(in crate::analysis::decompile) struct Stepped {
    /// The count after the step.
    pub value: Expr,
    /// The count's width.
    pub bits: u8,
    /// The step.
    pub by: Step,
    /// The carry kept, 0 or 1, or `None` where nothing says what it was.
    pub carry: Option<Expr>,
}

impl Stepped {
    /// Returns the count and the carry kept.
    pub(in crate::analysis::decompile) fn operands(&self) -> impl Iterator<Item = &Expr> {
        std::iter::once(&self.value).chain(&self.carry)
    }

    /// Rewrites the count, then the carry kept.
    ///
    /// # Arguments
    ///
    /// * `to` - Returns what an operand becomes.
    pub(in crate::analysis::decompile) fn map(self, mut to: impl FnMut(Expr) -> Expr) -> Stepped {
        Stepped {
            value: to(self.value),
            carry: self.carry.map(to),
            ..self
        }
    }
}

impl Flags {
    /// Returns the flags a condition over a code holds: these, or after
    /// `inc` or `dec` ([`Flags::Step`]) the one source the code reads. The
    /// signed codes and the overflow read the count's step by one. The carry
    /// alone is unknown where nothing says what the step kept.
    ///
    /// # Arguments
    ///
    /// * `cc` - The code.
    pub(in crate::analysis::decompile) fn asked(self, cc: Cc) -> Flags {
        use ConditionCode as C;
        let Flags::Step(Stepped {
            value,
            bits,
            by,
            carry,
        }) = self
        else {
            return self;
        };
        let one = Expr::Const(1);
        match (cc.0, carry) {
            (C::b | C::ae | C::be | C::a, Some(carry)) => Flags::Shift(value, bits, carry),
            (C::b | C::ae, None) => Flags::Unknown,
            (C::be | C::a, None) | (C::None | C::e | C::ne | C::s | C::ns | C::p | C::np, _) => {
                Flags::Result(value, bits)
            }
            (C::o | C::no | C::l | C::ge | C::le | C::g, _) => match by {
                Step::Up => Flags::Add(fold(Op::Sub, value, one.clone(), bits), one, bits),
                Step::Down => Flags::Cmp(fold(Op::Add, value, one.clone(), bits), one, bits),
            },
        }
    }

    /// Tells whether any operand satisfies `pred`, the left one asked first.
    ///
    /// # Arguments
    ///
    /// * `pred` - Predicate over the operands.
    pub(super) fn any_operand(&self, pred: &dyn Fn(&Expr) -> bool) -> bool {
        match self {
            Flags::Cmp(l, r, _)
            | Flags::Float(l, r, _)
            | Flags::FCmp(_, l, r, _)
            | Flags::Test(l, r, _)
            | Flags::Add(l, r, _) => pred(l) || pred(r),
            Flags::Result(e, _) | Flags::Carry(e) | Flags::Truth(e, _) => pred(e),
            Flags::Shift(e, _, c) => pred(e) || pred(c),
            Flags::Step(s) => s.operands().any(pred),
            Flags::Unknown => false,
        }
    }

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
            Flags::Step(s) => Flags::Step(s.clone().map(|e| swap(&e))),
            Flags::Truth(e, cc) => Flags::Truth(swap(e), *cc),
            Flags::Unknown => Flags::Unknown,
        }
    }
}

impl Cond {
    /// Returns the condition a carry test is really about, where the carry
    /// was kept as the truth of the condition that set it, however many
    /// instructions kept it.
    pub(super) fn kept_carry(&self) -> Option<Cond> {
        let (mut cond, mut holds) = (self, true);
        while let Flags::Carry(Expr::Cond(kept)) | Flags::Shift(_, _, Expr::Cond(kept)) =
            &cond.flags
            && matches!(cond.cc.0, ConditionCode::b | ConditionCode::ae)
        {
            holds ^= cond.cc.0 == ConditionCode::ae;
            cond = kept;
        }
        if std::ptr::eq(cond, self) {
            return None;
        }
        Some(if holds { cond.clone() } else { cond.invert() })
    }

    /// Returns the condition as a value, 0 or 1: the constant it is where
    /// the flags decide it ([`Cond::eval`]).
    pub(in crate::analysis::decompile) fn truth(self) -> Expr {
        match self.eval() {
            Some(holds) => Expr::Const(u64::from(holds)),
            None => Expr::Cond(Box::new(self)),
        }
    }
}
