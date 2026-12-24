//! What a computed frame address may reach: the slots a read through it
//! may read, and the lowest it may land on.

use super::{Expr, Key, Op, Ty, known_bits, min_opt};

/// One read of the stack frame ([`Expr::reads_frame`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::analysis::decompile) enum FrameRead {
    /// Of the slot at an offset, at a type.
    At(i64, Ty),
    /// Of the slot at an offset, by its name alone.
    Named(i64),
    /// Through a computed address: any slot from an offset up.
    From(i64),
}

impl Expr {
    /// Tells whether the expression may read text variable `k`: it reads
    /// it, or, for a stack slot, reads through a computed frame address at
    /// or below the slot (`*(&local_14 + ebx * 4)` may read any slot from
    /// `local_14` up), which a write of the slot changes as well.
    ///
    /// Only a slot asks for the walk to the base, so a register costs one
    /// walk of the expression.
    ///
    /// # Arguments
    ///
    /// * `k` - The variable.
    pub(in crate::analysis::decompile) fn may_read(&self, k: Key) -> bool {
        self.mentions(k)
            || (Expr::base_reads(i64::MIN, k)
                && self
                    .frame_read_base()
                    .is_some_and(|b| Expr::base_reads(b, k)))
    }

    /// Returns what the expression may read ([`Expr::may_read`]), for a
    /// caller that asks once and keeps the answer.
    ///
    /// The variables it names are appended to `keys`, in the order
    /// [`Expr::any_var`] visits them and as often; the return is the lowest frame offset it
    /// reads through a computed address from, whose slots
    /// [`Expr::base_reads`] says it may read as well.
    ///
    /// # Arguments
    ///
    /// * `keys` - Where the variables named go.
    pub(in crate::analysis::decompile) fn reads(&self, keys: &mut Vec<Key>) -> Option<i64> {
        let named = std::cell::RefCell::new(std::mem::take(keys));
        self.any_var(&|v| {
            named.borrow_mut().push(v);
            false
        });
        *keys = named.into_inner();
        self.frame_read_base()
    }

    /// Tells whether a read through a computed frame address from `base`
    /// up may read variable `k`: a slot at or above the base.
    ///
    /// # Arguments
    ///
    /// * `base` - The lowest frame offset the read starts from.
    /// * `k` - The variable.
    pub(in crate::analysis::decompile) fn base_reads(base: i64, k: Key) -> bool {
        matches!(k, Key::Slot(o) if base <= o)
    }

    /// Tells whether one of the reads the expression makes of the stack
    /// frame satisfies `pred`, in one walk.
    ///
    /// # Arguments
    ///
    /// * `pred` - Predicate over a read.
    pub(in crate::analysis::decompile) fn reads_frame(
        &self,
        pred: &dyn Fn(FrameRead) -> bool,
    ) -> bool {
        match self {
            Expr::Deref(a, ty) => match **a {
                Expr::Sp(o) => pred(FrameRead::At(o, *ty)),
                _ => {
                    a.frame_read_from()
                        .is_some_and(|b| pred(FrameRead::From(b)))
                        || a.reads_frame(pred)
                }
            },
            Expr::Var(Key::Slot(o)) => pred(FrameRead::Named(*o)),
            Expr::Const(_) | Expr::Str(_) | Expr::Sp(_) | Expr::Var(_) | Expr::FConst(..) => false,
            Expr::Bin(_, l, r) => l.reads_frame(pred) || r.reads_frame(pred),
            Expr::Un(_, e) | Expr::Sext(e, _) | Expr::Cast(e, ..) | Expr::Bitcast(e, _) => {
                e.reads_frame(pred)
            }
            Expr::Call(_, args) | Expr::Helper(_, args) => args.iter().any(|a| a.reads_frame(pred)),
            Expr::Cond(c) => c.flags.any_operand(&|e| e.reads_frame(pred)),
            Expr::Ternary(c, a, b) => {
                c.flags.any_operand(&|e| e.reads_frame(pred))
                    || a.reads_frame(pred)
                    || b.reads_frame(pred)
            }
        }
    }

    /// The lowest frame offset the expression reads through a computed
    /// address from ([`Expr::frame_floor`]): `k` for `*(&local + x)`, never
    /// for a slot read whole.
    pub(in crate::analysis::decompile) fn frame_read_base(&self) -> Option<i64> {
        match self {
            Expr::Deref(a, _) => match **a {
                Expr::Sp(_) => None,
                _ => min_opt(a.frame_read_from(), a.frame_read_base()),
            },
            Expr::Const(_) | Expr::Str(_) | Expr::Sp(_) | Expr::Var(_) | Expr::FConst(..) => None,
            Expr::Bin(_, l, r) => min_opt(l.frame_read_base(), r.frame_read_base()),
            Expr::Un(_, e) | Expr::Sext(e, _) | Expr::Cast(e, ..) | Expr::Bitcast(e, _) => {
                e.frame_read_base()
            }
            Expr::Call(_, args) | Expr::Helper(_, args) => {
                args.iter().filter_map(Expr::frame_read_base).min()
            }
            Expr::Cond(c) => c.frame_read_base(),
            Expr::Ternary(c, a, b) => min_opt(
                c.frame_read_base(),
                min_opt(a.frame_read_base(), b.frame_read_base()),
            ),
        }
    }

    /// The lowest frame offset the expression's value can point at, as an
    /// address: `k` for `&local_k + x`, never through a value loaded from
    /// memory.
    pub(super) fn frame_address(&self) -> Option<i64> {
        match self {
            Expr::Sp(k) => Some(*k),
            Expr::Bin(_, l, r) => min_opt(l.frame_address(), r.frame_address()),
            Expr::Un(_, e) | Expr::Sext(e, _) | Expr::Cast(e, ..) | Expr::Bitcast(e, _) => {
                e.frame_address()
            }
            Expr::Ternary(_, a, b) => min_opt(a.frame_address(), b.frame_address()),
            Expr::Const(_)
            | Expr::Str(_)
            | Expr::Var(_)
            | Expr::FConst(..)
            | Expr::Deref(..)
            | Expr::Call(..)
            | Expr::Helper(..)
            | Expr::Cond(_) => None,
        }
    }

    /// The lowest frame offset a read through the expression as a computed
    /// address reads: any where it has no floor, `None` when it is no frame
    /// address.
    fn frame_read_from(&self) -> Option<i64> {
        self.frame_address()
            .map(|_| self.frame_floor().unwrap_or(i64::MIN))
    }

    /// Returns the lowest frame offset a frame address may land on: its base,
    /// less an index subtracted from it.
    ///
    /// An index whose bits are bounded below `2^31` (a byte loaded, masked,
    /// scaled by a constant) only reaches up from the base it is added to,
    /// and no further down than its bound from one it is subtracted from
    /// (`&local_8 - (a3 & 1) * 4`).
    ///
    /// # Returns
    ///
    /// `None` when the address may land anywhere: its index is not provably
    /// small, so it may be negative (`&local_88 + (int64_t)a4 * 16`) or wrap
    /// the address space (`&local_418 + rcx * 8` for an `rcx` near `2^61`),
    /// or it is no frame address.
    pub(in crate::analysis::decompile) fn frame_floor(&self) -> Option<i64> {
        /// Largest index that cannot wrap an address around.
        const SMALL: u64 = 1 << 31;
        /// An upper bound of `e`'s unsigned value, when one is known.
        fn bound(e: &Expr) -> u64 {
            match e {
                Expr::Bin(Op::Mul, l, r) => match (&**l, &**r) {
                    (x, Expr::Const(c)) | (Expr::Const(c), x) => bound(x).saturating_mul(*c),
                    _ => u64::MAX,
                },
                Expr::Bin(Op::Shl, x, s) => match **s {
                    Expr::Const(s) if s < 64 => bound(x).saturating_mul(1 << s),
                    _ => u64::MAX,
                },
                Expr::Bin(Op::Add, l, r) => bound(l).saturating_add(bound(r)),
                _ => known_bits(e),
            }
        }
        /// The bound of an index, when it is small and no frame address.
        fn index(e: &Expr) -> Option<i64> {
            if e.frame_address().is_some() {
                return None;
            }
            i64::try_from(bound(e).min(SMALL + 1))
                .ok()
                .filter(|b| b.unsigned_abs() <= SMALL)
        }
        match self {
            Expr::Sp(k) => Some(*k),
            Expr::Bin(Op::Add, l, r) => match (index(l), index(r)) {
                (None, Some(_)) => l.frame_floor(),
                (Some(_), None) => r.frame_floor(),
                (Some(_), Some(_)) | (None, None) => None,
            },
            Expr::Bin(Op::Sub, l, r) => l.frame_floor()?.checked_sub(index(r)?),
            Expr::Const(_)
            | Expr::Str(_)
            | Expr::Var(_)
            | Expr::FConst(..)
            | Expr::Deref(..)
            | Expr::Bin(..)
            | Expr::Un(..)
            | Expr::Sext(..)
            | Expr::Cast(..)
            | Expr::Bitcast(..)
            | Expr::Call(..)
            | Expr::Helper(..)
            | Expr::Cond(_)
            | Expr::Ternary(..) => None,
        }
    }
}
