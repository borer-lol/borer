//! What a computed frame address may reach: the slots a read through it
//! may read, and whether it may land below its base.

use super::{Expr, Flags, Key, Op, known_bits, min_opt};

impl Expr {
    /// Tells whether the expression may read text variable `k`: it reads
    /// it, or, for a stack slot, reads through a computed frame address at
    /// or below the slot (`*(&local_14 + ebx * 4)` may read any slot from
    /// `local_14` up), which a write of the slot changes as well.
    ///
    /// # Arguments
    ///
    /// * `k` - The variable.
    pub(in crate::analysis::decompile) fn may_read(&self, k: Key) -> bool {
        self.mentions(k)
            || self
                .frame_read_base()
                .is_some_and(|b| Expr::base_reads(b, k))
    }

    /// Returns what the expression may read ([`Expr::may_read`]), for a
    /// caller that asks once and keeps the answer.
    ///
    /// The variables it names are appended to `keys`, in the order it
    /// names them and as often; the return is the lowest frame offset it
    /// reads through a computed address from, whose slots
    /// [`Expr::base_reads`] says it may read as well.
    ///
    /// # Arguments
    ///
    /// * `keys` - Where the variables named go.
    pub(in crate::analysis::decompile) fn reads(&self, keys: &mut Vec<Key>) -> Option<i64> {
        self.push_vars(keys);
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

    /// Appends each variable the expression names to `out`, as
    /// [`Expr::any_var`] visits them.
    ///
    /// # Arguments
    ///
    /// * `out` - Where the variables go.
    fn push_vars(&self, out: &mut Vec<Key>) {
        match self {
            Expr::Var(v) => out.push(*v),
            Expr::Const(_) | Expr::Str(_) | Expr::Sp(_) | Expr::FConst(..) => {}
            Expr::Deref(a, _) if matches!(**a, Expr::Sp(_)) => {
                if let Expr::Sp(k) = **a {
                    out.push(Key::Slot(k));
                }
            }
            Expr::Bin(_, l, r) => {
                l.push_vars(out);
                r.push_vars(out);
            }
            Expr::Un(_, e)
            | Expr::Deref(e, _)
            | Expr::Sext(e, _)
            | Expr::Cast(e, ..)
            | Expr::Bitcast(e, _) => e.push_vars(out),
            Expr::Call(_, args) | Expr::Helper(_, args) => {
                args.iter().for_each(|a| a.push_vars(out));
            }
            Expr::Cond(c) => c.flags.push_vars(out),
            Expr::Ternary(c, a, b) => {
                c.flags.push_vars(out);
                a.push_vars(out);
                b.push_vars(out);
            }
        }
    }

    /// The lowest frame offset the expression reads through a computed
    /// address from: `k` for `*(&local + x)`, any offset when `x` may
    /// reach below it ([`Expr::reaches_below`]), never for a slot read
    /// whole.
    pub(super) fn frame_read_base(&self) -> Option<i64> {
        match self {
            Expr::Deref(a, _) => match **a {
                Expr::Sp(_) => None,
                _ => min_opt(
                    a.frame_address()
                        .map(|b| if a.reaches_below() { i64::MIN } else { b }),
                    a.frame_read_base(),
                ),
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

    /// Tells whether a frame address may land below its base: an index
    /// added to it is not provably small, so it may be negative
    /// (`&local_88 + (int64_t)a4 * 16`) or wrap the address space
    /// (`&local_418 + rcx * 8` for an `rcx` near `2^61`).
    ///
    /// An index whose bits are bounded below `2^31` (a byte loaded,
    /// masked, scaled by a constant) only reaches up from the base.
    pub(in crate::analysis::decompile) fn reaches_below(&self) -> bool {
        /// Largest index that cannot reach below a frame base.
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
        match self {
            Expr::Sp(_) => false,
            Expr::Bin(Op::Add, l, r) => match (l.frame_address(), r.frame_address()) {
                (Some(_), None) => l.reaches_below() || bound(r) > SMALL,
                (None, Some(_)) => r.reaches_below() || bound(l) > SMALL,
                _ => true,
            },
            _ => true,
        }
    }
}

impl Flags {
    /// Appends each variable the operands name to `out`, as
    /// [`Flags::any_var`] visits them.
    ///
    /// # Arguments
    ///
    /// * `out` - Where the variables go.
    fn push_vars(&self, out: &mut Vec<Key>) {
        match self {
            Flags::Cmp(l, r, _)
            | Flags::Float(l, r, _)
            | Flags::FCmp(_, l, r, _)
            | Flags::Test(l, r, _)
            | Flags::Add(l, r, _)
            | Flags::Shift(l, _, r) => {
                l.push_vars(out);
                r.push_vars(out);
            }
            Flags::Result(e, _) | Flags::Carry(e) | Flags::Truth(e, _) => e.push_vars(out),
            Flags::Unknown => {}
        }
    }
}
