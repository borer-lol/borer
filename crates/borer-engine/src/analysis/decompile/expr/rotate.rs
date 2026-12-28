//! The shifts [`super::fold`] reads as a rotate.

use super::{Expr, Op, const_of, fold, invokes, known_bits, mask_bits};

/// Returns `l | r` where a logical shift in either is one of the operation's
/// own width, which only the lifter that wrote it knows: a rotate, or the or.
///
/// # Arguments
///
/// * `l` - Left operand.
/// * `r` - Right operand.
/// * `bits` - Width of the operation and of the shifts.
pub(in crate::analysis::decompile) fn joined_shifts(l: Expr, r: Expr, bits: u8) -> Expr {
    own_rotate(Op::Or, &l, &r, bits).unwrap_or_else(|| fold(Op::Or, l, r, bits))
}

/// Reads a rotate ([`own_rotate`]) whose shifts may be wider than the
/// operation.
///
/// `x >> 27` of a 64-bit `x` moves bits 32 and up into a 32-bit result, where
/// `rotl32(x, 5)` has only the low 32. So the value has to fit the width.
///
/// # Arguments
///
/// * `op` - The operation being folded.
/// * `l` - Left operand.
/// * `r` - Right operand.
/// * `bits` - Width of the operation.
///
/// # Returns
///
/// The rotate, or `None` when this is not that shape.
pub(super) fn rotate_idiom(op: Op, l: &Expr, r: &Expr, bits: u8) -> Option<Expr> {
    own_rotate(op, l, r, bits)
        .filter(|e| matches!(e, Expr::Bin(_, x, _) if known_bits(x) <= mask_bits(bits)))
}

/// `(x << n) | (x >> (width - n))` as a rotate, the shifts taken to be of the
/// operation's width.
///
/// The shifts are logical, of one value, by constants that add to the
/// operation width. The width is one `rotl` and `rotr` already name (8,
/// 16, 32, or 64). The printed count is the smaller of the two, and
/// `rotl` on a tie. An arithmetic shift is not a rotate: it fills with
/// the sign. A value that calls stays an or, so the text does not claim
/// the call ran once. A double shift of a register with itself (`shld rax,
/// rax, n`) is this shape; two different registers are not. A variable
/// count is the same rotate when it is masked to a 32-bit or 64-bit
/// width, which is the form `shld x, x, cl` lifts. The printed count is
/// the value under that mask. An 8-bit or 16-bit variable count can be
/// past the operand width, so it stays the shifts.
///
/// # Arguments
///
/// * `op` - The operation being folded.
/// * `l` - Left operand.
/// * `r` - Right operand.
/// * `bits` - Width of the operation.
///
/// # Returns
///
/// The rotate, or `None` when this is not that shape.
fn own_rotate(op: Op, l: &Expr, r: &Expr, bits: u8) -> Option<Expr> {
    if op != Op::Or || !matches!(bits, 8 | 16 | 32 | 64) {
        return None;
    }
    /// `(left, value, count)` of a logical shift, or `None`.
    fn shift(e: &Expr) -> Option<(bool, &Expr, u64)> {
        match e {
            Expr::Bin(Op::Shl, v, n) => Some((true, v.as_ref(), const_of(n)?)),
            Expr::Bin(Op::Shr, v, n) => Some((false, v.as_ref(), const_of(n)?)),
            _ => None,
        }
    }
    if let (Some(a), Some(b)) = (shift(l), shift(r)) {
        if a.1 != b.1 || a.0 == b.0 || invokes(a.1) {
            return None;
        }
        let (left, right) = if a.0 { (a.2, b.2) } else { (b.2, a.2) };
        let width = u64::from(bits);
        if left == 0 || right == 0 || left >= width || right >= width || left + right != width {
            return None;
        }
        let (op, n) = if left <= right {
            (Op::Rol(bits), left)
        } else {
            (Op::Ror(bits), right)
        };
        return Some(Expr::Bin(
            op,
            Box::new(a.1.clone()),
            Box::new(Expr::Const(n)),
        ));
    }
    variable_rotate(l, r, bits)
}

/// `shld` or `shrd` of one value by a count masked to the width.
///
/// The lifter writes `shld x, x, n` as the or of `x << (n & (w - 1))` and
/// `(x >> 1) >> ((w - 1) - (n & (w - 1)))`, and `shrd` with the shifts
/// swapped.
/// That is a rotate by `n` at 32 and 64 bits, where the mask keeps the
/// count inside the width. A rotate reduces its count the same way, so
/// the printed count is `n`. An unmasked count is not this shape. A call
/// in the value or the count stays the shifts.
///
/// # Arguments
///
/// * `l` - Left operand of the or.
/// * `r` - Right operand of the or.
/// * `bits` - Width of the operation.
///
/// # Returns
///
/// The rotate, or `None` when this is not that shape.
fn variable_rotate(l: &Expr, r: &Expr, bits: u8) -> Option<Expr> {
    if !matches!(bits, 32 | 64) {
        return None;
    }
    let mask = u64::from(bits) - 1;
    /// `(op, value, count)` of a logical shift, or `None`.
    fn shift(e: &Expr) -> Option<(Op, &Expr, &Expr)> {
        match e {
            Expr::Bin(op @ (Op::Shl | Op::Shr), v, n) => Some((*op, v.as_ref(), n.as_ref())),
            _ => None,
        }
    }
    /// The value under `& mask`, or `None`.
    fn under_mask(e: &Expr, mask: u64) -> Option<&Expr> {
        match e {
            Expr::Bin(Op::And, n, m) if const_of(m) == Some(mask) => Some(n.as_ref()),
            Expr::Bin(Op::And, m, n) if const_of(m) == Some(mask) => Some(n.as_ref()),
            _ => None,
        }
    }
    /// `(value, rest)` of a shift by one then by `rest`, or `None`.
    fn doubled(e: &Expr, op: Op) -> Option<(&Expr, &Expr)> {
        let (which, inner, rest) = shift(e)?;
        if which != op {
            return None;
        }
        let (which, base, one) = shift(inner)?;
        (which == op && const_of(one) == Some(1)).then_some((base, rest))
    }
    /// Whether `rest` is `(width - 1) - cnt`.
    fn complement(rest: &Expr, cnt: &Expr, mask: u64) -> bool {
        match rest {
            Expr::Bin(Op::Sub, top, c) => const_of(top) == Some(mask) && c.as_ref() == cnt,
            _ => false,
        }
    }
    for (near, far) in [(l, r), (r, l)] {
        let Some((near_op, base, cnt)) = shift(near) else {
            continue;
        };
        let Some(count) = under_mask(cnt, mask) else {
            continue;
        };
        let far_op = if near_op == Op::Shl { Op::Shr } else { Op::Shl };
        let Some((other, rest)) = doubled(far, far_op) else {
            continue;
        };
        if other != base || !complement(rest, cnt, mask) || invokes(base) || invokes(count) {
            continue;
        }
        let op = if near_op == Op::Shl {
            Op::Rol(bits)
        } else {
            Op::Ror(bits)
        };
        return Some(Expr::Bin(
            op,
            Box::new(base.clone()),
            Box::new(count.clone()),
        ));
    }
    None
}
