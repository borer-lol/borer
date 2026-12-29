//! The shifts [`super::fold`] reads as a rotate.

use super::{Expr, Op, UnOp, const_of, fold, invokes, mask, same_low_bits, shifts_at, unary};

/// `(x << n) | (x >> (width - n))` as a rotate.
///
/// The shifts are logical, of one value of the operation's width
/// ([`shifts_at`]), by constants that add to it: `x >> 27` of a 64-bit `x`
/// moves bits 32 and up into a 32-bit result, where `rotl32(x, 5)` has only
/// the low 32. The right shift's value may carry a cut to the width, which
/// the rotate does itself, so the left one's is printed. The width is one
/// `rotl` and `rotr` already name (8, 16, 32, or 64). The printed count is
/// the smaller of the two, and `rotl` on a tie. An arithmetic shift is not a
/// rotate: it fills with the sign. A value that calls stays an or, so the
/// text does not claim the call ran once. A double shift of a register with
/// itself (`shld rax, rax, n`) is this shape; two different registers are
/// not. A variable count is the same rotate when it is masked to a 32-bit or
/// 64-bit width, which is the form `shld x, x, cl` lifts. The printed count
/// is the value under that mask. An 8-bit or 16-bit variable count can be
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
pub(super) fn rotate_idiom(op: Op, l: &Expr, r: &Expr, bits: u8) -> Option<Expr> {
    if op != Op::Or || !matches!(bits, 8 | 16 | 32 | 64) {
        return None;
    }
    let counted = |e| {
        let (left, x, n) = logical_shift(e, bits)?;
        Some((left, x, const_of(n)?))
    };
    if let (Some(a), Some(b)) = (counted(l), counted(r)) {
        if a.0 == b.0 {
            return None;
        }
        let (x, left, right) = if a.0 {
            (a.1, a.2, b.2)
        } else {
            (b.1, b.2, a.2)
        };
        let width = u64::from(bits);
        if left == 0 || right == 0 || left >= width || right >= width || left + right != width {
            return None;
        }
        if !same_low_bits(a.1, b.1, bits) || invokes(a.1) {
            return None;
        }
        let (op, n) = if left <= right {
            (Op::Rol(bits), left)
        } else {
            (Op::Ror(bits), right)
        };
        return Some(Expr::Bin(op, Box::new(x.clone()), Box::new(Expr::Const(n))));
    }
    variable_rotate(l, r, bits)
}

/// Returns whether a logical shift of a value of `bits` bits goes left, the
/// value and the count.
///
/// # Arguments
///
/// * `e` - The shift.
/// * `bits` - The width.
///
/// # Returns
///
/// `None` for another operation and for a shift right of a wider value.
fn logical_shift(e: &Expr, bits: u8) -> Option<(bool, &Expr, &Expr)> {
    match e {
        Expr::Bin(Op::Shl, x, n) => Some((true, x, n)),
        Expr::Bin(Op::Shr(shifted), x, n) if shifts_at(*shifted, x, bits) => Some((false, x, n)),
        _ => None,
    }
}

/// Returns the count that is left of `bits - 1` after another: `~n & 31`.
///
/// It is `31 - (n & 31)` with the count under one mask instead of two
/// operations, so a double shift of two registers by `cl` stays small enough
/// to be written where it is read.
///
/// # Arguments
///
/// * `count` - The count, below the width.
/// * `bits` - The width, 32 or 64.
pub(in crate::analysis::decompile) fn rest_of_count(count: Expr, bits: u8) -> Expr {
    mask(unary(UnOp::Not, count, bits), u64::from(bits) - 1)
}

/// `shld` or `shrd` of one value by a count masked to the width.
///
/// The lifter writes `shld x, x, n` as the or of `x << (n & (w - 1))` and
/// `(x >> 1) >> (~n & (w - 1))` ([`rest_of_count`]), and `shrd` with the
/// shifts swapped. Code that computes the second count itself, as `31 - n`,
/// lifts it as `(31 - n) & 31`, since every variable count is masked.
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
    let top = u64::from(bits) - 1;
    /// The value under `& mask`, or `None`.
    fn under_mask(e: &Expr, mask: u64) -> Option<&Expr> {
        match e {
            Expr::Bin(Op::And, n, m) if const_of(m) == Some(mask) => Some(n.as_ref()),
            Expr::Bin(Op::And, m, n) if const_of(m) == Some(mask) => Some(n.as_ref()),
            _ => None,
        }
    }
    /// `(value, rest)` of a shift by one then by `rest`, or `None`.
    fn doubled(e: &Expr, left: bool, bits: u8) -> Option<(&Expr, &Expr)> {
        let (outer, inner, rest) = logical_shift(e, bits)?;
        let (first, base, one) = logical_shift(inner, bits)?;
        (outer == left && first == left && const_of(one) == Some(1)).then_some((base, rest))
    }
    /// Whether `rest` is `(width - 1) - cnt`, as a complement or a difference.
    fn complement(rest: &Expr, cnt: &Expr, bits: u8) -> bool {
        let top = u64::from(bits) - 1;
        let less = fold(Op::Sub, Expr::Const(top), cnt.clone(), bits);
        *rest == rest_of_count(cnt.clone(), bits) || *rest == mask(less, top)
    }
    for (near, far) in [(l, r), (r, l)] {
        let Some((left, base, cnt)) = logical_shift(near, bits) else {
            continue;
        };
        let Some(count) = under_mask(cnt, top) else {
            continue;
        };
        let Some((other, rest)) = doubled(far, !left, bits) else {
            continue;
        };
        if !same_low_bits(other, base, bits)
            || !complement(rest, cnt, bits)
            || invokes(base)
            || invokes(count)
        {
            continue;
        }
        let (op, x) = if left {
            (Op::Rol(bits), base)
        } else {
            (Op::Ror(bits), other)
        };
        return Some(Expr::Bin(op, Box::new(x.clone()), Box::new(count.clone())));
    }
    None
}
