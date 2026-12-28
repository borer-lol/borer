//! The masks of the bitwise operators, as C spells them at the width of the
//! value they are applied to.

use super::{Expr, Key, Names, UNARY, lo32, paren_if_lower, render_const};
use crate::analysis::decompile::vector::packs;

/// The text of an `and` mask that clears only low bits.
///
/// A mask with its top bit set and fewer than twelve low bits off is a
/// clearing mask: `x & 0xfffffffffffffff0` reads better as `x & ~0xf`.
///
/// # Arguments
///
/// * `mask` - The right operand of the `and`.
/// * `word` - The machine word in bytes.
///
/// # Returns
///
/// The mask's text, or `None` for any other operand.
pub(super) fn low_clear(mask: &Expr, word: i64) -> Option<String> {
    match mask {
        Expr::Const(c) if clears_as_int(*c, word) => Some(format!("~{}", render_const(!*c, true))),
        _ => None,
    }
}

/// Tells whether a mask prints as `~` of a small constant, an `int` that
/// leaves a signed operand signed.
///
/// What a byte write keeps of a 32-bit register does not: under an `int` a
/// signed operand would compare signed, so it prints as [`kept_mask`]
/// spells it.
///
/// # Arguments
///
/// * `mask` - The mask.
/// * `word` - The machine word in bytes.
pub(super) fn clears_as_int(mask: u64, word: i64) -> bool {
    !mask < 0x1000 && !(word == 4 && !mask == 0xff)
}

/// Cuts a mask of a 32-bit register to the register's width.
///
/// A mask is held in 64 bits, sign-extended (`or eax, -16`) or with every
/// bit above a partial write's field set. As a 64-bit constant it would
/// widen a 32-bit value, and `bswap` or `popcnt` of that reads the upper
/// half too. A mask with nothing in its low half, or not all of its high
/// half, is one of a 64-bit vector lane and stays.
///
/// # Arguments
///
/// * `mask` - The mask.
/// * `word` - The machine word in bytes.
pub(in crate::analysis::decompile) fn register_mask(mask: u64, word: i64) -> u64 {
    let low = lo32(mask);
    if word == 4 && low != 0 && mask >> 32 == 0xffff_ffff {
        u64::from(low)
    } else {
        mask
    }
}

/// Returns a bitwise operator's constant as its text spells it: cut to the
/// register it is applied to ([`register_mask`]) unless an operand is a
/// 64-bit lane.
///
/// # Arguments
///
/// * `mask` - The constant.
/// * `operands` - Both operands of the operator.
/// * `n` - Name resolution, which knows the variables' types.
pub(super) fn operand_mask(mask: u64, operands: [&Expr; 2], n: &Names<'_>) -> u64 {
    let cut = register_mask(mask, n.word);
    let wide = cut != mask && operands.iter().any(|e| wide_lane(e, n));
    if wide { mask } else { cut }
}

/// Tells whether a value on a 32-bit target is a 64-bit lane: a vector
/// register, a packed operation, or a load or variable wider than the word.
///
/// A call that hands a general register its result (`pmovmskb`, `pextrw`,
/// `__hi32`) is none.
///
/// # Arguments
///
/// * `e` - The value.
/// * `n` - Name resolution, which knows the variables' types.
fn wide_lane(e: &Expr, n: &Names<'_>) -> bool {
    match e {
        Expr::Var(Key::Reg(r)) => r.is_vector_register(),
        Expr::Var(Key::Global(_, ty)) => ty.bits() > 32,
        Expr::Var(Key::Slot(off)) => n.slot_types.get(off).is_some_and(|ty| ty.bits() > 32),
        Expr::Deref(_, ty) | Expr::Cast(_, ty, _) | Expr::Bitcast(_, ty) | Expr::FConst(_, ty) => {
            ty.bits() > 32
        }
        Expr::Bin(_, l, r) | Expr::Ternary(_, l, r) => wide_lane(l, n) || wide_lane(r, n),
        Expr::Un(_, x) => wide_lane(x, n),
        Expr::Call(name, _) => name != "__hi32" && packs(name),
        Expr::Const(_)
        | Expr::Var(Key::Tmp(_) | Key::Param(_) | Key::A64(_) | Key::A32(_) | Key::Rv(_))
        | Expr::Str(_)
        | Expr::Sp(_)
        | Expr::Cond(_)
        | Expr::Sext(..)
        | Expr::Helper(..) => false,
    }
}

/// Renders what a byte or word write keeps of a register's value, `(a1 | a2) &
/// ~0xff`.
///
/// # Arguments
///
/// * `value` - The register's value before the write.
/// * `cleared` - The bits the write sets.
/// * `n` - Name resolution.
pub(in crate::analysis::decompile) fn kept_bits(
    value: &Expr,
    cleared: u64,
    n: &Names<'_>,
) -> String {
    let value = paren_if_lower(value, n, UNARY);
    format!("{value} & {}", kept_mask(cleared, n.word))
}

/// Spells the mask of what a byte or word write keeps of a register.
///
/// On a 32-bit target it is an unsigned 32-bit mask, `0xffff0000`:
/// `~0xffff` is an `int`, under which a signed operand would compare
/// signed.
///
/// # Arguments
///
/// * `cleared` - The bits the write sets.
/// * `word` - The machine word in bytes.
fn kept_mask(cleared: u64, word: i64) -> String {
    if word == 4 {
        format!("{:#x}", !lo32(cleared))
    } else {
        format!("~{}", render_const(cleared, true))
    }
}
