//! The masks that clear a few low bits and keep the rest, as C spells them.

use super::{Expr, lo32, render_const};

/// The text of an `and` mask that clears only low bits.
///
/// A mask with its top bit set and fewer than twelve low bits off is a
/// clearing mask: `x & 0xffffffffffffff00` reads better as `x & ~0xff`.
/// On a 32-bit target so is the mask a word or high byte write leaves
/// ([`kept_mask`]).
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
        Expr::Const(c) if !*c < 0x1000 || word == 4 && matches!(!*c, 0xff00 | 0xffff) => {
            Some(kept_mask(!*c, word))
        }
        _ => None,
    }
}

/// Spells the mask that clears `cleared` and keeps the bits above and
/// below it.
///
/// What a byte or word write keeps of a 32-bit register is an unsigned
/// 32-bit mask, `0xffff0000`: `~0xffff` is an `int`, under which a signed
/// operand would compare signed, and the 64-bit constant would widen the
/// value. Any other mask reads as `~0xfff`.
///
/// # Arguments
///
/// * `cleared` - The bits the mask clears.
/// * `word` - The machine word in bytes.
pub(in crate::analysis::decompile) fn kept_mask(cleared: u64, word: i64) -> String {
    if word == 4 && matches!(cleared, 0xff | 0xff00 | 0xffff) {
        format!("{:#x}", !lo32(cleared))
    } else {
        format!("~{}", render_const(cleared, true))
    }
}
