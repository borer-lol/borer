//! Comparisons as C reads them: which side takes a signed or unsigned cast.

use super::super::conversions::Typed;
use super::super::ctext::Bin;
use super::*;

/// Renders a comparison, casting both sides to the signed type when the
/// condition is signed.
///
/// A cast binds tighter than any binary operator, so non-atomic operands
/// are parenthesized; an operand already carrying the signed cast of the
/// compared width takes no second one, and a negative constant an `int` holds is the
/// signed literal it prints as (`a1 < -12345`). Byte and word immediates
/// take their sign from the compared field before C promotes them to
/// `int`. A Windows status macro has signed type. Keep its low 32 bits
/// in an unsigned dword comparison or when the instruction zero-extended
/// the status to 64 bits. A sign-extended status already has the right value.
/// An unsigned ordering of a value whose text may be below zero
/// ([`typed()`]) casts it to the unsigned
/// type of the compared width: `ja` after `movsxd
/// rbx, ecx; cmp ebx, 0x40f` finds `-1` above `0x40f`, which C's signed
/// `(int64_t)(int32_t)a1 <= 0x40f` does not, and `*(uint8_t*)p - 12` goes
/// below zero in `int` where the machine's difference wraps. So does a
/// compare narrower than the machine's word of an operand that may be wider:
/// `cmp edx, eax` compares the low halves of two 64-bit variables, and reads
/// no bits of either above them ([`Expr::render_at`]). Where C would still
/// compare two whole words another way, the side that decides it is cast to
/// the unsigned word ([`typed::word_casts`]): `(uint32_t)*(uint8_t*)a1 < -5`,
/// `a2 == (uint32_t)((int64_t)(int32_t)a1 >> 31)`.
///
/// The passes that drop the casts of a narrow variable keep the one before
/// `== name`, so a right side that opens with a name keeps its own cast and
/// the variable loses it: `a1 != (uint32_t)g32_140003000`.
///
/// # Arguments
///
/// * `n` - Name resolution.
/// * `l` - Left operand.
/// * `r` - Right operand.
/// * `rel` - The relational operator text.
/// * `signed` - The compare is signed.
/// * `bits` - Operand width, selecting the signed type.
pub(super) fn compare(
    n: &Names<'_>,
    l: &Expr,
    r: &Expr,
    rel: &str,
    signed: bool,
    bits: u8,
) -> String {
    let wide = bits > 32;
    let equality = matches!(rel, "==" | "!=");
    let (word, below) = (n.word_bits(), bits < n.word_bits());
    let constant = |e: &Expr| matches!(e, Expr::Const(_));
    let cut = |e: &Expr, value: Typed| {
        below && value.past(bits) || !equality && value.negative && !constant(e)
    };
    let (cut_left, cut_right) = if signed {
        let past = |e: &Expr| constant(e) && cut(e, typed(e, wide, Some(n)));
        (past(l), past(r))
    } else {
        let (left, right) = (typed(l, wide, Some(n)), typed(r, wide, Some(n)));
        let cuts = (cut(l, left), cut(r, right));
        let relation = if equality { Bin::Eq } else { Bin::Lt };
        if bits == word {
            typed::word_casts(relation, left, right, cuts, word)
        } else {
            cuts
        }
    };
    let named = equality && below && opens_with_name(r);
    let cast = |e: &Expr, unsigned: bool| -> String {
        let text = if let Expr::Const(c) = e {
            if signed && matches!(bits, 8 | 16) {
                return render_number(sext(*c, bits), false, n.word);
            }
            let text = paren_compared(e, n, UNARY);
            if *c >= 1 << 31
                && (bits == 32 && !signed && !unsigned || bits == 64 && u32::try_from(*c).is_ok())
                && crate::winconst::name(*c) == Some(text.as_str())
            {
                return format!("(uint32_t){text}");
            }
            if signed
                && (*c < 1 << 31 && !unsigned
                    || text
                        .strip_prefix('-')
                        .and_then(|m| m.parse::<u32>().ok())
                        .is_some_and(|m| m <= 1 << 31))
            {
                return text;
            }
            text
        } else {
            let (s, p) = e.render_in(n, false, false, wide);
            let prec = if signed || unsigned { UNARY } else { 7 };
            if p < prec { format!("({s})") } else { s }
        };
        if signed {
            let ty = signed_ty(bits);
            if text
                .strip_prefix('(')
                .and_then(|t| t.strip_prefix(ty))
                .is_some_and(|t| t.starts_with(')'))
            {
                text
            } else {
                format!("({ty}){text}")
            }
        } else if unsigned {
            format!("({}){text}", Ty::from_bits(bits).name())
        } else {
            text
        }
    };
    format!(
        "{} {rel} {}",
        cast(l, cut_left),
        cast(r, cut_right || named)
    )
}

/// Tells whether the text of an expression opens with a variable, a global
/// or a helper's name.
///
/// A bitwise operation takes parentheses in a compare. A logical shift is
/// left to its range: what a constant count leaves may fit the width.
///
/// # Arguments
///
/// * `e` - The expression.
fn opens_with_name(e: &Expr) -> bool {
    match e {
        Expr::Var(_) | Expr::Helper(..) => true,
        Expr::Un(op, _) => op.helper().is_some(),
        Expr::Bin(op, l, _) => {
            op.helper().is_some()
                || !op.hex_operands() && !matches!(op, Op::Shr(_)) && opens_with_name(l)
        }
        _ => false,
    }
}
