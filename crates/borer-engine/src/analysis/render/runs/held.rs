//! What a run notes of the text that C does not define, held against the
//! verdict.

use super::Verdict;
use crate::analysis::decompile::interp::{HalfArgument, HalfUse, UndefinedShift};

/// Holds a shift C does not define against a text, whatever else it does and
/// however the binary's run ended.
///
/// Any other difference is told first, the shift after it.
///
/// # Arguments
///
/// * `verdict` - What [`judge`](super::judge) says of the text's run.
/// * `shift` - The shift the run noted, if any.
pub(super) fn with_shift(verdict: Verdict, shift: Option<UndefinedShift>) -> Verdict {
    match shift {
        None => verdict,
        Some(shift) => against(verdict, shift.line, &shift),
    }
}

/// Holds an argument C hands over half of against a text.
///
/// One a format reads whole is a difference, whatever else the run does. One an
/// import may read leaves an agreement unchecked. Where the callee ran, the
/// comparison has seen the half, so it only explains a difference.
///
/// # Arguments
///
/// * `verdict` - What [`judge`](super::judge) says of the text's run.
/// * `half` - The argument the run noted, if any.
pub(super) fn with_half(verdict: Verdict, half: Option<&HalfArgument>) -> Verdict {
    let Some(half) = half else {
        return verdict;
    };
    match (half.used, verdict) {
        (HalfUse::Read, verdict)
        | (HalfUse::Ran | HalfUse::Unseen, verdict @ Verdict::Differs(..)) => {
            against(verdict, half.line, half)
        }
        (HalfUse::Unseen, Verdict::Agrees) => Verdict::Unchecked(Some(half.line), half.to_string()),
        (HalfUse::Ran | HalfUse::Unseen, verdict) => verdict,
    }
}

/// Returns a verdict with what C does not define held against the text.
///
/// # Arguments
///
/// * `verdict` - The verdict without it.
/// * `line` - The text's line.
/// * `what` - What C does not define there.
fn against(verdict: Verdict, line: usize, what: &dyn std::fmt::Display) -> Verdict {
    match verdict {
        Verdict::Agrees => Verdict::Differs(line, format!("as ISO C, {what}")),
        Verdict::Unchecked(_, why) => Verdict::Differs(
            line,
            format!("as ISO C, {what}; the rest is unchecked: {why}"),
        ),
        Verdict::Differs(line, why) => Verdict::Differs(line, format!("{why}; as ISO C, {what}")),
    }
}
