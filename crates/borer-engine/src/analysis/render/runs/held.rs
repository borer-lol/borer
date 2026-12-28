//! What a run notes of the text that C does not define, held against the
//! verdict.

use super::Verdict;
use crate::analysis::decompile::interp::{HalfArgument, HalfUse, TextRun, UndefinedShift};

/// What a text does that C does not define, though the binary contradicts
/// nothing of its run.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Fault {
    /// It shifts by the width of the value or more.
    Shift,
    /// It hands over 32 bits of an argument a format reads whole.
    Argument,
}

impl std::fmt::Display for Fault {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::Shift => "shifts further than C defines",
            Self::Argument => "hands over fewer bits than the format reads",
        })
    }
}

/// Holds what a run notes against the verdict on it.
///
/// # Arguments
///
/// * `verdict` - What [`judge`](super::judge) says of the run.
/// * `run` - The text's run.
///
/// # Returns
///
/// The verdict, and the faults that alone make it a difference, none where the
/// binary contradicts the run too.
pub(super) fn held(verdict: Verdict, run: &TextRun<'_>) -> (Verdict, Vec<Fault>) {
    let mut faults = Vec::new();
    if !matches!(verdict, Verdict::Differs(..)) {
        let half = run.half.as_ref();
        let read = half.is_some_and(|half| half.used == HalfUse::Read);
        faults.extend(run.undefined.map(|_| Fault::Shift));
        faults.extend(read.then_some(Fault::Argument));
    }
    let verdict = with_shift(with_half(verdict, run.half.as_ref()), run.undefined);
    (verdict, faults)
}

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
