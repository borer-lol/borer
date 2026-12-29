//! The hand-on rule over tail calls, run to its fixpoint.

use super::Site;
use super::calls::Called;
use crate::analysis::Analysis;
use crate::fxmap::FxHashMap;

/// Returns the callers of each function's tail calls, as [`hand_on`] takes
/// them.
///
/// # Arguments
///
/// * `analysis` - The functions, for a caller's index.
/// * `called` - What the calls of each function say about its result.
pub(super) fn callers(
    analysis: &Analysis,
    called: &[Called],
) -> impl Iterator<Item = impl Iterator<Item = Option<usize>>> {
    called.iter().map(move |c| {
        c.rax.iter().filter_map(move |site| match site {
            Site::Tail(caller) => Some(analysis.entry_index.get(caller).copied()),
            Site::Used(_) | Site::Dead | Site::Unknown => None,
        })
    })
}

/// Marks as returning a value every function whose result a tail call
/// hands on to a caller that may use it, until no verdict changes.
///
/// A function not already `Some(true)` and not known to produce nothing
/// becomes `Some(true)` when some tail caller is unknown, or is a caller
/// whose verdict is not `Some(false)` and that hands back no float. The
/// rule only ever sets `Some(true)`, and it is monotone: a caller's
/// condition holds for good once it holds, since floats are fixed and a
/// verdict moves only to `Some(true)`. Record only the edges waiting on
/// a caller that can still change. Each new positive verdict releases its
/// waiting edges once, so the work is linear and a graph without tails
/// needs no auxiliary storage.
///
///
/// # Arguments
///
/// * `tails` - Per function, by index, the caller of each tail call into
///   it: its index, or `None` when the caller is no known function.
/// * `nothing` - Per function, whether its body produces no result.
/// * `floats` - Per function, the float result it hands back, if any.
/// * `verdicts` - Per function, whether it returns a value; raised in place.
pub(super) fn hand_on(
    tails: impl Iterator<Item = impl Iterator<Item = Option<usize>>>,
    nothing: &[bool],
    floats: &[Option<u8>],
    verdicts: &mut [Option<bool>],
) {
    let mut waiting: FxHashMap<usize, Vec<usize>> = FxHashMap::default();
    let mut due = Vec::new();
    for (i, callers) in tails.enumerate() {
        if verdicts[i] == Some(true) || nothing[i] {
            continue;
        }
        for caller in callers {
            if let Some(c) = caller {
                if floats[c].is_some() {
                    continue;
                }
                if verdicts[c] == Some(false) {
                    if !nothing[c] {
                        waiting.entry(c).or_default().push(i);
                    }
                    continue;
                }
            }
            verdicts[i] = Some(true);
            due.push(i);
            break;
        }
    }
    while let Some(c) = due.pop() {
        if let Some(callees) = waiting.remove(&c) {
            for i in callees {
                if verdicts[i] != Some(true) {
                    verdicts[i] = Some(true);
                    due.push(i);
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::hand_on;
    use crate::analysis::decompile::verify::Rng;

    /// What [`hand_on`] takes, owned: the tail callers, what produces
    /// nothing, the floats and the verdicts.
    type Graph = (
        Vec<Vec<Option<usize>>>,
        Vec<bool>,
        Vec<Option<u8>>,
        Vec<Option<bool>>,
    );

    /// Applies the hand-on rule the plain way, every function swept until
    /// none changes: what [`hand_on`] must agree with.
    ///
    /// # Arguments
    ///
    /// * `tails` - Per function, the index of each tail caller, or `None`.
    /// * `nothing` - Per function, whether it produces no result.
    /// * `floats` - Per function, its float result.
    /// * `verdicts` - Per function, its verdict; raised in place.
    fn swept(
        tails: &[Vec<Option<usize>>],
        nothing: &[bool],
        floats: &[Option<u8>],
        verdicts: &mut [Option<bool>],
    ) {
        loop {
            let mut changed = false;
            for (i, callers) in tails.iter().enumerate() {
                if verdicts[i] == Some(true) || nothing[i] {
                    continue;
                }
                let handed_on = callers
                    .iter()
                    .any(|t| t.is_none_or(|c| verdicts[c] != Some(false) && floats[c].is_none()));
                if handed_on {
                    verdicts[i] = Some(true);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
    }

    /// The worklist reaches the verdicts the plain sweep does.
    ///
    /// The graphs are drawn, with cycles, self tail calls, unknown callers,
    /// `None` verdicts, float results and functions that produce nothing,
    /// and one is a chain of tail calls laid out against the sweep.
    ///
    /// # Panics
    ///
    /// When the two disagree on a graph.
    #[test]
    fn hand_on_agrees_with_the_plain_sweep() {
        let mut draw = Rng(0x2545_f491_4f6c_dd1d);
        let mut graphs: Vec<Graph> = (0..500)
            .map(|_| {
                let n = 1 + draw.below(10);
                let tails = (0..n)
                    .map(|_| {
                        (0..draw.below(3))
                            .map(|_| (draw.below(8) != 0).then(|| draw.below(n)))
                            .collect()
                    })
                    .collect();
                let nothing = (0..n).map(|_| draw.below(6) == 0).collect();
                let floats = (0..n)
                    .map(|_| draw.pick(&[None, None, None, Some(32), Some(64)]))
                    .collect();
                let verdicts = (0..n)
                    .map(|_| draw.pick(&[None, Some(false), Some(false), Some(true)]))
                    .collect();
                (tails, nothing, floats, verdicts)
            })
            .collect();
        let chain = 64;
        let mut verdicts = vec![Some(false); chain];
        verdicts[chain - 1] = Some(true);
        graphs.push((
            (0..chain)
                .map(|i| {
                    if i + 1 < chain {
                        vec![Some(i + 1)]
                    } else {
                        Vec::new()
                    }
                })
                .collect(),
            vec![false; chain],
            vec![None; chain],
            verdicts,
        ));
        for (k, (tails, nothing, floats, verdicts)) in graphs.into_iter().enumerate() {
            let mut expected = verdicts.clone();
            swept(&tails, &nothing, &floats, &mut expected);
            let mut got = verdicts;
            hand_on(
                tails.iter().map(|t| t.iter().copied()),
                &nothing,
                &floats,
                &mut got,
            );
            assert_eq!(got, expected, "graph {k}: {tails:?}");
        }
    }
}
