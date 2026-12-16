//! The hand-on rule over tail calls, run to its fixpoint.

use crate::analysis::decompile::predecessors;

/// Marks as returning a value every function whose result a tail call
/// hands on to a caller that may use it, until no verdict changes.
///
/// A function not already `Some(true)` and not known to produce nothing
/// becomes `Some(true)` when some tail caller is unknown, or is a caller
/// whose verdict is not `Some(false)` and that hands back no float. The
/// rule only ever sets `Some(true)`, and it is monotone: a caller's
/// condition holds for good once it holds, since floats are fixed and a
/// verdict moves only to `Some(true)`. So the least fixpoint above the
/// given verdicts is the same whatever order the functions are checked
/// in, and a plain sweep repeated until nothing changes reaches it too.
/// The condition of a function can only turn true when one of its tail
/// callers changed: one from `None` already held it (`None` is not
/// `Some(false)`), and one that hands back a float never does. Each
/// function is checked once, then again only when a function that hands
/// its result on changed, which settles it, so the work is the functions
/// plus the tail edges. The sweep moved a chain of tail calls one link a
/// pass.
///
/// # Arguments
///
/// * `tails` - Per function, by index, the caller of each tail call into
///   it: its index, or `None` when the caller is no known function.
/// * `nothing` - Per function, whether its body produces no result.
/// * `floats` - Per function, the float result it hands back, if any.
/// * `verdicts` - Per function, whether it returns a value; raised in place.
pub(super) fn hand_on(
    tails: &[Vec<Option<usize>>],
    nothing: &[bool],
    floats: &[Option<u8>],
    verdicts: &mut [Option<bool>],
) {
    let known: Vec<Vec<usize>> = tails
        .iter()
        .map(|callers| callers.iter().flatten().copied().collect())
        .collect();
    let callees = predecessors(&known);
    let mut due: Vec<usize> = (0..tails.len()).rev().collect();
    while let Some(i) = due.pop() {
        if verdicts[i] == Some(true) || nothing[i] {
            continue;
        }
        let handed_on = tails[i]
            .iter()
            .any(|t| t.is_none_or(|c| verdicts[c] != Some(false) && floats[c].is_none()));
        if handed_on {
            verdicts[i] = Some(true);
            if floats[i].is_none() {
                due.extend(&callees[i]);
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
            hand_on(&tails, &nothing, &floats, &mut got);
            assert_eq!(got, expected, "graph {k}: {tails:?}");
        }
    }
}
