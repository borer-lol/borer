//! The constants registers hold, followed along a function's edges.
//!
//! A system call is named by a number its block need not set, so which
//! parameters it reads is asked of every block's paths, before the lift has
//! values of its own.

use std::collections::BTreeMap;

/// Registers known to hold a constant, each with it.
pub(in crate::analysis::decompile) type Held<R> = BTreeMap<R, u64>;

/// Calls `visit` on each instruction the entry reaches, with the constants
/// held before it on every path there.
///
/// A block starts with what all its predecessors reached agree on, and is
/// followed again when that shrinks: once more per register `step` tracks at
/// most.
///
/// # Arguments
///
/// * `code` - Each block's instructions.
/// * `succs` - Successor block indices per block.
/// * `entry` - Index of the entry block, which starts with none.
/// * `step` - Applies an instruction to the constants held, given the one
///   before it in its block.
/// * `visit` - Called once per instruction, in block order.
pub(in crate::analysis::decompile) fn visit_held<I, R: Copy + Ord>(
    code: &[Vec<I>],
    succs: &[Vec<usize>],
    entry: usize,
    mut step: impl FnMut(&mut Held<R>, Option<&I>, &I),
    mut visit: impl FnMut(&Held<R>, &I),
) {
    let mut starts: Vec<Option<Held<R>>> = vec![None; code.len()];
    if let Some(start) = starts.get_mut(entry) {
        *start = Some(Held::new());
    }
    let mut follow = |start: &Held<R>, instrs: &[I], visit: &mut dyn FnMut(&Held<R>, &I)| {
        let mut held = start.clone();
        let mut before = None;
        for i in instrs {
            visit(&held, i);
            step(&mut held, before, i);
            before = Some(i);
        }
        held
    };
    let mut work = vec![entry];
    while let Some(b) = work.pop() {
        let (Some(Some(start)), Some(instrs)) = (starts.get(b), code.get(b)) else {
            continue;
        };
        let end = follow(start, instrs, &mut |_, _| {});
        for &s in succs.get(b).into_iter().flatten() {
            let Some(start) = starts.get_mut(s) else {
                continue;
            };
            let known = start.as_ref().map(BTreeMap::len);
            let met = start.get_or_insert_with(|| end.clone());
            met.retain(|r, v| end.get(r) == Some(v));
            if known != Some(met.len()) {
                work.push(s);
            }
        }
    }
    for (instrs, start) in code.iter().zip(&starts) {
        if let Some(start) = start {
            follow(start, instrs, &mut visit);
        }
    }
}
