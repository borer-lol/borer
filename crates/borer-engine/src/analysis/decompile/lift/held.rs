//! What registers hold, followed along a function's edges: a constant, or
//! what the caller left there.
//!
//! A system call is named by a number its block need not set, so which
//! parameters it reads is asked of every block's paths, before the lift has
//! values of its own.

use std::collections::BTreeMap;

/// The registers the function set, each with the constant it holds, `None`
/// for another value.
///
/// Any other register holds what the caller left there, or what was made of
/// that alone.
pub(in crate::analysis::decompile) type Held<R> = BTreeMap<R, Option<u64>>;

/// What a register holds.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::analysis::decompile) enum Content {
    /// What the caller passed, or what was made of it.
    Passed,
    /// A constant.
    Constant(u64),
    /// Another value the function set.
    Computed,
}

impl Content {
    /// Returns what a register holds.
    ///
    /// # Arguments
    ///
    /// * `held` - The registers the function set.
    /// * `r` - The register.
    pub(in crate::analysis::decompile) fn of<R: Ord>(held: &Held<R>, r: &R) -> Self {
        match held.get(r) {
            None => Self::Passed,
            Some(Some(value)) => Self::Constant(*value),
            Some(None) => Self::Computed,
        }
    }
}

/// Calls `visit` on each instruction the entry reaches, with what registers
/// hold before it.
///
/// A block starts with a constant where every path there holds it, and with
/// what the caller passed where one does. It is followed again when a path
/// changes that, at most twice per register `step` tracks.
///
/// # Arguments
///
/// * `code` - Each block's instructions.
/// * `succs` - Successor block indices per block.
/// * `entry` - Index of the entry block, which starts with none.
/// * `step` - Applies an instruction to what is held, given the one before
///   it in its block.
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
            let mut met = start.clone().unwrap_or_else(|| end.clone());
            met.retain(|r, v| {
                let left = end.get(r);
                if left != Some(&*v) {
                    *v = None;
                }
                left.is_some()
            });
            if start.as_ref() != Some(&met) {
                *start = Some(met);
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
