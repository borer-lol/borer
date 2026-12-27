//! What a sweep over seeds found, as a list, and the smallest functions that
//! show it.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::ops::RangeInclusive;

use super::super::commonest;
use super::check::check;
use super::generate::{Function, Piece, Target, draw};
use crate::analysis::striped;

/// Most shrunk functions a report prints.
const SHOWN_MAX: usize = 10;

/// Most functions a report shrinks to find them: many shrink to one shape.
const SHRUNK_MAX: usize = 40;

/// The first line of the recorded differences.
const HEADER: &str = "# random functions that differ or go unchecked, by target and seed, after what went unchecked in all: a new line needs a reason";

/// Every body one step smaller: a part gone, or a structure replaced by
/// one of its bodies or holding a smaller one.
///
/// # Arguments
///
/// * `body` - The body.
fn smaller(body: &[Piece]) -> Vec<Vec<Piece>> {
    let mut out = Vec::new();
    for (k, piece) in body.iter().enumerate() {
        let mut instead = vec![Vec::new()];
        instead.extend(piece.arms().iter().cloned());
        for (n, arm) in piece.arms().iter().enumerate() {
            for less in smaller(arm) {
                let mut piece = piece.clone();
                piece.arms_mut()[n] = less;
                instead.push(vec![piece]);
            }
        }
        for part in instead {
            out.push([&body[..k], &part, &body[k + 1..]].concat());
        }
    }
    out
}

/// Shrinks a function while something still holds of it.
///
/// # Arguments
///
/// * `f` - The function, of which it holds.
/// * `holds` - What must stay so.
///
/// # Returns
///
/// A function of which it holds, and of no function one step smaller.
pub(super) fn shrink(mut f: Function, holds: impl Fn(&Function) -> bool) -> Function {
    loop {
        let bodies = smaller(&f.body)
            .into_iter()
            .map(|body| Function { body, ..f.clone() });
        let bare = [
            f.pointer.then(|| Function {
                pointer: false,
                ..f.clone()
            }),
            f.frame.then(|| Function {
                frame: false,
                ..f.clone()
            }),
        ];
        let Some(less) = bodies.chain(bare.into_iter().flatten()).find(&holds) else {
            return f;
        };
        f = less;
    }
}

/// What one drawn function's check found.
pub(super) struct Case {
    /// What the function runs on.
    target: Target,
    /// Its seed.
    seed: u64,
    /// Its size in bytes.
    size: usize,
    /// All that is wrong with it, empty for one that agrees.
    label: String,
    /// Blocks the lift's check did not compare.
    blocks: usize,
    /// Why inputs went unchecked, with how many each.
    causes: BTreeMap<String, usize>,
}

impl Case {
    /// The function's line in the list, `None` for one that agrees.
    pub(super) fn line(&self) -> Option<String> {
        let (target, seed, label) = (self.target, self.seed, &self.label);
        (!label.is_empty()).then(|| format!("{target}\t{seed}\t{label}"))
    }

    /// The function shrunk while the checks say the same of it.
    ///
    /// # Returns
    ///
    /// Its shape, and all a test of it needs.
    ///
    /// # Panics
    ///
    /// When the shrunk function reads something nothing set.
    fn shrunk(&self) -> (String, String) {
        let look = |f: &Function| check(f, self.seed, |text| text);
        let least = shrink(draw(self.target, self.seed), |f| {
            look(f).is_some_and(|s| s.label() == self.label)
        });
        let seen = look(&least).expect("a shrunk function is sound");
        (least.shape(), seen.report())
    }
}

/// Draws and checks the functions of some seeds, spread over the cores.
///
/// # Arguments
///
/// * `seeds` - The seeds, none zero.
///
/// # Panics
///
/// When a drawn function reads something nothing set.
pub(super) fn sweep(seeds: RangeInclusive<u64>) -> Vec<Case> {
    striped(&work(seeds), |&(target, seed)| {
        let seen =
            check(&draw(target, seed), seed, |text| text).expect("a drawn function is sound");
        Case {
            target,
            seed,
            size: seen.code.len(),
            label: seen.label(),
            blocks: seen.blocks,
            causes: seen.causes(),
        }
    })
}

/// Pairs each seed with both targets.
///
/// # Arguments
///
/// * `seeds` - The seeds.
pub(super) fn work(seeds: RangeInclusive<u64>) -> Vec<(Target, u64)> {
    seeds
        .flat_map(|seed| Target::ALL.map(|target| (target, seed)))
        .collect()
}

/// Lists the functions the checks say something against, as `random.tsv`
/// does: for each target the inputs and the blocks that went unchecked in
/// all, then a line for each function.
///
/// # Arguments
///
/// * `cases` - What a sweep found.
pub(super) fn list(cases: &[Case]) -> String {
    let mut out = format!("{HEADER}\n");
    for target in Target::ALL {
        let of = || cases.iter().filter(move |case| case.target == target);
        let inputs: usize = of().flat_map(|case| case.causes.values()).sum();
        let blocks: usize = of().map(|case| case.blocks).sum();
        let _ = writeln!(out, "{target}\tunchecked\t{inputs} inputs, {blocks} blocks");
        for line in of().filter_map(Case::line) {
            let _ = writeln!(out, "{line}");
        }
    }
    out
}

/// Spells the smallest functions that differ, shrunk, those of one shape
/// once with their seeds, and the rest by seed alone.
///
/// # Arguments
///
/// * `cases` - The functions, the ones that agree left out.
pub(super) fn shown(mut cases: Vec<&Case>) -> String {
    cases.sort_by_key(|case| (case.size, case.seed, case.target));
    let mut shapes: Vec<(&str, String, String, Vec<u64>)> = Vec::new();
    let mut rest = String::new();
    for (n, case) in cases.into_iter().enumerate() {
        if n >= SHRUNK_MAX || shapes.len() == SHOWN_MAX {
            let _ = write!(rest, " {}/{}", case.target, case.seed);
            continue;
        }
        let (shape, report) = case.shrunk();
        match shapes
            .iter_mut()
            .find(|(label, known, ..)| *label == case.label && *known == shape)
        {
            Some((.., seeds)) => seeds.push(case.seed),
            None => shapes.push((case.label.as_str(), shape, report, vec![case.seed])),
        }
    }
    let mut out = String::new();
    for (_, shape, report, seeds) in shapes {
        let _ = writeln!(out, "seeds {seeds:?}, {shape}\n{report}");
    }
    if !rest.is_empty() {
        let _ = writeln!(out, "not shown:{rest}");
    }
    out
}

/// Spells why a target's inputs went unchecked, most first.
///
/// # Arguments
///
/// * `cases` - What a sweep found.
/// * `target` - The target.
pub(super) fn causes(cases: &[Case], target: Target) -> String {
    let mut counts: BTreeMap<&str, usize> = BTreeMap::new();
    for case in cases.iter().filter(|case| case.target == target) {
        for (why, n) in &case.causes {
            *counts.entry(why).or_default() += n;
        }
    }
    let mut out = String::new();
    for (why, n) in commonest(counts) {
        let _ = writeln!(out, "{n}\t{why}");
    }
    out
}
