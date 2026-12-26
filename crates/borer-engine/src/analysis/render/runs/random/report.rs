//! What a sweep over seeds found, held to the recorded differences, and the
//! smallest functions that show the new ones.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::ops::RangeInclusive;

use super::super::commonest;
use super::check::{Family, Side, check};
use super::generate::{Function, Piece, Target, draw};
use crate::analysis::striped;

/// Most shrunk functions a report prints.
const SHOWN_MAX: usize = 10;

/// Most functions a report shrinks to find them: many shrink to one shape.
const SHRUNK_MAX: usize = 40;

/// The first line of the recorded differences.
const HEADER: &str = "# random functions that differ or go unchecked, by target and seed: may shrink, a new line needs a reason";

/// A target, a seed, and the check that has something to say.
pub(super) type Key = (Target, u64, Side);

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
    /// What each check says against it, nothing for one that agrees.
    families: Vec<Family>,
    /// Why inputs went unchecked, with how many each.
    causes: BTreeMap<String, usize>,
}

impl Case {
    /// The function's lines in a record.
    fn lines(&self) -> impl Iterator<Item = (Key, Family)> {
        let families = self.families.iter();
        families.map(move |&family| ((self.target, self.seed, family.side()), family))
    }

    /// The function shrunk while a check says the same of it.
    ///
    /// # Arguments
    ///
    /// * `family` - What it says.
    ///
    /// # Returns
    ///
    /// Its shape, and all a test of it needs.
    ///
    /// # Panics
    ///
    /// When the shrunk function reads something nothing set.
    fn shrunk(&self, family: Family) -> (String, String) {
        let look = |f: &Function| check(f, self.seed, |text| text);
        let least = shrink(draw(self.target, self.seed), |f| {
            look(f).is_some_and(|s| [s.lift, s.family].contains(&Some(family)))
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
            families: seen.lift.into_iter().chain(seen.family).collect(),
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
        .flat_map(|seed| [(Target::X64, seed), (Target::X86, seed)])
        .collect()
}

/// How a line of a sweep's record and the recorded one differ.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Change {
    /// It is not recorded.
    New,
    /// It is recorded, and the check agrees.
    Gone,
    /// The check found a difference and compares nothing any more.
    Blind,
    /// The check says something worse.
    Worse,
    /// The check says something less bad.
    Better,
}

impl std::fmt::Display for Change {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::New => "new. Fix the cause: a new line in random.tsv needs a reason",
            Self::Gone => "agree now, remove these lines from random.tsv",
            Self::Blind => "now unchecked, which is no fix",
            Self::Worse => "worse than recorded",
            Self::Better => "less bad than recorded, record them",
        })
    }
}

/// The functions a check says something against, as `random.tsv` records
/// them.
pub(super) struct Record(pub(super) BTreeMap<Key, Family>);

impl Record {
    /// Sums up a sweep.
    ///
    /// # Arguments
    ///
    /// * `cases` - What it found.
    pub(super) fn of(cases: &[Case]) -> Self {
        Self(cases.iter().flat_map(Case::lines).collect())
    }

    /// Reads a record back from the text it is spelled as.
    ///
    /// # Arguments
    ///
    /// * `text` - Its lines, the header first.
    ///
    /// # Panics
    ///
    /// When a line is not one of a record.
    pub(super) fn parse(text: &str) -> Self {
        let line = |line: &str| {
            let mut columns = line.splitn(3, '\t');
            let target = columns.next()?;
            let target = [Target::X64, Target::X86]
                .into_iter()
                .find(|t| t.to_string() == target)?;
            let seed: u64 = columns.next()?.parse().ok()?;
            let label = columns.next()?;
            let family = Family::ALL.into_iter().find(|f| f.to_string() == label)?;
            Some(((target, seed, family.side()), family))
        };
        let lines = text.lines().skip(1);
        Self(
            lines
                .map(|l| line(l).unwrap_or_else(|| panic!("no line of a record: {l}")))
                .collect(),
        )
    }

    /// Compares a sweep's record with this one.
    ///
    /// # Arguments
    ///
    /// * `found` - The sweep's.
    ///
    /// # Returns
    ///
    /// The lines that differ, by how.
    pub(super) fn changes(&self, found: &Self) -> BTreeMap<Change, BTreeSet<Key>> {
        let mut out: BTreeMap<Change, BTreeSet<Key>> = BTreeMap::new();
        for key in self.0.keys().chain(found.0.keys()) {
            let change = match (self.0.get(key), found.0.get(key)) {
                (Some(was), Some(is)) if was == is => continue,
                (Some(_), Some(is)) if is.is_blind() => Change::Blind,
                (Some(was), Some(is)) if is > was => Change::Worse,
                (Some(_), Some(_)) => Change::Better,
                (Some(_), None) => Change::Gone,
                (None, _) => Change::New,
            };
            out.entry(change).or_default().insert(*key);
        }
        out
    }

    /// Spells some changes: the recorded lines, then the functions as they
    /// are.
    ///
    /// # Arguments
    ///
    /// * `changes` - The changes from this record.
    /// * `cases` - What the sweep found.
    pub(super) fn told(&self, changes: &BTreeMap<Change, BTreeSet<Key>>, cases: &[Case]) -> String {
        let mut out = String::new();
        for (change, keys) in changes {
            let was = self.0.iter().filter(|(key, _)| keys.contains(key));
            let was = Self(was.map(|(key, family)| (*key, *family)).collect());
            let _ = writeln!(
                out,
                "{} {change}:\n{}{}",
                keys.len(),
                was.lines(),
                shown(cases, keys)
            );
        }
        out
    }

    /// The record's lines, without its header.
    fn lines(&self) -> String {
        let mut out = String::new();
        for ((target, seed, _), family) in &self.0 {
            let _ = writeln!(out, "{target}\t{seed}\t{family}");
        }
        out
    }
}

impl std::fmt::Display for Record {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{HEADER}\n{}", self.lines())
    }
}

/// Spells the smallest functions that differ, shrunk, those of one shape
/// once with their seeds, and the rest by seed alone.
///
/// # Arguments
///
/// * `cases` - What a sweep found.
/// * `keys` - The differences to show.
pub(super) fn shown(cases: &[Case], keys: &BTreeSet<Key>) -> String {
    let mut found: Vec<(&Case, Family)> = cases
        .iter()
        .flat_map(|case| case.lines().map(move |(key, family)| (key, case, family)))
        .filter(|(key, ..)| keys.contains(key))
        .map(|(_, case, family)| (case, family))
        .collect();
    found.sort_by_key(|(case, family)| (case.size, case.seed, case.target, *family));
    let mut shapes: Vec<(Family, String, String, Vec<u64>)> = Vec::new();
    let mut rest = String::new();
    for (n, (case, family)) in found.into_iter().enumerate() {
        if n >= SHRUNK_MAX || shapes.len() == SHOWN_MAX {
            let _ = write!(rest, " {}/{}", case.target, case.seed);
            continue;
        }
        let (shape, report) = case.shrunk(family);
        match shapes
            .iter_mut()
            .find(|(f, known, ..)| *f == family && *known == shape)
        {
            Some((.., seeds)) => seeds.push(case.seed),
            None => shapes.push((family, shape, report, vec![case.seed])),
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
