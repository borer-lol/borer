//! What the walks of one program may keep, sized by the code its file
//! holds.
//!
//! Every function keeps its own copy of what its walk found, and functions
//! share code: thousands of short ones that jump into one long run each keep
//! the run. Nothing but the file bounds how many do, so the walks stop once
//! they keep more than its code can say without being shared.

use std::collections::{BTreeMap, BTreeSet};

use super::GUESS_WALK_MAX;
use crate::analysis::{Analysis, Function};
use crate::num::from_usize;
use crate::program::Program;

/// Records kept per byte of code in the file.
///
/// No instructions keep more than two a byte unless functions share them: a
/// `ret` is a block in one byte, and a short conditional jump a block with
/// two successors in two. A compiler's block of five instructions is twenty
/// bytes and keeps about four. The densest compilers, for T32 and compressed
/// RISC-V, keep one for each instruction of two or four bytes. A function of
/// sixty bytes there counts about 32 of the 120 it brings.
///
/// A function of a few bytes counts more than it brings, nine for a lone
/// `ret` that brings two. The code that calls it makes up for it: a call of
/// five bytes brings ten and counts three.
const KEPT_PER_CODE_BYTE: u64 = 2;
/// Records a kept function counts for beside its walk's, for the function
/// and the rows other tables hold of it.
const KEPT_PER_FUNCTION: usize = 8;
/// Fewest records the walks may keep, some ninety megabytes, however little
/// code the sections marked executable hold: the entry's own section may
/// not be marked.
const KEPT_MIN: u64 = 1 << 20;
/// Fewest instructions a batch of walks may hold before they are committed.
const AHEAD_MIN: u64 = 1 << 16;
/// Most instructions a batch of walks may hold before they are committed,
/// some hundred bytes each.
const AHEAD_MAX: u64 = 1 << 20;

/// What reading one jump table entry costs a walk, in instructions.
///
/// Entries are kept to a quarter of [`super::WALK_MAX`]: a table names cases
/// for a byte each, and any number of jumps may read it.
pub(in crate::analysis) const CASE_COST: usize = 4;
/// Instructions between two looks at the cancel flag inside a walk.
pub(super) const CANCEL_STEPS: u64 = 1 << 12;

/// What the walks may still keep, and what each function's last walk does.
pub(in crate::analysis) struct Room {
    /// Records left.
    left: u64,
    /// Records each function's last kept walk holds, by entry.
    kept: BTreeMap<u64, u64>,
    /// Entries of the functions whose last kept walk was cut short.
    pub(in crate::analysis) cut: BTreeSet<u64>,
}

impl Room {
    /// Sizes the room for a program.
    ///
    /// # Arguments
    ///
    /// * `program` - The loaded image.
    pub(in crate::analysis) fn of(program: &Program) -> Self {
        let left = code_bytes(program).saturating_mul(KEPT_PER_CODE_BYTE);
        Self {
            left: left.max(KEPT_MIN),
            kept: BTreeMap::new(),
            cut: BTreeSet::new(),
        }
    }

    /// Makes room for a function's walk, in place of the one kept for it
    /// before.
    ///
    /// # Arguments
    ///
    /// * `entry` - The function's entry.
    /// * `records` - What the walk holds, one for each block, successor,
    ///   call or reference, or for each instruction where those are kept,
    ///   and one for each case of its jump tables. The function counts for
    ///   [`KEPT_PER_FUNCTION`] more.
    /// * `cut` - Whether [`super::WALK_MAX`] or the budget of all walks ended the
    ///   walk before it was done.
    ///
    /// # Returns
    ///
    /// Whether there was room; where there was not, the walk is to be
    /// dropped and discovery to end.
    pub(in crate::analysis) fn keep(&mut self, entry: u64, records: usize, cut: bool) -> bool {
        let records = from_usize(records.saturating_add(KEPT_PER_FUNCTION));
        let before = self.kept.get(&entry).copied().unwrap_or(0);
        let left = self.left.saturating_add(before).checked_sub(records);
        if let Some(left) = left {
            self.left = left;
            self.kept.insert(entry, records);
            if cut {
                self.cut.insert(entry);
            } else {
                self.cut.remove(&entry);
            }
        }
        left.is_some()
    }

    /// Starts the analysis the walks fill, with the functions they cut short.
    ///
    /// # Arguments
    ///
    /// * `incomplete` - Whether discovery ended early for another reason.
    pub(in crate::analysis) fn analysis(self, incomplete: bool) -> Analysis {
        Analysis {
            incomplete: incomplete || !self.cut.is_empty(),
            cut_walks: self.cut,
            ..Analysis::default()
        }
    }
}

/// Counts the blocks of a function and their successors.
///
/// # Arguments
///
/// * `func` - The function.
pub(in crate::analysis) fn block_records(func: &Function) -> usize {
    func.blocks.iter().map(|b| 1 + b.successors.len()).sum()
}

/// What one walk may still cost, one for each instruction and [`CASE_COST`] for
/// each jump table entry.
///
/// Any number of jumps may dispatch through one table, and each holds all of
/// its cases.
pub(in crate::analysis) struct Fuel {
    /// What is left. Nothing is once it is asked for more.
    pub(in crate::analysis) left: u64,
    /// Whether it was asked for more than was left: the walk left something out.
    pub(in crate::analysis) short: bool,
}

impl Fuel {
    /// Starts a walk's budget.
    ///
    /// # Arguments
    ///
    /// * `left` - What the walk may cost.
    pub(in crate::analysis) fn new(left: u64) -> Self {
        Self { left, short: false }
    }

    /// Takes from the budget.
    ///
    /// # Arguments
    ///
    /// * `cost` - What to take.
    ///
    /// # Returns
    ///
    /// Whether there was as much to take.
    pub(in crate::analysis) fn take(&mut self, cost: usize) -> bool {
        let rest = self.left.checked_sub(from_usize(cost));
        self.left = rest.unwrap_or(0);
        self.short |= rest.is_none();
        rest.is_some()
    }

    /// Takes what reading jump table entries costs from the budget.
    ///
    /// # Arguments
    ///
    /// * `entries` - How many.
    ///
    /// # Returns
    ///
    /// Whether there was as much to take.
    pub(in crate::analysis) fn take_entries(&mut self, entries: usize) -> bool {
        self.take(entries.saturating_mul(CASE_COST))
    }

    /// Takes one instruction from the budget, and the whole budget once the
    /// request is stopped ([`stopped`]).
    ///
    /// # Returns
    ///
    /// Whether there was one to take.
    pub(in crate::analysis) fn step(&mut self) -> bool {
        if stopped(self.left) {
            self.left = 0;
        }
        self.take(1)
    }
}

/// Tells whether the cancel flag is raised, which a walk reads every
/// [`CANCEL_STEPS`] instructions.
///
/// # Arguments
///
/// * `count` - The instructions the walk holds or may still take.
pub(in crate::analysis) fn stopped(count: u64) -> bool {
    count.is_multiple_of(CANCEL_STEPS) && crate::cancel::Cancel::raised()
}

/// What ended a walk that left something out.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Cut {
    /// Its own cap, past the length of any function: a guess decoded its way
    /// out of one, and any other is cut there.
    OwnCap,
    /// The budget of all walks, or a raised cancel flag.
    Budget,
}

/// Returns how many instructions a batch of walks may hold before they are
/// committed.
///
/// # Arguments
///
/// * `program` - The loaded image.
pub(super) fn ahead(program: &Program) -> u64 {
    code_bytes(program).clamp(AHEAD_MIN, AHEAD_MAX)
}

/// Returns how many instructions one lane may walk of a batch: its share, or a
/// guess's whole cap where that is more.
///
/// A lane hands back nothing of a walk past its budget, which is then made again
/// on the pass's own walker. A guess that ran too long keeps nothing, so the
/// larger budget holds no more for it.
///
/// # Arguments
///
/// * `ahead` - What the batch may hold ([`ahead`]).
/// * `lanes` - How many lanes share it, one at least.
pub(super) fn per_lane(ahead: u64, lanes: usize) -> u64 {
    (ahead / from_usize(lanes).max(1)).max(GUESS_WALK_MAX)
}

/// Counts the bytes of the file its executable sections hold, each once
/// however many sections map it.
///
/// # Arguments
///
/// * `program` - The loaded image.
pub(super) fn code_bytes(program: &Program) -> u64 {
    let len = from_usize(program.bytes.len());
    let spans = program.sections.iter().filter(|s| s.executable).map(|s| {
        let end = s.file_off.0.saturating_add(s.file_size);
        (s.file_off.0.min(len), end.min(len))
    });
    merged(spans.collect())
        .iter()
        .map(|(start, end)| end - start)
        .sum()
}

/// Merges extents into sorted, disjoint ones.
///
/// # Arguments
///
/// * `extents` - `(start, end)` pairs in any order, `end` exclusive.
pub(in crate::analysis) fn merged(mut extents: Vec<(u64, u64)>) -> Vec<(u64, u64)> {
    extents.sort_unstable();
    let mut out: Vec<(u64, u64)> = Vec::with_capacity(extents.len());
    for (lo, hi) in extents {
        match out.last_mut() {
            Some(last) if lo <= last.1 => last.1 = last.1.max(hi),
            Some(_) | None => out.push((lo, hi)),
        }
    }
    out
}
