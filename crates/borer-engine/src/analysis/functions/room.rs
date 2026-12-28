//! What the walks of one program may keep, sized by the code its file
//! holds.
//!
//! Every function keeps its own copy of what its walk found, and functions
//! share code: thousands of short ones that jump into one long run each keep
//! the run. Nothing but the file bounds how many do, so the walks stop once
//! they keep more than its code can say without being shared.

use std::collections::{BTreeMap, BTreeSet};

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

/// What the walks may still keep, and what each function's last walk does.
pub(in crate::analysis) struct Room {
    /// Records left.
    left: u64,
    /// Records each function's last kept walk holds, by entry.
    kept: BTreeMap<u64, u64>,
    /// Entries of the functions whose last kept walk its own cap cut short.
    pub(super) cut: BTreeSet<u64>,
    /// The function whose walk the spent fuel or the lack of room ended, once
    /// one did. None is walked after it.
    ended: Option<u64>,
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
            ended: None,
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
    /// * `cut` - Whether [`super::WALK_MAX`] ended the walk.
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
        } else {
            self.end(entry);
        }
        left.is_some()
    }

    /// Notes that the walks ended, once. A second end changes nothing.
    ///
    /// # Arguments
    ///
    /// * `entry` - The function whose walk they ended in.
    pub(in crate::analysis) fn end(&mut self, entry: u64) {
        self.ended.get_or_insert(entry);
    }

    /// Tells whether discovery failed to read a function whole, so that code
    /// it did not see may return.
    ///
    /// The function's last walk was cut at its cap, the walks ended in it, or
    /// they ended before they reached it. Until they end, an address with no
    /// kept walk is none: it may hold no function.
    ///
    /// # Arguments
    ///
    /// * `entry` - The function's entry.
    pub(in crate::analysis) fn read_short(&self, entry: u64) -> bool {
        self.cut.contains(&entry)
            || self
                .ended
                .is_some_and(|e| e == entry || !self.kept.contains_key(&entry))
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

/// Takes from what a walk may still cost, one for each instruction and each
/// case of a jump table.
///
/// Any number of jumps may dispatch through one table, and each holds all of
/// its cases.
///
/// # Arguments
///
/// * `left` - What is left. Nothing is once it is asked for more.
/// * `cost` - What to take.
///
/// # Returns
///
/// Whether there was as much to take.
pub(in crate::analysis) fn charge(left: &mut u64, cost: usize) -> bool {
    let rest = left.checked_sub(from_usize(cost));
    *left = rest.unwrap_or(0);
    rest.is_some()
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
