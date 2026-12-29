//! What each instruction of a block leaves needed, held as the changes from
//! one instruction to the next.
//!
//! Neighbouring instructions need nearly the same registers, so a full table
//! for each would say the same thing over and over. The changes are noted
//! while the block is walked back from its exit, and the full table exists
//! once, in the [`Walk`] of the block being run.

use std::num::NonZeroU8;

use super::super::expr::Key;
use super::regs::code;
use super::{Effects, Exec, Lanes, transfer};
use crate::fxmap::FxHashMap;

/// The lane width in bits each register is needed at, by its [`code`]:
/// `None` where nothing reads it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::analysis::decompile) struct Needed([Option<NonZeroU8>; 256]);

impl Needed {
    /// No register needed.
    const NOTHING: Self = Self([None; 256]);

    /// Returns the lane a register is needed at.
    ///
    /// # Arguments
    ///
    /// * `k` - The variable.
    ///
    /// # Returns
    ///
    /// The lane, or `None` for a register nothing reads and for a variable
    /// that is no register.
    pub(in crate::analysis::decompile) fn get(&self, k: &Key) -> Option<u8> {
        self.0[usize::from(code(*k)?)].map(NonZeroU8::get)
    }

    /// Tells whether a register is needed.
    ///
    /// # Arguments
    ///
    /// * `k` - The variable; one that is no register never is.
    pub(super) fn contains_key(&self, k: &Key) -> bool {
        self.get(k).is_some()
    }

    /// Makes a register needed.
    ///
    /// # Arguments
    ///
    /// * `k` - The variable; one that is no register is passed over.
    /// * `lane` - The lane it is needed at from here on; none of it is no
    ///   need.
    pub(in crate::analysis::decompile) fn insert(&mut self, k: Key, lane: u8) {
        if let Some(c) = code(k) {
            self.0[usize::from(c)] = NonZeroU8::new(lane);
        }
    }

    /// Makes a register no longer needed.
    ///
    /// # Arguments
    ///
    /// * `k` - The variable; one that is no register is passed over.
    pub(super) fn remove(&mut self, k: &Key) {
        self.insert(*k, 0);
    }
}

/// A register's [`code`] and the lane it is needed at from an instruction
/// on, `None` where nothing reads it any more.
type Change = (u8, Option<NonZeroU8>);

/// The registers an instruction reads and those it writes, as far as the
/// needs at the instruction itself count them.
type Own<'e> = (&'e [(Key, u8)], &'e [(Key, u8)]);

/// The registers needed at each instruction of a block, as changes.
///
/// Both lists run from the last instruction to the first, the order the walk
/// back finds them in.
#[derive(Debug)]
pub(in crate::analysis::decompile) struct Needs {
    /// What changes at each instruction from the one before it, at the first
    /// from nothing needed.
    changes: Box<[Change]>,
    /// How many of `changes` are each instruction's: at most one for each
    /// code.
    counts: Box<[u16]>,
}

impl Needs {
    /// Notes, for every instruction of a block, the registers some later
    /// instruction reads.
    ///
    /// # Arguments
    ///
    /// * `effects` - What each instruction reads and writes.
    /// * `out` - Each register live at the block's exit, with its lane.
    pub(in crate::analysis::decompile) fn after(
        effects: &[Effects],
        out: FxHashMap<Key, u8>,
    ) -> Self {
        let none: &[(Key, u8)] = &[];
        Self::walked_back(effects, out, |_, _| (none, none))
    }

    /// Notes, for every instruction of a block, the registers some later
    /// instruction reads and those it reads itself, each at the wider lane.
    ///
    /// A call into the kernel is lifted by code that keeps what it reads
    /// itself ([`Exec::keep_reads`]) and has to know which of it nothing
    /// reads later. Its needs are the registers whose value before the call
    /// a later instruction reads, so not the one it answers in.
    ///
    /// # Arguments
    ///
    /// * `effects` - What each instruction reads and writes.
    /// * `out` - Each register live at the block's exit, with its lane.
    /// * `enters_kernel` - Tells whether the instruction at an index is such
    ///   a call.
    pub(in crate::analysis::decompile) fn with_reads(
        effects: &[Effects],
        out: FxHashMap<Key, u8>,
        enters_kernel: impl Fn(usize) -> bool,
    ) -> Self {
        let none: &[(Key, u8)] = &[];
        Self::walked_back(effects, out, |at, (reads, writes)| {
            if enters_kernel(at) {
                (none, writes.as_slice())
            } else {
                (reads.as_slice(), none)
            }
        })
    }

    /// Walks a block back from its exit and notes what changes at each
    /// instruction.
    ///
    /// One map holds the needs all the way. What an instruction reads and
    /// writes itself may be counted in it when [`transfer`] passes over the
    /// instruction: that counts the same, so the needs before it are those it
    /// gives without.
    ///
    /// # Arguments
    ///
    /// * `effects` - What each instruction reads and writes.
    /// * `need` - Each register live at the block's exit, with its lane.
    /// * `own` - Returns what the needs at the instruction itself count of
    ///   its effects, by its index and those.
    fn walked_back<'e>(
        effects: &'e [Effects],
        mut need: FxHashMap<Key, u8>,
        own: impl Fn(usize, &'e Effects) -> Own<'e>,
    ) -> Self {
        let mut changes = Vec::new();
        let mut counts = Vec::with_capacity(effects.len());
        let mut held: Lanes = Vec::new();
        if let Some((at, last)) = effects.iter().enumerate().next_back() {
            let (read, written) = own(at, last);
            transfer(&mut need, read, written);
        }
        for (at, [earlier, (reads, writes)]) in effects.array_windows().enumerate().rev() {
            let (read, written) = own(at, earlier);
            held.clear();
            for (k, _) in reads.iter().chain(writes).chain(read).chain(written) {
                if held.iter().all(|(seen, _)| seen != k) {
                    held.push((*k, need.get(k).copied().unwrap_or(0)));
                }
            }
            transfer(&mut need, reads, writes);
            transfer(&mut need, read, written);
            counts.push(note(&held, &need, &mut changes));
        }
        if !effects.is_empty() {
            let first: Lanes = need.drain().collect();
            counts.push(note(&first, &need, &mut changes));
        }
        Self {
            changes: changes.as_slice().into(),
            counts: counts.into_boxed_slice(),
        }
    }

    /// Starts before the block's first instruction, where nothing is held.
    pub(in crate::analysis::decompile) fn walk(&self) -> Walk<'_> {
        Walk {
            changes: &self.changes,
            counts: &self.counts,
            steps: 0,
            now: Needed::NOTHING,
        }
    }
}

/// Notes the lanes some registers had that the needs no longer give them.
///
/// # Arguments
///
/// * `held` - Each register once, with the lane it had, 0 for none.
/// * `need` - The lanes needed now.
/// * `changes` - Receives the lanes registers had.
///
/// # Returns
///
/// How many it noted.
fn note(held: &[(Key, u8)], need: &FxHashMap<Key, u8>, changes: &mut Vec<Change>) -> u16 {
    let mut count = 0;
    for (k, lane) in held {
        if let Some(c) = code(*k)
            && need.get(k).copied().unwrap_or(0) != *lane
        {
            changes.push((c, NonZeroU8::new(*lane)));
            count += 1;
        }
    }
    count
}

/// One pass over a block's [`Needs`], first instruction to last.
#[derive(Debug)]
pub(in crate::analysis::decompile) struct Walk<'n> {
    /// The changes of the instructions not stepped over, the next one's last.
    changes: &'n [Change],
    /// How many are each one's, the next one's last.
    counts: &'n [u16],
    /// Instructions stepped over.
    steps: usize,
    /// The registers needed at the last instruction stepped over.
    now: Needed,
}

impl Walk<'_> {
    /// Walks forward to an instruction, over any not asked about.
    ///
    /// # Arguments
    ///
    /// * `idx` - Its index in the block.
    ///
    /// # Returns
    ///
    /// The registers needed there, `None` past the last instruction and for
    /// one before the last asked about, which the walk has left behind.
    pub(in crate::analysis::decompile) fn at(&mut self, idx: usize) -> Option<&Needed> {
        if idx.saturating_add(1) < self.steps {
            return None;
        }
        while self.steps <= idx {
            self.step()?;
        }
        Some(&self.now)
    }

    /// Steps over the next instruction, or returns `None` past the last.
    fn step(&mut self) -> Option<()> {
        let (&count, counts) = self.counts.split_last()?;
        let rest = self.changes.len().checked_sub(usize::from(count))?;
        let (changes, step) = self.changes.split_at_checked(rest)?;
        for &(code, lane) in step {
            self.now.0[usize::from(code)] = lane;
        }
        self.changes = changes;
        self.counts = counts;
        self.steps += 1;
        Some(())
    }
}

impl Exec<'_, '_> {
    /// Moves [`Exec::regs_needed`] on to an instruction of the block; for
    /// one the walk cannot give ([`Walk::at`]) every register is needed.
    ///
    /// The instruction gets a copy of its own, because a call adds to it
    /// while its arguments are written out.
    ///
    /// # Arguments
    ///
    /// * `idx` - The instruction's index in the block.
    pub(in crate::analysis::decompile) fn need_at(&mut self, idx: usize) {
        self.regs_needed = self.needs.as_mut().and_then(|walk| walk.at(idx)).copied();
    }
}

#[cfg(test)]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
mod tests {
    use super::{Effects, FxHashMap, Key, Needed, Needs};
    use crate::isa::x86::Register;

    impl Needed {
        /// Tells whether the registers needed are those of a row, each at
        /// its lane, and no other.
        ///
        /// # Arguments
        ///
        /// * `row` - Each needed register's lane.
        pub(in crate::analysis::decompile) fn holds(&self, row: &FxHashMap<Key, u8>) -> bool {
            self.0.iter().flatten().count() == row.len()
                && row.iter().all(|(k, &lane)| self.get(k) == Some(lane))
        }
    }

    /// The walk gives back the registers needed at each instruction, and only
    /// what changes between two of them is stored, `mm7` among them.
    ///
    /// An instruction left out shifts no later one, and one already passed
    /// has no answer. Row 4 is row 3 though the instruction between reads and
    /// writes `rcx`, and no row shows what the first instruction does.
    #[test]
    fn needs_walk_back_to_the_rows_they_were_packed_from() {
        use Register::{MM7, RAX, RCX, RDX, XMM0};
        let [rax, rcx, rdx, xmm0, mm7] = [RAX, RCX, RDX, XMM0, MM7].map(Key::Reg);
        let effects: [Effects; 10] = [
            (vec![], vec![(rax, 64)]),
            (vec![(rax, 32)], vec![]),
            (vec![], vec![(rdx, 32)]),
            (vec![(rdx, 32)], vec![(rdx, 64)]),
            (vec![(rcx, 64)], vec![(rcx, 64)]),
            (vec![(rcx, 64), (rdx, 64)], vec![]),
            (vec![], vec![(rdx, 8)]),
            (vec![], vec![(xmm0, 1), (mm7, 32)]),
            (vec![(xmm0, 1), (mm7, 32)], vec![(xmm0, 64), (mm7, 64)]),
            (vec![(xmm0, 64), (mm7, 64)], vec![]),
        ];
        let rows: Vec<FxHashMap<Key, u8>> = [
            vec![(rax, 32), (rcx, 64)],
            vec![(rcx, 64)],
            vec![(rcx, 64), (rdx, 32)],
            vec![(rcx, 64), (rdx, 64)],
            vec![(rcx, 64), (rdx, 64)],
            vec![],
            vec![(rdx, 8)],
            vec![(rdx, 8), (xmm0, 1), (mm7, 32)],
            vec![(rdx, 8), (xmm0, 64), (mm7, 64)],
            vec![(rdx, 8)],
        ]
        .into_iter()
        .map(|row| row.into_iter().collect())
        .collect();
        let needs = Needs::after(&effects, rows[9].clone());
        assert_eq!(*needs.counts, [2, 2, 2, 1, 2, 0, 1, 1, 1, 2]);
        assert_eq!(needs.changes.len(), 14);
        let mut walk = needs.walk();
        for (n, row) in rows.iter().enumerate() {
            let now = walk.at(n).expect("the needs of each row");
            assert!(now.holds(row), "row {n}: {row:?}");
        }
        assert_eq!(walk.at(rows.len()), None);
        let mut skipping = needs.walk();
        for n in [2, 6, 6, 9] {
            let now = skipping.at(n).expect("the needs past a skipped row");
            assert!(now.holds(&rows[n]), "row {n}: {:?}", rows[n]);
        }
        assert_eq!(skipping.at(8), None);
        assert_eq!(Needs::after(&[], rows[0].clone()).walk().at(0), None);
    }

    /// At a call into the kernel only what a later instruction reads again is
    /// needed, not what the call alone reads nor the register it answers in,
    /// and the instruction before it needs all the call reads.
    #[test]
    fn a_call_into_the_kernel_needs_what_is_read_again() {
        use Register::{RAX, RCX, RDX, RSI};
        let [rax, rcx, rdx, rsi] = [RAX, RCX, RDX, RSI].map(Key::Reg);
        let effects: [Effects; 4] = [
            (vec![(rcx, 64)], vec![(rdx, 64)]),
            (vec![(rcx, 64)], vec![(rax, 64)]),
            (vec![(rax, 64), (rdx, 64), (rsi, 64)], vec![(rax, 64)]),
            (vec![(rax, 64), (rsi, 32)], vec![]),
        ];
        let rows = [
            vec![(rcx, 64), (rdx, 64), (rsi, 64)],
            vec![(rax, 64), (rcx, 64), (rdx, 64), (rsi, 64)],
            vec![(rsi, 32)],
            vec![(rax, 64), (rsi, 32)],
        ];
        let call = |at: usize| at == 2;
        let needs = Needs::with_reads(&effects, FxHashMap::default(), call);
        let mut walk = needs.walk();
        for (n, row) in rows.into_iter().enumerate() {
            let row: FxHashMap<Key, u8> = row.into_iter().collect();
            let now = walk.at(n).expect("the needs of each row");
            assert!(now.holds(&row), "row {n}: {row:?}");
        }
        let answer = [(rax, 64)].into_iter().collect();
        let last = Needs::with_reads(&effects[..3], answer, call);
        let nothing = FxHashMap::default();
        assert!(last.walk().at(2).is_some_and(|now| now.holds(&nothing)));
    }
}
