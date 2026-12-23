//! What each instruction of a block leaves needed, held as the changes from
//! one instruction to the next.
//!
//! Neighbouring instructions need nearly the same registers, so a full table
//! for each would say the same thing over and over. The full table exists
//! once, in the [`Walk`] of the block being run.

use std::num::NonZeroU8;

use super::super::expr::Key;
use super::Exec;
use super::regs::code;
use crate::fxmap::FxHashMap;

/// Registers compared at once when two rows are packed ([`Needs::pack`]).
const SPAN: usize = 32;

/// The lane width in bits each register is needed at, by its [`code`]:
/// `None` where nothing reads it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::analysis::decompile) struct Needed([Option<NonZeroU8>; 256]);

impl Needed {
    /// No register needed.
    const NOTHING: Self = Self([None; 256]);

    /// Lays out one instruction's needs by register code.
    ///
    /// # Arguments
    ///
    /// * `row` - Each needed register's lane.
    fn of(row: &FxHashMap<Key, u8>) -> Self {
        let mut needed = Self::NOTHING;
        row.iter().for_each(|(&k, &lane)| needed.insert(k, lane));
        needed
    }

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

/// The registers each instruction of a block leaves needed, as changes.
#[derive(Debug)]
pub(in crate::analysis::decompile) struct Needs {
    /// Each change in order: a register's [`code`] and the lane it is
    /// needed at from there on, `None` where nothing reads it any more.
    changes: Box<[(u8, Option<NonZeroU8>)]>,
    /// Where each instruction's changes end in `changes`.
    ends: Box<[usize]>,
}

impl Needs {
    /// Packs the needs of a block's instructions.
    ///
    /// # Arguments
    ///
    /// * `rows` - Per instruction, each needed register's lane.
    pub(in crate::analysis::decompile) fn pack(rows: &[FxHashMap<Key, u8>]) -> Needs {
        let mut changes = Vec::new();
        let mut ends = Vec::with_capacity(rows.len());
        let mut before = Needed::NOTHING;
        for row in rows {
            let now = Needed::of(row);
            let spans = now.0.as_chunks::<SPAN>().0.iter();
            let spans = spans.zip(before.0.as_chunks::<SPAN>().0);
            for (first, (now, before)) in (0..=u8::MAX).step_by(SPAN).zip(spans) {
                if now != before {
                    changes.extend(
                        (first..=u8::MAX)
                            .zip(*now)
                            .zip(*before)
                            .filter(|&((_, lane), was)| lane != was)
                            .map(|(change, _)| change),
                    );
                }
            }
            ends.push(changes.len());
            before = now;
        }
        Needs {
            changes: changes.as_slice().into(),
            ends: ends.into_boxed_slice(),
        }
    }

    /// Starts before the block's first instruction, where nothing is held.
    pub(in crate::analysis::decompile) fn walk(&self) -> Walk<'_> {
        Walk {
            needs: self,
            steps: 0,
            applied: 0,
            now: Needed::NOTHING,
        }
    }
}

/// One pass over a block's [`Needs`], first instruction to last.
#[derive(Debug)]
pub(in crate::analysis::decompile) struct Walk<'n> {
    /// The needs walked.
    needs: &'n Needs,
    /// Instructions stepped over.
    steps: usize,
    /// Changes applied to `now`.
    applied: usize,
    /// The registers needed at the last instruction stepped over.
    now: Needed,
}

impl Walk<'_> {
    /// Steps over the next instruction.
    ///
    /// # Returns
    ///
    /// The registers needed there, `None` past the last instruction.
    pub(in crate::analysis::decompile) fn step(&mut self) -> Option<&Needed> {
        let end = *self.needs.ends.get(self.steps)?;
        for &(code, lane) in self.needs.changes.get(self.applied..end)? {
            self.now.0[usize::from(code)] = lane;
        }
        self.steps += 1;
        self.applied = end;
        Some(&self.now)
    }
}

impl Exec<'_, '_> {
    /// Moves [`Exec::regs_needed`] on to the next instruction.
    ///
    /// The instruction gets a copy of its own, because a call adds to it
    /// while its arguments are written out. Every instruction must take its
    /// step, or each later one reads another's needs.
    pub(in crate::analysis::decompile) fn need_next(&mut self) {
        self.regs_needed = self.needs.as_mut().and_then(Walk::step).copied();
    }
}

#[cfg(test)]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
mod tests {
    use super::{FxHashMap, Key, Needed, Needs};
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

    /// Rows come back as they were packed, and only what changes between
    /// two of them is stored, `mm7` in the last span of codes included.
    #[test]
    fn needs_walk_back_to_the_rows_they_were_packed_from() {
        use Register::{MM7, RAX, RCX, RDX, XMM0};
        let [rax, rcx, rdx, xmm0, mm7] = [RAX, RCX, RDX, XMM0, MM7].map(Key::Reg);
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
        let needs = Needs::pack(&rows);
        assert_eq!(*needs.ends, [2, 3, 4, 5, 5, 7, 8, 10, 12, 14]);
        let mut walk = needs.walk();
        for (n, row) in rows.iter().enumerate() {
            let now = walk.step().expect("a step for each row");
            assert!(now.holds(row), "row {n}: {row:?}");
        }
        assert_eq!(walk.step(), None);
        assert_eq!(Needs::pack(&[]).walk().step(), None);
    }
}
