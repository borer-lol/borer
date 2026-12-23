//! What each instruction of a block leaves needed, held as the changes from
//! one instruction to the next.
//!
//! Neighbouring instructions need nearly the same registers, so a full map
//! for each would say the same thing over and over. The full map exists
//! once, in the [`Walk`] of the block being run.

use super::super::expr::Key;
use super::Exec;
use crate::fxmap::FxHashMap;

/// The registers each instruction of a block leaves needed, as changes.
#[derive(Debug)]
pub(in crate::analysis::decompile) struct Needs {
    /// Each change in order: a register and the lane it is needed at from
    /// there on, `None` where nothing reads it any more.
    changes: Box<[(Key, Option<u8>)]>,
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
        let nothing = FxHashMap::default();
        let mut before = &nothing;
        for row in rows {
            changes.extend(
                row.iter()
                    .filter(|&(k, lane)| before.get(k) != Some(lane))
                    .map(|(&k, &lane)| (k, Some(lane))),
            );
            changes.extend(
                before
                    .keys()
                    .filter(|&k| !row.contains_key(k))
                    .map(|&k| (k, None)),
            );
            ends.push(changes.len());
            before = row;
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
            now: FxHashMap::default(),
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
    now: FxHashMap<Key, u8>,
}

impl Walk<'_> {
    /// Steps over the next instruction.
    ///
    /// # Returns
    ///
    /// Each register needed there with its lane, `None` past the last
    /// instruction.
    pub(in crate::analysis::decompile) fn step(&mut self) -> Option<&FxHashMap<Key, u8>> {
        let end = *self.needs.ends.get(self.steps)?;
        for &(k, lane) in self.needs.changes.get(self.applied..end)? {
            match lane {
                Some(lane) => self.now.insert(k, lane),
                None => self.now.remove(&k),
            };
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
        match self.needs.as_mut().and_then(Walk::step) {
            Some(now) => self.regs_needed.get_or_insert_default().clone_from(now),
            None => self.regs_needed = None,
        }
    }
}

#[cfg(test)]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
mod tests {
    use super::{FxHashMap, Key, Needs};
    use crate::isa::x86::Register;

    /// Rows come back as they were packed, and only what changes between
    /// two of them is stored.
    #[test]
    fn needs_walk_back_to_the_rows_they_were_packed_from() {
        let [rax, rcx, rdx] = [Register::RAX, Register::RCX, Register::RDX].map(Key::Reg);
        let rows: Vec<FxHashMap<Key, u8>> = [
            vec![(rax, 32), (rcx, 64)],
            vec![(rcx, 64)],
            vec![(rcx, 64), (rdx, 32)],
            vec![(rcx, 64), (rdx, 64)],
            vec![(rcx, 64), (rdx, 64)],
            vec![],
            vec![(rdx, 8)],
        ]
        .into_iter()
        .map(|row| row.into_iter().collect())
        .collect();
        let needs = Needs::pack(&rows);
        assert_eq!(*needs.ends, [2, 3, 4, 5, 5, 7, 8]);
        let mut walk = needs.walk();
        for (n, row) in rows.iter().enumerate() {
            assert_eq!(walk.step(), Some(row), "row {n}");
        }
        assert_eq!(walk.step(), None);
        assert_eq!(Needs::pack(&[]).walk().step(), None);
    }
}
