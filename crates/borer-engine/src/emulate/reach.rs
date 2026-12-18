//! Where a run went: the landings a profile counts, and which of the block
//! starts it was watched for it executed.

use super::{Emulator, Run};

impl Emulator<'_> {
    /// Runs from `entry` with fresh observations, keeping registers, memory,
    /// watched block coverage and the configured watches.
    ///
    /// # Arguments
    ///
    /// * `entry` - The routine's first instruction.
    ///
    /// # Returns
    ///
    /// The stop reason, step count, writes and recorded history.
    pub fn run(&mut self, entry: u64) -> Run {
        self.last_ip = 0;
        self.fall_through = 0;
        self.calls.clear();
        self.defaulted.clear();
        self.neutralized.clear();
        self.jumps.clear();
        self.skipped = 0;
        self.oep = None;
        self.origin_at = None;
        self.trace.clear();
        if self.profiling {
            self.set_profile(true);
        }
        self.run_inner(entry)
    }

    /// Runs an interpreted callee without discarding earlier calls. A fault
    /// before the first instruction belongs to this callee's entry.
    ///
    /// # Arguments
    ///
    /// * `entry` - The callee's first instruction.
    ///
    /// # Returns
    ///
    /// The stop reason, step count, writes and recorded history.
    pub(crate) fn run_segment(&mut self, entry: u64) -> Run {
        self.last_ip = entry;
        self.run_inner(entry)
    }

    /// Notes the instruction at `ip` as the run is about to execute it: a
    /// landing a profile counts, and a watched block start reached.
    ///
    /// # Arguments
    ///
    /// * `ip` - The instruction's address.
    pub(super) fn note_step(&mut self, ip: u64) {
        if self.profiling && (self.steps == 1 || ip != self.fall_through) {
            *self.hits.entry(ip).or_insert(0) += 1;
        }
        if let Ok(k) = self.watched.binary_search_by_key(&ip, |w| w.0)
            && let Some(w) = self.watched.get_mut(k)
        {
            w.1 = true;
        }
    }

    /// Watches the runs that follow for the block starts given, so
    /// [`Emulator::reached`] can say which of them executed: how far a
    /// function's inputs took it.
    ///
    /// # Arguments
    ///
    /// * `starts` - The blocks' first instruction addresses, any order.
    pub fn watch_starts(&mut self, starts: impl IntoIterator<Item = u64>) {
        let mut watched: Vec<(u64, bool)> = starts.into_iter().map(|s| (s, false)).collect();
        watched.sort_unstable();
        watched.dedup();
        self.watched = watched;
    }

    /// The watched block starts a run executed, in address order.
    #[must_use]
    pub fn reached(&self) -> Vec<u64> {
        self.watched.iter().filter(|w| w.1).map(|w| w.0).collect()
    }
}
