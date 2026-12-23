//! What a run costs in wall and processor time, as the benches measure it.

use std::time::{Duration, Instant};

/// What one run cost.
#[derive(Debug, Clone, Copy)]
pub(crate) struct Run {
    /// Its wall-clock time.
    pub(crate) wall: Duration,
    /// The processor time every thread of the process spent on it, in the
    /// ticks of [`borer_live::process_cpu_ticks`].
    pub(crate) cpu: u64,
}

/// Returns the processor ticks this process has spent so far.
#[expect(
    clippy::expect_used,
    reason = "a bench that cannot read processor time cannot hold its bar"
)]
fn cpu_ticks() -> u64 {
    borer_live::process_cpu_ticks().expect("the processor time this process spent")
}

/// Returns what `f` returns and what the run cost: the output is dropped by
/// the caller, after the clocks stop.
///
/// # Arguments
///
/// * `f` - The work to time.
#[expect(clippy::disallowed_methods, reason = "a timing harness measures time")]
pub(crate) fn timed<T>(f: impl FnOnce() -> T) -> (T, Run) {
    let (t, cpu) = (Instant::now(), cpu_ticks());
    let out = f();
    let run = Run {
        wall: t.elapsed(),
        cpu: cpu_ticks().saturating_sub(cpu),
    };
    (out, run)
}
