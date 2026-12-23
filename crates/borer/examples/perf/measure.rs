//! One scenario and what running it reports.

use std::fmt;

use borer::index::{FNV_SEED, fnv1a};
use borer_engine::analysis::decompile::step_times;

use crate::clock::{Run, timed};
use crate::counting::{Counts, count, counted};
use crate::real;

/// The sizes a scenario runs at.
pub(crate) enum Sizes {
    /// These many of a unit, ascending.
    Of(&'static str, &'static [usize]),
    /// One run per real binary, by its place in the list.
    Files,
}

impl Sizes {
    /// Returns what a size counts.
    pub(crate) fn unit(&self) -> &'static str {
        match self {
            Sizes::Of(unit, _) => unit,
            Sizes::Files => "file",
        }
    }

    /// Returns the sizes, none for real binaries when none are named.
    pub(crate) fn each(&self) -> Vec<usize> {
        match self {
            Sizes::Of(_, sizes) => sizes.to_vec(),
            Sizes::Files => (0..real::files().len()).collect(),
        }
    }
}

/// One thing worth timing.
pub(crate) struct Scenario {
    /// `area/case`, unique in the table.
    pub(crate) name: &'static str,
    /// What it is, in a line.
    pub(crate) what: &'static str,
    /// The sizes it runs at.
    pub(crate) sizes: Sizes,
    /// Its setup, body and answer.
    parts: Box<dyn Measured>,
}

/// A scenario's functions: the setup makes an `S` of a size, the body an
/// answer `T` of it, and `read` hashes that.
struct Parts<S, T> {
    /// Builds the input; not timed.
    setup: fn(usize) -> S,
    /// The work timed.
    body: fn(&mut S) -> T,
    /// Hashes the answer; not timed.
    read: fn(&T) -> u64,
}

/// [`Parts`] of any types.
trait Measured {
    /// Runs one round of a size on the clocks, and hashes its answer.
    fn round(&self, size: usize) -> (Run, u64);
    /// Runs one round of a size counting what it allocates, and hashes its
    /// answer.
    fn tally(&self, size: usize) -> (Counts, u64);
    /// Runs the bodies of `rounds` rounds of a size with nothing else between
    /// the marks this writes, and returns what they cost. The answers are
    /// freed after the clocks stop, as in [`Measured::round`].
    fn marked(&self, size: usize, rounds: usize) -> Run;
}

impl<S, T> Measured for Parts<S, T> {
    fn round(&self, size: usize) -> (Run, u64) {
        let mut input = (self.setup)(size);
        let (out, run) = timed(|| (self.body)(&mut input));
        (run, (self.read)(&out))
    }

    fn tally(&self, size: usize) -> (Counts, u64) {
        count(true);
        let mut input = (self.setup)(size);
        let (out, counts) = counted(|| (self.body)(&mut input));
        count(false);
        (counts, (self.read)(&out))
    }

    fn marked(&self, size: usize, rounds: usize) -> Run {
        let mut inputs: Vec<S> = (0..rounds).map(|_| (self.setup)(size)).collect();
        println!("# steps before\n{}", step_times().unwrap_or_default());
        eprintln!("perf marks begin");
        let (_answers, run) =
            timed(|| -> Vec<T> { inputs.iter_mut().map(|input| (self.body)(input)).collect() });
        eprintln!("perf marks end");
        println!("# steps after\n{}", step_times().unwrap_or_default());
        run
    }
}

/// Describes a scenario.
///
/// # Arguments
///
/// * `name` - `area/case`.
/// * `what` - What it is, in a line.
/// * `sizes` - The sizes it runs at.
/// * `setup` - Builds the input of a size; not timed.
/// * `body` - The work.
/// * `read` - Hashes the answer; not timed.
pub(crate) fn scenario<S: 'static, T: 'static>(
    name: &'static str,
    what: &'static str,
    sizes: Sizes,
    setup: fn(usize) -> S,
    body: fn(&mut S) -> T,
    read: fn(&T) -> u64,
) -> Scenario {
    Scenario {
        name,
        what,
        sizes,
        parts: Box::new(Parts { setup, body, read }),
    }
}

/// An FNV-1a hash that text is written into.
struct Fnv(u64);

impl fmt::Write for Fnv {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        self.0 = fnv1a(self.0, s.as_bytes());
        Ok(())
    }
}

/// Hashes an answer by its debug form.
///
/// # Arguments
///
/// * `out` - The answer.
pub(crate) fn shown<T: fmt::Debug>(out: &T) -> u64 {
    use fmt::Write as _;
    let mut hash = Fnv(FNV_SEED);
    write!(hash, "{out:?}").expect("a hash takes any text");
    hash.0
}

/// Returns the least and the median of `runs`.
///
/// # Arguments
///
/// * `runs` - What each round cost; at least one.
fn spread(mut runs: Vec<u128>) -> (u128, u128) {
    runs.sort_unstable();
    (runs[0], runs[runs.len() / 2])
}

impl Scenario {
    /// Runs one round of a size and returns the hash of its answer.
    ///
    /// # Arguments
    ///
    /// * `size` - The size.
    #[cfg(test)]
    pub(crate) fn answer(&self, size: usize) -> u64 {
        self.parts.round(size).1
    }

    /// Prints one row per size: its costs and the hash of its answer.
    ///
    /// # Arguments
    ///
    /// * `rounds` - The timed rounds of each size, at least one.
    /// * `counts` - Whether to count allocations in one more run.
    ///
    /// # Errors
    ///
    /// When two runs of a size gave different answers.
    pub(crate) fn run(&self, rounds: usize, counts: bool) -> Result<(), String> {
        println!(
            "# scenario\tunit\tsize\trounds\twall_best_ns\twall_median_ns\tcpu_best\tcpu_median\tblocks\tbytes\tpeak\tanswer"
        );
        for size in self.sizes.each() {
            let answer = self.parts.round(size).1;
            let same = |other: u64| {
                (other == answer).then_some(()).ok_or_else(|| {
                    format!("{} at {size}: two runs gave different answers", self.name)
                })
            };
            let (mut wall, mut cpu) = (Vec::new(), Vec::new());
            for _ in 0..rounds {
                let (run, other) = self.parts.round(size);
                same(other)?;
                wall.push(run.wall.as_nanos());
                cpu.push(u128::from(run.cpu));
            }
            let ((wall, wall_median), (cpu, cpu_median)) = (spread(wall), spread(cpu));
            let heap = if counts {
                let (c, other) = self.parts.tally(size);
                same(other)?;
                format!("{}\t{}\t{}", c.blocks, c.bytes, c.peak)
            } else {
                "-\t-\t-".to_owned()
            };
            println!(
                "{}\t{}\t{size}\t{rounds}\t{wall}\t{wall_median}\t{cpu}\t{cpu_median}\t{heap}\t{answer:016x}",
                self.name,
                self.sizes.unit()
            );
        }
        Ok(())
    }

    /// Prints the engine's phase marks (stderr) and step totals (stdout) of
    /// the body alone at the largest size, then the wall time of it.
    ///
    /// # Arguments
    ///
    /// * `rounds` - How many times the body runs.
    ///
    /// # Errors
    ///
    /// When the scenario has no size: real binaries, and none are named.
    pub(crate) fn why(&self, rounds: usize) -> Result<(), String> {
        let size = self
            .sizes
            .each()
            .pop()
            .ok_or_else(|| format!("{} needs a binary: set {}", self.name, real::BINARIES))?;
        self.parts.round(size);
        let run = self.parts.marked(size, rounds);
        println!(
            "# wall_ns\t{}\t{}\t{size}\t{rounds}",
            run.wall.as_nanos(),
            self.sizes.unit()
        );
        Ok(())
    }
}
