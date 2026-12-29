//! The heap counter the bars on a load's heap read ([`measured`]), and
//! the lock ([`serial`]) every test in this binary holds so that no other
//! test's allocations land in a measured window.

use std::alloc::System;
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Duration;

use borer_engine::program::{Program, read_regular};

use super::counting::{AS_MOVED, Counter, Counting, HEAP, counted};
use super::load;

/// One test at a time, since the counters are process-wide: every test in
/// this binary holds it, or what it allocates on its own thread is charged
/// to a load measured on another.
static SERIAL: std::sync::Mutex<()> = std::sync::Mutex::new(());

/// The system allocator, counted.
#[global_allocator]
static GLOBAL: Counting<System> = Counting(System);

/// Runs `f` and reports the most heap it held beyond what was live before.
///
/// # Arguments
///
/// * `f` - The work to measure.
///
/// # Returns
///
/// The result and the extra bytes at the peak.
pub(crate) fn measured<T>(f: impl FnOnce() -> T) -> (T, usize) {
    let (out, counts) = counted(f);
    (out, counts.peak)
}

/// Loads `bytes` under [`measured`] and checks the load held at most eight
/// bytes of heap per file byte beyond the file.
///
/// The count is the whole process's, and the test runner's own list of
/// finished tests doubles on its thread now and then, 77 KB at the 257th,
/// which is over the bar of a small file. A load holds the same each time and
/// the list grows once, so a load over the bar is measured a second time.
pub(crate) fn within_the_heap_bar(bytes: Vec<u8>) -> Program {
    let len = bytes.len();
    let again = bytes.clone();
    let (mut p, mut extra) = measured(|| load(bytes));
    if extra > 8 * len {
        (p, extra) = measured(|| load(again));
    }
    assert!(
        extra <= 8 * len,
        "a {len}-byte file held {extra} bytes beyond it"
    );
    p
}

/// Runs `run` on two fresh inputs and reports the most heap the second run
/// held, to compare with another's.
///
/// The first run pays for what a process builds once, and every block
/// resized is charged as one that moved, so the peak depends neither on the
/// tests run before nor on what the system heap has free beside a block.
/// An input may keep results, an `Analysis` does, so each run gets its own
/// and the second does the whole work again.
///
/// # Arguments
///
/// * `fresh` - Builds an input, outside the measured run.
/// * `run` - The work to measure.
///
/// # Returns
///
/// The second run's input, its result and the extra bytes at its peak.
pub(crate) fn comparable<S, T>(fresh: impl Fn() -> S, run: impl Fn(&S) -> T) -> (S, T, usize) {
    run(&fresh());
    let input = fresh();
    AS_MOVED.store(true, Ordering::Relaxed);
    let (out, peak) = measured(|| run(&input));
    AS_MOVED.store(false, Ordering::Relaxed);
    (input, out, peak)
}

/// Runs `f` and reports the heap it left held.
///
/// # Arguments
///
/// * `f` - The work to measure.
///
/// # Returns
///
/// The result and the live bytes after `f` beyond those before.
pub(crate) fn kept<T>(f: impl FnOnce() -> T) -> (T, usize) {
    let before = HEAP.live.load(Ordering::Relaxed);
    let out = f();
    (
        out,
        HEAP.live.load(Ordering::Relaxed).saturating_sub(before),
    )
}

/// Runs `run` and says how long it took.
///
/// # Arguments
///
/// * `run` - The work to time.
///
/// # Returns
///
/// The result and the time `run` took.
pub(crate) fn timed<T>(run: impl FnOnce() -> T) -> (T, Duration) {
    #[expect(
        clippy::disallowed_methods,
        reason = "the tests bound the time a hostile input takes"
    )]
    let started = std::time::Instant::now();
    let out = run();
    (out, started.elapsed())
}

/// Times [`assert_scales`] measures before it calls the growth real.
const TRIES: usize = 3;

/// Times two sizes until the larger takes at most `at_most` times as long as
/// the smaller, with 100 ms to spare for a loaded machine.
///
/// A pause of the machine can fall into either, so both are timed again up to
/// [`TRIES`] times and the fastest of each are compared.
///
/// # Arguments
///
/// * `size` - The smaller size.
/// * `times` - How many times the smaller size the larger is.
/// * `at_most` - How many times as long the larger may take.
/// * `took` - How long the work of a size takes ([`timed`]).
///
/// # Returns
///
/// The fastest times of the smaller and the larger size when the larger always
/// took longer than that, else `None`.
fn outgrown(
    size: usize,
    times: usize,
    at_most: u32,
    took: impl Fn(usize) -> Duration,
) -> Option<(Duration, Duration)> {
    let (mut short, mut long) = (Duration::MAX, Duration::MAX);
    for _ in 0..TRIES {
        short = short.min(took(size));
        long = long.min(took(times * size));
        if long <= short * at_most + Duration::from_millis(100) {
            return None;
        }
    }
    Some((short, long))
}

/// Checks that `times` times the size takes at most `at_most` times as long as
/// the size, as [`outgrown`] times them.
///
/// # Arguments
///
/// * `what` - The input's name, for the message.
/// * `size` - The smaller size.
/// * `times` - How many times the smaller size the larger is.
/// * `at_most` - How many times as long the larger may take.
/// * `took` - How long the work of a size takes ([`timed`]).
///
/// # Panics
///
/// When the larger size takes longer than that.
pub(crate) fn assert_scales(
    what: &str,
    size: usize,
    times: usize,
    at_most: u32,
    took: impl Fn(usize) -> Duration,
) {
    let found = outgrown(size, times, at_most, took);
    assert!(
        found.is_none(),
        "{what}: {size} and {} took {found:?}, at most {at_most} times that plus 100 ms",
        times * size
    );
}

/// A pause in one run is forgiven, growth in every run is not, and the fastest
/// times may come from different runs.
#[test]
fn growth_is_judged_by_the_fastest_run_of_each_size() {
    let _serial = serial();
    let judged = |runs: [[u64; 2]; TRIES]| {
        let left = std::cell::RefCell::new(runs.into_iter().flatten());
        let found = outgrown(1, 8, 10, |_| {
            Duration::from_millis(left.borrow_mut().next().unwrap())
        });
        let found = found.map(|(short, long)| [short.as_millis(), long.as_millis()]);
        (found, left.into_inner().count())
    };
    assert_eq!(judged([[20, 300], [0, 0], [0, 0]]), (None, 4));
    assert_eq!(judged([[20, 301], [20, 200], [0, 0]]), (None, 2));
    assert_eq!(judged([[20, 900], [20, 800], [20, 300]]), (None, 0));
    let grown = [[20, 900], [90, 700], [80, 800]];
    assert_eq!(judged(grown), (Some([20, 700]), 0));
}

/// Takes the serial lock, poisoned or not, and counts a resize as the
/// system heap makes it, whatever a test that failed left set.
pub(crate) fn serial() -> std::sync::MutexGuard<'static, ()> {
    let guard = SERIAL
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    AS_MOVED.store(false, Ordering::Relaxed);
    guard
}

/// Lists the Rust files under `root`, each by its path from there.
///
/// # Arguments
///
/// * `root` - The folder.
#[expect(clippy::disallowed_methods, reason = "the test lists its own folder")]
fn sources(root: &Path) -> BTreeSet<PathBuf> {
    let mut found = BTreeSet::new();
    let mut folders = vec![root.to_path_buf()];
    while let Some(folder) = folders.pop() {
        for entry in std::fs::read_dir(&folder).expect("a test folder lists") {
            let path = entry.expect("a test folder's entry reads").path();
            if path.is_dir() {
                folders.push(path);
            } else if path.extension().is_some_and(|e| e == "rs") {
                let file = path.strip_prefix(root).expect("the file is under the root");
                found.insert(file.to_path_buf());
            }
        }
    }
    found
}

/// Every test in this binary, its submodules' too, holds [`serial`].
///
/// A test that did not take it allocated on its own thread while another
/// measured a load, and under a full gate's load the 2048-byte file of
/// `a_section_whose_sizes_cannot_be_true_is_not_mapped` seemed to hold
/// 412296 bytes beyond itself. The submodules are followed from `main.rs` by
/// their `mod` lines, `support` aside, and a file of the folder no line
/// reaches fails the test too.
#[test]
fn every_test_here_holds_the_serial_lock() {
    let _serial = serial();
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../tests/hostile");
    let read = |file: &Path| {
        let bytes = read_regular(&dir.join(file), u64::MAX).expect("a test source reads");
        String::from_utf8(bytes).expect("a test source is UTF-8")
    };
    let files = sources(&dir);
    let mut reached = BTreeSet::new();
    let mut modules = vec![(PathBuf::from("main.rs"), PathBuf::new())];
    let mut open = Vec::new();
    while let Some((file, folder)) = modules.pop() {
        let text = read(&file);
        let lines: Vec<&str> = text.lines().collect();
        for name in lines
            .iter()
            .filter_map(|l| l.strip_prefix("mod ")?.strip_suffix(';'))
            .filter(|name| *name != "support")
        {
            let children = folder.join(name);
            let flat = children.with_extension("rs");
            let nested = children.join("mod.rs");
            let module = if files.contains(&flat) { flat } else { nested };
            modules.push((module, children));
        }
        for (at, _) in lines
            .iter()
            .enumerate()
            .filter(|(_, l)| l.trim() == "#[test]")
        {
            let mut body = lines[at..].iter().take_while(|l| **l != "}");
            if !body.clone().any(|l| l.contains("serial()")) {
                let name = body.find(|l| l.starts_with("fn ")).unwrap_or(&"?");
                open.push(format!("{}: {name}", file.display()));
            }
        }
        reached.insert(file);
    }
    let missed: Vec<_> = files.difference(&reached).collect();
    assert!(missed.is_empty(), "files no `mod` line reaches: {missed:?}");
    assert!(open.is_empty(), "tests without the serial lock: {open:#?}");
}

/// A `realloc` from 1 `MiB` to 2 `MiB` peaks at both blocks when it moves
/// and at the new one when it grows in place, and leaves the new block live.
///
/// The counter charged every `realloc` as the new size minus the old, so a
/// move that held both blocks read as 2 `MiB`. The test counts into a
/// counter of its own: on the process-wide one, the harness freeing 48 bytes
/// meanwhile read as a peak of 3,145,680.
#[test]
fn a_moving_realloc_is_charged_both_blocks_and_one_in_place_the_new() {
    let _serial = serial();
    let mib = 1 << 20;
    for (moved, peak) in [(true, 3 * mib), (false, 2 * mib)] {
        let counter = Counter::new();
        counter.bump(mib);
        counter.charge_realloc(moved, mib, 2 * mib);
        let read = |n: &AtomicUsize| n.load(Ordering::Relaxed);
        assert_eq!(read(&counter.peak), peak, "moved {moved}");
        assert_eq!(read(&counter.live), 2 * mib, "moved {moved}");
    }
}

/// A real `realloc` through [`Counting`] peaks at both blocks where its
/// pointer moved and at the new block where it grew in place.
///
/// The system heap moves a 1 `MiB` block that grows to 2 `MiB` beside a
/// second live one, and grows a 200,000-byte block by 8 bytes in place; on
/// an allocator that decides otherwise each case checks the peak its own
/// decision calls for, give or take 64 KiB the test harness's own threads
/// may take or give back meanwhile. The counter charged a move the difference alone: 3
/// `MiB` for the first.
#[test]
fn the_counter_charges_a_real_realloc_by_whether_it_moved() {
    let _serial = serial();
    let mib = 1 << 20;
    for (old, new, beside, moved_peak, in_place_peak) in [
        (mib, 2 * mib, mib, 4 * mib, 3 * mib),
        (200_000, 200_008, 0, 400_008, 200_008),
    ] {
        let (moved, extra) = measured(|| {
            let mut a: Vec<u8> = Vec::with_capacity(old);
            let b: Vec<u8> = Vec::with_capacity(beside);
            let before = a.as_ptr();
            a.reserve_exact(new);
            drop(b);
            a.as_ptr() != before
        });
        let peak = if moved { moved_peak } else { in_place_peak };
        assert!(
            (peak - 65_536..peak + 65_536).contains(&extra),
            "{old} to {new} bytes, moved {moved}: peak {extra}, not {peak}"
        );
    }
}

/// A peak to compare counts both blocks of one that grows, moved or not,
/// and what the input keeps, but nothing kept for the process.
///
/// The peak of a plain run counts the kept block, and one block of a buffer
/// the system heap grows in place. One comparison of two such peaks failed
/// on Linux with the same code that passed on the next run.
#[test]
fn a_peak_to_compare_counts_a_grown_block_as_moved() {
    static KEPT: std::sync::OnceLock<Vec<u8>> = std::sync::OnceLock::new();
    let _serial = serial();
    let mib = 1 << 20;
    let (_, _, peak) = comparable(std::sync::OnceLock::<Vec<u8>>::new, |input| {
        let kept = KEPT.get_or_init(|| Vec::with_capacity(8 * mib));
        let held = input.get_or_init(|| Vec::with_capacity(2 * mib));
        let mut grown: Vec<u8> = Vec::with_capacity(4 * mib);
        grown.reserve_exact(4 * mib + 8);
        kept.capacity() + held.capacity() + grown.capacity()
    });
    let both = 2 * mib + 8 * mib + 8;
    assert!(
        (both - 65_536..both + 65_536).contains(&peak),
        "the peak was {peak}, not {both}"
    );
}
