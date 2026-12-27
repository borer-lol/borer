//! An allocator that counts what the process allocates, for the bars on
//! heap and for the perf scenarios.
//!
//! The binary that measures installs [`Counting`] over the allocator it
//! wants measured. Counting is on from the start; [`count`] turns it off for
//! the runs a clock times, which then pay one read of a flag per call.

use std::alloc::{GlobalAlloc, Layout};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

/// The heap [`Counting`] counts for the whole process.
pub(crate) static HEAP: Counter = Counter::new();
/// Whether [`Counting`] counts.
static ON: AtomicBool = AtomicBool::new(true);
/// Whether every `realloc` is charged as one that moved.
///
/// The inner allocator grows a block in place or moves it by what lies
/// beside it, so two peaks measured without this can differ by a whole block
/// for no work of theirs.
pub(crate) static AS_MOVED: AtomicBool = AtomicBool::new(false);

/// An allocator, counting into [`HEAP`].
pub(crate) struct Counting<A>(pub(crate) A);

/// Live heap bytes, their high-water mark, and what was ever allocated.
pub(crate) struct Counter {
    /// Live bytes.
    pub(crate) live: AtomicUsize,
    /// Highest `live` since the peak was last reset.
    pub(crate) peak: AtomicUsize,
    /// Blocks allocated or resized.
    blocks: AtomicUsize,
    /// Bytes those asked for, a resize only what it grew by.
    bytes: AtomicUsize,
}

/// What one run allocated.
#[derive(Debug, Clone, Copy)]
pub(crate) struct Counts {
    /// Blocks allocated or resized.
    pub(crate) blocks: usize,
    /// Bytes those asked for, a resize only what it grew by.
    pub(crate) bytes: usize,
    /// The most bytes held beyond what was live before the run.
    pub(crate) peak: usize,
}

impl Counter {
    /// Returns a counter at zero.
    pub(crate) const fn new() -> Counter {
        Counter {
            live: AtomicUsize::new(0),
            peak: AtomicUsize::new(0),
            blocks: AtomicUsize::new(0),
            bytes: AtomicUsize::new(0),
        }
    }

    /// Adds `n` live bytes and raises the peak.
    pub(crate) fn bump(&self, n: usize) {
        let now = self.live.fetch_add(n, Ordering::Relaxed) + n;
        self.peak.fetch_max(now, Ordering::Relaxed);
    }

    /// Lets `n` live bytes go.
    fn free(&self, n: usize) {
        self.live.fetch_sub(n, Ordering::Relaxed);
    }

    /// Notes one block allocated or grown by `n` bytes.
    fn tally(&self, n: usize) {
        self.blocks.fetch_add(1, Ordering::Relaxed);
        self.bytes.fetch_add(n, Ordering::Relaxed);
    }

    /// Charges a `realloc` of a block from `old` to `new` bytes.
    ///
    /// One that moved held both blocks at once, so it is charged the new
    /// block before the old one is let go; one in place only the difference.
    pub(crate) fn charge_realloc(&self, moved: bool, old: usize, new: usize) {
        self.bump(if moved { new } else { new.saturating_sub(old) });
        self.free(if moved { old } else { old.saturating_sub(new) });
    }
}

#[expect(
    unsafe_code,
    reason = "a global allocator is the one way to measure what a run allocates"
)]
// SAFETY: every method forwards to the inner allocator unchanged and only counts bytes.
unsafe impl<A: GlobalAlloc> GlobalAlloc for Counting<A> {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        // SAFETY: the caller's `alloc` contract is passed on unchanged.
        let p = unsafe { self.0.alloc(layout) };
        if !p.is_null() && ON.load(Ordering::Relaxed) {
            HEAP.bump(layout.size());
            HEAP.tally(layout.size());
        }
        p
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        // SAFETY: the caller's `alloc_zeroed` contract is passed on unchanged.
        let p = unsafe { self.0.alloc_zeroed(layout) };
        if !p.is_null() && ON.load(Ordering::Relaxed) {
            HEAP.bump(layout.size());
            HEAP.tally(layout.size());
        }
        p
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        // SAFETY: `ptr` came from the inner allocator through this one with `layout`.
        unsafe { self.0.dealloc(ptr, layout) };
        if ON.load(Ordering::Relaxed) {
            HEAP.free(layout.size());
        }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        // SAFETY: `ptr` came from the inner allocator through this one with `layout`.
        let p = unsafe { self.0.realloc(ptr, layout, new_size) };
        if !p.is_null() && ON.load(Ordering::Relaxed) {
            let moved = p != ptr || AS_MOVED.load(Ordering::Relaxed);
            HEAP.charge_realloc(moved, layout.size(), new_size);
            HEAP.tally(new_size.saturating_sub(layout.size()));
        }
        p
    }
}

/// Turns the counting on or off.
///
/// Turned on, the live count starts half way up, so freeing a block made
/// while it was off cannot take the count below zero.
///
/// # Arguments
///
/// * `on` - Whether to count from here on.
pub(crate) fn count(on: bool) {
    HEAP.live.store(usize::MAX / 2, Ordering::Relaxed);
    ON.store(on, Ordering::Relaxed);
}

/// Runs `f` and reports what it allocated.
///
/// # Arguments
///
/// * `f` - The work to measure.
///
/// # Returns
///
/// The result and the counts, all zero while counting is off.
pub(crate) fn counted<T>(f: impl FnOnce() -> T) -> (T, Counts) {
    let read = |n: &AtomicUsize| n.load(Ordering::Relaxed);
    let live = read(&HEAP.live);
    HEAP.peak.store(live, Ordering::Relaxed);
    let (blocks, bytes) = (read(&HEAP.blocks), read(&HEAP.bytes));
    let out = f();
    let counts = Counts {
        blocks: read(&HEAP.blocks) - blocks,
        bytes: read(&HEAP.bytes) - bytes,
        peak: read(&HEAP.peak).saturating_sub(live),
    };
    (out, counts)
}
