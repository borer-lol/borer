//! How a sweep renders many functions across the cores, and how a caller
//! reads a callee's own decompile instead of decompiling it again.

use std::cell::Cell;
use std::cmp::Reverse;
use std::collections::BinaryHeap;
use std::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError};

use super::{CALLEE_INSTRUCTIONS_MAX, Decompiled, Kept, Subject, decompile_with, fits, stack};
use crate::analysis::reads;
use crate::analysis::{Analysis, Function, Overlay, components, decompiled_cached};
use crate::program::Program;

/// The memo kind a swept callee's own decompile is filed under for its
/// callers ([`raw`]).
const SWEPT: &str = "swept_text";

/// Renders many functions with `render` across the cores, the results in
/// the order of `entries`.
///
/// The workers take the functions from one ready list ([`Ready`]), callees
/// before their callers and otherwise by the longest chain of callers a
/// function holds up. A caller's text reads its callees' own texts; a
/// callee rendered first files its raw decompile for its callers in the
/// sweep ([`raw`]), so each is decompiled once. A binary's few largest
/// functions take seconds each where the rest take milliseconds, so a
/// sweep lasts as long as its largest function from the moment a worker
/// starts it, and the small callees it waits for go first.
///
/// Each worker has a decompile's stack and runs the decompile it renders
/// and that function's warning line in place ([`stack::worker`]), one
/// even with one core, so neither starts a thread of its own; work a
/// render fans out further (a class's methods, voted on in stripes) may
/// still. What no worker took is rendered on this thread: all of it when
/// no thread is to be had.
///
/// A sweep outlives one bad function: a render that panics leaves that
/// function without a text, as one that does not decompile does, and
/// costs no other function its own, on this thread or on many workers.
///
/// Once the request's cancel flag is raised ([`crate::cancel::Cancel`]) no
/// worker takes another function: each finishes the one it holds, and the
/// functions not taken come back `None`.
///
/// The renderers a batch takes build their text afresh instead of through
/// the memo of [`Analysis::derived`]: a sweep over a binary would fill it
/// with every function's text, which the caller holds already, and a
/// sweep's overlay (the plain one, before the name tables) is not the one
/// the tools decompile under. A callee's raw decompile filed for its
/// callers is the exception, and it is let go once they are done.
///
/// # Arguments
///
/// * `program` - The loaded binary.
/// * `analysis` - Its analysis.
/// * `overlay` - Names and comments to apply.
/// * `entries` - Function entries, in any order.
/// * `render` - The entry point that renders one function in its turn.
///
/// # Returns
///
/// One result per entry, in the order of `entries`; `None` where `render`
/// returned none, panicked, or the sweep was cut before taking the entry.
pub(super) fn render_all<T: Send + Clone>(
    program: &Program,
    analysis: &Analysis,
    overlay: &Overlay,
    entries: &[u64],
    render: fn(&Program, &Analysis, &Overlay, u64, &Turn<'_>) -> Option<T>,
) -> Vec<Option<T>> {
    let workers = crate::progress::cores().min(entries.len());
    let ready = Ready::new(program, analysis, overlay, entries);
    let sweep = crate::progress::Sweep::start(entries.len());
    let take = || {
        let (mut done, mut tally) = (Vec::new(), sweep.tally());
        while let Some(turn) = ready.take() {
            let (p, a, o, e) = turn.subject();
            let one = || render(p, a, o, e, &turn);
            let text = std::panic::catch_unwind(std::panic::AssertUnwindSafe(one));
            done.push((turn.at, text.ok().flatten()));
            tally.one();
        }
        done
    };
    let mut stripes: Vec<Vec<(usize, Option<T>)>> = reads::Handle::scope(|here| {
        std::thread::scope(|scope| {
            let made = (0..workers).filter_map(|_| {
                let (here, take) = (here.clone(), &take);
                stack::worker(scope, move || here.enter(take))
            });
            crate::analysis::joined(made.collect())
        })
    });
    stripes.push(take());
    ready.let_go(0..entries.len());
    let mut out: Vec<Option<T>> = vec![None; entries.len()];
    for (i, text) in stripes.into_iter().flatten() {
        if let Some(slot) = out.get_mut(i) {
            *slot = text;
        }
    }
    out
}

/// Returns a callee's raw decompile for a caller's text to read: the one
/// a sweep filed for its callers ([`raw`]), or else the memoized one
/// ([`decompiled_cached`]).
///
/// # Arguments
///
/// * `callee` - The callee and what it is decompiled under.
pub(super) fn callee_decompile(callee: Subject<'_>) -> Arc<Option<Decompiled>> {
    let (program, analysis, overlay, entry) = callee;
    let names = overlay.fingerprint();
    analysis
        .derived
        .peek_item(SWEPT, names, entry)
        .unwrap_or_else(|| decompiled_cached(program, analysis, overlay, names, entry))
}

/// Returns the direct calls between the functions of a sweep.
///
/// # Arguments
///
/// * `analysis` - The functions and their near call targets.
/// * `entries` - The sweep's function entries, in any order.
///
/// # Returns
///
/// Per position in `entries`, the positions of the other entries its
/// function calls, in address order; a call to itself is left out, and an
/// entry listed twice is called at one of its positions.
fn calls(analysis: &Analysis, entries: &[u64]) -> Vec<Vec<usize>> {
    let mut at: Vec<(u64, usize)> = entries.iter().copied().zip(0..).collect();
    at.sort_unstable();
    let position = |callee: u64| {
        let k = at.partition_point(|&(e, _)| e < callee);
        at.get(k).filter(|&&(e, _)| e == callee).map(|&(_, i)| i)
    };
    entries
        .iter()
        .map(|&e| {
            let callees = analysis
                .function(e)
                .map_or(&[][..], |f| f.callees.as_slice());
            callees
                .iter()
                .filter(|&&c| c != e)
                .filter_map(|&c| position(c))
                .collect()
        })
        .collect()
}

/// The functions of a sweep and which a worker takes next.
///
/// A function waits for each callee of the sweep small enough for its text
/// to read ([`CALLEE_INSTRUCTIONS_MAX`]), except a callee in its own
/// strongly connected component of the direct call graph
/// ([`components`]), so functions that call each other are taken by rank
/// and read each other through the memo. A callee's turn releases its
/// callers once its raw decompile is filed ([`Turn::release`]), and at the
/// latest when its render ends, however it ends. The ready function of
/// the highest [`Rank`] goes first; a worker that finds none ready waits
/// while a turn that may release one runs. The waits follow the condensed
/// graph, which has no cycle, so while a function is left one is ready or
/// running.
#[derive(Debug)]
struct Ready<'a> {
    /// The loaded binary.
    program: &'a Program,
    /// Its analysis.
    analysis: &'a Analysis,
    /// The names in force.
    overlay: &'a Overlay,
    /// The sweep's function entries.
    entries: &'a [u64],
    /// What the workers take and release.
    queue: Mutex<Queue>,
    /// Woken when a turn releases its callers or ends.
    moved: Condvar,
    /// Per position, the positions of the callers waiting for it.
    waiters: Vec<Vec<usize>>,
    /// Per position, the positions of the callees it waits for.
    awaited: Vec<Vec<usize>>,
    /// Per position, its rank.
    ranks: Vec<Rank>,
}

/// A function's rank in the ready list, highest taken first, compared
/// field by field.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Rank {
    /// Bytes on the heaviest chain from the function through the callers
    /// it holds up, its own included: the work its turn stands before.
    work: u64,
    /// The function's entry, the lower first.
    entry: Reverse<u64>,
    /// Its position in the sweep's entries, the lower first.
    at: Reverse<usize>,
}

/// The part of [`Ready`] the workers change.
#[derive(Debug)]
struct Queue {
    /// The ranks of the functions ready and not taken.
    ready: BinaryHeap<Rank>,
    /// Per position, the callees it still waits for.
    waits: Vec<usize>,
    /// Per position, the callers waiting for it whose turns have not
    /// ended: its filed decompile is let go when none is left.
    readers: Vec<usize>,
    /// Turns taken and not ended.
    running: usize,
}

/// One function's turn in a sweep, which a worker took from [`Ready`].
///
/// Dropping it releases the function's callers when nothing did before,
/// and lets go of what its callees filed for it, on return and on unwind
/// alike.
#[derive(Debug)]
pub(super) struct Turn<'a> {
    /// The list it came from.
    ready: &'a Ready<'a>,
    /// Its position in the sweep's entries.
    at: usize,
    /// Whether its callers were released.
    released: Cell<bool>,
}

impl<'a> Ready<'a> {
    /// Returns the list of a sweep's functions, those no callee holds up
    /// ready.
    ///
    /// # Arguments
    ///
    /// * `program` - The loaded binary.
    /// * `analysis` - The functions, their sizes and instruction counts.
    /// * `overlay` - The names in force.
    /// * `entries` - The sweep's function entries.
    fn new(
        program: &'a Program,
        analysis: &'a Analysis,
        overlay: &'a Overlay,
        entries: &'a [u64],
    ) -> Self {
        let calls = calls(analysis, entries);
        let component = components(&calls);
        let function = |i: usize| entries.get(i).and_then(|&e| analysis.function(e));
        let read = |j: usize| {
            entries
                .get(j)
                .is_some_and(|&e| fits(analysis, e, CALLEE_INSTRUCTIONS_MAX))
        };
        let (mut waiters, mut awaited) =
            (vec![Vec::new(); calls.len()], vec![Vec::new(); calls.len()]);
        for (i, callees) in calls.iter().enumerate() {
            for &j in callees {
                if component[j] != component[i] && read(j) {
                    waiters[j].push(i);
                    awaited[i].push(j);
                }
            }
        }
        let mut work = vec![0u64; calls.len()];
        let mut order: Vec<usize> = (0..calls.len()).collect();
        order.sort_unstable_by_key(|&i| Reverse(component[i]));
        for i in order {
            let held = waiters[i].iter().map(|&w| work[w]).max().unwrap_or(0);
            work[i] = function(i).map_or(0, Function::size).saturating_add(held);
        }
        let ranks: Vec<Rank> = entries
            .iter()
            .enumerate()
            .map(|(i, &e)| Rank {
                work: work[i],
                entry: Reverse(e),
                at: Reverse(i),
            })
            .collect();
        let waits: Vec<usize> = awaited.iter().map(Vec::len).collect();
        let ready = ranks
            .iter()
            .filter(|r| waits[r.at.0] == 0)
            .copied()
            .collect();
        Self {
            program,
            analysis,
            overlay,
            entries,
            queue: Mutex::new(Queue {
                ready,
                waits,
                readers: waiters.iter().map(Vec::len).collect(),
                running: 0,
            }),
            moved: Condvar::new(),
            waiters,
            awaited,
            ranks,
        }
    }

    /// Takes the ready function of the highest rank, waiting while none is
    /// ready and a turn that may release one runs.
    ///
    /// # Returns
    ///
    /// The function's turn; `None` once the request's cancel flag is
    /// raised, or when none is ready and none runs.
    fn take(&self) -> Option<Turn<'_>> {
        let mut queue = self.lock();
        loop {
            if crate::cancel::Cancel::raised() {
                return None;
            }
            if let Some(rank) = queue.ready.pop() {
                queue.running += 1;
                return Some(Turn {
                    ready: self,
                    at: rank.at.0,
                    released: Cell::new(false),
                });
            }
            if queue.running == 0 {
                return None;
            }
            queue = self
                .moved
                .wait(queue)
                .unwrap_or_else(PoisonError::into_inner);
        }
    }

    /// Returns the queue, also when a worker panicked holding it: no
    /// change to it leaves it half made.
    fn lock(&self) -> MutexGuard<'_, Queue> {
        self.queue.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// Lets go of the decompiles the functions at `positions` filed for
    /// their callers.
    ///
    /// # Arguments
    ///
    /// * `positions` - Positions in the sweep's entries.
    fn let_go(&self, positions: impl IntoIterator<Item = usize>) {
        let names = self.overlay.fingerprint();
        for j in positions {
            if let Some(&entry) = self.entries.get(j) {
                self.analysis
                    .derived
                    .drop_item::<u64, Option<Decompiled>>(SWEPT, names, entry);
            }
        }
    }
}

impl Turn<'_> {
    /// Returns the function the turn is for and what it is decompiled
    /// under.
    fn subject(&self) -> Subject<'_> {
        let ready = self.ready;
        (
            ready.program,
            ready.analysis,
            ready.overlay,
            ready.entries[self.at],
        )
    }

    /// Returns whether a caller in the sweep waits for this function.
    fn waited_for(&self) -> bool {
        self.ready
            .waiters
            .get(self.at)
            .is_some_and(|w| !w.is_empty())
    }

    /// Releases the callers this function held up, once: each is one
    /// callee nearer to ready, and one no callee holds up any longer is
    /// ready.
    fn release(&self) {
        if self.released.replace(true) {
            return;
        }
        let ready = self.ready;
        let mut guard = ready.lock();
        let queue = &mut *guard;
        for &i in ready.waiters.get(self.at).into_iter().flatten() {
            let Some(left) = queue.waits.get_mut(i) else {
                continue;
            };
            *left = left.saturating_sub(1);
            if *left == 0
                && let Some(&rank) = ready.ranks.get(i)
            {
                queue.ready.push(rank);
            }
        }
        drop(guard);
        ready.moved.notify_all();
    }
}

impl Drop for Turn<'_> {
    /// Ends the turn: releases its callers when nothing did before, and
    /// lets go of each callee's filed decompile no other caller still
    /// reads.
    fn drop(&mut self) {
        self.release();
        let ready = self.ready;
        let mut done = Vec::new();
        let mut queue = ready.lock();
        queue.running = queue.running.saturating_sub(1);
        for &j in ready.awaited.get(self.at).into_iter().flatten() {
            if let Some(left) = queue.readers.get_mut(j) {
                *left = left.saturating_sub(1);
                if *left == 0 {
                    done.push(j);
                }
            }
        }
        drop(queue);
        ready.moved.notify_all();
        ready.let_go(done);
    }
}

/// Returns a sweep's raw decompile of one function, filing it for the
/// callers in the sweep that wait for it, then releasing them.
///
/// A caller's text reads its callees' own texts: their parameter types
/// and, for a small one, its definition in the caller's unit. What it
/// reads is built when it reads it, from the decompile filed here
/// ([`callee_decompile`]): the same bytes the memoized decompile would
/// give, since the text does not depend on what `kept` keeps beside it.
/// Only the text and what the code shows are filed, which is all a
/// caller reads, under what the decompile read of the overlay, as a build
/// through the memo would be. A decompile cut by the request's cancel
/// flag files nothing. The callers read nothing else of the function, so
/// they are released before its render goes on.
///
/// # Arguments
///
/// * `turn` - The function's turn in the sweep.
/// * `kept` - What the render keeps beside the text ([`Kept`]).
///
/// # Returns
///
/// The decompilation, or `None` as for [`decompile_with`].
pub(super) fn raw(turn: &Turn<'_>, kept: Kept) -> Option<Decompiled> {
    let (program, analysis, overlay, entry) = turn.subject();
    let (d, read) =
        reads::recording(|| decompile_with(program, analysis, overlay, entry, true, &[], kept));
    reads::absorb(&read);
    if let Some(d) = &d
        && turn.waited_for()
        && !crate::cancel::Cancel::seen()
    {
        let filed = || {
            reads::absorb(&read);
            Some(Decompiled {
                text: d.text.clone(),
                shown: d.shown.clone(),
                ..Decompiled::default()
            })
        };
        let weigh = |d: &Option<Decompiled>| d.as_ref().map_or(0, Decompiled::bytes);
        analysis
            .derived
            .get_or_build_item(SWEPT, overlay.fingerprint(), entry, filed, weigh);
    }
    turn.release();
    d
}

#[cfg(test)]
mod tests {
    use super::{Turn, render_all};
    use crate::analysis::{Analysis, Overlay};
    use crate::program::Program;
    use std::num::NonZeroUsize;
    use std::sync::{Mutex, PoisonError};

    /// Returns the image of `links` functions `0x10` bytes apart from
    /// `0x1000`, each calling the next (`call next; ret`), the last a bare
    /// `ret`, and their entries, the first caller first.
    ///
    /// # Arguments
    ///
    /// * `links` - How many functions, at most 256.
    fn chain(links: usize) -> (Program, Analysis, Vec<u64>) {
        let mut code = Vec::new();
        for i in 0..links {
            code.resize(0x10 * i, 0xcc);
            if i + 1 < links {
                code.extend_from_slice(&[0xe8, 0x0b, 0x00, 0x00, 0x00]); // ASM: call next
            }
            code.push(0xc3); // ASM: ret
        }
        let p = Program::raw_x64(&code);
        let a = Analysis::compute(&p);
        let entries = (0..links).map(|i| 0x1000 + 0x10 * crate::num::from_usize(i));
        (p, a, entries.collect())
    }

    /// Renders an entry as itself, except the chain's callee at `0x1010`,
    /// whose render panics.
    ///
    /// # Arguments
    ///
    /// * `entry` - The function's entry.
    ///
    /// # Panics
    ///
    /// For the callee.
    fn callee_panics(
        _: &Program,
        _: &Analysis,
        _: &Overlay,
        entry: u64,
        _: &Turn<'_>,
    ) -> Option<u64> {
        assert_ne!(entry, 0x1010, "the callee does not render");
        Some(entry)
    }

    /// A callee whose render panics still releases its caller, which
    /// renders.
    ///
    /// # Panics
    ///
    /// When the caller lacks its text or the callee has one.
    #[test]
    fn a_callee_that_panics_leaves_its_caller_rendered() {
        let (p, a, entries) = chain(2);
        let one = crate::progress::Workers(NonZeroUsize::MIN);
        let got = one.within(|| render_all(&p, &a, &Overlay::default(), &entries, callee_panics));
        assert_eq!(got, vec![Some(0x1000), None]);
    }

    /// The entry of [`ranked`]'s small callee `H`.
    const H: u64 = 0x1060;

    /// The entry of [`ranked`]'s large caller `X`.
    const X: u64 = 0x1020;

    /// The entry of [`ranked`]'s mid-sized function `Y`, which no function
    /// of the sweep calls.
    const Y: u64 = 0x1080;

    /// Returns the image of a large `X` calling a small `H`, and a `Y`
    /// between them in size that no function of the sweep calls, each
    /// reached from the entry at `0x1000`, and their entries.
    ///
    /// `X` is `call H` and 16 no-ops (22 bytes), `H` a bare `ret`, `Y` 8
    /// no-ops (9 bytes).
    fn ranked() -> (Program, Analysis, Vec<u64>) {
        let mut code = vec![
            0xe8, 0x1b, 0x00, 0x00, 0x00, // ASM: call 0x1020
            0xe8, 0x76, 0x00, 0x00, 0x00, // ASM: call 0x1080
            0xc3, // ASM: ret
        ];
        code.resize(0x20, 0xcc);
        code.extend_from_slice(&[0xe8, 0x3b, 0x00, 0x00, 0x00]); // ASM: call 0x1060
        code.resize(0x35, 0x90); // ASM: nop
        code.push(0xc3); // ASM: ret
        code.resize(0x60, 0xcc);
        code.push(0xc3); // ASM: ret
        code.resize(0x80, 0xcc);
        code.resize(0x88, 0x90); // ASM: nop
        code.push(0xc3); // ASM: ret
        let p = Program::raw_x64(&code);
        let a = Analysis::compute(&p);
        (p, a, vec![X, Y, H])
    }

    /// The entries [`taken_in_order`] rendered, in the order rendered.
    static TAKEN: Mutex<Vec<u64>> = Mutex::new(Vec::new());

    /// Renders an entry as itself, noting it in [`TAKEN`].
    ///
    /// # Arguments
    ///
    /// * `entry` - The function's entry.
    fn taken_in_order(
        _: &Program,
        _: &Analysis,
        _: &Overlay,
        entry: u64,
        _: &Turn<'_>,
    ) -> Option<u64> {
        TAKEN
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .push(entry);
        Some(entry)
    }

    /// A small callee goes before a larger function no one calls when the
    /// callee holds up a caller larger still: the rank is the chain a
    /// function holds up, not its own size, which took `Y` first.
    ///
    /// # Panics
    ///
    /// When the sweep took the functions in another order.
    #[test]
    fn a_callee_holding_up_a_large_caller_goes_first() {
        let (p, a, entries) = ranked();
        let one = crate::progress::Workers(NonZeroUsize::MIN);
        let got = one.within(|| render_all(&p, &a, &Overlay::default(), &entries, taken_in_order));
        assert_eq!(got, vec![Some(X), Some(Y), Some(H)]);
        let taken = TAKEN.lock().unwrap_or_else(PoisonError::into_inner);
        assert_eq!(*taken, vec![H, X, Y]);
    }

    /// The entries [`taken_till_h_panics`] rendered, in the order rendered.
    static TAKEN_PAST_A_PANIC: Mutex<Vec<u64>> = Mutex::new(Vec::new());

    /// Renders an entry as itself, noting it in [`TAKEN_PAST_A_PANIC`],
    /// except `H`, whose render panics once noted.
    ///
    /// # Arguments
    ///
    /// * `entry` - The function's entry.
    ///
    /// # Panics
    ///
    /// For `H`.
    fn taken_till_h_panics(
        _: &Program,
        _: &Analysis,
        _: &Overlay,
        entry: u64,
        _: &Turn<'_>,
    ) -> Option<u64> {
        TAKEN_PAST_A_PANIC
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .push(entry);
        assert_ne!(entry, H, "the callee does not render");
        Some(entry)
    }

    /// A callee whose render panics releases its caller as it unwinds, so
    /// the caller still goes before `Y`, as it would have.
    ///
    /// # Panics
    ///
    /// When the sweep took the functions in another order.
    #[test]
    fn a_panicking_callee_releases_its_caller_at_once() {
        let (p, a, entries) = ranked();
        let one = crate::progress::Workers(NonZeroUsize::MIN);
        let render = taken_till_h_panics;
        let got = one.within(|| render_all(&p, &a, &Overlay::default(), &entries, render));
        assert_eq!(got, vec![Some(X), Some(Y), None]);
        let taken = TAKEN_PAST_A_PANIC
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        assert_eq!(*taken, vec![H, X, Y]);
    }
}
