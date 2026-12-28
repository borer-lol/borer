//! How a sweep renders many functions across the cores, and how a caller
//! reads a callee's own decompile instead of decompiling it again.

use std::cell::Cell;
use std::cmp::Reverse;
use std::collections::{BTreeSet, BinaryHeap};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError, Weak};

use super::unit::{BODY_INSTRUCTIONS_MAX, read_by_callers};
use super::{
    Begun, CALLEE_INSTRUCTIONS_MAX, Decompiled, Kept, Shown, Subject, Traced, decompile_with, fits,
    polish_at, stack,
};
use crate::analysis::reads::{self, Reads};
use crate::analysis::{Analysis, Function, ItemKind, Overlay, components, decompiled_cached};
use crate::num;
use crate::program::Program;
use crate::timing::{Step, timed};

/// The memo kind a swept callee's filing is kept under, by entry ([`raw`]).
const FILINGS: ItemKind<u64, Filed> = ItemKind::new("swept_text");

/// Bytes the decompile of a large function is taken to hold for each of its
/// instructions.
///
/// Indexing shell32 with sixteen workers peaked about 380 MiB above the
/// loaded analysis. Its sixteen largest functions, 124,747 instructions,
/// make that 3.2 KB each if all ran then.
const INSTRUCTION_BYTES: usize = 3 << 10;

/// Bytes the large functions running at once are charged ([`charge`]) before the
/// next one is held back.
///
/// An index of shell32 holds about 170 MiB as its sweep starts and 340 MiB
/// as it ends, with every text and posting list. This keeps the sweep's
/// start below its end, with some 40 MiB left for the small functions and
/// the memo; a lower budget would not lower the peak.
const IN_FLIGHT_BYTES: usize = 128 << 20;

/// Most bytes one function is charged, so that four of any size run side
/// by side: a file of huge functions would else be read one at a time.
const TURN_BYTES_MAX: usize = IN_FLIGHT_BYTES / 4;

/// How many times longer an instruction of a large function takes than one of the
/// rest.
///
/// The largest function of notepad took 135 microseconds for each of its 11,304,
/// the load of the file counted in, and an index of shell32 43 for each of its 1.5
/// million. A lower value may
/// start a large function so late that the sweep ends with it, a higher one gives
/// up the budget sooner.
const LARGE_COST: usize = 3;

/// The share of the time left, as a fraction, in which the budget must be able to
/// finish the large functions no worker took.
///
/// What it cannot finish runs beside a nearly whole index as the sweep ends. In a
/// model of the sweep over random files the peak was up to 30 percent above that of
/// no budget at the whole time. At two thirds it was at most 5 percent above on up
/// to 16 workers, and up to 25 percent on 64.
const BACKLOG_SHARE: (u64, u64) = (2, 3);

/// What a swept callee files for its callers: all a caller's text reads.
///
/// Sweeps on one analysis under one overlay share a callee's filing, so it
/// counts the sweeps holding it and goes when the last lets go. A sweep
/// that takes it up as another lets go of the last hold finds it gone,
/// which costs its callers a decompile through the memo, never a text.
#[derive(Debug)]
struct Filed {
    /// The pointer to a named type its own text gives each parameter
    /// ([`Begun::pointer_types`]).
    types: Vec<Option<String>>,
    /// Its own text, for a callee small enough for a unit to define
    /// ([`BODY_INSTRUCTIONS_MAX`]): the only other thing a caller reads.
    body: Option<Mutex<Arc<Body>>>,
    /// Sweeps holding it.
    holders: AtomicUsize,
}

/// The text of a callee small enough to define, as its sweep holds it.
///
/// Which of the two a caller finds depends on how far the callee's turn
/// is. Both give the caller the same text and the same reads of the
/// overlay: it runs on the raw text the polish the callee's turn runs.
#[derive(Debug)]
enum Body {
    /// Its raw decompile's text, and what its code shows that the text alone
    /// does not say.
    Raw(String, Shown),
    /// The text after its whole polish.
    ///
    /// The memo carries a filing over an edit that misses what the raw
    /// decompile read. The polish read more, so its text is good only under
    /// the names it ran under.
    Polished {
        /// [`Overlay::fingerprint`] of the names it ran under.
        names: u64,
        /// The text.
        text: String,
        /// What the polish read of the overlay.
        read: Arc<Reads>,
    },
}

impl Body {
    /// The bytes the text and what is kept beside it hold.
    fn bytes(&self) -> usize {
        size_of::<Self>()
            + match self {
                Self::Raw(text, shown) => {
                    let seen = shown.seen.iter();
                    text.capacity()
                        + size_of::<usize>() * shown.wide.len()
                        + seen
                            .map(|name| size_of::<String>() + name.capacity())
                            .sum::<usize>()
                }
                Self::Polished { text, read, .. } => {
                    text.capacity() + size_of::<Reads>() + read.bytes()
                }
            }
    }
}

/// Renders many functions with `render` across the cores, the results in
/// the order of `entries`.
///
/// The workers take the functions from one ready list ([`Ready`]), callees
/// before their callers and otherwise by the longest chain of callers a
/// function holds up. A caller's text reads its callees' own texts. A
/// callee of the sweep that a caller waits for (one in a lower strongly
/// connected component, within the size cap) and whose text a caller
/// reads files its raw decompile for its callers ([`raw`]), so it is
/// decompiled once unless the filing goes first: the memo's budget may
/// let go of it, or one sweep giving up its last hold as another files the
/// same callee may drop it ([`Filed`]), which costs that sweep's callers a
/// decompile through the memo. A
/// callee in the caller's own component, one outside the sweep, and a
/// function the caller's unit reads that it does not call directly are
/// read through the memo instead ([`polished_callee`]). A binary's few largest
/// functions take seconds each where the rest take milliseconds, so a
/// sweep lasts as long as its largest function from the moment a worker
/// starts it, and the small callees it waits for go first. A worker that
/// finds no function ready starts one whose callees are all taken: its
/// raw decompile overlaps theirs, and it waits for them before it reads
/// them. The large functions running at once share a budget of bytes
/// ([`IN_FLIGHT_BYTES`]), and small ones run beside them, as long as holding a
/// large one back costs the sweep no time.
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
/// callers is the exception: the sweep lets go of it once they are done,
/// unless another sweep still holds it ([`Filed`]).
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
    let ready = Ready::new(program, analysis, overlay, entries, workers);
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
    let held = ready.take_filed(&mut ready.lock(), 0..entries.len());
    ready.give_up(held);
    let mut out: Vec<Option<T>> = vec![None; entries.len()];
    for (i, text) in stripes.into_iter().flatten() {
        if let Some(slot) = out.get_mut(i) {
            *slot = text;
        }
    }
    out
}

/// Returns a callee's text after its whole polish, its fields not named.
///
/// It is the text the callee's own turn polished under these names when a
/// sweep holds that ([`polished_for_callers`]). Else it is polished here to
/// the same bytes, from the raw text a sweep filed ([`raw`]) or from the
/// memoized decompile ([`decompiled_cached`]).
///
/// # Arguments
///
/// * `callee` - The callee and what it is decompiled under.
///
/// # Returns
///
/// The text, or `None` when the callee does not decompile.
pub(super) fn polished_callee(callee: Subject<'_>) -> Option<String> {
    let (program, analysis, overlay, entry) = callee;
    let polished = |text: &str, shown: &Shown| {
        let text = Traced::new(text.to_owned(), None);
        let skip = overlay.passes;
        polish_at(text, skip, program, analysis, overlay, entry, shown).into_text()
    };
    let names = overlay.fingerprint();
    let held = FILINGS
        .peek(&analysis.derived, names, entry)
        .and_then(|filed| Some(Arc::clone(&lock(filed.body.as_ref()?))));
    match held.as_deref() {
        Some(Body::Polished {
            names: under,
            text,
            read,
        }) if *under == names => {
            reads::absorb(read);
            Some(text.clone())
        }
        Some(Body::Raw(text, shown)) => Some(polished(text, shown)),
        Some(Body::Polished { .. }) | None => {
            let d = decompiled_cached(program, analysis, overlay, names, entry);
            d.as_ref().as_ref().map(|d| polished(&d.text, &d.shown))
        }
    }
}

/// Polishes a swept function's text in its own turn, and puts it in the
/// place of the raw text a sweep holds of it for its callers.
///
/// Only a callee small enough to define has its text held, and one whose
/// callers are done has no filing left. A polish the request's cancel flag
/// cut is not filed.
///
/// # Arguments
///
/// * `subject` - The function and what it is decompiled under.
/// * `polish` - Polishes its raw text, its fields not named.
///
/// # Returns
///
/// What `polish` returns.
pub(super) fn polished_for_callers(
    subject: Subject<'_>,
    polish: impl FnOnce() -> Traced,
) -> Traced {
    let (_, analysis, overlay, entry) = subject;
    if !fits(analysis, entry, BODY_INSTRUCTIONS_MAX) {
        return polish();
    }
    let (text, read) = reads::recording(polish);
    reads::absorb(&read);
    let names = overlay.fingerprint();
    if !crate::cancel::Cancel::seen()
        && let Some(filed) = FILINGS.peek(&analysis.derived, names, entry)
        && let Some(body) = &filed.body
    {
        let polished = Arc::new(Body::Polished {
            names,
            text: (*text).to_owned(),
            read,
        });
        let to = polished.bytes();
        let from = std::mem::replace(&mut *lock(body), polished).bytes();
        FILINGS.recharge(&analysis.derived, names, entry, &filed, (from, to));
    }
    text
}

/// Returns what a lock guards, also when a worker panicked holding it: no
/// change made under one here leaves it half made.
///
/// # Arguments
///
/// * `held` - The lock.
fn lock<T>(held: &Mutex<T>) -> MutexGuard<'_, T> {
    held.lock().unwrap_or_else(PoisonError::into_inner)
}

/// Returns the parameter types a sweep filed for a callee's callers.
///
/// # Arguments
///
/// * `callee` - The callee and what it is decompiled under.
///
/// # Returns
///
/// Per parameter, its type when that is a pointer to a named type; `None`
/// when no sweep holds a filing of the callee.
pub(super) fn filed_types(callee: Subject<'_>) -> Option<Vec<Option<String>>> {
    let (_, analysis, overlay, entry) = callee;
    let filed = FILINGS.peek(&analysis.derived, overlay.fingerprint(), entry)?;
    Some(filed.types.clone())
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
/// ([`components()`]), so functions that call each other are taken by rank
/// and read each other through the memo. Whether a caller reads the
/// callee at all ([`read_by_callers`]) depends, for a callee too large to
/// define, on the callee's ABI facts, which come from its shape memo;
/// building every callee's shape here would lift them one after another
/// before any worker starts, so the callee's turn asks once its own
/// decompile has built it. A callee within the definition cap is read
/// without asking for its facts. A callee no caller reads files nothing,
/// and its callers wait only as long as its decompile. A callee's turn
/// releases its callers once its raw decompile is filed and its own
/// callees released it ([`raw`]), and at the latest when its render ends,
/// however it ends.
///
/// The ready function of the highest [`Rank`] goes first. When none is
/// ready, the started one of the highest rank does: one whose every callee
/// is taken but not every callee released. Its raw decompile runs beside
/// theirs, and then it waits for them ([`Turn::wait`]) before its text
/// reads them; reading earlier would decompile them a second time. A
/// function is started only once its callees are all taken, so a turn
/// waits only on running turns, and those wait only on their own callees,
/// lower in the condensed call graph, which has no cycle: the lowest runs
/// on, and every wait ends. The same order makes the minimal function not
/// taken ready or started, so no worker leaves while one is left.
///
/// A large function ([`charge`]) waits for room in the budget, set aside
/// while the workers take small ones. Those set aside go strictly by rank,
/// so none is passed over for a smaller one that fits. No caller waits for a
/// large function, so among them the rank is the size.
///
/// The budget only orders the work and never idles a worker. One set aside goes
/// without room once the rest of the sweep, spread over the workers, takes no
/// longer than it does ([`Queue::urgent`]), once the budget would not finish all
/// large ones in time ([`Queue::behind`]), and when no small function is left.
/// A file of little but large functions so holds as many at once as it has
/// workers.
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
    /// [`Overlay::fingerprint`] of `overlay`, which filings are read under.
    names: u64,
    /// What the workers take and release.
    queue: Mutex<Queue>,
    /// Woken when a turn releases its callers.
    releases: Condvar,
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
    /// How many instructions it has; its position decides first.
    instructions: usize,
}

/// The part of [`Ready`] the workers change.
#[derive(Debug)]
struct Queue {
    /// The ranks of the functions no callee holds up, maybe taken.
    ready: BinaryHeap<Rank>,
    /// The ranks of the functions whose every callee is taken, maybe
    /// ready or taken since.
    started: BinaryHeap<Rank>,
    /// The large functions set aside until they fit, none of them taken: a
    /// set, as one started comes again once it is ready.
    large: BTreeSet<Rank>,
    /// Bytes the running turns are charged.
    in_flight: usize,
    /// Instructions of the functions no worker took.
    left: usize,
    /// The large ones among them.
    backlog: Backlog,
    /// How many workers take functions.
    workers: usize,
    /// Per position, the callees that have not released it.
    waits: Vec<usize>,
    /// Per position, the callees it waits for that no worker took.
    untaken: Vec<usize>,
    /// Per position, the callers whose turns have not ended reading its filing.
    readers: Vec<usize>,
    /// Per position, whether a worker took it.
    taken: Vec<bool>,
    /// Per position, what it filed for its callers and has not let go of;
    /// the memo's budget may let go of it first.
    filed: Vec<Option<Weak<Filed>>>,
}

/// The large functions no worker took, ready or not.
#[derive(Debug, Default)]
struct Backlog {
    /// Their instructions.
    instructions: u64,
    /// The sum of each one's instructions times its [`charge`]: how much of the
    /// budget they take, for how long.
    held: u64,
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
    /// Bytes it is charged until it ends.
    charge: usize,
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
    /// * `workers` - How many workers take them.
    fn new(
        program: &'a Program,
        analysis: &'a Analysis,
        overlay: &'a Overlay,
        entries: &'a [u64],
        workers: usize,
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
                instructions: function(i).map_or(0, |f| f.instr_count),
            })
            .collect();
        let waits: Vec<usize> = awaited.iter().map(Vec::len).collect();
        let mut backlog = Backlog::default();
        for rank in &ranks {
            let (instructions, held) = Backlog::share(rank.instructions);
            backlog.instructions = backlog.instructions.saturating_add(instructions);
            backlog.held = backlog.held.saturating_add(held);
        }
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
            names: overlay.fingerprint(),
            queue: Mutex::new(Queue {
                ready,
                started: BinaryHeap::new(),
                large: BTreeSet::new(),
                in_flight: 0,
                left: ranks
                    .iter()
                    .fold(0, |sum, rank| sum.saturating_add(rank.instructions)),
                backlog,
                workers,
                untaken: waits.clone(),
                waits,
                readers: waiters.iter().map(Vec::len).collect(),
                taken: vec![false; entries.len()],
                filed: vec![None; entries.len()],
            }),
            releases: Condvar::new(),
            waiters,
            awaited,
            ranks,
        }
    }

    /// Takes the function the queue admits ([`Queue::admit`]); a caller whose
    /// last untaken callee this is becomes started.
    ///
    /// # Returns
    ///
    /// The function's turn; `None` once the request's cancel flag is
    /// raised, or when every function was taken.
    fn take(&self) -> Option<Turn<'_>> {
        let mut guard = self.lock();
        if crate::cancel::Cancel::raised() {
            return None;
        }
        let queue = &mut *guard;
        let rank = queue.admit()?;
        let (at, charge) = (rank.at.0, charge(rank.instructions));
        queue.taken[at] = true;
        queue.in_flight = queue.in_flight.saturating_add(charge);
        queue.left = queue.left.saturating_sub(rank.instructions);
        let (instructions, held) = Backlog::share(rank.instructions);
        queue.backlog.instructions = queue.backlog.instructions.saturating_sub(instructions);
        queue.backlog.held = queue.backlog.held.saturating_sub(held);
        for &i in self.waiters.get(at).into_iter().flatten() {
            let Some(left) = queue.untaken.get_mut(i) else {
                continue;
            };
            *left = left.saturating_sub(1);
            if *left == 0
                && queue.waits.get(i).is_some_and(|&w| w > 0)
                && let Some(&rank) = self.ranks.get(i)
            {
                queue.started.push(rank);
            }
        }
        Some(Turn {
            ready: self,
            at,
            charge,
            released: Cell::new(false),
        })
    }

    /// Returns the queue ([`lock`]).
    fn lock(&self) -> MutexGuard<'_, Queue> {
        lock(&self.queue)
    }

    /// Takes the holds of the functions at `positions` that filed.
    ///
    /// # Arguments
    ///
    /// * `queue` - The queue, locked.
    /// * `positions` - Positions in the sweep's entries.
    ///
    /// # Returns
    ///
    /// Each hold with the entry its filing is kept under.
    fn take_filed(
        &self,
        queue: &mut Queue,
        positions: impl IntoIterator<Item = usize>,
    ) -> Vec<(u64, Weak<Filed>)> {
        positions
            .into_iter()
            .filter_map(|j| Some((*self.entries.get(j)?, queue.filed.get_mut(j)?.take()?)))
            .collect()
    }

    /// Gives up holds on filings, the queue unlocked.
    ///
    /// The last holder of a filing lets it go from the memo; one the
    /// memo's budget let go of first needs nothing.
    ///
    /// # Arguments
    ///
    /// * `held` - Each hold with the entry its filing is kept under.
    fn give_up(&self, held: impl IntoIterator<Item = (u64, Weak<Filed>)>) {
        for (entry, filing) in held {
            let Some(filing) = filing.upgrade() else {
                continue;
            };
            if filing.holders.fetch_sub(1, Ordering::AcqRel) == 1 {
                FILINGS.let_go(&self.analysis.derived, self.names, entry, &filing);
            }
        }
    }
}

impl Queue {
    /// Picks the function a worker takes next, in the order [`Ready`] gives.
    ///
    /// # Returns
    ///
    /// Its rank; `None` when none is left.
    fn admit(&mut self) -> Option<Rank> {
        let room = IN_FLIGHT_BYTES.saturating_sub(self.in_flight);
        let held = |rank: &Rank| charge(rank.instructions) > room;
        while self
            .large
            .last()
            .is_none_or(|rank| held(rank) && !self.urgent(rank) && !self.behind())
        {
            let Some(next) = untaken(&mut self.ready, &self.taken)
                .or_else(|| untaken(&mut self.started, &self.taken))
            else {
                break;
            };
            if charge(next.instructions) == 0 {
                return Some(next);
            }
            self.large.insert(next);
        }
        self.large.pop_last()
    }

    /// Tells whether the sweep would end later if a large function waited longer.
    ///
    /// # Arguments
    ///
    /// * `rank` - The function's rank.
    ///
    /// # Returns
    ///
    /// Whether it takes as long alone ([`LARGE_COST`]) as all functions no worker
    /// took do spread over the workers.
    fn urgent(&self, rank: &Rank) -> bool {
        let alone = rank.instructions.saturating_mul(LARGE_COST);
        alone.saturating_mul(self.workers) >= self.left
    }

    /// Tells whether the budget is too small to finish the large functions no worker
    /// took within [`BACKLOG_SHARE`] of the time left.
    ///
    /// One let go without room then overlaps the others early, while the index is
    /// small, and not at the end beside all of it.
    fn behind(&self) -> bool {
        let (part, whole) = BACKLOG_SHARE;
        let cost = num::from_usize(LARGE_COST);
        let needed = self
            .backlog
            .held
            .saturating_mul(cost)
            .saturating_mul(num::from_usize(self.workers))
            .saturating_mul(whole);
        let work = self
            .backlog
            .instructions
            .saturating_mul(cost - 1)
            .saturating_add(num::from_usize(self.left));
        let given = work
            .saturating_mul(num::from_usize(IN_FLIGHT_BYTES))
            .saturating_mul(part);
        needed >= given
    }
}

impl Backlog {
    /// Returns what a function adds to the two sums, nothing for a small one.
    ///
    /// # Arguments
    ///
    /// * `instructions` - How many instructions the function has.
    fn share(instructions: usize) -> (u64, u64) {
        match num::from_usize(charge(instructions)) {
            0 => (0, 0),
            bytes => {
                let instructions = num::from_usize(instructions);
                (instructions, instructions.saturating_mul(bytes))
            }
        }
    }
}

/// Returns the bytes a function's turn is charged against
/// [`IN_FLIGHT_BYTES`].
///
/// A function small enough for a caller to wait for
/// ([`CALLEE_INSTRUCTIONS_MAX`]) is charged nothing, so no budget holds up a
/// callee, and none more than [`TURN_BYTES_MAX`].
///
/// # Arguments
///
/// * `instructions` - How many instructions the function has.
fn charge(instructions: usize) -> usize {
    if instructions <= CALLEE_INSTRUCTIONS_MAX {
        return 0;
    }
    instructions
        .saturating_mul(INSTRUCTION_BYTES)
        .min(TURN_BYTES_MAX)
}

/// Pops the highest rank of a heap whose function no worker took.
///
/// # Arguments
///
/// * `heap` - The ranks; those of functions taken are dropped on the way.
/// * `taken` - Per position, whether a worker took it.
///
/// # Returns
///
/// The rank, or `None` when every function in the heap was taken.
fn untaken(heap: &mut BinaryHeap<Rank>, taken: &[bool]) -> Option<Rank> {
    std::iter::from_fn(|| heap.pop()).find(|r| !taken.get(r.at.0).copied().unwrap_or(true))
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

    /// Holds what this function filed for its callers until they are done.
    ///
    /// A hold the function took before is given up. No render in the
    /// engine files twice in one turn, so this guards a latent leak: a
    /// render that called [`raw`] twice would otherwise hold its filing
    /// past the sweep.
    ///
    /// # Arguments
    ///
    /// * `filing` - The filing, maybe one another sweep holds too.
    fn file(&self, filing: &Arc<Filed>) {
        let ready = self.ready;
        let before = {
            let mut queue = ready.lock();
            let Some(slot) = queue.filed.get_mut(self.at) else {
                return;
            };
            filing.holders.fetch_add(1, Ordering::AcqRel);
            slot.replace(Arc::downgrade(filing))
        };
        ready.give_up(before.map(|held| (ready.entries[self.at], held)));
    }

    /// Returns whether a caller in the sweep waits for this function.
    fn waited_for(&self) -> bool {
        self.ready
            .waiters
            .get(self.at)
            .is_some_and(|w| !w.is_empty())
    }

    /// Waits until every callee this function waits for released it.
    ///
    /// Each is taken already ([`Ready`]), so the wait ends.
    fn wait(&self) {
        let ready = self.ready;
        let mut queue = ready.lock();
        while queue.waits.get(self.at).is_some_and(|&w| w > 0) {
            queue = ready
                .releases
                .wait(queue)
                .unwrap_or_else(PoisonError::into_inner);
        }
    }

    /// Releases the callers this function held up, once: each is one
    /// callee nearer to ready, and one no callee holds up any longer and
    /// no worker took is ready.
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
                && !queue.taken.get(i).copied().unwrap_or(true)
                && let Some(&rank) = ready.ranks.get(i)
            {
                queue.ready.push(rank);
            }
        }
        drop(guard);
        ready.releases.notify_all();
    }
}

impl Drop for Turn<'_> {
    /// Ends the turn: releases its callers when nothing did before, gives
    /// its bytes back, and lets go of each callee's filed decompile no
    /// other caller still reads.
    fn drop(&mut self) {
        self.release();
        let ready = self.ready;
        let held = {
            let mut queue = ready.lock();
            queue.in_flight = queue.in_flight.saturating_sub(self.charge);
            let mut done = Vec::new();
            for &j in ready.awaited.get(self.at).into_iter().flatten() {
                if let Some(left) = queue.readers.get_mut(j) {
                    *left = left.saturating_sub(1);
                    if *left == 0 {
                        done.push(j);
                    }
                }
            }
            ready.take_filed(&mut queue, done)
        };
        ready.give_up(held);
    }
}

/// Returns a sweep's raw decompile of one function, filing it for the
/// callers in the sweep that wait for it, waiting for its own callees,
/// then releasing its callers.
///
/// A caller's text reads its callees' own texts: their parameter types
/// and, for a small one, its definition in the caller's unit. What it
/// reads comes from what is filed here ([`filed_types`], [`polished_callee`]):
/// the same bytes the memoized decompile would give, since the text does
/// not depend on what `kept` keeps beside it. The types are read off the
/// text polished up to them ([`Begun`]), which the function's own render
/// goes on from. All is filed under what the decompile read of the overlay,
/// as a build through the memo would be: the passes up to the types read
/// nothing more of it. A decompile cut by the request's cancel
/// flag files nothing, nor one no caller's text reads
/// ([`read_by_callers`]). A function started before its callees released it
/// ([`Ready`]) waits for them here, after its decompile and before its
/// render reads them; a caller's text reads its callees' callees through
/// their definitions, so its callers are released only after that wait.
/// They read nothing else of the function, so they are released before
/// its render goes on. The render then polishes the text, and a caller that
/// comes to define the callee after that takes the polished one
/// ([`polished_for_callers`]).
///
/// # Arguments
///
/// * `turn` - The function's turn in the sweep.
/// * `kept` - What the render keeps beside the text ([`Kept`]).
///
/// # Returns
///
/// The decompilation, and its text polished up to the parameter types when
/// it was filed; `None` as for [`decompile_with`].
pub(super) fn raw(turn: &Turn<'_>, kept: Kept) -> Option<(Decompiled, Option<Begun>)> {
    let subject = turn.subject();
    let (program, analysis, overlay, entry) = subject;
    let decompile = || decompile_with(program, analysis, overlay, entry, true, &[], kept);
    let mut begun = None;
    let d = if turn.waited_for() {
        let (d, read) = reads::recording(decompile);
        reads::absorb(&read);
        if let Some(d) = &d
            && !crate::cancel::Cancel::seen()
            && read_by_callers(subject)
        {
            let own = timed(Step::Polish, || Begun::new(d.traced(), subject, &d.shown));
            let make = || {
                reads::absorb(&read);
                Filed {
                    types: own.pointer_types(),
                    body: fits(analysis, entry, BODY_INSTRUCTIONS_MAX)
                        .then(|| Mutex::new(Arc::new(Body::Raw(d.text.clone(), d.shown.clone())))),
                    holders: AtomicUsize::new(0),
                }
            };
            let weigh = |filed: &Filed| {
                let types = filed.types.iter().flatten().map(String::capacity);
                filed.types.capacity() * size_of::<Option<String>>()
                    + types.sum::<usize>()
                    + filed.body.as_ref().map_or(0, |body| lock(body).bytes())
            };
            let filing =
                FILINGS.get_or_build(&analysis.derived, turn.ready.names, entry, make, weigh);
            turn.file(&filing);
            begun = Some(own);
        }
        d
    } else {
        decompile()
    };
    turn.wait();
    turn.release();
    d.map(|d| (d, begun))
}

#[cfg(test)]
mod tests {
    use super::super::finish::POLISHES;
    use super::super::{finished_swept, finished_traced};
    use super::{
        FILINGS, IN_FLIGHT_BYTES, INSTRUCTION_BYTES, Kept, Ready, Traced, Turn, polished_callee,
        raw, render_all,
    };
    use crate::analysis::{Analysis, Overlay};
    use crate::program::Program;
    use std::num::NonZeroUsize;
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
    use std::sync::mpsc::RecvTimeoutError;
    use std::sync::{Mutex, PoisonError};
    use std::time::Duration;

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

    /// Decompiles a function in its turn, rendering it as its entry.
    ///
    /// # Arguments
    ///
    /// * `entry` - The function's entry.
    /// * `turn` - Its turn.
    fn raw_only(
        _: &Program,
        _: &Analysis,
        _: &Overlay,
        entry: u64,
        turn: &Turn<'_>,
    ) -> Option<u64> {
        raw(turn, Kept::NOTHING)?;
        Some(entry)
    }

    /// Decompiles a function of [`chain`]`(2)` and renders it as its entry.
    ///
    /// The callee then sweeps itself alone, which files nothing, and then
    /// the whole chain, which files the callee again; the caller reads the
    /// callee as a caller's text does.
    ///
    /// # Arguments
    ///
    /// * `program` - The image.
    /// * `analysis` - Its analysis.
    /// * `overlay` - The names in force.
    /// * `entry` - The function's entry.
    /// * `turn` - Its turn.
    fn sweeps_the_callee_again(
        program: &Program,
        analysis: &Analysis,
        overlay: &Overlay,
        entry: u64,
        turn: &Turn<'_>,
    ) -> Option<u64> {
        raw(turn, Kept::NOTHING)?;
        if entry == 0x1010 {
            for inner in [&[0x1010][..], &[0x1000, 0x1010]] {
                render_all(program, analysis, overlay, inner, raw_only);
            }
        } else {
            polished_callee((program, analysis, overlay, 0x1010))?;
        }
        Some(entry)
    }

    /// Checks a sweep inside a render keeps a filing the outer sweep holds.
    ///
    /// Neither the inner sweep that files nothing nor the one that files
    /// the same callee lets go of the outer sweep's filing, so the outer
    /// caller reads it and decompiles the callee no second time.
    ///
    /// # Panics
    ///
    /// When a function lacks its text or the callee was decompiled again.
    #[test]
    fn a_sweep_inside_a_render_keeps_the_outer_filing() {
        let (p, a, entries) = chain(2);
        let one = crate::progress::Workers(NonZeroUsize::MIN);
        let render = sweeps_the_callee_again;
        let got = one.within(|| render_all(&p, &a, &Overlay::default(), &entries, render));
        assert_eq!(got, vec![Some(0x1000), Some(0x1010)]);
        assert_eq!(a.derived.held("plain_text"), 0, "decompiled again");
    }

    /// Decompiles a function in its turn, rendering it as the count of
    /// filings held after.
    ///
    /// # Arguments
    ///
    /// * `analysis` - The analysis the filings are held in.
    /// * `turn` - The function's turn.
    fn filings_after_raw(
        _: &Program,
        analysis: &Analysis,
        _: &Overlay,
        _: u64,
        turn: &Turn<'_>,
    ) -> Option<usize> {
        raw(turn, Kept::NOTHING)?;
        Some(analysis.derived.held("swept_text"))
    }

    /// Checks a callee no caller's text reads files nothing for its caller.
    ///
    /// `g` takes no argument and has 40 instructions, too many for a unit
    /// to define, so `f` reads nothing of it.
    ///
    /// # Panics
    ///
    /// When `f`'s render finds `g`'s decompile filed.
    #[test]
    fn a_callee_passed_nothing_files_nothing() {
        let mut code = vec![0xe8, 0x0b, 0x00, 0x00, 0x00, 0xc3]; // ASM: call g; ret
        code.resize(0x10, 0xcc);
        for _ in 0..39 {
            code.extend_from_slice(&[0xb8, 0x01, 0x00, 0x00, 0x00]); // ASM: mov eax, 1
        }
        code.push(0xc3); // ASM: ret
        let p = Program::raw_x64(&code);
        let a = Analysis::compute(&p);
        let one = crate::progress::Workers(NonZeroUsize::MIN);
        let sweep = || {
            render_all(
                &p,
                &a,
                &Overlay::default(),
                &[0x1000, 0x1010],
                filings_after_raw,
            )
        };
        assert_eq!(one.within(sweep), vec![Some(0), Some(0)]);
    }

    /// Checks a callee's filing goes once its last caller's turn ends.
    ///
    /// `H` files for `X`, and `Y`, rendered after `X`, finds the filing
    /// gone though the sweep has not ended.
    ///
    /// # Panics
    ///
    /// When `Y`'s render finds a filing held, or `H` filed nothing.
    #[test]
    fn a_filing_goes_when_its_last_caller_is_done() {
        let (p, a, entries) = ranked();
        let one = crate::progress::Workers(NonZeroUsize::MIN);
        let sweep = || render_all(&p, &a, &Overlay::default(), &entries, filings_after_raw);
        assert_eq!(one.within(sweep), vec![Some(1), Some(0), Some(1)]);
    }

    /// The no-ops that make [`passing`]'s `g` too large for a unit to define.
    const TOO_LARGE: usize = 40;

    /// Returns the image of `passers` functions `0x20` bytes apart, each
    /// passing its `rcx` to the next, the last to a `g` which loads through it
    /// and runs `nops` no-ops, and all their entries, the first caller first.
    ///
    /// # Arguments
    ///
    /// * `passers` - How many functions pass `rcx` on.
    /// * `nops` - The no-ops `g` runs.
    fn passing(passers: usize, nops: usize) -> (Program, Analysis, Vec<u64>) {
        let mut code = Vec::new();
        for at in 1..=passers {
            code.extend_from_slice(&[
                0x48, 0x83, 0xec, 0x28, // ASM: sub rsp,0x28
                0x48, 0x89, 0xc8, // ASM: mov rax,rcx
                0x48, 0x89, 0xc1, // ASM: mov rcx,rax
                0xe8, 0x11, 0x00, 0x00, 0x00, // ASM: call the next function
                0x48, 0x83, 0xc4, 0x28, // ASM: add rsp,0x28
                0xc3, // ASM: ret
            ]);
            code.resize(0x20 * at, 0xcc);
        }
        code.extend_from_slice(&[0x48, 0x8b, 0x01]); // ASM: mov rax,[rcx]
        code.resize(code.len() + nops, 0x90); // ASM: nop
        code.push(0xc3); // ASM: ret
        let p = Program::raw_x64(&code);
        let a = Analysis::compute(&p);
        let entries = (0..=passers).map(|i| 0x1000 + 0x20 * crate::num::from_usize(i));
        (p, a, entries.collect())
    }

    /// Finishes a function in its turn, rendering it as how many texts its
    /// thread polished so far.
    ///
    /// # Arguments
    ///
    /// * `program` - The image.
    /// * `analysis` - Its analysis.
    /// * `overlay` - The names in force.
    /// * `entry` - The function's entry.
    /// * `turn` - Its turn.
    fn polishes(
        program: &Program,
        analysis: &Analysis,
        overlay: &Overlay,
        entry: u64,
        turn: &Turn<'_>,
    ) -> Option<usize> {
        let (d, begun) = raw(turn, Kept::NOTHING)?;
        let scope = (program, analysis, overlay, entry);
        drop(finished_swept(d.traced(), (&d, begun), scope));
        Some(POLISHES.get())
    }

    /// A callee whose types its caller reads is polished once in a sweep.
    ///
    /// The worker takes `g` first and then `f`, which reads `g`'s types.
    ///
    /// # Panics
    ///
    /// When `f` did not read the types or a text was polished twice.
    #[test]
    fn a_callee_is_polished_once_for_itself_and_its_caller() {
        let (p, a, entries) = passing(1, TOO_LARGE);
        let one = crate::progress::Workers(NonZeroUsize::MIN);
        let sweep = || render_all(&p, &a, &Overlay::default(), &entries, polishes);
        assert_eq!(one.within(sweep), vec![Some(2), Some(1)]);
        assert_eq!(a.derived.held("callee_pointers"), 1, "no types were read");
        assert_eq!(a.derived.held("plain_text"), 0, "decompiled again");
    }

    /// A callee small enough to define is polished once in a sweep, for its
    /// own text, its types and its definition in its caller's unit.
    ///
    /// The worker ends `g`'s turn before it takes `f`. What the memo is
    /// charged for `g`'s filing, whose text changed in between, is what it
    /// gives back.
    ///
    /// # Panics
    ///
    /// When `f`'s unit asked for no definition, a text was polished twice or
    /// bytes stayed charged for nothing held.
    #[test]
    fn a_defined_callee_is_polished_once_for_itself_and_its_caller() {
        let (p, a, entries) = passing(1, 0);
        let one = crate::progress::Workers(NonZeroUsize::MIN);
        let sweep = || render_all(&p, &a, &Overlay::default(), &entries, polishes);
        assert_eq!(one.within(sweep), vec![Some(2), Some(1)]);
        assert_eq!(a.derived.held("unit_definition"), 1, "none was asked for");
        assert_eq!(a.derived.held("plain_text"), 0, "decompiled again");
        a.derived.forget_all();
        assert_eq!(a.derived.item_bytes(), 0);
    }

    /// Returns an overlay with a comment none of the test images reads.
    ///
    /// The memo moves what it holds under these names over an edit
    /// ([`Derived::moved`](crate::analysis::Derived::moved)). What it holds
    /// under the empty overlay stays there, as that is always in force.
    fn noted_elsewhere() -> Overlay {
        let mut names = Overlay::default();
        names.comments.insert(0x1700, "elsewhere".to_owned());
        names
    }

    /// Reads a function's text as a unit does before its own polish, after it,
    /// and after an edit of a comment the text does not read.
    ///
    /// It renders as whether the first two gave the same text with the same
    /// reads, whether the polish read more of the overlay than the filed raw
    /// decompile, and how many texts the second and the third polished.
    ///
    /// # Arguments
    ///
    /// * `program` - The image.
    /// * `analysis` - Its analysis.
    /// * `overlay` - The names in force.
    /// * `entry` - The function's entry.
    /// * `turn` - Its turn.
    fn reads_of_the_body(
        program: &Program,
        analysis: &Analysis,
        overlay: &Overlay,
        entry: u64,
        turn: &Turn<'_>,
    ) -> Option<(bool, bool, usize, usize)> {
        let (d, begun) = raw(turn, Kept::NOTHING)?;
        let scope = (program, analysis, overlay, entry);
        let read = || crate::analysis::reads::recording(|| polished_callee(scope));
        let early = read();
        let names = overlay.fingerprint();
        let peek = || FILINGS.peek(&analysis.derived, names, entry).is_some();
        let (filed, decompiled) = crate::analysis::reads::recording(peek);
        let more = filed && early.1 != decompiled;
        drop(finished_swept(d.traced(), (&d, begun), scope));
        let polished = POLISHES.get();
        let late = read();
        let taken = POLISHES.get() - polished;
        let mut edited = overlay.clone();
        edited.comments.insert(0x1800, "note".to_owned());
        analysis.derived.moved(analysis, overlay, &edited);
        FILINGS.peek(&analysis.derived, edited.fingerprint(), entry)?;
        polished_callee((program, analysis, &edited, entry))?;
        let anew = POLISHES.get() - polished - taken;
        Some((early.0.is_some() && early == late, more, taken, anew))
    }

    /// A caller that defines a callee before the callee's own polish ended
    /// gets the text and the reads one that comes later gets, and one under
    /// names an edit made polishes the text anew.
    ///
    /// The memo carries `g`'s filing over the edit, which it holds against
    /// what the raw decompile read and not the polish. `f` files nothing.
    ///
    /// # Panics
    ///
    /// When the two reads differ, the later one polished the text again, or
    /// the filing was not carried or its polished text was taken.
    #[test]
    fn a_filed_body_is_the_one_a_caller_would_polish() {
        let (p, a, entries) = passing(1, 0);
        let one = crate::progress::Workers(NonZeroUsize::MIN);
        let names = noted_elsewhere();
        let sweep = || render_all(&p, &a, &names, &entries, reads_of_the_body);
        assert_eq!(one.within(sweep), vec![None, Some((true, false, 0, 1))]);
    }

    /// A caller that takes a callee's polished body reads what the callee's
    /// polish read, so a rename the polish read of lets go of the caller too.
    ///
    /// The callee passes its `rcx` on, so its polish looks up by name the
    /// function that takes it, which its raw decompile does not.
    ///
    /// # Panics
    ///
    /// When the polish read nothing more, or the caller that came later
    /// missed a read of it.
    #[test]
    fn a_filed_body_hands_on_what_its_polish_read() {
        let (p, a, entries) = passing(2, TOO_LARGE);
        let one = crate::progress::Workers(NonZeroUsize::MIN);
        let names = noted_elsewhere();
        let sweep = || render_all(&p, &a, &names, &entries, reads_of_the_body);
        let read = one.within(sweep);
        assert_eq!(read.get(1), Some(&Some((true, true, 0, 1))));
    }

    /// Finishes a function in its turn from another text than its raw one,
    /// rendering it as whether that is the text finished from its start.
    ///
    /// # Arguments
    ///
    /// * `program` - The image.
    /// * `analysis` - Its analysis.
    /// * `overlay` - The names in force.
    /// * `entry` - The function's entry.
    /// * `turn` - Its turn.
    fn renamed_is_whole(
        program: &Program,
        analysis: &Analysis,
        overlay: &Overlay,
        entry: u64,
        turn: &Turn<'_>,
    ) -> Option<bool> {
        let (d, begun) = raw(turn, Kept::NOTHING)?;
        let named = || Traced::new(format!("{}// named\n", d.text), None);
        let whole = finished_traced(named(), program, analysis, overlay, entry, &d.shown);
        let scope = (program, analysis, overlay, entry);
        let swept = finished_swept(named(), (&d, begun), scope);
        Some(*swept == *whole && swept.contains("// named"))
    }

    /// A callee whose fields were named is finished from the text with the
    /// names, not from the raw one its callers' types come from.
    ///
    /// # Panics
    ///
    /// When a swept text lost what was named.
    #[test]
    fn a_callee_with_named_fields_is_polished_from_its_start() {
        let one = crate::progress::Workers(NonZeroUsize::MIN);
        for nops in [0, TOO_LARGE] {
            let (p, a, entries) = passing(1, nops);
            let sweep = || render_all(&p, &a, &Overlay::default(), &entries, renamed_is_whole);
            assert_eq!(one.within(sweep), vec![Some(true), Some(true)], "{nops}");
        }
    }

    /// Decompiles a function in its turn, rendering it as the count of
    /// filings held after and whether its sweep still keeps one alive.
    ///
    /// # Arguments
    ///
    /// * `analysis` - The analysis the filings are held in.
    /// * `turn` - The function's turn.
    fn filings_alive_after_raw(
        _: &Program,
        analysis: &Analysis,
        _: &Overlay,
        _: u64,
        turn: &Turn<'_>,
    ) -> Option<(usize, bool)> {
        raw(turn, Kept::NOTHING)?;
        let alive = {
            let queue = turn.ready.lock();
            let mut holds = queue.filed.iter().flatten();
            holds.any(|held| held.upgrade().is_some())
        };
        Some((analysis.derived.held("swept_text"), alive))
    }

    /// Checks a sweep keeps no filing alive the memo's budget let go of.
    ///
    /// Under a budget of nothing, `H`'s filing goes as soon as it is built,
    /// and `X` reads its callee through the memo.
    ///
    /// # Panics
    ///
    /// When `X`'s render finds a filing held or alive.
    #[test]
    fn a_filing_the_budget_let_go_is_not_kept_alive() {
        let (p, a, entries) = ranked();
        a.derived.set_budget(0);
        let one = crate::progress::Workers(NonZeroUsize::MIN);
        let sweep = || {
            render_all(
                &p,
                &a,
                &Overlay::default(),
                &entries,
                filings_alive_after_raw,
            )
        };
        assert_eq!(one.within(sweep).first(), Some(&Some((0, false))));
    }

    /// Decompiles a function twice in its turn, rendering it as its entry.
    ///
    /// # Arguments
    ///
    /// * `entry` - The function's entry.
    /// * `turn` - Its turn.
    fn raw_twice(
        _: &Program,
        _: &Analysis,
        _: &Overlay,
        entry: u64,
        turn: &Turn<'_>,
    ) -> Option<u64> {
        raw(turn, Kept::NOTHING)?;
        raw(turn, Kept::NOTHING)?;
        Some(entry)
    }

    /// Checks a callee that files twice leaves no filing once swept.
    ///
    /// # Panics
    ///
    /// When a function lacks its text or `H`'s filing stayed.
    #[test]
    fn a_callee_filing_twice_leaves_nothing_held() {
        let (p, a, entries) = ranked();
        let one = crate::progress::Workers(NonZeroUsize::MIN);
        let got = one.within(|| render_all(&p, &a, &Overlay::default(), &entries, raw_twice));
        assert_eq!(got, vec![Some(X), Some(Y), Some(H)]);
        assert_eq!(a.derived.held("swept_text"), 0, "the filing stayed");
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

    /// Renders running now in [`in_flight`].
    static IN_FLIGHT: AtomicUsize = AtomicUsize::new(0);

    /// The most renders [`in_flight`] saw running at once.
    static PEAK: AtomicUsize = AtomicUsize::new(0);

    /// Most times a render of [`in_flight`] yields waiting for another to
    /// start.
    const SPINS: usize = 100_000;

    /// Renders an entry as itself, counting the renders running beside
    /// it, and yields until another one starts or [`SPINS`] run out.
    ///
    /// # Arguments
    ///
    /// * `entry` - The function's entry.
    fn in_flight(_: &Program, _: &Analysis, _: &Overlay, entry: u64, _: &Turn<'_>) -> Option<u64> {
        let now = IN_FLIGHT.fetch_add(1, Ordering::SeqCst) + 1;
        PEAK.fetch_max(now, Ordering::SeqCst);
        for _ in 0..SPINS {
            if PEAK.load(Ordering::SeqCst) > 1 {
                break;
            }
            std::thread::yield_now();
        }
        IN_FLIGHT.fetch_sub(1, Ordering::SeqCst);
        Some(entry)
    }

    /// A chain of small callees sweeps on more than one worker: one that
    /// finds no function ready starts one whose callees are all taken.
    ///
    /// A ready list that took only ready functions swept a chain one
    /// function at a time however many cores the sweep had.
    ///
    /// # Panics
    ///
    /// When a function lacks its text, or no two renders ran at once on a
    /// host of two cores or more.
    #[test]
    fn a_chain_of_small_callees_sweeps_on_many_workers() {
        let (p, a, entries) = chain(60);
        let eight = crate::progress::Workers(NonZeroUsize::new(8).unwrap_or(NonZeroUsize::MIN));
        let (got, cores) = eight.within(|| {
            let got = render_all(&p, &a, &Overlay::default(), &entries, in_flight);
            (got, crate::progress::cores())
        });
        assert_eq!(got, entries.iter().copied().map(Some).collect::<Vec<_>>());
        let peak = PEAK.load(Ordering::SeqCst);
        assert!(
            peak > 1 || cores < 2,
            "{peak} renders at once on {cores} cores"
        );
    }

    /// Renders an entry as itself; [`ranked`]'s callee `H` raises the
    /// cancel flag in force.
    ///
    /// # Arguments
    ///
    /// * `entry` - The function's entry.
    fn h_cuts(_: &Program, _: &Analysis, _: &Overlay, entry: u64, _: &Turn<'_>) -> Option<u64> {
        if entry == H
            && let Some(flag) = crate::cancel::Cancel::current()
        {
            flag.raise();
        }
        Some(entry)
    }

    /// A cut raised while `X` still waits for its callee `H` and `Y` is
    /// ready ends the sweep: neither is taken, though `H`'s turn releases
    /// `X` as it ends.
    ///
    /// # Panics
    ///
    /// When the sweep rendered `X` or `Y`, or lost `H`'s text.
    #[test]
    fn a_cut_raised_while_a_caller_waits_leaves_it_unrendered() {
        let (_, got) = ranked_with_a_cut(h_cuts);
        assert_eq!(got, vec![None, None, Some(H)]);
    }

    /// Sweeps [`ranked`] with `render` on one worker under a cancel flag.
    ///
    /// # Arguments
    ///
    /// * `render` - Renders each function; it may raise the flag.
    ///
    /// # Returns
    ///
    /// The analysis swept and the sweep's results.
    fn ranked_with_a_cut(
        render: fn(&Program, &Analysis, &Overlay, u64, &Turn<'_>) -> Option<u64>,
    ) -> (Analysis, Vec<Option<u64>>) {
        let (p, a, entries) = ranked();
        let (one, cut) = (
            crate::progress::Workers(NonZeroUsize::MIN),
            crate::cancel::Cancel::new(),
        );
        let sweep = || render_all(&p, &a, &Overlay::default(), &entries, render);
        let got = cut.within(|| one.within(sweep));
        (a, got)
    }

    /// Decompiles an entry in its turn, then renders it as [`h_cuts`] does.
    ///
    /// # Arguments
    ///
    /// * `program` - The image.
    /// * `analysis` - Its analysis.
    /// * `overlay` - The names in force.
    /// * `entry` - The function's entry.
    /// * `turn` - Its turn.
    fn h_files_then_cuts(
        program: &Program,
        analysis: &Analysis,
        overlay: &Overlay,
        entry: u64,
        turn: &Turn<'_>,
    ) -> Option<u64> {
        raw(turn, Kept::NOTHING)?;
        h_cuts(program, analysis, overlay, entry, turn)
    }

    /// Checks a filing no caller's turn read goes as the sweep ends.
    ///
    /// `H` files for `X` and then cuts the sweep, so no turn of `X` lets
    /// go of the filing.
    ///
    /// # Panics
    ///
    /// When the sweep rendered `X` or `Y`, lost `H`'s text or kept its
    /// filing.
    #[test]
    fn a_filing_no_caller_read_goes_as_the_sweep_ends() {
        let (a, got) = ranked_with_a_cut(h_files_then_cuts);
        assert_eq!(got, vec![None, None, Some(H)]);
        assert_eq!(a.derived.held("swept_text"), 0, "the filing stayed");
    }

    /// Yields a callee holds out for its caller to reach its wait.
    const SETTLE_SPINS: usize = 1000;

    /// Most a two-worker wait test waits for its sweep to end.
    const SWEEP_TIMEOUT: Duration = Duration::from_mins(1);

    /// Returns what `sweep` returns, run on a thread of its own.
    ///
    /// # Arguments
    ///
    /// * `sweep` - The sweep.
    ///
    /// # Panics
    ///
    /// When the sweep panicked, or did not end within [`SWEEP_TIMEOUT`].
    fn ended<R: Send + 'static>(sweep: impl FnOnce() -> R + Send + 'static) -> R {
        let (send, receive) = std::sync::mpsc::channel();
        std::thread::spawn(move || send.send(sweep()));
        match receive.recv_timeout(SWEEP_TIMEOUT) {
            Ok(got) => got,
            Err(RecvTimeoutError::Disconnected) => panic!("the sweep panicked"),
            Err(RecvTimeoutError::Timeout) => {
                panic!("the sweep did not end within {SWEEP_TIMEOUT:?}")
            }
        }
    }

    /// Decompiles [`chain`]`(2)`'s caller in its turn after it notes in
    /// `started` that it began, or holds its callee until then.
    ///
    /// On two cores or more the callee yields until `started` is set, with
    /// no cap ([`ended`] fails a sweep that never ends), then
    /// [`SETTLE_SPINS`] more, so the caller most likely waits for it; on
    /// one, no caller can start beside it.
    ///
    /// # Arguments
    ///
    /// * `entry` - The function's entry.
    /// * `turn` - Its turn.
    /// * `started` - Set once the caller began.
    ///
    /// # Returns
    ///
    /// The caller's render, its entry or `None`; `None` for the callee.
    fn caller_or_held(entry: u64, turn: &Turn<'_>, started: &AtomicBool) -> Option<Option<u64>> {
        if entry == 0x1000 {
            started.store(true, Ordering::SeqCst);
            return Some(raw(turn, Kept::NOTHING).map(|_| entry));
        }
        if crate::progress::cores() >= 2 {
            while !started.load(Ordering::SeqCst) {
                std::thread::yield_now();
            }
            (0..SETTLE_SPINS).for_each(|_| std::thread::yield_now());
        }
        None
    }

    /// Set once [`callee_panics_while_waited`]'s caller began.
    static BEFORE_A_PANIC: AtomicBool = AtomicBool::new(false);

    /// Renders [`chain`]`(2)`'s caller as itself; the callee's render
    /// panics once the caller most likely waits for it.
    ///
    /// # Arguments
    ///
    /// * `entry` - The function's entry.
    /// * `turn` - Its turn.
    ///
    /// # Panics
    ///
    /// For the callee.
    fn callee_panics_while_waited(
        _: &Program,
        _: &Analysis,
        _: &Overlay,
        entry: u64,
        turn: &Turn<'_>,
    ) -> Option<u64> {
        let caller = caller_or_held(entry, turn, &BEFORE_A_PANIC);
        assert!(caller.is_some(), "the callee does not render");
        caller.flatten()
    }

    /// A caller started beside its callee waits for it, and the wait ends
    /// when the callee's render panics.
    ///
    /// # Panics
    ///
    /// When the caller lacks its text, the callee has one, or a turn that
    /// did not release its caller as it unwound left the sweep hung.
    #[test]
    fn a_wait_ends_when_the_callee_panics() {
        let got = ended(|| {
            let (p, a, entries) = chain(2);
            let two = crate::progress::Workers(NonZeroUsize::new(2).unwrap_or(NonZeroUsize::MIN));
            let render = callee_panics_while_waited;
            two.within(|| render_all(&p, &a, &Overlay::default(), &entries, render))
        });
        assert_eq!(got, vec![Some(0x1000), None]);
    }

    /// Set once [`callee_cuts_while_waited`]'s caller began.
    static BEFORE_A_CUT: AtomicBool = AtomicBool::new(false);

    /// Renders [`chain`]`(2)`'s caller as itself; the callee raises the
    /// cancel flag in force once the caller most likely waits for it, and
    /// renders as itself.
    ///
    /// # Arguments
    ///
    /// * `entry` - The function's entry.
    /// * `turn` - Its turn.
    fn callee_cuts_while_waited(
        _: &Program,
        _: &Analysis,
        _: &Overlay,
        entry: u64,
        turn: &Turn<'_>,
    ) -> Option<u64> {
        if let Some(caller) = caller_or_held(entry, turn, &BEFORE_A_CUT) {
            return caller;
        }
        if let Some(flag) = crate::cancel::Cancel::current() {
            flag.raise();
        }
        Some(entry)
    }

    /// A caller started beside its callee waits for it, and the wait ends
    /// when the callee's turn ends, though the callee cut the sweep.
    ///
    /// On two cores or more the callee holds until the caller started, so
    /// the caller is taken before the cut and renders, its decompile cut or
    /// not; on one, the caller is not taken and has no text.
    ///
    /// # Panics
    ///
    /// When the callee lacks its text, the caller's text does not match
    /// the cores, or a wait the cut did not end left the sweep hung.
    #[test]
    fn a_wait_ends_when_the_callee_cuts_the_sweep() {
        let (got, cores) = ended(|| {
            let (p, a, entries) = chain(2);
            let (two, cut) = (
                crate::progress::Workers(NonZeroUsize::new(2).unwrap_or(NonZeroUsize::MIN)),
                crate::cancel::Cancel::new(),
            );
            let sweep = || {
                let render = callee_cuts_while_waited;
                let got = render_all(&p, &a, &Overlay::default(), &entries, render);
                (got, crate::progress::cores())
            };
            cut.within(|| two.within(sweep))
        });
        let caller = (cores >= 2).then_some(0x1000);
        assert_eq!(got, vec![caller, Some(0x1010)], "on {cores} cores");
    }

    /// Returns a [`chain`] of ready functions, ranked in their order.
    ///
    /// # Arguments
    ///
    /// * `percent` - How much of the budget each takes; 0 for a small one.
    fn unlinked(percent: &[usize]) -> (Program, Analysis, Vec<u64>) {
        let (p, mut a, entries) = chain(percent.len());
        for (f, share) in a.functions.iter_mut().zip(percent) {
            f.instr_count = IN_FLIGHT_BYTES / INSTRUCTION_BYTES * share / 100;
            f.callees.clear();
        }
        (p, a, entries)
    }

    /// Four functions run side by side whatever their size, and those without room
    /// go by size though a smaller one fits.
    ///
    /// Small ones go before them until the rest of the sweep takes no longer than the
    /// largest of them.
    ///
    /// # Panics
    ///
    /// When a turn was given out of order or not at all.
    #[test]
    fn large_functions_wait_for_room_in_the_order_of_their_size() {
        let (p, a, entries) = unlinked(&[200, 100, 25, 20, 15, 15, 15, 15, 5, 0, 0]);
        let names = Overlay::default();
        let ready = Ready::new(&p, &a, &names, &entries, 1);
        let take = |at: usize| ready.take().filter(|turn| turn.at == at).expect("in order");
        let first = take(0);
        let _beside = [1, 2, 3, 9].map(take);
        drop(first);
        let _fit = [4, 5].map(take);
        let _urgent = [6, 7, 8].map(take);
        let _last = take(10);
        assert!(ready.take().is_none());
    }

    /// Large functions the budget cannot finish in time go without room at once,
    /// down to as many as it can.
    ///
    /// Alone none of the 20 would be late: the largest takes 264 percent of the
    /// budget's instructions over the 4 workers, with 552 left to take.
    ///
    /// # Panics
    ///
    /// When another number of them went before the first small one.
    #[test]
    fn a_backlog_the_budget_cannot_finish_starts_early() {
        let mut percent = vec![22; 20];
        percent.resize(120, 2);
        let (p, a, entries) = unlinked(&percent);
        let names = Overlay::default();
        let ready = Ready::new(&p, &a, &names, &entries, 4);
        let turns: Vec<Turn<'_>> = std::iter::from_fn(|| ready.take()).take(12).collect();
        let taken: Vec<usize> = turns.iter().map(|turn| turn.at).collect();
        assert_eq!(taken, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 20]);
    }

    /// Large functions start on every worker once no small one is left, and at
    /// once where they are most of the sweep.
    ///
    /// # Panics
    ///
    /// When one was held back.
    #[test]
    fn no_worker_idles_for_want_of_room() {
        for (small, workers, fifth) in [(0, 1, 4), (1, 1, 12), (1, 4, 4)] {
            let mut percent = vec![25; 12];
            percent.resize(12 + small, 0);
            let (p, a, entries) = unlinked(&percent);
            let names = Overlay::default();
            let ready = Ready::new(&p, &a, &names, &entries, workers);
            let turns: Vec<Turn<'_>> = std::iter::from_fn(|| ready.take()).collect();
            assert_eq!(turns.len(), entries.len(), "{workers} workers");
            assert_eq!(turns[4].at, fifth, "{workers} workers");
        }
    }
}
