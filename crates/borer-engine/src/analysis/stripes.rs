//! The pool the sweeps over functions run on: a map striped across the
//! cores, results in the items' order, and two passes run side by side.

use std::iter::Peekable;
use std::vec::IntoIter;

use super::reads;

/// Fewest functions worth spreading over the cores in a sweep.
const STRIPE_MIN: usize = 256;
/// Fewest functions worth spreading over the cores when each is decompiled:
/// one takes milliseconds, a thread a fraction of one.
const DECOMPILES_MIN: usize = 8;
/// Items of one group a worker of [`striped_groups`] takes at a time.
const GROUP_RUN: usize = 64;
/// Fewest runs of groups worth spreading over the cores.
const GROUP_RUNS_MIN: usize = 64;

/// Maps `f` over `items` across the cores, results in the items' order.
///
/// Workers take every `threads`-th item, so the work spreads without a
/// queue. With one core, or fewer than 256 items, the map runs inline. A
/// panic in `f` fails the call either way ([`striped_on`]).
///
/// # Arguments
///
/// * `items` - The inputs.
/// * `f` - The per-item function; it sees only shared references.
///
/// # Returns
///
/// One result per item, in order.
pub(crate) fn striped<T: Sync, R: Send>(items: &[T], f: impl Fn(&T) -> R + Sync) -> Vec<R> {
    striped_with(items, STRIPE_MIN, || (), |(), x| f(x))
}

/// Maps `f`, which decompiles, over `items` across the cores, results in the
/// items' order: [`striped`] for work so slow that eight items pay for the
/// threads.
///
/// Inside another sweep's worker ([`reads::Handle::entered`]) the map runs
/// inline: each of those workers starting its own would run as many
/// decompiles at once as the square of the cores, each on a stack of its
/// own, and one whose thread the system refuses has no text. The other maps
/// spread wherever they run, since a sweep's workers wait together for an
/// index one of them builds.
///
/// Items whose decompile a memo holds pay for no thread: with fewer than
/// eight others the map is [`striped`]'s, for what `f` does beside it.
///
/// # Arguments
///
/// * `items` - The inputs, a function each.
/// * `held` - Tells whether a memo holds what `f` would decompile for an
///   item.
/// * `f` - The per-item function; it sees only shared references.
///
/// # Returns
///
/// One result per item, in order.
pub(crate) fn striped_decompiles<T: Sync, R: Send>(
    items: &[T],
    held: impl Fn(&T) -> bool,
    f: impl Fn(&T) -> R + Sync,
) -> Vec<R> {
    let missing = || items.iter().filter(|x| !held(x)).nth(DECOMPILES_MIN - 1);
    let fewest = if reads::Handle::entered() {
        usize::MAX
    } else if items.len() < STRIPE_MIN && missing().is_none() {
        STRIPE_MIN
    } else {
        DECOMPILES_MIN
    };
    striped_with(items, fewest, || (), |(), x| f(x))
}

/// Yields what a memo holds for each item, in the items' order, building
/// what it lacks across the cores ([`striped_decompiles`]).
///
/// The memo is asked item by item, so a sweep of held items costs the asks
/// alone: no thread and no list. At the first item it lacks, that one and
/// every later one it lacks are built, and their results handed out as their
/// turn comes.
///
/// # Arguments
///
/// * `items` - The inputs, a function each.
/// * `held` - Asks the memo for an item's result.
/// * `build` - Builds an item's result and keeps it in the memo.
///
/// # Returns
///
/// One result per item.
pub(super) fn held_or_built<'a, T: Sync, R: Send + 'a>(
    items: &'a [T],
    held: impl Fn(&T) -> Option<R> + 'a,
    build: impl Fn(&T) -> R + Sync + 'a,
) -> impl Iterator<Item = R> + 'a {
    let mut ahead: Option<Peekable<IntoIter<(usize, R)>>> = None;
    items.iter().enumerate().map(move |(at, item)| {
        let turn = |ahead: &mut Peekable<IntoIter<(usize, R)>>| {
            ahead.next_if(|&(of, _)| of == at).map(|(_, result)| result)
        };
        if let Some(result) = ahead.as_mut().and_then(turn) {
            return result;
        }
        if let Some(result) = held(item) {
            return result;
        }
        if ahead.is_none() {
            let later = items.iter().enumerate().skip(at + 1);
            let lacking = later.filter(|(_, x)| held(x).is_none());
            let missing: Vec<(usize, &T)> = std::iter::once((at, item)).chain(lacking).collect();
            let built = striped_decompiles(&missing, |_| false, |&(of, x)| (of, build(x)));
            if let Some(result) = turn(ahead.insert(built.into_iter().peekable())) {
                return result;
            }
        }
        build(item)
    })
}

/// Maps `f` over `items` across the cores with a state per worker (a
/// context carrying memos), results in the items' order.
///
/// The cores are those [`crate::progress::cores`] allows. Workers take
/// every `threads`-th item; each makes its own state with
/// `init` first, so a memo need not be shared. With one core, or fewer
/// than `min` items, the map runs inline over one state. A panic in `f`
/// fails the call either way ([`striped_on`]).
///
/// # Arguments
///
/// * `items` - The inputs.
/// * `min` - Fewest items worth a thread each.
/// * `init` - Makes one worker's state.
/// * `f` - The per-item function over the worker's state.
///
/// # Returns
///
/// One result per item, in order.
pub(crate) fn striped_with<T: Sync, S, R: Send>(
    items: &[T],
    min: usize,
    init: impl Fn() -> S + Sync,
    f: impl Fn(&S, &T) -> R + Sync,
) -> Vec<R> {
    let threads = if items.len() < min {
        1
    } else {
        crate::progress::cores()
    };
    striped_on(threads, items, init, f)
}

/// Maps `f` over `items` on up to `threads` threads with a state per
/// thread, results in the items' order: [`striped_with`] told how many
/// threads rather than reading the machine's.
///
/// A panic in `init` or `f` fails the whole call, at any thread count
/// ([`joined`]): no caller is handed results with a worker's share
/// missing, and no result built from them is kept ([`super::Derived`] lets go of a
/// build that unwinds).
///
/// # Arguments
///
/// * `threads` - Most threads to map on; with one, or one item, the map
///   runs inline.
/// * `items` - The inputs.
/// * `init` - Makes one worker's state.
/// * `f` - The per-item function over the worker's state.
///
/// # Returns
///
/// One result per item, in order.
pub(crate) fn striped_on<T: Sync, S, R: Send>(
    threads: usize,
    items: &[T],
    init: impl Fn() -> S + Sync,
    f: impl Fn(&S, &T) -> R + Sync,
) -> Vec<R> {
    let threads = threads.min(items.len());
    let sweep = crate::progress::Sweep::start(items.len());
    let counted = |state: &S, x: &T, tally: &mut crate::progress::Tally<'_>| {
        let out = f(state, x);
        tally.one();
        out
    };
    if threads <= 1 {
        let (state, mut tally) = (init(), sweep.tally());
        return items
            .iter()
            .map(|x| counted(&state, x, &mut tally))
            .collect();
    }
    let (init, counted, sweep) = (&init, &counted, &sweep);
    let mut stripes: Vec<IntoIter<R>> = reads::Handle::scope(|here| {
        std::thread::scope(|scope| {
            let workers = (0..threads).map(|t| {
                let here = here.clone();
                scope.spawn(move || {
                    here.enter(|| {
                        let (state, mut tally) = (init(), sweep.tally());
                        let stripe = items.iter().skip(t).step_by(threads);
                        stripe
                            .map(|x| counted(&state, x, &mut tally))
                            .collect::<Vec<_>>()
                    })
                })
            });
            let stripes = joined(workers.collect());
            stripes.into_iter().map(Vec::into_iter).collect()
        })
    });
    (0..items.len())
        .filter_map(|i| stripes.get_mut(i % threads)?.next())
        .collect()
}

/// Maps groups of items across the cores, a large group's items spread over
/// the workers too, results in the groups' order.
///
/// A group is cut into runs of 64 items, each run mapped whole, and what
/// a group's runs gave is joined in the items' order. For work whose
/// groups differ in size by thousands, the calls of each function: a map
/// over the groups waits for the largest.
///
/// # Arguments
///
/// * `groups` - The items of each group.
/// * `init` - Makes one worker's state, which no result may depend on
///   ([`striped_with`]).
/// * `f` - Maps some items of a group, told the group's index.
/// * `join` - Adds what a group's next run gave to what those before it
///   gave.
///
/// # Returns
///
/// One result per group, in order; the default for a group of none.
pub(crate) fn striped_groups<T: Sync, S, R: Default + Send>(
    groups: &[&[T]],
    init: impl Fn() -> S + Sync,
    f: impl Fn(&S, usize, &[T]) -> R + Sync,
    join: impl Fn(&mut R, R),
) -> Vec<R> {
    let runs: Vec<(usize, &[T])> = groups
        .iter()
        .enumerate()
        .flat_map(|(at, items)| items.chunks(GROUP_RUN).map(move |run| (at, run)))
        .collect();
    let mapped = striped_with(&runs, GROUP_RUNS_MIN, init, |state, &(at, run)| {
        f(state, at, run)
    });
    let mut mapped = mapped.into_iter();
    groups
        .iter()
        .map(|items| {
            let mut of_group = mapped.by_ref().take(items.len().div_ceil(GROUP_RUN));
            let mut whole = of_group.next().unwrap_or_default();
            of_group.for_each(|run| join(&mut whole, run));
            whole
        })
        .collect()
}

/// Waits for a scope's workers in order and returns what each returned,
/// raising a worker's panic again on the calling thread.
///
/// A worker that panicked is never read as one that found nothing: its
/// panic ends the caller's work as it would have on one thread.
///
/// # Arguments
///
/// * `workers` - The workers.
///
/// # Returns
///
/// What the workers returned, in their order.
pub(crate) fn joined<T>(workers: Vec<std::thread::ScopedJoinHandle<'_, T>>) -> Vec<T> {
    let ended = workers.into_iter().map(std::thread::ScopedJoinHandle::join);
    ended
        .map(|worker| worker.unwrap_or_else(|panic| std::panic::resume_unwind(panic)))
        .collect()
}

/// Runs `side` on a thread of its own while `main` runs on this one.
///
/// For two passes that read nothing of each other: the analysis scans the
/// image for crypto tables, which reads the program alone, while discovery
/// walks the code. With one core both run here, `main` first.
///
/// # Arguments
///
/// * `main` - The pass this thread runs.
/// * `side` - The pass the other thread runs.
///
/// # Returns
///
/// What `main` returned, and what `side` returned or `None` when its
/// thread failed.
pub(crate) fn beside<M, S: Send>(
    main: impl FnOnce() -> M,
    side: impl FnOnce() -> S + Send,
) -> (M, Option<S>) {
    if crate::progress::cores() <= 1 {
        let m = main();
        return (m, Some(side()));
    }
    reads::Handle::scope(|here| {
        std::thread::scope(|scope| {
            let handle = scope.spawn(|| here.clone().enter(side));
            let m = main();
            (m, handle.join().ok())
        })
    })
}
