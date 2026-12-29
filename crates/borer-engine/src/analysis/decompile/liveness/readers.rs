//! Which variables hold a value that reads another variable, closed over the
//! readers of those.

use std::collections::{BTreeMap, BTreeSet};

use crate::analysis::decompile::expr::{Expr, Key};
use crate::analysis::decompile::lift::Env;

#[cfg(test)]
thread_local! {
    /// The variables whose readers [`ReadIndex::readers`] looked up on this
    /// thread: a test's evidence of what a closure asks.
    static ASKED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Runs `take` over every variable whose value in `env` may read a
/// variable of `start` ([`Expr::may_read`]), or one `take` accepted.
///
/// A lone variable is answered by a scan; with more than one to ask
/// about, or once a scan names a reader, the values are indexed by what
/// each may read ([`ReadIndex`]), so each later question costs its
/// readers. The index is of this one state, which no caller can swap.
///
/// # Arguments
///
/// * `env` - The state that holds the values.
/// * `start` - The variables first asked about, ascending.
/// * `take` - Tells whether a reader is new, so its own readers are asked
///   about too.
pub(super) fn close_readers(env: &Env, start: &[Key], mut take: impl FnMut(Key) -> bool) {
    let mut index = (start.len() > 1).then(|| ReadIndex::of(env));
    let first: Vec<Key> = match (&index, start) {
        (Some(index), _) => index.readers_of_any(start),
        (None, &[k]) => env
            .vals
            .iter()
            .filter(|&(&x, e)| x != k && e.may_read(k, &env.pointers))
            .map(|(&x, _)| x)
            .collect(),
        (None, _) => Vec::new(),
    };
    let mut work: Vec<Key> = first.into_iter().filter(|&x| take(x)).collect();
    while let Some(k) = work.pop() {
        let found = index.get_or_insert_with(|| ReadIndex::of(env)).readers(k);
        work.extend(found.into_iter().filter(|&x| take(x)));
    }
}

/// Returns variables with every one whose value in `env` may read one of
/// them, or one of those, ascending ([`close_readers`]).
///
/// # Arguments
///
/// * `env` - The state that holds the values.
/// * `start` - The variables first asked about, ascending.
pub(super) fn with_readers(env: &Env, start: Vec<Key>) -> Vec<Key> {
    let mut readers = BTreeSet::new();
    close_readers(env, &start, |x| {
        start.binary_search(&x).is_err() && readers.insert(x)
    });
    let mut closed = start;
    closed.extend(readers);
    closed.sort();
    closed
}

/// The values of an environment indexed by what each may read
/// ([`Expr::reads`]).
struct ReadIndex {
    /// Per variable, the variables whose values name it.
    names: BTreeMap<Key, Vec<Key>>,
    /// The variables whose values read through a computed frame address,
    /// each with the lowest slot that read reaches, ascending.
    based: Vec<(i64, Key)>,
}

impl ReadIndex {
    /// Returns the index of the values of `env`.
    ///
    /// # Arguments
    ///
    /// * `env` - The state that holds them.
    fn of(env: &Env) -> Self {
        let mut names: BTreeMap<Key, Vec<Key>> = BTreeMap::new();
        let mut based = Vec::new();
        let mut read = Vec::new();
        for (&x, e) in &env.vals {
            read.clear();
            if let Some(b) = e.reads(&mut read, &env.pointers) {
                based.push((b, x));
            }
            read.sort_unstable();
            read.dedup();
            for &v in &read {
                names.entry(v).or_default().push(x);
            }
        }
        based.sort_unstable();
        Self { names, based }
    }

    /// Lists the variables whose values may read one of `of`, itself aside,
    /// in no set order and each as often as it is found.
    ///
    /// PERF: the values that read something are asked, not the variables: a
    /// join forgets thousands of slots that nothing reads.
    ///
    /// # Arguments
    ///
    /// * `of` - The variables read, ascending.
    fn readers_of_any(&self, of: &[Key]) -> Vec<Key> {
        let named = self
            .names
            .iter()
            .filter(|(k, _)| of.binary_search(k).is_ok())
            .flat_map(|(k, readers)| readers.iter().filter(move |x| *x != k));
        let slots = of.partition_point(|&k| k <= Key::Slot(i64::MAX));
        let highest = &of[slots.saturating_sub(2)..slots];
        let based = self
            .based
            .iter()
            .filter(|(b, x)| highest.iter().any(|k| k != x && Expr::base_reads(*b, *k)));
        named.chain(based.map(|(_, x)| x)).copied().collect()
    }

    /// Lists the variables other than `k` whose values may read `k`, in no
    /// set order.
    ///
    /// # Arguments
    ///
    /// * `k` - The variable read.
    fn readers(&self, k: Key) -> Vec<Key> {
        #[cfg(test)]
        ASKED.set(ASKED.get() + 1);
        self.names
            .get(&k)
            .into_iter()
            .flatten()
            .copied()
            .chain(
                self.based
                    .iter()
                    .take_while(|&&(b, _)| Expr::base_reads(b, k))
                    .map(|&(_, x)| x),
            )
            .filter(|&x| x != k)
            .collect()
    }
}

#[cfg(test)]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
mod tests {
    use super::{ASKED, close_readers};
    use crate::analysis::decompile::expr::{Expr, Key};
    use crate::analysis::decompile::lift::Env;

    /// Only the readers found have their own readers looked up: a slot
    /// written out that no value reads costs no lookup, however many are.
    #[test]
    fn slots_no_value_reads_are_not_looked_up() {
        for slots in [100, 200] {
            let mut env = Env::unknown();
            let written: Vec<Key> = (0..slots).map(|i| Key::Slot(8 * i)).collect();
            for &k in &written {
                env.vals.insert(k, Expr::Const(7));
            }
            env.vals.insert(Key::Tmp(1), Expr::Var(Key::Slot(8)));
            env.vals.insert(Key::Tmp(2), Expr::Var(Key::Tmp(1)));
            let mut found = Vec::new();
            ASKED.set(0);
            close_readers(&env, &written, |x| {
                found.push(x);
                true
            });
            assert_eq!(found, [Key::Tmp(1), Key::Tmp(2)]);
            assert_eq!(ASKED.get(), 2, "{slots} slots");
        }
    }
}
