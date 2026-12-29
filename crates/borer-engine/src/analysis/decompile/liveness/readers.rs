//! Which variables hold a value that reads another variable, closed over the
//! readers of those.

use std::collections::BTreeMap;

use crate::analysis::decompile::expr::{Expr, Key};
use crate::analysis::decompile::lift::Env;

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
/// * `start` - The variables first asked about.
/// * `take` - Tells whether a reader is new, so its own readers are asked
///   about too.
pub(super) fn close_readers(env: &Env, start: Vec<Key>, mut take: impl FnMut(Key) -> bool) {
    let mut index = (start.len() > 1).then(|| ReadIndex::of(env));
    let mut work = start;
    while let Some(k) = work.pop() {
        let found = match &index {
            Some(index) => index.readers(k),
            None => {
                let found: Vec<Key> = env
                    .vals
                    .iter()
                    .filter(|&(&x, e)| x != k && e.may_read(k, &env.pointers))
                    .map(|(&x, _)| x)
                    .collect();
                if !found.is_empty() {
                    index = Some(ReadIndex::of(env));
                }
                found
            }
        };
        work.extend(found.into_iter().filter(|&x| take(x)));
    }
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

    /// Lists the variables other than `k` whose values may read `k`, in no
    /// set order.
    ///
    /// # Arguments
    ///
    /// * `k` - The variable read.
    fn readers(&self, k: Key) -> Vec<Key> {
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
