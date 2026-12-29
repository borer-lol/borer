//! An ordered map whose copies share the entries neither has written since.

use std::ops::{Bound, RangeBounds};
use std::sync::Arc;

/// Most entries of a run ([`SharedMap`]): what one write to a copy copies.
const RUN_MAX: usize = 32;

/// Neighbouring entries, in key order.
type Run<K, V> = Vec<(K, V)>;

/// A map in key order, held in runs its copies share until one writes them.
///
/// The lifter keeps a state per block, and a block changes a few variables
/// of the state it starts from. PERF: a copy costs no entry, and a write
/// copies the one run it lands in and the list of runs, so the states of a
/// function hold what its blocks write and a pointer for each run, not every
/// slot known at each block. The list is kept at its length, or each state
/// would hold room for as many runs again. Most maps are short: an empty one
/// allocates nothing, and one run needs no list.
#[derive(Debug, Clone, Default)]
pub(in crate::analysis::decompile) enum SharedMap<K, V> {
    /// No entry.
    #[default]
    Empty,
    /// One run.
    One(Arc<Run<K, V>>),
    /// The runs, none empty, each below the next.
    Many(Arc<Vec<Arc<Run<K, V>>>>),
}

/// The entries of a [`SharedMap`], in key order.
#[derive(Debug)]
pub(in crate::analysis::decompile) struct Iter<'m, K, V> {
    /// The runs after this one.
    runs: std::slice::Iter<'m, Arc<Run<K, V>>>,
    /// The rest of this run.
    run: std::slice::Iter<'m, (K, V)>,
}

impl<'m, K, V> Iterator for Iter<'m, K, V> {
    type Item = (&'m K, &'m V);

    fn next(&mut self) -> Option<Self::Item> {
        loop {
            if let Some((k, v)) = self.run.next() {
                return Some((k, v));
            }
            self.run = self.runs.next()?.iter();
        }
    }
}

impl<'m, K, V> IntoIterator for &'m SharedMap<K, V> {
    type Item = (&'m K, &'m V);
    type IntoIter = Iter<'m, K, V>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl<K: PartialEq, V: PartialEq> PartialEq for SharedMap<K, V> {
    /// Compares the entries, and reads none where the maps share every run.
    fn eq(&self, other: &Self) -> bool {
        let ours = self.runs().iter().map(Arc::as_ptr);
        ours.eq(other.runs().iter().map(Arc::as_ptr)) || self.iter().eq(other.iter())
    }
}

impl<K: Eq, V: Eq> Eq for SharedMap<K, V> {}

impl<K, V> SharedMap<K, V> {
    /// Returns the runs in key order.
    fn runs(&self) -> &[Arc<Run<K, V>>] {
        match self {
            Self::Empty => &[],
            Self::One(run) => std::slice::from_ref(run),
            Self::Many(runs) => runs,
        }
    }

    /// Tells whether the map has no entry.
    pub(in crate::analysis::decompile) fn is_empty(&self) -> bool {
        self.runs().is_empty()
    }

    /// Returns the entries in key order.
    pub(in crate::analysis::decompile) fn iter(&self) -> Iter<'_, K, V> {
        Iter {
            runs: self.runs().iter(),
            run: std::slice::Iter::default(),
        }
    }

    /// Returns the keys in order.
    pub(in crate::analysis::decompile) fn keys(&self) -> impl Iterator<Item = &K> {
        self.iter().map(|(k, _)| k)
    }

    /// Returns the values in the order of their keys.
    pub(in crate::analysis::decompile) fn values(&self) -> impl Iterator<Item = &V> {
        self.iter().map(|(_, v)| v)
    }
}

impl<K: Copy + Ord, V: Clone + PartialEq> SharedMap<K, V> {
    /// Returns the index of the run a key is in, or belongs in.
    ///
    /// # Arguments
    ///
    /// * `key` - The key.
    fn run_of(&self, key: &K) -> usize {
        self.runs()
            .partition_point(|run| run.first().is_some_and(|(k, _)| k <= key))
            .saturating_sub(1)
    }

    /// Returns a run to write, copied first where another map shares it.
    ///
    /// # Arguments
    ///
    /// * `at` - The run's index.
    fn run_mut(&mut self, at: usize) -> Option<&mut Run<K, V>> {
        let run = match self {
            Self::Empty => return None,
            Self::One(run) => run,
            Self::Many(runs) => Arc::make_mut(runs).get_mut(at)?,
        };
        Some(Arc::make_mut(run))
    }

    /// Returns where the entry of a key is: its run and its place there.
    ///
    /// # Arguments
    ///
    /// * `key` - The key.
    fn find(&self, key: &K) -> Option<(usize, usize)> {
        let at = self.run_of(key);
        let i = self.runs().get(at)?.binary_search_by_key(key, |(k, _)| *k);
        Some((at, i.ok()?))
    }

    /// Returns the value of a key.
    ///
    /// # Arguments
    ///
    /// * `key` - The key.
    pub(in crate::analysis::decompile) fn get(&self, key: &K) -> Option<&V> {
        let (at, i) = self.find(key)?;
        Some(&self.runs()[at][i].1)
    }

    /// Tells whether a key has a value.
    ///
    /// # Arguments
    ///
    /// * `key` - The key.
    pub(in crate::analysis::decompile) fn contains_key(&self, key: &K) -> bool {
        self.find(key).is_some()
    }

    /// Gives a key a value, in place of the one it has; a map that holds the
    /// value there stays shared.
    ///
    /// # Arguments
    ///
    /// * `key` - The key.
    /// * `value` - Its value.
    pub(in crate::analysis::decompile) fn insert(&mut self, key: K, value: V) {
        if self.get(&key) == Some(&value) {
            return;
        }
        let at = self.run_of(&key);
        let Some(run) = self.run_mut(at) else {
            *self = Self::One(Arc::new(vec![(key, value)]));
            return;
        };
        match run.binary_search_by_key(&key, |(k, _)| *k) {
            Ok(i) => run[i].1 = value,
            Err(i) => run.insert(i, (key, value)),
        }
        if run.len() > RUN_MAX {
            let upper = Arc::new(run.split_off(RUN_MAX / 2));
            match self {
                Self::Many(runs) => {
                    let runs = Arc::make_mut(runs);
                    runs.reserve_exact(1);
                    runs.insert(at + 1, upper);
                }
                Self::Empty | Self::One(_) => {
                    let runs = self.runs().iter().cloned().chain([upper]).collect();
                    *self = Self::Many(Arc::new(runs));
                }
            }
        }
    }

    /// Takes the entry of a key out; a map without one stays shared.
    ///
    /// # Arguments
    ///
    /// * `key` - The key.
    ///
    /// # Returns
    ///
    /// The value it had.
    pub(in crate::analysis::decompile) fn remove(&mut self, key: &K) -> Option<V> {
        let (at, i) = self.find(key)?;
        let run = self.run_mut(at)?;
        let (_, value) = run.remove(i);
        if run.is_empty() {
            match self {
                Self::Many(runs) => {
                    Arc::make_mut(runs).remove(at);
                }
                Self::Empty | Self::One(_) => *self = Self::Empty,
            }
        }
        Some(value)
    }

    /// Keeps the entries `keep` picks; a run that loses none stays shared.
    ///
    /// # Arguments
    ///
    /// * `keep` - Predicate over a key and its value.
    pub(in crate::analysis::decompile) fn retain(&mut self, keep: impl Fn(&K, &V) -> bool) {
        let gone: Vec<K> = self
            .iter()
            .filter(|(k, v)| !keep(k, v))
            .map(|(k, _)| *k)
            .collect();
        for k in gone {
            self.remove(&k);
        }
    }

    /// Returns the entries whose keys lie in a range, in key order.
    ///
    /// # Arguments
    ///
    /// * `range` - The keys.
    pub(in crate::analysis::decompile) fn range(
        &self,
        range: impl RangeBounds<K>,
    ) -> impl Iterator<Item = (&K, &V)> {
        let below = |(k, _): &(K, V)| match range.start_bound() {
            Bound::Included(start) => k < start,
            Bound::Excluded(start) => k <= start,
            Bound::Unbounded => false,
        };
        let runs = self.runs();
        let at = runs.partition_point(|run| run.last().is_some_and(below));
        let before = runs.get(at).map_or(0, |run| run.partition_point(below));
        Iter {
            runs: runs[at..].iter(),
            run: std::slice::Iter::default(),
        }
        .skip(before)
        .take_while(move |(k, _)| range.contains(*k))
    }
}

impl<K: Copy + Ord, V: Copy + Ord> SharedMap<K, V> {
    /// Raises the value of a key to at least `value`.
    ///
    /// # Arguments
    ///
    /// * `key` - The key.
    /// * `value` - The value, which a key without one takes.
    pub(in crate::analysis::decompile) fn raise(&mut self, key: K, value: V) {
        if self.get(&key).is_none_or(|held| *held < value) {
            self.insert(key, value);
        }
    }

    /// Raises each entry to the one another map holds there, for facts that
    /// need only hold on some path.
    ///
    /// # Arguments
    ///
    /// * `other` - The other map.
    pub(in crate::analysis::decompile) fn join(&mut self, other: &Self) {
        let apart: Vec<(K, V)> = other.apart(self).map(|(&k, &v)| (k, v)).collect();
        for (k, v) in apart {
            self.raise(k, v);
        }
    }
}

impl<K: Copy + Ord, V: Clone + PartialEq> SharedMap<K, V> {
    /// Returns the entries another map does not hold alike, in key order.
    ///
    /// PERF: a run both maps share is passed over unread.
    ///
    /// # Arguments
    ///
    /// * `other` - The other map.
    pub(in crate::analysis::decompile) fn apart<'m>(
        &'m self,
        other: &'m Self,
    ) -> impl Iterator<Item = (&'m K, &'m V)> {
        self.runs()
            .iter()
            .filter(move |run| {
                let at = run.first().map(|(k, _)| other.run_of(k));
                let held = at.and_then(|at| other.runs().get(at));
                held.is_none_or(|held| !Arc::ptr_eq(held, run))
            })
            .flat_map(|run| run.iter())
            .filter(move |(k, v)| other.get(k) != Some(v))
            .map(|(k, v)| (k, v))
    }

    /// Keeps the entries another map holds alike.
    ///
    /// # Arguments
    ///
    /// * `other` - The other map.
    pub(in crate::analysis::decompile) fn meet(&mut self, other: &Self) {
        let gone: Vec<K> = self.apart(other).map(|(k, _)| *k).collect();
        for k in gone {
            self.remove(&k);
        }
    }
}

#[cfg(test)]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
mod tests {
    use std::collections::BTreeMap;
    use std::ops::Bound;
    use std::sync::Arc;

    use super::{RUN_MAX, SharedMap};
    use crate::analysis::decompile::verify::Rng;

    /// Drawn writes to maps copied from one another leave each with what an
    /// ordered map of its own holds: no write shows in a copy.
    #[test]
    fn copies_written_apart_agree_with_ordered_maps() {
        let mut draw = Rng(0x2545_f491_4f6c_dd1d);
        let mut maps: [SharedMap<usize, usize>; 3] = Default::default();
        let mut plain: [BTreeMap<usize, usize>; 3] = Default::default();
        let mut longest = 0;
        for step in 0..3000 {
            let (at, from, k) = (draw.below(3), draw.below(3), draw.below(500));
            match draw.below(100) {
                0..3 => (maps[at], plain[at]) = (maps[from].clone(), plain[from].clone()),
                3 => {
                    maps[at].retain(|k, v| (k + v) % 5 > 0);
                    plain[at].retain(|k, v| (*k + *v) % 5 > 0);
                }
                4..60 => {
                    maps[at].insert(k, step);
                    plain[at].insert(k, step);
                }
                _ => assert_eq!(maps[at].remove(&k), plain[at].remove(&k)),
            }
            let (low, high) = (k.min(draw.below(500)), k);
            for (map, plain) in maps.iter().zip(&plain) {
                assert!(map.iter().eq(plain), "{map:?} is not {plain:?}");
                assert_eq!(map.get(&k), plain.get(&k));
                assert_eq!(map.is_empty(), plain.is_empty());
                assert!(map.range(low..high).eq(plain.range(low..high)));
                let above = (Bound::Excluded(low), Bound::Unbounded);
                assert!(map.range(above).eq(plain.range(above)));
                longest = longest.max(map.runs().len());
            }
            assert_eq!(maps[at] == maps[from], plain[at] == plain[from]);
            let apart = plain[at]
                .iter()
                .filter(|&(k, v)| plain[from].get(k) != Some(v));
            assert!(maps[at].apart(&maps[from]).eq(apart));
            let mut met = maps[at].clone();
            met.meet(&maps[from]);
            let alike = plain[at]
                .iter()
                .filter(|&(k, v)| plain[from].get(k) == Some(v));
            assert!(met.iter().eq(alike));
        }
        assert!(longest > 4, "the maps held {longest} runs at most");
    }

    /// A map up to the longest run holds it alone, one that lost its last
    /// entry is empty again, and either takes the next.
    #[test]
    fn a_short_map_has_no_list_of_runs() {
        let last = RUN_MAX - 1;
        let mut map = SharedMap::default();
        for k in 0..RUN_MAX {
            map.insert(k, k + 7);
        }
        assert!(matches!(&map, SharedMap::One(run) if run.len() == RUN_MAX));
        let mut copy = map.clone();
        copy.insert(RUN_MAX, 1);
        assert!(matches!(&copy, SharedMap::Many(runs) if runs.len() == 2));
        assert_eq!((copy.get(&last), copy.get(&RUN_MAX)), (Some(&38), Some(&1)));
        assert_eq!((map.get(&last), map.get(&RUN_MAX)), (Some(&38), None));
        for mut emptied in [map, copy] {
            emptied.retain(|_, _| false);
            assert_eq!(emptied, SharedMap::Empty);
            emptied.insert(5, 6);
            assert!(emptied.iter().eq([(&5, &6)]));
        }
    }

    /// A write to a copy copies the one run it lands in, and a call that
    /// changes nothing copies none.
    #[test]
    fn a_write_to_a_copy_leaves_the_other_runs_shared() {
        let mut map = SharedMap::default();
        for k in 0..1000 {
            map.insert(2 * k, 2 * k);
        }
        let mut copy = map.clone();
        assert_eq!(copy.remove(&501), None);
        copy.retain(|k, v| k == v);
        copy.insert(500, 500);
        assert!(std::ptr::eq(copy.runs(), map.runs()));
        copy.insert(500, 7);
        let own = copy
            .runs()
            .iter()
            .filter(|run| !map.runs().iter().any(|r| Arc::ptr_eq(r, run)));
        assert_eq!(own.count(), 1);
        assert_eq!((map.get(&500), copy.get(&500)), (Some(&500), Some(&7)));
        assert_ne!(copy, map);
        assert!(copy.apart(&map).eq([(&500, &7)]));
        copy.insert(500, 500);
        assert_eq!(copy, map, "equal entries of unshared runs are equal");
        assert_eq!(copy.apart(&map).next(), None);
    }
}
