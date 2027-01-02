//! Slot liveness: the frame slots read on some path from each block's entry,
//! by whose reads count.

use std::collections::BTreeMap;
use std::sync::Arc;

use super::{SlotLive, SlotRec, SlotUse, lift, settle_backward};

/// Whose reads of the frame keep a slot live, each a part of the one before.
#[derive(Debug, Clone, Copy)]
enum Reader {
    /// Anyone's: a call at an unknown stack pointer reads every slot, one of
    /// which may be its argument.
    Any,
    /// The function's and those of the callees it handed an address: such a
    /// call reads from the lowest slot whose address escaped up, and nothing
    /// when none did.
    Handed(Option<i64>),
    /// The function's own: no callee's, and a read at an index of no known
    /// bound sees the slots from where it starts up.
    Own,
}

impl Reader {
    /// Returns the offsets a read sees, from the first up to the end, which
    /// is past every offset when `None`.
    ///
    /// # Arguments
    ///
    /// * `seen` - What the lifter recorded of the read.
    ///
    /// # Returns
    ///
    /// `None` for a read that does not count.
    fn bounds(self, seen: &SlotUse) -> Option<(i64, Option<i64>)> {
        match (seen, self) {
            (&SlotUse::Window(lo, hi), _) => Some((lo, Some(hi))),
            (&SlotUse::All(start), Reader::Own) if start > i64::MIN => {
                Some((start, Some(i64::MAX)))
            }
            (SlotUse::All(_), _) | (SlotUse::Callee, Reader::Any) => Some((i64::MIN, None)),
            (&SlotUse::Escaped(lo), Reader::Any | Reader::Handed(_)) => Some((lo, None)),
            (SlotUse::Callee, Reader::Handed(floor)) => Some((floor?, None)),
            (SlotUse::Escaped(_) | SlotUse::Callee, Reader::Own) => None,
        }
    }
}

/// Computes backward liveness over slot offsets, for each [`Reader`].
///
/// A call reads whatever a callee may see (the argument window, or
/// everything once an address escaped), minus what the block already wrote
/// before the call.
///
/// A raised cancel flag ([`crate::cancel::Cancel`]) stops the iteration
/// before the next block, as it stops the dataflow.
///
/// PERF: the sets are bit vectors over the offsets the blocks touch, one
/// word per 64 of them, so a function of a thousand blocks ORs words
/// instead of merging trees. The blocks settle from a worklist
/// ([`settle_backward`]); a row only gains bits as its successors' do, so
/// the fixpoint is the least one above the uses. The readers settle in one
/// walk: no bit of one depends on another's, so each reaches the fixpoint it
/// has alone, and the offsets, the stores and the worklist are built once.
/// Readers share an answer when they agree on every read. With no offsets
/// to mark, all three share the empty answer without walking the graph.
///
/// # Arguments
///
/// * `recorded` - Per-block slot accesses from a dataflow round, widened
///   ([`widen_slots`](super::widen_slots)).
/// * `succs` - Successor block indices per block.
/// * `floor` - The lowest slot whose address escaped ([`Reader::Handed`]).
///
/// # Returns
///
/// For every block, the slots live at its entry for [`Reader::Any`],
/// [`Reader::Handed`] and [`Reader::Own`], one shared where two readers
/// agree on every read, or `None` when the request was cancelled first:
/// every slot then counts as live.
pub(super) fn slot_liveness(
    recorded: &[SlotRec],
    succs: &[Vec<usize>],
    floor: Option<i64>,
) -> Option<[Arc<SlotLive>; 3]> {
    let touched = recorded.iter().flat_map(|r| r.uses.iter().chain(&r.defs));
    let mut universe: Vec<i64> = touched.copied().collect();
    if universe.is_empty() {
        if !succs.is_empty() && crate::cancel::Cancel::raised() {
            return None;
        }
        let empty = Arc::new(SlotLive {
            universe: Arc::default(),
            words: 0,
            live: Vec::new(),
        });
        return Some([Arc::clone(&empty), Arc::clone(&empty), empty]);
    }
    universe.sort_unstable();
    universe.dedup();
    let words = universe.len().div_ceil(64);
    let mut defs = vec![0u64; recorded.len() * words];
    let agree = |a: Reader, b: Reader| {
        let mut reads = recorded.iter().flat_map(|r| r.frame_reads.reads());
        reads.all(|(seen, _)| a.bounds(seen) == b.bounds(seen))
    };
    let mut live: Vec<(Reader, Vec<u64>)> = Vec::new();
    let sets = [Reader::Any, Reader::Handed(floor), Reader::Own].map(|reader| {
        if live.last().is_none_or(|(last, _)| !agree(*last, reader)) {
            live.push((reader, defs.clone()));
        }
        live.len() - 1
    });
    for (b, r) in recorded.iter().enumerate() {
        for (reader, live) in &mut live {
            let row = &mut live[b * words..(b + 1) * words];
            frame_bits(row, &universe, &r.frame_reads, *reader);
        }
        let bit = |o: &i64| {
            let i = universe.binary_search(o).ok()?;
            Some((b * words + i / 64, 1u64 << (i % 64)))
        };
        for (at, bit) in r.uses.iter().filter_map(bit) {
            for (_, live) in &mut live {
                live[at] |= bit;
            }
        }
        for (at, bit) in r.defs.iter().filter_map(bit) {
            defs[at] |= bit;
        }
    }
    let mut out = vec![0u64; words];
    settle_backward(succs, |b, next| {
        let row = b * words..(b + 1) * words;
        let mut changed = false;
        for (_, live) in &mut live {
            out.fill(0);
            for &s in next {
                for (o, l) in out.iter_mut().zip(&live[s * words..(s + 1) * words]) {
                    *o |= l;
                }
            }
            let kept = out.iter().zip(&defs[row.clone()]).map(|(o, d)| o & !d);
            for (inn, kept) in live[row.clone()].iter_mut().zip(kept) {
                changed |= kept & !*inn != 0;
                *inn |= kept;
            }
        }
        changed
    })?;
    let universe: Arc<[i64]> = universe.into();
    let live: Vec<Arc<SlotLive>> = live
        .into_iter()
        .map(|(_, live)| {
            Arc::new(SlotLive {
                universe: Arc::clone(&universe),
                words,
                live,
            })
        })
        .collect();
    Some(sets.map(|n| Arc::clone(&live[n])))
}

/// Sets in a block's row the slots its frame reads see that its stores
/// before them do not cover whole.
///
/// A slot counts at the first read whose window holds it: the stores only
/// grow, so a slot covered then is covered at every later read as well.
/// The windows are ranges of the sorted offsets, so each read claims the
/// runs no earlier read did, a word at a time.
///
/// # Arguments
///
/// * `row` - The block's row of uses, zero so far; bit `i` stands for
///   `universe[i]`.
/// * `universe` - The offsets the blocks touch, ascending.
/// * `frame` - The block's frame reads, widened ([`widen_slots`](super::widen_slots)).
/// * `reader` - Whose reads count.
fn frame_bits(row: &mut [u64], universe: &[i64], frame: &lift::FrameReads, reader: Reader) {
    let mut held: BTreeMap<usize, usize> = BTreeMap::new();
    let mut claims: BTreeMap<usize, (usize, lift::StoreCount)> = BTreeMap::new();
    for (seen, before) in frame.reads() {
        let Some((lo, hi)) = reader.bounds(seen) else {
            continue;
        };
        let below = |end: i64| universe.partition_point(|&o| o < end);
        let (a, b) = (below(lo), hi.map_or(universe.len(), below));
        if a >= b {
            continue;
        }
        let mut met: Vec<(usize, usize)> = held
            .range(..=a)
            .next_back()
            .filter(|&(_, &e)| e >= a)
            .map(|(&s, &e)| (s, e))
            .into_iter()
            .collect();
        met.extend(held.range(a + 1..=b).map(|(&s, &e)| (s, e)));
        let mut at = a;
        for &(s, e) in &met {
            if s > at {
                claims.insert(at, (s, *before));
            }
            at = at.max(e);
            held.remove(&s);
        }
        if at < b {
            claims.insert(at, (b, *before));
        }
        let first = met.first().map_or(a, |&(s, _)| s.min(a));
        let last = met.last().map_or(b, |&(_, e)| e.max(b));
        held.insert(first, last);
    }
    if claims.is_empty() {
        return;
    }
    for (&from, &(to, _)) in &claims {
        let mut i = from;
        while i < to {
            let (word, bit) = (i / 64, i % 64);
            let n = (to - i).min(64 - bit);
            if let Some(w) = row.get_mut(word) {
                *w |= (u64::MAX >> (64 - n)) << bit;
            }
            i += n;
        }
    }
    for (&o, &t) in frame.covered() {
        let Ok(i) = universe.binary_search(&o) else {
            continue;
        };
        if let Some((_, &(to, before))) = claims.range(..=i).next_back()
            && i < to
            && t <= before
            && let Some(w) = row.get_mut(i / 64)
        {
            *w &= !(1 << (i % 64));
        }
    }
}
