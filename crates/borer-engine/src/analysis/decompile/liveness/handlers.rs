//! Slot liveness over the edges only the exception runtime takes.

use std::collections::BTreeSet;

use super::{SlotLive, SlotRec, slot_liveness, widen_slots};
use crate::analysis::decompile::Ctx;

/// Finds the slots live at each block's entry, and those a handler of the
/// function may read ([`Ctx::handler_slots`]).
///
/// A protected block leads to its handlers as well as to its successors.
///
/// # Arguments
///
/// * `ctx` - The function's handlers and escape floor; its handler slots
///   are set here.
/// * `recorded` - The first dataflow round's block records, widened in
///   place ([`widen_slots`]).
/// * `succs` - Successor block indices per block.
///
/// # Returns
///
/// The live slots, or `None` when the request was cancelled first.
pub(in crate::analysis::decompile) fn settle_slots(
    ctx: &mut Ctx<'_>,
    recorded: &mut [SlotRec],
    succs: &[Vec<usize>],
) -> Option<SlotLive> {
    widen_slots(recorded);
    if ctx.eh_roots.is_empty() {
        return slot_liveness(recorded, succs);
    }
    let mut succs = succs.to_vec();
    for (root, feeders) in &ctx.eh_roots {
        for &p in feeders {
            succs[p].push(*root);
        }
    }
    ctx.handler_slots = read_by_handlers(ctx, recorded, &succs)?;
    slot_liveness(recorded, &succs)
}

/// Returns the slots live at the entry of some handler.
///
/// A call there at an unknown stack pointer reads the slots whose address
/// escaped, not every slot of the frame as it does for the liveness that
/// keeps stores: taken so, one such call would have every store of the
/// function written at once.
///
/// # Arguments
///
/// * `ctx` - The function's handlers and escape floor.
/// * `recorded` - The block records, widened ([`widen_slots`]).
/// * `succs` - Successor block indices per block, handlers included.
///
/// # Returns
///
/// The slots' offsets, or `None` when the request was cancelled first.
fn read_by_handlers(
    ctx: &Ctx<'_>,
    recorded: &[SlotRec],
    succs: &[Vec<usize>],
) -> Option<BTreeSet<i64>> {
    let handed: Vec<SlotRec> = recorded
        .iter()
        .map(|r| SlotRec {
            uses: r.uses.clone(),
            defs: r.defs.clone(),
            frame_reads: r.frame_reads.of_handed(ctx.escape_floor),
            ..SlotRec::default()
        })
        .collect();
    let live = slot_liveness(&handed, succs)?;
    let mut held = vec![0u64; live.words];
    for (root, _) in &ctx.eh_roots {
        for (h, row) in held.iter_mut().zip(&live.live[root * live.words..]) {
            *h |= row;
        }
    }
    let at = |i: usize| held[i / 64] & (1 << (i % 64)) != 0;
    let slots = live.universe.iter().enumerate();
    Some(slots.filter(|&(i, _)| at(i)).map(|(_, &o)| o).collect())
}
