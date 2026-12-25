//! Slot liveness over the edges only the exception runtime takes, and the
//! slots the code it runs on the function's frame reads.

use std::collections::{BTreeMap, BTreeSet};

use super::{SlotLive, SlotRec, slot_liveness, widen_slots};
use crate::analysis::Function;
use crate::analysis::decompile::lift::{self, Env};
use crate::analysis::decompile::{Ctx, decode_blocks};
use crate::isa::x86::{FlowControl, InstructionInfoFactory, Mnemonic, OpKind, Register};

/// The slots some code of the function may read by name, which says where a
/// pending store has to be in the text.
#[derive(Debug, Clone, Default)]
pub(in crate::analysis::decompile) struct SlotReaders {
    /// Those a handler may read, in the function or a funclet of it: any instruction before it may be the one
    /// that throws, so a store to one is written where it happens
    /// (`Exec::slot_write`).
    pub(in crate::analysis::decompile) handlers: BTreeSet<i64>,
    /// Those a block reads before it writes them, `None` until the first
    /// dataflow round has found them: a call that makes any other unknown
    /// loses nothing (`Exec::kept_past_call`).
    pub(in crate::analysis::decompile) blocks: Option<BTreeSet<i64>>,
}

/// Finds the slots live at each block's entry, and who reads the function's
/// slots ([`SlotReaders`]).
///
/// A protected block leads to its handlers as well as to its successors.
///
/// # Arguments
///
/// * `ctx` - The function's handlers and escape floor; its slot readers are
///   set here.
/// * `recorded` - The first dataflow round's block records, widened in
///   place ([`widen_slots`]).
/// * `succs` - Successor block indices per block.
/// * `ins` - The round's state at each block's entry.
/// * `funclets` - The functions the runtime runs on this one's frame.
///
/// # Returns
///
/// The live slots, or `None` when the request was cancelled first.
pub(in crate::analysis::decompile) fn settle_slots(
    ctx: &mut Ctx<'_>,
    recorded: &mut [SlotRec],
    succs: &[Vec<usize>],
    ins: &[Env],
    funclets: &BTreeSet<u64>,
) -> Option<SlotLive> {
    widen_slots(recorded);
    let read = recorded.iter().flat_map(|r| r.uses.iter().copied());
    ctx.slot_readers.blocks = Some(read.collect());
    ctx.slot_readers.handlers = read_by_funclets(ctx, recorded, ins, funclets);
    if ctx.eh_roots.is_empty() {
        return slot_liveness(recorded, succs);
    }
    let mut succs = succs.to_vec();
    for (root, feeders) in &ctx.eh_roots {
        for &p in feeders {
            succs[p].push(*root);
        }
    }
    let inline = read_by_handlers(ctx, recorded, &succs)?;
    ctx.slot_readers.handlers.extend(inline);
    slot_liveness(recorded, &succs)
}

/// Returns the stored slots the function's funclets read or point at.
///
/// # Arguments
///
/// * `ctx` - The function's context.
/// * `recorded` - The block records, for the stores.
/// * `ins` - The state at each block's entry.
/// * `funclets` - The funclets' entries.
///
/// # Returns
///
/// The slots' offsets, none where the frame's depth is unknown.
fn read_by_funclets(
    ctx: &Ctx<'_>,
    recorded: &[SlotRec],
    ins: &[Env],
    funclets: &BTreeSet<u64>,
) -> BTreeSet<i64> {
    let depth = ins.iter().filter_map(|e| e.sp).min();
    let given = match ctx.program.arch.bitness() {
        Some(64) => depth.map(|sp| (Register::RDX, sp)),
        Some(_) => Some((Register::RBP, -ctx.conv.word)),
        None => None,
    };
    let Some(given) = given.filter(|_| !funclets.is_empty()) else {
        return BTreeSet::new();
    };
    let mut read: BTreeMap<i64, i64> = BTreeMap::new();
    for f in funclets.iter().filter_map(|&e| ctx.analysis.function(e)) {
        frame_accesses(ctx, f, given, &mut read);
    }
    let longest = read.values().copied().max().unwrap_or(0);
    let stores = recorded.iter().flat_map(|r| &r.stores);
    stores
        .filter(|&(&o, &bytes)| {
            read.range(o.saturating_sub(longest)..o.saturating_add(bytes))
                .any(|(&at, &len)| at.saturating_add(len) > o)
        })
        .map(|(&o, _)| o)
        .collect()
}

/// Adds the accesses a funclet makes to its parent's frame, each at its
/// offset in the parent with its length in bytes.
///
/// The runtime hands a 64-bit funclet the frame in `rdx`, the parent's
/// stack pointer as its prologue left it, and a 32-bit one the parent's
/// `ebp`. The register is followed through the copies the funclet makes of
/// it (`mov rbp, rdx`, `lea rbp, [rdx+0x20]`) down the first block, and
/// what a call preserves of them into every other. An address taken stands
/// for the word there, the least a cleanup handed it reads.
///
/// # Arguments
///
/// * `ctx` - The parent's context.
/// * `f` - The funclet.
/// * `given` - The register that holds the frame at its entry, and the slot
///   offset it stands for.
/// * `out` - Where they are added.
fn frame_accesses(
    ctx: &Ctx<'_>,
    f: &Function,
    given: (Register, i64),
    out: &mut BTreeMap<i64, i64>,
) {
    let mut factory = InstructionInfoFactory::new();
    let saved: Vec<Register> = ctx
        .conv
        .callee_saved
        .iter()
        .map(|r| r.full_register())
        .collect();
    let mut start: BTreeMap<Register, i64> = BTreeMap::from([given]);
    for (b, code) in decode_blocks(ctx, f).iter().enumerate() {
        let mut held = start.clone();
        for i in code {
            let base = held.get(&i.memory_base().full_register());
            let at = base
                .filter(|_| i.memory_index() == Register::None)
                .map(|b| b.saturating_add(crate::disasm::displacement(i, ctx.bitness)));
            if let Some(at) = at {
                let bytes = i64::try_from(i.memory_size().size()).unwrap_or(0);
                let bytes = if bytes == 0 { ctx.conv.word } else { bytes };
                let longest = out.entry(at).or_default();
                *longest = (*longest).max(bytes);
            }
            let copied = match i.mnemonic() {
                Mnemonic::Mov if i.op1_kind() == OpKind::Register => {
                    held.get(&i.op1_register().full_register()).copied()
                }
                Mnemonic::Lea => at,
                _ => None,
            };
            for used in factory.info(i).used_registers() {
                if lift::access_writes(used.access()) {
                    held.remove(&used.register().full_register());
                }
            }
            if matches!(
                i.flow_control(),
                FlowControl::Call | FlowControl::IndirectCall
            ) {
                held.retain(|r, _| saved.contains(r));
            }
            if let Some(v) = copied.filter(|_| i.op0_kind() == OpKind::Register) {
                held.insert(i.op0_register().full_register(), v);
            }
        }
        if b == 0 {
            held.retain(|r, _| saved.contains(r));
            start = held;
        }
    }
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
