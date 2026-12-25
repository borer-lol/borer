//! Slot liveness over the edges only the exception runtime takes, and the
//! slots the code it runs on the function's frame reads.

use std::collections::{BTreeMap, BTreeSet};

use super::{Live, SlotLive, SlotRec, slot_liveness, widen_slots};
use crate::analysis::Function;
use crate::analysis::decompile::guarded::Plan;
use crate::analysis::decompile::lift::{self, Env};
use crate::analysis::decompile::{Ctx, decode_blocks};
use crate::isa::x86::{FlowControl, InstructionInfoFactory, Mnemonic, OpKind, Register};

/// Finds the slots live at each block's entry and past its call
/// ([`Live::slots`], [`Live::past_calls`]), and those a handler may read
/// ([`Ctx::handler_slots`]).
///
/// A protected block leads to its handlers as well as to its successors.
/// Stores are kept as if a call at an unknown stack pointer read every slot,
/// one of which may be its argument. What such a call reads itself is no
/// more than the slots whose address escaped: taken to read every slot, one
/// call would have every store of the function written, old arguments
/// included.
///
/// # Arguments
///
/// * `ctx` - The function's handlers and escape floor; its handlers' slots
///   are set here.
/// * `live` - The liveness, whose slots are set here.
/// * `recorded` - The first dataflow round's block records, widened in
///   place ([`widen_slots`]), their calls then narrowed
///   ([`FrameReads::narrow_calls`](lift::FrameReads::narrow_calls)).
/// * `succs` - Successor block indices per block.
/// * `ins` - The round's state at each block's entry.
/// * `plan` - The function's guarded regions, for the functions the runtime
///   runs on its frame.
///
/// # Returns
///
/// `None` when the request was cancelled first.
pub(in crate::analysis::decompile) fn settle_slots(
    ctx: &mut Ctx<'_>,
    live: &mut Live,
    recorded: &mut [SlotRec],
    succs: &[Vec<usize>],
    ins: &[Env],
    plan: &Plan,
) -> Option<()> {
    widen_slots(recorded);
    ctx.handler_slots = read_by_funclets(ctx, recorded, ins, &plan.funclets);
    let mut succs = succs.to_vec();
    for (root, feeders) in &ctx.eh_roots {
        for &p in feeders {
            succs[p].push(*root);
        }
    }
    let every = slot_liveness(recorded, &succs)?;
    let mut narrowed = false;
    for r in recorded.iter_mut() {
        narrowed |= r.frame_reads.narrow_calls(ctx.escape_floor);
    }
    let roots: [Vec<usize>; 1] = [ctx.eh_roots.iter().map(|r| r.0).collect()];
    let past = |entries: &SlotLive| (entries.joined(&succs), entries.joined(&roots));
    let (exits, handlers) = if narrowed {
        past(&slot_liveness(recorded, &succs)?)
    } else {
        past(&every)
    };
    let slots = handlers.universe.iter().copied();
    ctx.handler_slots
        .extend(slots.filter(|&o| handlers.contains(0, o)));
    live.slots = Some(every);
    live.past_calls = Some(exits);
    Some(())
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
