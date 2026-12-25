//! The state the code only the exception runtime enters starts from, slot
//! liveness over the edges it takes, and the slots the code it runs on the
//! function's frame reads.

use std::collections::{BTreeMap, BTreeSet};

use super::{Live, SlotLive, SlotRec, slot_liveness, widen_slots};
use crate::analysis::Function;
use crate::analysis::decompile::expr::min_opt;
use crate::analysis::decompile::guarded::Plan;
use crate::analysis::decompile::lift::raising::{Depth, covered};
use crate::analysis::decompile::lift::region::Escapes;
use crate::analysis::decompile::lift::{self, Env};
use crate::analysis::decompile::{Ctx, decode_blocks};
use crate::isa::x86::{FlowControl, InstructionInfoFactory, Mnemonic, OpKind, Register};

/// The state a block only the exception runtime enters starts from: every
/// register and local its own value, on the frame the protected blocks
/// share, those of every `try` that resumes there.
///
/// The runtime restores the stack pointer of the frame it resumes, and
/// nothing a register held survives the throw that a reader may assume,
/// so only the stack pointer is carried and the addresses that escaped in
/// any protected block. Where unwind info states the frame, the stack pointer
/// is the one the protected instructions that may raise run with: nothing an
/// epilogue or a push does elsewhere matters, and an `alloca` before them
/// does. Where none may raise, it is the one all of them run with, and the one
/// the prologue leaves while none has run.
/// Where nothing states the frame, it is the one every protected block that
/// has run leaves, when they agree and none has an `alloca`.
///
/// # Arguments
///
/// * `ctx` - The function's context, for its roots.
/// * `b` - The block.
/// * `outs` - The OUT state of each block.
/// * `processed` - Which blocks have run.
/// * `recorded` - The record of each block's last run.
/// * `last` - The state the block started from before, once the dataflow
///   widens: a stack pointer that still moves then is unknown.
///
/// # Returns
///
/// The state, or `None` when the block is no such block.
pub(super) fn eh_env(
    ctx: &Ctx<'_>,
    b: usize,
    outs: &[Env],
    processed: &[bool],
    recorded: &[SlotRec],
    last: Option<&Env>,
) -> Option<Env> {
    let roots = ctx.eh_roots.iter().filter(|r| r.block == b);
    let stated = roots.clone().next()?.sp;
    let mut env = Env::unknown();
    let left = roots
        .clone()
        .flat_map(|r| &r.feeders)
        .filter(|&&p| processed.get(p).copied().unwrap_or(false))
        .filter_map(|&p| outs.get(p));
    env.escapes = left
        .clone()
        .map(|o| o.escapes)
        .fold(env.escapes, Escapes::join);
    let sp = if stated.is_some() {
        let at = |list: fn(&SlotRec) -> &[Depth]| {
            let depths = roots.clone().flat_map(move |root| {
                let feeders = root.feeders.iter().filter_map(move |&p| recorded.get(p));
                feeders.flat_map(move |r| covered(list(r), &root.ranges))
            });
            agreed(depths.map(|d| d.sp))
        };
        at(|r| &r.depths.raising)
            .or_else(|| at(|r| &r.depths.every))
            .unwrap_or(stated)
    } else {
        let fixed = left.clone().all(|o| o.allocas.is_empty());
        agreed(left.map(|o| o.sp)).flatten().filter(|_| fixed)
    };
    env.sp = sp.filter(|_| last.is_none_or(|l| l.sp == sp));
    Some(env)
}

/// Returns the stack pointer several places share.
///
/// # Arguments
///
/// * `sps` - The one at each place.
///
/// # Returns
///
/// `None` without a place, `Some(None)` where one is unknown or two differ.
fn agreed(mut sps: impl Iterator<Item = Option<i64>>) -> Option<Option<i64>> {
    let first = sps.next()?;
    Some(first.filter(|_| sps.all(|sp| sp == first)))
}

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
    plan: &Plan,
) -> Option<()> {
    widen_slots(recorded);
    ctx.handler_slots = read_by_funclets(ctx, recorded, plan)?;
    let mut succs = succs.to_vec();
    for root in &ctx.eh_roots {
        for &p in &root.feeders {
            succs[p].push(root.block);
        }
    }
    let every = slot_liveness(recorded, &succs)?;
    let mut narrowed = false;
    for r in recorded.iter_mut() {
        narrowed |= r.frame_reads.narrow_calls(ctx.escape_floor);
    }
    let roots: [Vec<usize>; 1] = [ctx.eh_roots.iter().map(|r| r.block).collect()];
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
/// * `plan` - The funclets and the frame they are handed.
///
/// # Returns
///
/// The slots' offsets, none where nothing says which frame that is, or
/// `None` when the request was cancelled first.
fn read_by_funclets(ctx: &Ctx<'_>, recorded: &[SlotRec], plan: &Plan) -> Option<BTreeSet<i64>> {
    let Some(given) = plan.handed else {
        return Some(BTreeSet::new());
    };
    let mut read = Accesses::default();
    for &entry in &plan.funclets {
        if crate::cancel::Cancel::raised() {
            return None;
        }
        if let Some(f) = ctx.analysis.function(entry) {
            frame_accesses(ctx, f, given, &mut read);
        }
    }
    let longest = read.named.values().copied().max().unwrap_or(0);
    let stores = recorded.iter().flat_map(|r| &r.stores);
    let reached = stores.filter(|&(&o, &bytes)| {
        let end = o.saturating_add(bytes);
        let mut near = read.named.range(o.saturating_sub(longest)..end);
        read.from.is_some_and(|low| end > low) || near.any(|(&at, &len)| at.saturating_add(len) > o)
    });
    Some(reached.map(|(&o, _)| o).collect())
}

/// What funclets access of their parent's frame, in its slot offsets.
#[derive(Debug, Default)]
struct Accesses {
    /// Each access at a fixed offset, with its length in bytes.
    named: BTreeMap<i64, i64>,
    /// The lowest address indexed, passed on or stored: whoever has it may
    /// read from there up, as from an address that escaped.
    from: Option<i64>,
}

/// Adds the accesses a funclet makes to its parent's frame.
///
/// The register the runtime hands it ([`Plan::handed`]) is followed through
/// the copies the funclet makes of it (`mov rbp, rdx`, `lea rbp,
/// [rdx+0x20]`) down the first block, and what a call preserves of them into
/// every other. A copy in a register a call preserves is the funclet's own
/// way to the frame. One anywhere else is there to be passed on (`lea rcx,
/// [rdx+0x20]; jmp ~T`), and so is an address stored, but for the frame
/// itself, which a prologue saves.
///
/// # Arguments
///
/// * `ctx` - The parent's context.
/// * `f` - The funclet.
/// * `given` - The register that holds the frame at its entry, and the slot
///   offset it stands for.
/// * `out` - Where they are added.
fn frame_accesses(ctx: &Ctx<'_>, f: &Function, given: (Register, i64), out: &mut Accesses) {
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
            let base = i.memory_base().full_register();
            let at = held
                .get(&base)
                .map(|b| b.saturating_add(crate::disasm::displacement(i, ctx.bitness)));
            let indexed = i.memory_index() != Register::None;
            let target = (i.op0_kind() == OpKind::Register).then(|| i.op0_register());
            let target = target.map(Register::full_register);
            let copied = match i.mnemonic() {
                Mnemonic::Mov if i.op1_kind() == OpKind::Register => {
                    held.get(&i.op1_register().full_register()).copied()
                }
                Mnemonic::Lea if !indexed => at,
                _ => None,
            };
            let kept = copied.is_some() && target.is_some_and(|r| saved.contains(&r));
            let saves = i.mnemonic() == Mnemonic::Push || i.op0_kind() == OpKind::Memory;
            let mut passed = at.filter(|_| indexed || i.mnemonic() == Mnemonic::Lea && !kept);
            if let Some(at) = at.filter(|_| !indexed && i.mnemonic() != Mnemonic::Lea) {
                let bytes = i64::try_from(i.memory_size().size()).unwrap_or(0);
                let bytes = if bytes == 0 { ctx.conv.word } else { bytes };
                let longest = out.named.entry(at).or_default();
                *longest = (*longest).max(bytes);
            }
            for used in factory.info(i).used_registers() {
                let r = used.register().full_register();
                let read = lift::access_reads(used.access()) && r != base && !kept;
                let value = held.get(&r).copied().filter(|_| read);
                passed = min_opt(passed, value.filter(|&o| !(saves && o == given.1)));
                if lift::access_writes(used.access()) {
                    held.remove(&r);
                }
            }
            out.from = min_opt(out.from, passed);
            if matches!(
                i.flow_control(),
                FlowControl::Call | FlowControl::IndirectCall
            ) {
                held.retain(|r, _| saved.contains(r));
            }
            if let (Some(r), Some(v)) = (target, copied) {
                held.insert(r, v);
            }
        }
        if b == 0 {
            held.retain(|r, _| saved.contains(r));
            start = held;
        }
    }
}
