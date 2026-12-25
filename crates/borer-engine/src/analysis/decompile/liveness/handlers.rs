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
use crate::isa::x86::{
    FlowControl, Instruction, InstructionInfoFactory, Mnemonic, OpKind, Register,
};
use crate::num::lo32;

/// How often [`frame_accesses`] runs a funclet's blocks, for each block.
///
/// A block runs again for a register or an offset another path adds, so only
/// a loop that steps an address down comes this far.
const VISITS_MAX: usize = 16;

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
            frame_accesses(ctx, f, given, &mut read)?;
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

impl Accesses {
    /// Counts every slot from an offset up as read.
    ///
    /// # Arguments
    ///
    /// * `low` - The offset.
    fn reach(&mut self, low: i64) {
        self.from = min_opt(self.from, Some(low));
    }
}

/// An address in the parent's frame a funclet's register holds.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Held {
    /// That of a slot offset.
    At(i64),
    /// One of no known offset, with the lowest it may be.
    From(i64),
}

impl Held {
    /// Returns the lowest offset it may be.
    fn low(self) -> i64 {
        match self {
            Held::At(low) | Held::From(low) => low,
        }
    }

    /// Returns the address a constant further up.
    ///
    /// # Arguments
    ///
    /// * `by` - The constant.
    fn moved(self, by: i64) -> Held {
        match self {
            Held::At(o) => Held::At(o.saturating_add(by)),
            Held::From(low) => Held::From(low.saturating_add(by)),
        }
    }

    /// Returns what a register holds that holds either address, each on a
    /// path of its own.
    ///
    /// # Arguments
    ///
    /// * `other` - The other address.
    fn joined(self, other: Held) -> Held {
        if self == other {
            self
        } else {
            Held::From(self.low().min(other.low()))
        }
    }
}

/// The registers of a funclet that hold an address in its parent's frame on
/// some path to a point.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
struct Registers {
    /// Each full register, with the address.
    frame: BTreeMap<Register, Held>,
}

impl Registers {
    /// Returns what they hold where two paths meet.
    ///
    /// # Arguments
    ///
    /// * `other` - What they hold on the other path.
    fn joined(mut self, other: &Registers) -> Registers {
        for (&r, &held) in &other.frame {
            let entry = self.frame.entry(r).or_insert(held);
            *entry = entry.joined(held);
        }
        self
    }

    /// Returns the frame address an instruction's memory operand names.
    ///
    /// # Arguments
    ///
    /// * `i` - The instruction.
    /// * `bitness` - 32 or 64.
    fn place(&self, i: &Instruction, bitness: u32) -> Option<Held> {
        let base = self.frame.get(&i.memory_base().full_register())?;
        let at = base.moved(crate::disasm::displacement(i, bitness));
        Some(match i.memory_index() {
            Register::None => at,
            _ => Held::From(at.low()),
        })
    }

    /// Returns the frame address an instruction leaves in the register it
    /// writes: a copy, or one a constant away.
    ///
    /// # Arguments
    ///
    /// * `i` - The instruction, its first operand that register.
    /// * `place` - What its memory operand names ([`Registers::place`]).
    fn result(&self, i: &Instruction, place: Option<Held>) -> Option<Held> {
        let held = |r: Register| self.frame.get(&r.full_register()).copied();
        let constant = || {
            let by = i.try_immediate(1).ok()?;
            Some(match i.op0_register().size() {
                4 => i64::from(lo32(by).cast_signed()),
                _ => by.cast_signed(),
            })
        };
        let by = match i.mnemonic() {
            Mnemonic::Lea => return place,
            Mnemonic::Mov if i.op1_kind() == OpKind::Register => return held(i.op1_register()),
            Mnemonic::Add => constant()?,
            Mnemonic::Sub => constant()?.saturating_neg(),
            Mnemonic::Inc => 1,
            Mnemonic::Dec => -1,
            _ => return None,
        };
        held(i.op0_register()).map(|h| h.moved(by))
    }
}

/// The walk of a funclet's instructions, for what they access of its
/// parent's frame.
struct Walk {
    /// The registers a call preserves, whole.
    saved: Vec<Register>,
    /// The frame the runtime hands over ([`Plan::handed`]), a slot offset.
    home: i64,
    /// 32 or 64.
    bitness: u32,
    /// A word's size in bytes.
    word: i64,
    /// Tells which registers an instruction reads and writes.
    factory: InstructionInfoFactory,
}

impl Walk {
    /// Runs one instruction.
    ///
    /// An address left in a register a call preserves is the funclet's own
    /// way to the frame. One anywhere else is there to be passed on (`lea
    /// rcx, [rdx+0x20]; jmp ~T`), and so is an address stored, but for the
    /// frame itself, which a prologue saves.
    ///
    /// # Arguments
    ///
    /// * `i` - The instruction.
    /// * `held` - What the registers hold, before it and then after it.
    /// * `out` - Where its accesses are added.
    fn step(&mut self, i: &Instruction, held: &mut Registers, out: &mut Accesses) {
        let place = held.place(i, self.bitness);
        let target = (i.op0_kind() == OpKind::Register).then(|| i.op0_register());
        let result = target
            .filter(|r| r.size() >= 4)
            .and_then(|r| Some((r.full_register(), held.result(i, place)?)));
        match place.filter(|_| i.mnemonic() != Mnemonic::Lea) {
            Some(Held::At(at)) => {
                let bytes = i64::try_from(i.memory_size().size()).unwrap_or(0);
                let bytes = if bytes == 0 { self.word } else { bytes };
                let longest = out.named.entry(at).or_default();
                *longest = (*longest).max(bytes);
            }
            Some(Held::From(low)) => out.reach(low),
            None => {}
        }
        if let Some((_, address)) = result.filter(|(r, _)| !self.saved.contains(r)) {
            out.reach(address.low());
        }
        let saves = i.mnemonic() == Mnemonic::Push || i.op0_kind() == OpKind::Memory;
        let base = i.memory_base().full_register();
        let used = self.factory.info(i).used_registers();
        for r in used.iter().filter(|u| lift::access_reads(u.access())) {
            let r = r.register().full_register();
            let Some(&address) = held.frame.get(&r).filter(|_| r != base && result.is_none())
            else {
                continue;
            };
            if !(saves && address == Held::At(self.home)) {
                out.reach(address.low());
            }
        }
        for r in used.iter().filter(|u| lift::access_writes(u.access())) {
            held.frame.remove(&r.register().full_register());
        }
        if matches!(
            i.flow_control(),
            FlowControl::Call | FlowControl::IndirectCall
        ) {
            held.frame.retain(|r, _| self.saved.contains(r));
        }
        held.frame.extend(result);
    }
}

/// Adds the accesses a funclet makes to its parent's frame.
///
/// The register the runtime hands it ([`Plan::handed`]) is followed through
/// the copies the funclet makes of it (`mov rbp, rdx`, `lea rbp,
/// [rdx+0x20]`) along the edges between its blocks, until a write or a call
/// removes them. Every slot counts as read when the walk is cut short
/// ([`VISITS_MAX`]), and for a block no edge leads to, whose registers
/// nothing states.
///
/// # Arguments
///
/// * `ctx` - The parent's context.
/// * `f` - The funclet.
/// * `given` - The register that holds the frame at its entry, and the slot
///   offset it stands for.
/// * `out` - Where they are added.
///
/// # Returns
///
/// `None` when the request was cancelled first.
fn frame_accesses(
    ctx: &Ctx<'_>,
    f: &Function,
    given: (Register, i64),
    out: &mut Accesses,
) -> Option<()> {
    let (register, home) = given;
    let saved = ctx.conv.callee_saved.iter().map(|r| r.full_register());
    let mut walk = Walk {
        saved: saved.collect(),
        home,
        bitness: ctx.bitness,
        word: ctx.conv.word,
        factory: InstructionInfoFactory::new(),
    };
    let code = decode_blocks(ctx, f);
    let block_at = |va: &u64| f.blocks.binary_search_by_key(va, |b| b.start).ok();
    let mut starts: Vec<Option<Registers>> = vec![None; f.blocks.len()];
    let mut todo: BTreeSet<usize> = block_at(&f.entry).into_iter().collect();
    for &b in &todo {
        starts[b] = Some(Registers {
            frame: BTreeMap::from([(register, Held::At(home))]),
        });
    }
    let mut left = f.blocks.len().saturating_mul(VISITS_MAX);
    while left > 0
        && let Some(b) = todo.pop_first()
    {
        if crate::cancel::Cancel::raised() {
            return None;
        }
        left -= 1;
        let mut held = starts[b].clone().unwrap_or_default();
        for i in &code[b] {
            walk.step(i, &mut held, out);
        }
        for s in f.blocks[b].successors.iter().filter_map(block_at) {
            let start = match starts[s].clone() {
                Some(start) => start.joined(&held),
                None => held.clone(),
            };
            if starts[s].as_ref() != Some(&start) {
                starts[s] = Some(start);
                todo.insert(s);
            }
        }
    }
    if !todo.is_empty() || starts.iter().any(Option::is_none) {
        out.reach(i64::MIN);
    }
    Some(())
}
