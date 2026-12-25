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
    ConditionCode, FlowControl, Instruction, InstructionInfoFactory, Mnemonic, OpAccess, OpKind,
    Register,
};
use crate::num::lo32;

/// How often [`frame_accesses`] runs a funclet's blocks, for each block.
///
/// A block runs again for a register or an offset another path adds, so only
/// a loop that steps an address down comes this far.
const VISITS_MAX: usize = 16;

/// The largest mask that proves an index not negative ([`Registers::counts`]):
/// eight times it, the largest scale, is positive in 32 bits too.
const INDEX_MAX: u64 = 0x0fff_ffff;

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
    /// An address that may be any of the frame.
    const ANYWHERE: Held = Held::From(i64::MIN);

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

/// What the registers of a funclet hold at a point.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
struct Registers {
    /// The full registers that hold an address in the parent's frame on some
    /// path, with the address.
    frame: BTreeMap<Register, Held>,
    /// Those that hold on every path an index that is not negative, scaled
    /// or not.
    index: BTreeSet<Register>,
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
        self.index.retain(|r| other.index.contains(r));
        self
    }

    /// Returns the frame address an instruction's memory operand names.
    ///
    /// Either register may be the address where the other is not scaled. An
    /// index reaches up from it when it is proven not negative, and anywhere
    /// otherwise, as a frame address scaled or added to another does.
    ///
    /// # Arguments
    ///
    /// * `i` - The instruction.
    /// * `bitness` - 32 or 64.
    fn place(&self, i: &Instruction, bitness: u32) -> Option<Held> {
        let [base, index] = [i.memory_base(), i.memory_index()].map(Register::full_register);
        let at = |r: Register| self.frame.get(&r).copied();
        let (address, by) = match (at(base), at(index)) {
            (None, None) => return None,
            (Some(address), None) => (address, index),
            (None, Some(address)) if i.memory_index_scale() == 1 => (address, base),
            (None | Some(_), Some(_)) => return Some(Held::ANYWHERE),
        };
        let address = address.moved(crate::disasm::displacement(i, bitness));
        Some(if by == Register::None {
            address
        } else if self.index.contains(&by) {
            Held::From(address.low())
        } else {
            Held::ANYWHERE
        })
    }

    /// Returns the frame address an instruction leaves in the register it
    /// writes: a copy, one a constant away, or either of the two a conditional
    /// move chooses from.
    ///
    /// # Arguments
    ///
    /// * `i` - The instruction, its first operand that register.
    /// * `place` - What its memory operand names ([`Registers::place`]).
    fn result(&self, i: &Instruction, place: Option<Held>) -> Option<Held> {
        let held = |r: Register| self.frame.get(&r.full_register()).copied();
        if i.condition_code() != ConditionCode::None {
            let source = held(i.op1_register()).filter(|_| i.op1_kind() == OpKind::Register);
            return match (held(i.op0_register()), source) {
                (Some(old), Some(new)) => Some(old.joined(new)),
                (old, new) => old.or(new),
            };
        }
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

    /// Returns the lowest slot offset whoever an address is passed on to may
    /// read from.
    ///
    /// The address of a local gives the slots from there up. The frame
    /// itself gives every slot, since a body outlined on it reads locals
    /// below it (`lea rbp, [rdx+0x40]; mov rdx, rbp; call ?fin$0` reads
    /// `[rdx-4]`). The frame is the address the runtime hands over, and the
    /// one the funclet has in `rbp`, where it restores its parent's frame
    /// register.
    ///
    /// # Arguments
    ///
    /// * `address` - The address.
    /// * `home` - The offset the runtime hands over.
    fn passed(&self, address: Held, home: i64) -> i64 {
        if address == Held::At(home) || self.frame.get(&Register::RBP) == Some(&address) {
            i64::MIN
        } else {
            address.low()
        }
    }

    /// Tells whether an instruction leaves an index that is not negative in
    /// the register it writes.
    ///
    /// A 32-bit write clears the upper half of a 64-bit register. In 32-bit
    /// code, where the address wraps, only a small one counts: a byte or a
    /// word widened, or a value under a mask of [`INDEX_MAX`] at most.
    ///
    /// # Arguments
    ///
    /// * `i` - The instruction, its first operand that register, four bytes
    ///   or more.
    /// * `bitness` - 32 or 64.
    fn counts(&self, i: &Instruction, bitness: u32) -> bool {
        if bitness == 64 && i.op0_register().is_gpr32() {
            return true;
        }
        match i.mnemonic() {
            Mnemonic::Movzx => true,
            Mnemonic::And => i.try_immediate(1).is_ok_and(|mask| mask <= INDEX_MAX),
            Mnemonic::Mov if i.op1_kind() == OpKind::Register => {
                self.index.contains(&i.op1_register().full_register())
            }
            _ => false,
        }
    }
}

/// The walk of a funclet's instructions, for what they access of its
/// parent's frame.
struct Walk {
    /// The registers a call preserves, whole.
    saved: Vec<Register>,
    /// The register the runtime hands the frame in, and the slot offset it
    /// stands for ([`Plan::handed`]).
    given: (Register, i64),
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
    /// rcx, [rdx+0x20]; jmp ~T`), and so is an address stored, but for
    /// the frame in the 64-bit register it comes in, which a prologue saves.
    /// One an instruction computes another value from (`add rdx, rax`) may be
    /// anywhere after it.
    ///
    /// A 32-bit funclet that moves `ebp` was handed the end of its parent's
    /// registration, not the parent's `ebp` (LLVM's start with `add ebp,
    /// 12`), and nothing here states which slot that is, so it may read any.
    ///
    /// # Arguments
    ///
    /// * `i` - The instruction.
    /// * `held` - What the registers hold, before it and then after it.
    /// * `out` - Where its accesses are added.
    fn step(&mut self, i: &Instruction, held: &mut Registers, out: &mut Accesses) {
        let (given, home) = self.given;
        let place = held.place(i, self.bitness);
        let target = (i.op0_kind() == OpKind::Register).then(|| i.op0_register());
        let wide = target.filter(|r| r.size() >= 4);
        let result = wide.and_then(|r| Some((r.full_register(), held.result(i, place)?)));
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
            out.reach(held.passed(address, home));
        }
        let saves = self.bitness == 64
            && (i.mnemonic() == Mnemonic::Push || i.op0_kind() == OpKind::Memory);
        let addressing = [i.memory_base(), i.memory_index()].map(Register::full_register);
        let info = self.factory.info(i);
        let operand = |r: Register| {
            (0..i.op_count()).any(|n| {
                i.op_kind(n) == OpKind::Register
                    && i.op_register(n).full_register() == r
                    && lift::access_reads(info.op_access(n))
            })
        };
        let computes =
            target.is_some_and(Register::is_gpr) && lift::access_writes(info.op0_access());
        let sure = matches!(info.op0_access(), OpAccess::Write | OpAccess::ReadWrite);
        let index = wide.filter(|_| sure && held.counts(i, self.bitness));
        let used = info.used_registers();
        for r in used.iter().filter(|u| lift::access_reads(u.access())) {
            let r = r.register().full_register();
            let read = result.is_none() && (!addressing.contains(&r) || operand(r));
            let Some(&address) = held.frame.get(&r).filter(|_| read) else {
                continue;
            };
            if computes {
                out.reach(i64::MIN);
            } else if !(saves && (r, address) == (given, Held::At(home))) {
                out.reach(held.passed(address, home));
            }
        }
        for u in used.iter().filter(|u| lift::access_writes(u.access())) {
            let r = u.register().full_register();
            if self.bitness == 32 && r == Register::RBP {
                out.reach(i64::MIN);
            }
            if matches!(u.access(), OpAccess::Write | OpAccess::ReadWrite) {
                held.frame.remove(&r);
            }
            held.index.remove(&r);
        }
        if matches!(
            i.flow_control(),
            FlowControl::Call | FlowControl::IndirectCall
        ) {
            held.frame.retain(|r, _| self.saved.contains(r));
            held.index.retain(|r| self.saved.contains(r));
        }
        held.frame.extend(result);
        held.index.extend(index.map(Register::full_register));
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
    let saved = ctx.conv.callee_saved.iter().map(|r| r.full_register());
    let mut walk = Walk {
        saved: saved.collect(),
        given,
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
            frame: BTreeMap::from([(given.0, Held::At(given.1))]),
            index: BTreeSet::new(),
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

#[cfg(test)]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
mod tests {
    use super::{Accesses, Register, frame_accesses};
    use crate::analysis::decompile::new_ctx;
    use crate::analysis::decompile::verify_testing::{AT, image};
    use crate::analysis::{Analysis, Overlay};
    use crate::program::Arch;

    /// Returns the fixed accesses, each with its length, and the lowest
    /// offset anything else reads from, of a 32-bit funclet handed an `ebp`
    /// that points at slot offset -4.
    ///
    /// # Arguments
    ///
    /// * `body` - Its instructions.
    fn accesses_32(body: &[u8]) -> (Vec<(i64, i64)>, Option<i64>) {
        let mut code = body.to_vec();
        code.resize(body.len().next_multiple_of(4), 0xcc);
        let words = code.as_chunks::<4>().0.iter().copied();
        let p = image(
            Arch::X86,
            &words.map(u32::from_le_bytes).collect::<Vec<_>>(),
        );
        let analysis = Analysis::compute(&p);
        let overlay = Overlay::default();
        let f = analysis.function(AT).expect("the entry is a function");
        let starts = f.blocks.iter().map(|b| b.start).collect();
        let ctx = new_ctx(&p, &analysis, &overlay, f, 32, starts, &[]);
        let mut out = Accesses::default();
        frame_accesses(&ctx, f, (Register::RBP, -4), &mut out).expect("nothing cancels it");
        (out.named.into_iter().collect(), out.from)
    }

    /// A 32-bit funclet names a slot only off the `ebp` it was handed, and
    /// an index bounds its reads only when it is small: a 32-bit write
    /// proves nothing there.
    #[test]
    fn a_32_bit_funclet_names_no_slot_by_a_guess() {
        let named = [
            0x8b, 0x45, 0xec, // ASM: mov eax, [ebp-0x14]
            0xc3, // ASM: ret
        ];
        let moved = [
            0x83, 0xc5, 0x0c, // ASM: add ebp, 12
            0x8b, 0x45, 0xec, // ASM: mov eax, [ebp-0x14]
            0xc3, // ASM: ret
        ];
        let copied = [
            0x89, 0xc8, // ASM: mov eax, ecx
            0x8b, 0x44, 0x85, 0xe0, // ASM: mov eax, [ebp+eax*4-0x20]
            0xc3, // ASM: ret
        ];
        let widened = [
            0x0f, 0xb6, 0xc1, // ASM: movzx eax, cl
            0x8b, 0x44, 0x85, 0xe0, // ASM: mov eax, [ebp+eax*4-0x20]
            0xc3, // ASM: ret
        ];
        assert_eq!(accesses_32(&named), (vec![(-0x18, 4)], None));
        assert_eq!(accesses_32(&moved).1, Some(i64::MIN));
        assert_eq!(accesses_32(&copied), (vec![], Some(i64::MIN)));
        assert_eq!(accesses_32(&widened), (vec![], Some(-0x24)));
    }
}
