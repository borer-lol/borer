//! The state the code only the exception runtime enters starts from, slot
//! liveness over the edges it takes, and the slots the code it runs on the
//! function's frame reads.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use super::slots::slot_liveness;
use super::{Live, PastCalls, SlotRec, widen_slots};
use crate::analysis::Function;
use crate::analysis::decompile::expr::min_opt;
use crate::analysis::decompile::guarded::Plan;
use crate::analysis::decompile::lift::raising::{Depth, covered};
use crate::analysis::decompile::lift::region::Escapes;
use crate::analysis::decompile::lift::{self, Env};
use crate::analysis::decompile::{Ctx, decode_blocks};
use crate::isa::x86::{
    ConditionCode, FlowControl, Instruction, InstructionInfo, InstructionInfoFactory, Mnemonic,
    OpAccess, OpKind, Register,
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

/// Most words of its own frame a funclet's walk follows an address through.
const WORDS_MAX: usize = 16;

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
/// one of which may be its argument. For a handler and for what a call loses,
/// such a call reads no more than the slots whose address escaped. Otherwise
/// one call would have every store of the function written, old arguments
/// included. Of the stack arguments a callee states, a later call reads none,
/// and a read at an index of no known bound keeps only those from its own
/// address up: it reads its array, not the outgoing words below.
///
/// # Arguments
///
/// * `ctx` - The function's handlers and escape floor; its handlers' slots
///   are set here.
/// * `live` - The liveness, whose slots are set here.
/// * `recorded` - The first dataflow round's block records, widened in
///   place ([`widen_slots`]).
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
    let mut succs = Cow::Borrowed(succs);
    for root in ctx.eh_roots.iter() {
        for &p in &root.feeders {
            succs.to_mut()[p].push(root.block);
        }
    }
    let [every, handed, own] = slot_liveness(recorded, &succs, ctx.escape_floor)?;
    live.slots = Some(every);
    if handed.universe.is_empty() {
        live.past_calls = Some(PastCalls {
            lost: handed,
            passed: own,
        });
        return Some(());
    }
    if !ctx.eh_roots.is_empty() {
        let roots: [Vec<usize>; 1] = [ctx.eh_roots.iter().map(|r| r.block).collect()];
        let handlers = handed.joined(&roots);
        let slots = handlers.universe.iter().copied();
        ctx.handler_slots
            .extend(slots.filter(|&o| handlers.contains(0, o)));
    }
    let lost = Arc::new(handed.joined(&succs));
    let passed = if Arc::ptr_eq(&handed, &own) {
        Arc::clone(&lost)
    } else {
        Arc::new(own.joined(&succs))
    };
    live.past_calls = Some(PastCalls { lost, passed });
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

    /// Counts what an instruction's memory operand reads or writes.
    ///
    /// # Arguments
    ///
    /// * `i` - The instruction.
    /// * `place` - The address the operand names.
    /// * `word` - A word's size in bytes, for an access of no stated length.
    fn touch(&mut self, i: &Instruction, place: Held, word: i64) {
        match place {
            Held::At(at) => {
                let bytes = i64::try_from(i.memory_size().size()).unwrap_or(0);
                let bytes = if bytes == 0 { word } else { bytes };
                let longest = self.named.entry(at).or_default();
                *longest = (*longest).max(bytes);
            }
            Held::From(low) => self.reach(low),
        }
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

/// What the registers and the frame of a funclet hold at a point.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
struct Registers {
    /// The full registers that hold an address in the parent's frame on some
    /// path, with the address.
    frame: BTreeMap<Register, Held>,
    /// Those that hold on every path an index that is not negative, scaled
    /// or not.
    index: BTreeSet<Register>,
    /// The stack pointer of a 64-bit funclet, from the one it is entered
    /// with; `None` where it is unknown.
    sp: Option<i64>,
    /// The words of the funclet's own frame it stored an address in, by
    /// their offset from that same stack pointer.
    words: BTreeMap<i64, Held>,
}

/// Adds what is held on another path.
///
/// # Arguments
///
/// * `into` - The addresses held on one path, each by where.
/// * `from` - Those held on the other.
fn join<K: Copy + Ord>(into: &mut BTreeMap<K, Held>, from: &BTreeMap<K, Held>) {
    for (&k, &held) in from {
        let entry = into.entry(k).or_insert(held);
        *entry = entry.joined(held);
    }
}

/// Returns the constant an instruction adds to the register it writes.
///
/// # Arguments
///
/// * `i` - The instruction, its first operand that register.
fn added(i: &Instruction) -> Option<i64> {
    let constant = || {
        let by = i.try_immediate(1).ok()?;
        Some(match i.op0_register().size() {
            4 => i64::from(lo32(by).cast_signed()),
            _ => by.cast_signed(),
        })
    };
    match i.mnemonic() {
        Mnemonic::Add => constant(),
        Mnemonic::Sub => constant().map(i64::saturating_neg),
        Mnemonic::Inc => Some(1),
        Mnemonic::Dec => Some(-1),
        _ => None,
    }
}

impl Registers {
    /// Returns what they hold where two paths meet.
    ///
    /// # Arguments
    ///
    /// * `other` - What they hold on the other path.
    fn joined(mut self, other: &Registers) -> Registers {
        join(&mut self.frame, &other.frame);
        join(&mut self.words, &other.words);
        self.sp = self.sp.filter(|_| self.sp == other.sp);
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
    /// writes: a copy, one a constant away, one loaded from the funclet's own
    /// frame, or either of the two a conditional move chooses from.
    ///
    /// # Arguments
    ///
    /// * `i` - The instruction, its first operand that register.
    /// * `place` - What its memory operand names ([`Registers::place`]).
    fn result(&self, i: &Instruction, place: Option<Held>) -> Option<Held> {
        let held = |r: Register| self.frame.get(&r.full_register()).copied();
        let source = || match i.op1_kind() {
            OpKind::Register => held(i.op1_register()),
            _ => self.reloaded(i),
        };
        if i.condition_code() != ConditionCode::None {
            return match (held(i.op0_register()), source()) {
                (Some(old), Some(new)) => Some(old.joined(new)),
                (old, new) => old.or(new),
            };
        }
        match i.mnemonic() {
            Mnemonic::Lea => place,
            Mnemonic::Mov => source(),
            Mnemonic::Pop => self.reloaded(i),
            _ => held(i.op0_register()).and_then(|h| Some(h.moved(added(i)?))),
        }
    }

    /// Tells whether an instruction accesses the funclet's own frame: it
    /// pushes or pops a register, or its memory operand is based on `rsp`.
    ///
    /// # Arguments
    ///
    /// * `i` - The instruction.
    fn owns(i: &Instruction) -> bool {
        let moves = matches!(i.mnemonic(), Mnemonic::Push | Mnemonic::Pop);
        moves && i.op0_kind() == OpKind::Register
            || i.memory_base().full_register() == Register::RSP
    }

    /// Returns which word of the funclet's own frame an instruction accesses,
    /// by its offset ([`Registers::words`]).
    ///
    /// # Arguments
    ///
    /// * `i` - An instruction that does ([`Registers::owns`]).
    ///
    /// # Returns
    ///
    /// `None` when the stack pointer is unknown or an index is added to it.
    fn word(&self, i: &Instruction) -> Option<i64> {
        let by = match i.mnemonic() {
            Mnemonic::Push if i.op0_kind() == OpKind::Register => {
                i64::from(i.stack_pointer_increment())
            }
            Mnemonic::Pop if i.op0_kind() == OpKind::Register => 0,
            _ if i.memory_index() == Register::None => i.memory_displacement64().cast_signed(),
            _ => return None,
        };
        Some(self.sp?.saturating_add(by))
    }

    /// Returns the address an instruction loads back from the funclet's own
    /// frame, any where which word it loads is unknown and one holds an
    /// address.
    ///
    /// # Arguments
    ///
    /// * `i` - The instruction.
    fn reloaded(&self, i: &Instruction) -> Option<Held> {
        if self.words.is_empty() || !Registers::owns(i) {
            return None;
        }
        match self.word(i) {
            Some(at) => self.words.get(&at).copied(),
            None => Some(Held::ANYWHERE),
        }
    }

    /// Returns the stack pointer after an instruction that writes it.
    ///
    /// # Arguments
    ///
    /// * `i` - The instruction, no call: that leaves it as it was.
    ///
    /// # Returns
    ///
    /// `None` when it moves by no constant.
    fn moved_sp(&self, i: &Instruction) -> Option<i64> {
        let set = i.op0_kind() == OpKind::Register
            && i.op0_register().full_register() == Register::RSP
            && i.mnemonic() != Mnemonic::Push;
        let by = if set {
            added(i)?
        } else {
            Some(i64::from(i.stack_pointer_increment())).filter(|&by| by != 0)?
        };
        Some(self.sp?.saturating_add(by))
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

    /// Adds what an instruction does with the addresses it reads, one that
    /// leaves none in the register it writes: it compares or stores them, or
    /// computes another value from them.
    ///
    /// # Arguments
    ///
    /// * `i` - The instruction.
    /// * `info` - What it reads and writes.
    /// * `given` - The register the frame comes in, and its slot offset.
    /// * `saves` - Whether it stores one in a word that is followed.
    /// * `out` - Where the slots are added.
    fn read(
        &self,
        i: &Instruction,
        info: &InstructionInfo,
        given: (Register, i64),
        saves: bool,
        out: &mut Accesses,
    ) {
        let reads = |n: u32| lift::access_reads(info.op_access(n));
        let loads = (0..i.op_count()).any(|n| i.op_kind(n) == OpKind::Memory && reads(n));
        if loads && self.reloaded(i).is_some() {
            out.reach(i64::MIN);
        }
        let operand = |r: Register| {
            (0..i.op_count()).any(|n| {
                i.op_kind(n) == OpKind::Register
                    && i.op_register(n).full_register() == r
                    && reads(n)
            })
        };
        let addressing = [i.memory_base(), i.memory_index()].map(Register::full_register);
        let computes = i.op0_kind() == OpKind::Register
            && i.op0_register().is_gpr()
            && lift::access_writes(info.op0_access());
        let used = info.used_registers().iter();
        for u in used.filter(|u| lift::access_reads(u.access())) {
            let r = u.register().full_register();
            let read = !addressing.contains(&r) || operand(r);
            let Some(&address) = self.frame.get(&r).filter(|_| read) else {
                continue;
            };
            if computes {
                out.reach(i64::MIN);
            } else if !(saves && (r, address) == (given.0, Held::At(given.1))) {
                out.reach(self.passed(address, given.1));
            }
        }
    }

    /// Forgets what the registers an instruction writes held, and what a
    /// call leaves in none.
    ///
    /// # Arguments
    ///
    /// * `i` - The instruction.
    /// * `info` - What it writes.
    /// * `saved` - The registers a call preserves, whole.
    fn write(&mut self, i: &Instruction, info: &InstructionInfo, saved: &[Register]) {
        let calls = matches!(
            i.flow_control(),
            FlowControl::Call | FlowControl::IndirectCall
        );
        let used = info.used_registers().iter();
        let written = || used.clone().filter(|u| lift::access_writes(u.access()));
        if calls {
            self.frame.retain(|r, _| saved.contains(r));
            self.index.retain(|r| saved.contains(r));
        } else if written().any(|u| u.register().full_register() == Register::RSP) {
            self.sp = self.moved_sp(i);
        }
        for u in written() {
            let r = u.register().full_register();
            if matches!(u.access(), OpAccess::Write | OpAccess::ReadWrite) {
                self.frame.remove(&r);
            }
            self.index.remove(&r);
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
    /// The words of its own frame the funclet stored an address in, on any
    /// path, [`WORDS_MAX`] at most.
    words: BTreeSet<i64>,
}

impl Walk {
    /// Follows an address a 64-bit funclet stores in its own frame.
    ///
    /// # Arguments
    ///
    /// * `i` - The instruction.
    /// * `held` - What the registers and the frame hold.
    /// * `out` - Every slot counts as read when the word the address goes to
    ///   is unknown or one too many.
    ///
    /// # Returns
    ///
    /// Whether it stores one and the word is followed.
    fn save(&mut self, i: &Instruction, held: &mut Registers, out: &mut Accesses) -> bool {
        let stored = match i.mnemonic() {
            Mnemonic::Push if i.op0_kind() == OpKind::Register => i.op0_register(),
            Mnemonic::Mov if i.op1_kind() == OpKind::Register => i.op1_register(),
            _ => return false,
        };
        let address = held.frame.get(&stored.full_register()).copied();
        let Some(address) = address.filter(|_| self.bitness == 64 && Registers::owns(i)) else {
            return false;
        };
        let word = held.word(i).filter(|at| {
            self.words.contains(at) || self.words.len() < WORDS_MAX && self.words.insert(*at)
        });
        match word {
            Some(at) => {
                held.words.insert(at, address);
            }
            None => out.reach(i64::MIN),
        }
        word.is_some()
    }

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
        let place = held.place(i, self.bitness);
        let target = (i.op0_kind() == OpKind::Register).then(|| i.op0_register());
        let wide = target.filter(|r| r.size() >= 4);
        let result = wide.and_then(|r| Some((r.full_register(), held.result(i, place)?)));
        if let Some(place) = place.filter(|_| i.mnemonic() != Mnemonic::Lea) {
            out.touch(i, place, self.word);
        }
        if let Some((_, address)) = result.filter(|(r, _)| !self.saved.contains(r)) {
            out.reach(held.passed(address, self.given.1));
        }
        let saves = self.save(i, held, out);
        let info = self.factory.info(i);
        if result.is_none() {
            held.read(i, info, self.given, saves, out);
        }
        let sure = matches!(info.op0_access(), OpAccess::Write | OpAccess::ReadWrite);
        let index = wide.filter(|_| sure && held.counts(i, self.bitness));
        let mut used = info.used_registers().iter();
        let moves_frame = used.any(|u| {
            lift::access_writes(u.access()) && u.register().full_register() == Register::RBP
        });
        if self.bitness == 32 && moves_frame {
            out.reach(i64::MIN);
        }
        held.write(i, info, &self.saved);
        held.frame.extend(result);
        held.index.extend(index.map(Register::full_register));
    }
}

/// Adds the accesses a funclet makes to its parent's frame.
///
/// The register the runtime hands it ([`Plan::handed`]) is followed through
/// the copies the funclet makes of it (`mov rbp, rdx`, `lea rbp,
/// [rdx+0x20]`), those in its own frame included, along the edges between its
/// blocks, until a write or a call removes them. Every slot counts as read
/// when the walk is cut short ([`VISITS_MAX`]), and for a block no edge leads
/// to, whose registers nothing states.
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
        words: BTreeSet::new(),
    };
    let code = decode_blocks(ctx, f);
    let block_at = |va: &u64| f.blocks.binary_search_by_key(va, |b| b.start).ok();
    let mut starts: Vec<Option<Registers>> = vec![None; f.blocks.len()];
    let mut todo: BTreeSet<usize> = block_at(&f.entry).into_iter().collect();
    for &b in &todo {
        starts[b] = Some(Registers {
            frame: BTreeMap::from([(given.0, Held::At(given.1))]),
            sp: (ctx.bitness == 64).then_some(0),
            ..Registers::default()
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
    use std::collections::BTreeMap;
    use std::sync::Arc;

    use super::{
        Accesses, Ctx, Function, Live, PastCalls, Plan, Register, SlotRec, frame_accesses,
        settle_slots,
    };
    use crate::analysis::decompile::arch::X86;
    use crate::analysis::decompile::lift::{FrameReads, SlotUse};
    use crate::analysis::decompile::new_ctx;
    use crate::analysis::decompile::verify_testing::{AT, image};
    use crate::analysis::{Analysis, Overlay};
    use crate::program::Arch;

    /// Runs a check in the context of a 32-bit function.
    ///
    /// # Arguments
    ///
    /// * `body` - Its instructions.
    /// * `check` - The check, handed the context and the function.
    fn in_ctx_32<R>(body: &[u8], check: impl FnOnce(&mut Ctx<'_>, &Function) -> R) -> R {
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
        let mut ctx = new_ctx(&p, &analysis, &overlay, f, 32, starts, &[]);
        check(&mut ctx, f)
    }

    /// Returns the fixed accesses, each with its length, and the lowest
    /// offset anything else reads from, of a 32-bit funclet handed an `ebp`
    /// that points at slot offset -4.
    ///
    /// # Arguments
    ///
    /// * `body` - Its instructions.
    fn accesses_32(body: &[u8]) -> (Vec<(i64, i64)>, Option<i64>) {
        let mut out = Accesses::default();
        in_ctx_32(body, |ctx, f| {
            frame_accesses(ctx, f, (Register::RBP, -4), &mut out).expect("nothing cancels it");
        });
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

    /// Returns what a block's call leaves live, of the slots at -24 and -8
    /// it stores, when the next block reads the frame.
    ///
    /// # Arguments
    ///
    /// * `seen` - What that read sees.
    fn past_call(seen: SlotUse) -> PastCalls {
        let mut frame_reads = FrameReads::default();
        frame_reads.push_read(seen);
        let mut recorded = [
            SlotRec {
                stores: BTreeMap::from([(-24, 8), (-8, 8)]),
                ..SlotRec::default()
            },
            SlotRec {
                frame_reads,
                ..SlotRec::default()
            },
        ];
        // ASM: ret
        in_ctx_32(&[0xc3], |ctx, _| {
            let mut live = Live {
                regs: Vec::new(),
                need: Vec::new(),
                slots: None,
                past_calls: None,
                lanes: ctx.lanes,
            };
            let succs = [vec![1], vec![]];
            settle_slots(ctx, &mut live, &mut recorded, &succs, &Plan::default())
                .expect("nothing cancels it");
            live.past_calls.expect("the slots are settled")
        })
    }

    /// With no slot offsets, even distinct frame reads share one empty
    /// answer across entries and exits. A cancelled request gets none.
    #[test]
    fn empty_slot_sets_share_one_answer_unless_cancelled() {
        // ASM: ret
        in_ctx_32(&[0xc3], |ctx, _| {
            let succs = [vec![0]];
            let mut live = Live::of::<X86>(ctx, &[vec![]], &succs).unwrap();
            let mut recorded = [SlotRec::default()];
            recorded[0].frame_reads.push_read(SlotUse::Callee);
            recorded[0].frame_reads.push_read(SlotUse::Escaped(-8));
            let plan = Plan::default();
            let mut run = || settle_slots(ctx, &mut live, &mut recorded, &succs, &plan);
            let cut = crate::cancel::Cancel::new();
            cut.raise();
            assert!(cut.within(&mut run).is_none());
            run().unwrap();
            let entry = live.slots.unwrap();
            let past = live.past_calls.unwrap();
            assert!(!entry.contains(0, -8));
            assert!(Arc::ptr_eq(&entry, &past.lost));
            assert!(Arc::ptr_eq(&entry, &past.passed));
        });
    }

    /// What a call may not drop of its own arguments is the answer for what
    /// it loses only where every read names its slots or may name any.
    ///
    /// Of a read through an escaped address, or at an index that only steps
    /// up, it keeps less.
    #[test]
    fn a_call_shares_what_it_loses_only_where_its_own_reads_say_the_same() {
        let cases = [
            (SlotUse::Window(-8, 0), [false, true], [false, true], true),
            (SlotUse::All(i64::MIN), [true, true], [true, true], true),
            (SlotUse::Escaped(-8), [false, true], [false, false], false),
            (SlotUse::All(-8), [true, true], [false, true], false),
        ];
        for (seen, lost, passed, shared) in cases {
            let past = past_call(seen.clone());
            assert_eq!(
                [-24, -8].map(|o| past.lost.contains(0, o)),
                lost,
                "{seen:?}"
            );
            assert_eq!(
                [-24, -8].map(|o| past.passed.contains(0, o)),
                passed,
                "{seen:?}"
            );
            assert_eq!(Arc::ptr_eq(&past.lost, &past.passed), shared, "{seen:?}");
        }
    }
}
