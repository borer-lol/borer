//! Whether any caller reads a function's return register after the call.
//!
//! A void function leaves whatever its last callee or scratch computation put
//! in `rax`; without this fact the decompiler has to render `return rax;` for
//! it. Each call site is scanned forward from the call, down both sides of
//! every branch: a read of `rax` on any path (any width, including as an
//! address register) means the value is used, a full write of `eax`/`rax` or
//! another call on every path means it is dead at that site, a `ret` hands
//! the value on to the caller's own callers (used exactly when the caller's
//! result is), and a path the scan cannot follow counts as used. A jump into
//! the function from another one is a tail call, which hands the value on
//! the same way. The hand-on rule runs to a fixpoint, so a chain of void
//! wrappers ending in a caller that discards the value is void through.
//!
//! The body speaks too: a function that reaches a `ret` without writing rax,
//! or whose every exit hands back what a callee that itself returns nothing
//! left there, returns nothing whatever its callers seem to do.
//!
//! A 64-bit target hands a `float` or a `double` back in `xmm0`, and such a
//! function never writes rax: it returns a value when its declaration says
//! so, when some caller reads xmm0 after the call and every exit leaves one
//! there, and also when nobody calls it and its own exits leave that float
//! ([`float_results`]).
//! A 32-bit target hands it back on the x87 stack, in `st0`, which every
//! exit of such a function leaves one value deeper than it was entered
//! ([`x87_results`]).

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use crate::isa::x86::{
    ConditionCode, FlowControl, Instruction, InstructionInfoFactory, Mnemonic, OpAccess, OpKind,
    Register,
};

use super::decompile::lift::{is_linux_gate, sets_without_reading};
use super::functions::decode_at;
use super::functions::helpers::is_noreturn_name;
use super::typelib;
use super::{
    Analysis, BasicBlock, BlockTerm, Function, RefKind, bare_name, is_imm, striped_with, x87,
};
use crate::program::{Program, SymbolKind};
use body::Body;
use calls::Called;
use exits::Scan;
use uses::{Call, Decoded, FloatUse, Sites, block_holding, block_starting, float_use};

mod args;
mod body;
mod calls;
mod exits;
mod tails;
mod uses;

/// Fewest functions worth a worker each when the call sites are classified.
const CLASSIFY_MIN: usize = 256;
/// Longest run of instructions scanned along one path after a call.
const SCAN_MAX: usize = 12;
/// Most paths a call site's scan follows through the caller's branches.
///
/// A switch the compiler lowered to a ladder of compares after the call
/// branches once per case. Eight cut dash's `readtoken1` short four cases
/// in, and the one site left unknown made `pungetc`, which returns nothing,
/// read as returning its scratch `rax`.
const PATHS_MAX: usize = 32;
/// Most rounds of the pass-through rule: each round lets one more link of a
/// chain of wrappers learn its callee returns nothing.
const PASS_ROUNDS_MAX: usize = 64;
/// Blocks followed backwards from a `ret` to find the last write of rax.
pub(super) const RET_LANE_DEPTH: u8 = 4;
/// Longest function checked for handing rax back untouched.
const PRESERVE_MAX: usize = 32;
/// Blocks a function's body is walked for the vector registers it takes
/// arguments in.
const VECTOR_SCAN_MAX: usize = 1024;
/// A bit for each of the vector registers a 32-bit function may take an
/// argument in, `xmm0` to `xmm5`.
const ALL_VECTORS: u8 = 0b11_1111;

/// What one call site does with the return register.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Site {
    /// Read before being overwritten, or lost in a branch: used, with the
    /// width in bits of the read (the whole register when nothing is known).
    Used(u8),
    /// Overwritten in full or clobbered by another call before any read.
    Dead,
    /// Handed on by the caller's `ret`: used exactly when the caller's result
    /// is (the caller's entry).
    Tail(u64),
    /// Lost in a branch, or the scan ran out: taken as used, but no read
    /// was seen.
    Unknown,
}

/// What one function's body says about its result.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Facts {
    /// Width in bits of the value the function's own `ret`s hand back
    /// ([`body_lane`]).
    body_lane: u8,
    /// Width in bits the function's own `ret` paths WRITE of rax
    /// ([`body_lane`]): a byte or word partial write, not a value that
    /// merely fits one.
    body_write: u8,
    /// The writes nearest the exits leave a float in xmm0 ([`float_last`]).
    float_last: bool,
}

/// The register a function hands its result back in.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ResultReg {
    /// `rax`, where an integer or a pointer comes back.
    Rax,
    /// `xmm0`, where a 64-bit target's `float` or `double` comes back.
    Xmm0,
}

/// What a function's exits hand back in rax: the last write of rax on each
/// path to a `ret`, or the callee a tail jump hands over to.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
struct Handed {
    /// Some path from the entry reaches a `ret` without writing rax, or
    /// through an idiom that says it holds no result ([`exits::scan`]).
    nothing: bool,
    /// Some path's last write of rax is the function's own instruction.
    own: bool,
    /// Some path's last write of rax is the function's own instruction and
    /// nothing after it on the way to the `ret` reads the value back: no
    /// compare, store or copy took it as scratch.
    bare: bool,
    /// Some path is a dedicated immediate-return block (`mov eax, imm; jmp/ret`).
    const_exit: bool,
    /// The direct callees whose result some path hands back, by a call
    /// before a `ret` or by a jump into them, sorted.
    calls: Vec<u64>,
    /// Some path hands back what an indirect call or jump left, or one
    /// could not be followed.
    unknown: bool,
    /// Widths in bits the own writes of xmm0 name: 32 for a single
    /// precision instruction, 64 for a double precision one; sorted, and
    /// empty for rax or a write that names none (`xorps xmm0, xmm0`).
    float_bits: Vec<u8>,
}

impl Handed {
    /// What a function nothing was learned of hands back.
    const UNKNOWN: Handed = Handed {
        nothing: false,
        own: false,
        bare: false,
        const_exit: false,
        calls: Vec::new(),
        unknown: true,
        float_bits: Vec::new(),
    };
}

/// Fills the return facts of every function.
///
/// [`Function::returns_value`](super::Function::returns_value),
/// [`Function::ret_width`](super::Function::ret_width) and
/// [`Function::ret_float`](super::Function::ret_float) come from the call
/// sites and the returning writes,
/// [`Function::preserves_rax`](super::Function::preserves_rax) from the
/// body alone. A function discovery knows never returns
/// ([`Analysis::noreturn`]) gets no verdict: it hands nothing back, so
/// what a caller reads after calling it is no result.
///
/// # Arguments
///
/// * `program` - The image the callers are decoded from.
/// * `analysis` - Functions and cross-references; the flag is written in place.
pub(crate) fn infer(program: &Program, analysis: &mut Analysis) {
    let Some(bitness) = program.arch.bitness() else {
        return;
    };
    let shared: &Analysis = analysis;
    let wide = bitness == 64;
    let entries = args::entry_facts(program, bitness, shared);
    let callers = Sites {
        program,
        analysis: shared,
        bitness,
        ordered: &entries.ordered,
    };
    let called = calls::read(&callers, &entries.rdx_args, &entries.xmm0_kept);
    let (facts, (handed, handed_float)): (Vec<Facts>, (Vec<Handed>, Vec<Handed>)) = striped_with(
        &shared.functions,
        CLASSIFY_MIN,
        || RefCell::new(InstructionInfoFactory::new()),
        |factory, f| {
            let factory = &mut *factory.borrow_mut();
            let body = Body::new(program, bitness, f);
            let facts = Facts {
                body_lane: body_lane(&body, factory),
                body_write: body_write(&body, factory),
                float_last: wide && float_last(&body, factory),
            };
            let rax = handed_back(&body, shared, factory, &entries.rax_kept, ResultReg::Rax);
            let xmm0 = if wide {
                handed_back(&body, shared, factory, &entries.xmm0_kept, ResultReg::Xmm0)
            } else {
                Handed::default()
            };
            (facts, (rax, xmm0))
        },
    )
    .into_iter()
    .unzip();
    let read: Vec<bool> = called
        .iter()
        .map(|c| c.rax.iter().any(|site| matches!(site, Site::Used(_))))
        .collect();
    let floats = if wide {
        let last: Vec<bool> = facts.iter().map(|f| f.float_last).collect();
        float_results(program, analysis, &called, &handed_float, &read, &last)
    } else {
        x87_results(program, shared, &x87_kept(program, shared))
    };
    let nothing = produces_nothing(analysis, &entries.rax_kept, &handed, &read, &floats);
    let mut verdicts: Vec<Option<bool>> = called
        .iter()
        .zip(&read)
        .zip(&nothing)
        .zip(&handed)
        .zip(&floats)
        .map(|((((c, &read), &nothing), h), float)| {
            if read || float.is_some() {
                Some(true)
            } else if nothing {
                Some(false)
            } else if c.rax.is_empty() {
                None
            } else if c.rax.iter().any(|site| matches!(site, Site::Unknown)) {
                Some(true)
            } else {
                (!(h.bare && (h.calls.is_empty() || h.const_exit) && !h.unknown)).then_some(false)
            }
        })
        .collect();
    let widths: Vec<Option<u8>> = facts
        .iter()
        .zip(&called)
        .map(|(f, c)| {
            let callers = c
                .rax
                .iter()
                .filter_map(|site| match site {
                    Site::Used(bits) => Some(*bits),
                    Site::Unknown | Site::Tail(_) => Some(64),
                    Site::Dead => None,
                })
                .max()
                .unwrap_or(64);
            let width = callers.min(f.body_lane);
            (width <= 16).then_some(width)
        })
        .collect();
    let partials: Vec<Option<u8>> = facts
        .iter()
        .map(|f| (f.body_write <= 16).then_some(f.body_write))
        .collect();
    let tails = called.iter().map(|c| {
        c.rax.iter().filter_map(|site| match site {
            Site::Tail(caller) => Some(analysis.entry_index.get(caller).copied()),
            Site::Used(_) | Site::Dead | Site::Unknown => None,
        })
    });
    tails::hand_on(tails, &nothing, &floats, &mut verdicts);
    for (i, ((((f, verdict), width), partial), float)) in analysis
        .functions
        .iter_mut()
        .zip(verdicts)
        .zip(widths)
        .zip(partials)
        .zip(floats)
        .enumerate()
    {
        f.returns_value = verdict.filter(|_| !analysis.noreturn.contains(&f.entry));
        f.ret_width = width;
        f.ret_partial = partial;
        f.preserves_rax = entries.rax_kept[i];
        f.hands_back_rdx = !entries.rdx_kept[i] && called[i].rdx;
        f.ret_float = float;
    }
}

/// The register an instruction writes rax through, when it writes it:
/// `al`, `ah`, `ax`, `eax` or `rax`.
///
/// `int 0x80` names no register, but the kernel hands its result back in
/// `eax`.
///
/// The register facts name a 32-bit destination on a 64-bit target by its
/// 64-bit register, since the write clears the upper half; a destination
/// operand names the width the instruction itself writes.
///
/// # Arguments
///
/// * `factory` - Register-access facts.
/// * `i` - The instruction.
fn rax_write(factory: &mut InstructionInfoFactory, i: &Instruction) -> Option<Register> {
    if is_linux_gate(i) {
        return Some(Register::EAX);
    }
    let written = written_part(factory, i, Register::RAX)?;
    let operand = (i.op_count() > 0 && i.op0_kind() == OpKind::Register)
        .then(|| i.op0_register())
        .filter(|r| r.full_register() == Register::RAX);
    Some(operand.unwrap_or(written))
}

/// The part of a register an instruction writes, or may write, whatever its
/// width.
///
/// # Arguments
///
/// * `factory` - Register-access facts.
/// * `i` - The instruction.
/// * `full` - The 64-bit register.
fn written_part(
    factory: &mut InstructionInfoFactory,
    i: &Instruction,
    full: Register,
) -> Option<Register> {
    factory
        .info(i)
        .used_registers()
        .iter()
        .find(|ur| {
            ur.register().full_register() == full
                && matches!(
                    ur.access(),
                    OpAccess::Write
                        | OpAccess::ReadWrite
                        | OpAccess::CondWrite
                        | OpAccess::ReadCondWrite
                )
        })
        .map(|ur| ur.register())
}

/// Tells whether an instruction is a call, which writes rax with its
/// result.
///
/// # Arguments
///
/// * `i` - The instruction.
fn is_call(i: &Instruction) -> bool {
    matches!(
        i.flow_control(),
        FlowControl::Call | FlowControl::IndirectCall
    )
}

/// Tells whether an instruction writes rax, a call counting as a write.
///
/// # Arguments
///
/// * `factory` - Register-access facts.
/// * `i` - The instruction.
fn writes_rax(factory: &mut InstructionInfoFactory, i: &Instruction) -> bool {
    is_call(i) || rax_write(factory, i).is_some()
}

/// Tells whether an instruction writes any part of `rdx`, a call counting
/// as a write.
///
/// # Arguments
///
/// * `factory` - Register-access facts.
/// * `i` - The instruction.
fn writes_rdx(factory: &mut InstructionInfoFactory, i: &Instruction) -> bool {
    is_call(i) || written_part(factory, i, Register::RDX).is_some()
}

/// The last write of a result register on a path to an exit.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Writer {
    /// A call to the direct callee at this entry.
    Call(u64),
    /// An indirect call.
    Indirect,
    /// One of the function's own instructions, with the float precision
    /// it names ([`float_bits`]).
    Own(Option<u8>),
}

/// What each exit of a function hands back in a result register.
///
/// From every `ret` the blocks are walked backwards to the last write of
/// the register on each path; reaching the entry first means the path
/// writes nothing. A call writes it with its callee's result, except a call
/// to a callee that hands the register back untouched ([`kept`]),
/// which the walk looks past. A jump out of the function hands over to its
/// target, whose result is then the function's, and so does code that runs
/// on into the next function ([`runs_on_to`]). The frame idiom `mov rax,
/// rsp` as the first instruction, rax standing in for the entry stack
/// pointer while the callee-saved registers are stored to their home slots,
/// is no write of a result. A lone `ret` is a stub that says nothing. The
/// idioms of a path that holds no result, and the reads that make an own
/// write scratch, are [`exits::scan`]'s.
/// A float exit whose writes name no precision (`movaps xmm0, xmm1`,
/// `xorps xmm0, xmm0`) takes the copy's source precision in the block
/// ([`copied_bits`]), else the one precision every scalar instruction of
/// the function names, when they agree.
///
/// # Arguments
///
/// * `body` - The function's body.
/// * `analysis` - The functions, for the callees' entries.
/// * `factory` - Register-access facts.
/// * `preserving` - Per function, in order, whether it hands the register
///   back untouched.
/// * `reg` - The result register followed.
fn handed_back(
    body: &Body<'_>,
    analysis: &Analysis,
    factory: &mut InstructionInfoFactory,
    preserving: &[bool],
    reg: ResultReg,
) -> Handed {
    let f = body.f;
    if f.instr_count <= 1 && f.blocks.iter().all(|b| b.term == BlockTerm::Ret) {
        return Handed::UNKNOWN;
    }
    let idx = body.index();
    let Some(&entry) = idx.get(&f.entry) else {
        return Handed::UNKNOWN;
    };
    let preds = body.preds();
    let mut out = Handed::default();
    let mut stack: Vec<(usize, bool)> = Vec::new();
    for (b, blk) in f.blocks.iter().enumerate() {
        match blk.term {
            BlockTerm::Ret => stack.push((b, false)),
            BlockTerm::Jmp | BlockTerm::Cond | BlockTerm::Fall => {
                out.unknown |= blk.term == BlockTerm::Jmp && blk.successors.is_empty();
                let onward = blk.successors.iter().copied();
                let onward = onward.chain(runs_on_to(analysis, blk));
                for s in onward.filter(|s| !idx.contains_key(s)) {
                    if analysis.function(s).is_some() {
                        out.calls.push(s);
                    } else {
                        out.unknown = true;
                    }
                }
            }
            BlockTerm::Indirect => out.unknown |= blk.successors.is_empty(),
            BlockTerm::Call | BlockTerm::Invalid => {}
        }
    }
    let preserves = |target: u64| {
        analysis
            .entry_index
            .get(&target)
            .is_some_and(|&i| preserving.get(i).copied().unwrap_or(false))
    };
    let frame_idiom = |i: &Instruction| {
        i.mnemonic() == Mnemonic::Mov
            && i.op0_kind() == OpKind::Register
            && i.op1_kind() == OpKind::Register
            && i.op0_register() == Register::RAX
            && i.op1_register() == Register::RSP
    };
    let mut seen = vec![[false; 2]; f.blocks.len()];
    while let Some((b, read)) = stack.pop() {
        if std::mem::replace(&mut seen[b][usize::from(read)], true) {
            continue;
        }
        let instrs = body.code(b);
        let skip = usize::from(b == entry && instrs.first().is_some_and(frame_idiom));
        let rest = instrs.get(skip..).unwrap_or_default();
        match exits::scan(factory, rest, instrs, reg, &preserves) {
            Scan::Wrote(Writer::Call(callee), _) => out.calls.push(callee),
            Scan::Wrote(Writer::Indirect, _) => out.unknown = true,
            Scan::Wrote(Writer::Own(bits), later) => {
                out.own = true;
                let restores = exits::undoes_alignment(body, rest);
                out.bare |= !(read || later || restores);
                out.const_exit |= !(read || later)
                    && rest.len() <= 2
                    && rest
                        .first()
                        .is_some_and(|i| i.mnemonic() == Mnemonic::Mov && is_imm(i.op1_kind()));
                out.float_bits.extend(bits);
            }
            Scan::Idle => out.nothing = true,
            Scan::Open(later) => {
                out.nothing |= b == entry;
                let read = read || later;
                stack.extend(preds.get(b).into_iter().flatten().map(|&p| (p, read)));
            }
        }
    }
    out.calls.sort_unstable();
    out.calls.dedup();
    if reg == ResultReg::Xmm0 && out.own && out.float_bits.is_empty() {
        let mut named: Vec<u8> = (0..f.blocks.len())
            .flat_map(|b| body.code(b))
            .filter_map(float_bits)
            .collect();
        named.sort_unstable();
        named.dedup();
        if let [only] = named[..] {
            out.float_bits.push(only);
        }
    }
    out.float_bits.sort_unstable();
    out.float_bits.dedup();
    out
}

/// Tells whether a function's exits leave a float result in xmm0 rather
/// than an integer in rax, read off the writes nearest each exit.
///
/// From every `ret` the blocks are walked backwards, at most
/// [`RET_LANE_DEPTH`] blocks along a path: a write of xmm0 that is vector
/// work rather than a float result ([`scalar_float_write`]) decides
/// against a float, any other write of xmm0 met first is a vote for one,
/// and a path that runs out of blocks first says nothing. A call met
/// first hands back what its callee leaves, which [`float_results`]
/// weighs by the callee, so it says nothing here either: the error path
/// of `ceilf` ends calling the handler that returns its float. A write of
/// rax met first decides against a float unless xmm0 still holds the
/// float argument there ([`argument_kept`]): that path hands the argument
/// back, and the write is scratch (`ceil` compares the argument's bits
/// with a constant in rax). A path the code cannot take (a loop counter
/// left in rax on the way to a test that skips the division) lies beyond
/// the nearest writes, so the depth keeps it out. A store of xmm0 met
/// first (`movss [rdi], xmm0`) is where a `void` function put the value it
/// computed, so it decides against a float too. `vzeroupper` clears only
/// the upper lanes, so the walk looks past it.
///
/// # Arguments
///
/// * `body` - The function's body.
/// * `factory` - Register-access facts.
///
/// # Returns
///
/// True when some exit's nearest result write is to xmm0 and nothing
/// decides against a float.
fn float_last(body: &Body<'_>, factory: &mut InstructionInfoFactory) -> bool {
    let (f, preds) = (body.f, body.preds());
    let mut stack: Vec<(usize, u8)> = f
        .blocks
        .iter()
        .enumerate()
        .filter(|(_, b)| b.term == BlockTerm::Ret)
        .map(|(i, _)| (i, 1))
        .collect();
    let mut seen = vec![false; f.blocks.len()];
    let (mut votes, mut scratch) = (false, Vec::new());
    while let Some((b, depth)) = stack.pop() {
        if std::mem::replace(&mut seen[b], true) {
            continue;
        }
        let nearest = body.code(b).iter().rev().find(|i| {
            i.mnemonic() != Mnemonic::Vzeroupper
                && (is_call(i)
                    || rax_write(factory, i).is_some()
                    || stores_xmm0(factory, i)
                    || writes_xmm0(factory, i))
        });
        match nearest {
            None if depth < RET_LANE_DEPTH => {
                stack.extend(preds.get(b).into_iter().flatten().map(|&p| (p, depth + 1)));
            }
            None => {}
            Some(i) if is_call(i) => {}
            Some(i) if rax_write(factory, i).is_some() => scratch.push(i.ip()),
            Some(i) if stores_xmm0(factory, i) || !scalar_float_write(i) => return false,
            Some(_) => votes = true,
        }
    }
    votes && (scratch.is_empty() || argument_kept(body, factory, &scratch))
}

/// Tells whether xmm0 still holds the float the function was handed at
/// each of the rax writes `at`.
///
/// The function takes a float in xmm0 when it reads the register before
/// any path writes it, and the register still holds that float at a write
/// when no path from the entry to it writes xmm0 or calls. Whether some
/// path wrote it runs forward from the entry to a fixpoint, each block
/// taken at most twice, and the answer reads each block's last pass.
///
/// # Arguments
///
/// * `body` - The function's body.
/// * `factory` - Register-access facts.
/// * `at` - Addresses of writes of rax in its body.
fn argument_kept(body: &Body<'_>, factory: &mut InstructionInfoFactory, at: &[u64]) -> bool {
    let (f, idx) = (body.f, body.index());
    let mut touched: Vec<Option<bool>> = vec![None; f.blocks.len()];
    let mut passes = vec![(false, true); f.blocks.len()];
    let mut work: Vec<(usize, bool)> = idx.get(&f.entry).map(|&e| (e, false)).into_iter().collect();
    while let Some((b, mut t)) = work.pop() {
        let Some(blk) = f.blocks.get(b).filter(|_| touched[b] < Some(t)) else {
            continue;
        };
        touched[b] = Some(t);
        let (mut read, mut kept) = (false, true);
        for i in body.code(b) {
            read |= !t && reads_vector(factory, i, Register::ZMM0);
            kept &= !t || !at.contains(&i.ip());
            t |= is_call(i) || writes_xmm0(factory, i);
        }
        passes[b] = (read, kept);
        for s in &blk.successors {
            work.extend(idx.get(s).map(|&s| (s, t)));
        }
    }
    passes.iter().any(|p| p.0) && passes.iter().all(|p| p.1)
}

/// Tells whether an instruction's write of a vector register is the kind
/// a float result ends with.
///
/// A scalar operation or conversion names its precision ([`float_bits`]);
/// a register move (`movaps`, `movapd`) hands one on and a zeroing
/// `xorps` or `xorpd` is `0.0`. A packed integer operation (`psubd`) or a
/// packed float one is vector work a `void` function stores.
///
/// # Arguments
///
/// * `i` - The instruction.
fn scalar_float_write(i: &Instruction) -> bool {
    if float_bits(i).is_some() {
        return true;
    }
    let regs = (0..i.op_count()).all(|k| i.op_kind(k) == OpKind::Register);
    match i.mnemonic() {
        Mnemonic::Movaps | Mnemonic::Movapd | Mnemonic::Vmovaps | Mnemonic::Vmovapd => regs,
        Mnemonic::Xorps | Mnemonic::Xorpd | Mnemonic::Vxorps | Mnemonic::Vxorpd => {
            regs && i.op_register(0) == i.op_register(i.op_count().saturating_sub(1))
        }
        _ => false,
    }
}

/// Tells whether an instruction writes memory from xmm0.
///
/// # Arguments
///
/// * `factory` - Register-access facts.
/// * `i` - The instruction.
fn stores_xmm0(factory: &mut InstructionInfoFactory, i: &Instruction) -> bool {
    let info = factory.info(i);
    info.used_memory().iter().any(|m| {
        matches!(
            m.access(),
            OpAccess::Write | OpAccess::CondWrite | OpAccess::ReadWrite
        )
    }) && info.used_registers().iter().any(|ur| {
        ur.register().full_register() == Register::ZMM0
            && matches!(ur.access(), OpAccess::Read | OpAccess::CondRead)
    })
}

/// Tells whether an instruction writes xmm0, in any lane.
///
/// # Arguments
///
/// * `factory` - Register-access facts.
/// * `i` - The instruction.
fn writes_xmm0(factory: &mut InstructionInfoFactory, i: &Instruction) -> bool {
    factory.info(i).used_registers().iter().any(|ur| {
        ur.register().full_register() == Register::ZMM0
            && matches!(
                ur.access(),
                OpAccess::Write
                    | OpAccess::ReadWrite
                    | OpAccess::CondWrite
                    | OpAccess::ReadCondWrite
            )
    })
}

/// The precision of the value a register-to-register vector copy moves,
/// read off the last instruction before it in the block that wrote its
/// source.
///
/// `addss xmm2, xmm3; movaps xmm0, xmm2` hands back a single: the copy
/// names no precision itself ([`float_bits`]), its source's writer does.
///
/// # Arguments
///
/// * `block` - The block's instructions.
/// * `copy` - The copy, one of them.
///
/// # Returns
///
/// The source writer's precision, or `None` when `copy` is no such copy
/// or no writer in the block names one.
fn copied_bits(block: &[Instruction], copy: &Instruction) -> Option<u8> {
    let moves = matches!(
        copy.mnemonic(),
        Mnemonic::Movaps
            | Mnemonic::Movapd
            | Mnemonic::Movups
            | Mnemonic::Movupd
            | Mnemonic::Vmovaps
            | Mnemonic::Vmovapd
    );
    if !moves || copy.op_count() != 2 || copy.op1_kind() != OpKind::Register {
        return None;
    }
    let src = copy.op1_register().full_register();
    let at = block.iter().position(|i| i.ip() == copy.ip())?;
    block[..at]
        .iter()
        .rev()
        .find(|i| i.op0_kind() == OpKind::Register && i.op0_register().full_register() == src)
        .and_then(float_bits)
}

/// The precision a scalar floating-point instruction names, in bits.
///
/// The SSE mnemonics spell it as their suffix: `addsd`, `cvtsi2sd` and
/// `movsd` leave a double, `addss`, `cvtsd2ss` and `movss` a single. A
/// bit move (`movaps`, `xorps`) names none.
///
/// # Arguments
///
/// * `i` - The instruction.
fn float_bits(i: &Instruction) -> Option<u8> {
    let name = format!("{:?}", i.mnemonic());
    if name.ends_with("sd") {
        Some(64)
    } else if name.ends_with("ss") {
        Some(32)
    } else {
        None
    }
}

/// Tells whether an instruction reads the value in a vector register.
///
/// A scalar move or conversion into the register (`movsd xmm0, xmm1`,
/// `cvtsi2sd xmm0, rax`) keeps its upper lanes, so the decoder counts it as
/// read, but the value in its low lane is replaced unread; `xorps xmm0,
/// xmm0` clears it and `pcmpeqd xmm0, xmm0` sets every bit whatever it held.
///
/// # Arguments
///
/// * `factory` - Register-access facts.
/// * `i` - The instruction.
/// * `full` - The register by its widest name (`zmm0` for `xmm0`).
fn reads_vector(factory: &mut InstructionInfoFactory, i: &Instruction, full: Register) -> bool {
    let xmm0 = |r: Register| r.full_register() == full;
    let independent = i.op0_register().is_xmm() && sets_without_reading(i);
    let replaces = matches!(
        i.mnemonic(),
        Mnemonic::Movsd
            | Mnemonic::Movss
            | Mnemonic::Cvtsi2sd
            | Mnemonic::Cvtsi2ss
            | Mnemonic::Cvtss2sd
            | Mnemonic::Cvtsd2ss
            | Mnemonic::Sqrtsd
            | Mnemonic::Sqrtss
            | Mnemonic::Roundsd
            | Mnemonic::Roundss
    ) && i.op0_kind() == OpKind::Register
        && xmm0(i.op0_register())
        && (1..i.op_count()).all(|k| i.op_kind(k) != OpKind::Register || !xmm0(i.op_register(k)));
    !replaces
        && !independent
        && factory.info(i).used_registers().iter().any(|ur| {
            xmm0(ur.register())
                && matches!(
                    ur.access(),
                    OpAccess::Read
                        | OpAccess::CondRead
                        | OpAccess::ReadWrite
                        | OpAccess::ReadCondWrite
                )
        })
}

/// The width of the floating-point result each function hands back in
/// xmm0, for the functions that hand one back.
///
/// A function whose declaration states its result
/// ([`typelib::declared_floats`]) hands back what it states, whatever its
/// body and its callers seem to say. Any other hands one back when three
/// things hold. Its body leaves one there: every exit's last write of xmm0
/// is its own instruction, or a call or jump to a function whose body does
/// or whose declaration states a `float` or `double`, and at least one
/// exit writes it; an exit that
/// writes nothing hands back the float argument that arrived in xmm0
/// (`ceil` returns a large argument as it came). A caller takes it: some
/// call site reads xmm0 before anything writes it, or hands it on by a
/// tail call to a function a caller takes it from ([`float_use`]). A
/// function nobody calls (an export, a callback reached through a
/// pointer) has no caller to ask, so its body alone answers: it takes the
/// float when its instructions write a scalar float to xmm0 nearest its
/// exits and nothing there decides against one ([`float_last`]). An
/// export's caller is not in this image, and dropping the value in xmm0
/// is a different result; packed vector work left there is not a float.
/// And no caller reads rax instead. A function whose every exit hands back
/// what a function so found leaves there forwards that float, whoever
/// reads it. The chains run to a fixpoint, capped at [`PASS_ROUNDS_MAX`]
/// rounds. The width is 32 bits when every write that names a precision
/// names a single, 64 otherwise; a body whose writes name none (`movd
/// xmm0, ecx`, a move of bits) takes the precision its callers read it at.
///
/// # Arguments
///
/// * `program` - The image, for the declarations.
/// * `analysis` - The functions, in the order of the other arguments.
/// * `called` - What each one's call sites do with xmm0 ([`float_use`]).
/// * `floats` - What their exits hand back in xmm0 ([`handed_back`]).
/// * `read` - Whether some caller reads each one's rax.
/// * `last` - Whether each one's exits write xmm0 after rax ([`float_last`]).
///
/// # Returns
///
/// One width per function, in order, `None` for no float result.
fn float_results(
    program: &Program,
    analysis: &Analysis,
    called: &[Called],
    floats: &[Handed],
    read: &[bool],
    last: &[bool],
) -> Vec<Option<u8>> {
    let declared = typelib::declared_floats(program, &analysis.functions);
    let callee = |c: &u64, known: &[Option<u8>]| {
        let j = *analysis.entry_index.get(c)?;
        declared[j].unwrap_or(known[j])
    };
    let mut body: Vec<Option<u8>> = declared.iter().map(|d| d.flatten()).collect();
    for _ in 0..PASS_ROUNDS_MAX {
        let mut changed = false;
        for (i, h) in floats.iter().enumerate() {
            if declared[i].is_some()
                || body[i].is_some()
                || h.unknown
                || (!h.own && h.calls.is_empty())
            {
                continue;
            }
            let callees: Option<Vec<u8>> = h.calls.iter().map(|c| callee(c, &body)).collect();
            let Some(callees) = callees else {
                continue;
            };
            let read: Vec<u8> = called[i]
                .xmm0
                .iter()
                .filter_map(|site| match site {
                    FloatUse::Read(bits) => *bits,
                    FloatUse::Tail(_) | FloatUse::Dropped => None,
                })
                .collect();
            let named = !h.float_bits.is_empty() || !callees.is_empty();
            let single = if named {
                h.float_bits.iter().chain(&callees).all(|&b| b == 32)
            } else {
                !read.is_empty() && read.iter().all(|&b| b == 32)
            };
            body[i] = Some(if single { 32 } else { 64 });
            changed = true;
        }
        if !changed {
            break;
        }
    }
    let mut taken: Vec<bool> = called
        .iter()
        .zip(floats)
        .zip(last)
        .zip(&declared)
        .map(|(((c, h), &last), d)| match d {
            Some(d) => d.is_some(),
            None => {
                c.xmm0.iter().any(|site| matches!(site, FloatUse::Read(_)))
                    || (c.xmm0.is_empty() && last && h.own)
            }
        })
        .collect();
    for _ in 0..PASS_ROUNDS_MAX {
        let mut changed = false;
        for (i, c) in called.iter().enumerate() {
            if taken[i] {
                continue;
            }
            let handed_on = c.xmm0.iter().any(|site| match site {
                FloatUse::Tail(caller) => analysis
                    .entry_index
                    .get(caller)
                    .is_some_and(|&j| taken[j] && body[j].is_some()),
                FloatUse::Read(_) | FloatUse::Dropped => false,
            });
            if handed_on {
                taken[i] = true;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    let mut found: Vec<Option<u8>> = body
        .into_iter()
        .zip(taken)
        .zip(read)
        .zip(&declared)
        .map(|(((bits, taken), &read), d)| match d {
            Some(d) => *d,
            None => bits.filter(|_| !read && taken),
        })
        .collect();
    for _ in 0..PASS_ROUNDS_MAX {
        let mut changed = false;
        for (i, h) in floats.iter().enumerate() {
            if found[i].is_some()
                || declared[i].is_some()
                || read[i]
                || h.own
                || h.nothing
                || h.unknown
                || h.calls.is_empty()
            {
                continue;
            }
            let callees: Option<Vec<u8>> = h.calls.iter().map(|c| callee(c, &found)).collect();
            if let Some(callees) = callees {
                found[i] = Some(if callees.iter().all(|&b| b == 32) {
                    32
                } else {
                    64
                });
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    found
}

/// The width of the floating-point result each 32-bit function hands back
/// in `st0`, for the functions that hand one back.
///
/// A function hands one back when every exit leaves the x87 stack one value
/// deeper than the function took it ([`x87::flow`]), an exit that hands on
/// a callee's result counting what that callee leaves: a C runtime helper
/// by its name ([`x87::helper`]) or its body ([`x87::leaf_helper`]), or a
/// function so found. The chains of such callees run to a fixpoint, capped
/// at [`PASS_ROUNDS_MAX`] rounds. A function that takes more than a helper
/// does keeps a stack the walk lost track of, and says nothing. A value
/// left on the stack is the result whatever the callers do with rax
/// (`fnstsw ax` reads the float's compare through it). The value is
/// extended precision on the stack, so the width is a `double`'s.
///
/// # Arguments
///
/// * `program` - The image the functions are decoded from.
/// * `analysis` - The functions.
/// * `kept` - The functions that leave the x87 stack alone ([`x87_kept`]).
///
/// # Returns
///
/// One width per function, in order, `None` for no float result.
fn x87_results(program: &Program, analysis: &Analysis, kept: &BTreeSet<u64>) -> Vec<Option<u8>> {
    /// Width of the value an x87 register holds, as C declares it.
    const DOUBLE: u8 = 64;
    let imports: BTreeMap<u64, &str> = program
        .symbols
        .iter()
        .filter(|s| s.kind == SymbolKind::Import && s.addr != 0)
        .map(|s| (s.addr, s.name.as_str()))
        .collect();
    let leaves: Vec<Option<x87::Effect>> = striped_with(
        &analysis.functions,
        CLASSIFY_MIN,
        || RefCell::new(InstructionInfoFactory::new()),
        |factory, f| x87::leaf_helper(program, analysis, &mut factory.borrow_mut(), f),
    );
    let kind = |t: u64| {
        let name = analysis
            .function(t)
            .and_then(|f| f.name.as_deref())
            .or_else(|| imports.get(&t).copied());
        let leaf = || {
            leaves
                .get(*analysis.entry_index.get(&t)?)
                .copied()
                .flatten()
        };
        match name.and_then(x87::helper).or_else(leaf) {
            Some(e) => x87::Call::Helper(e),
            None if kept.contains(&t) => x87::Call::Kept,
            None => x87::Call::Plain,
        }
    };
    let callee = |i: &Instruction| Some(x87::named_target(i).map_or(x87::Call::Plain, kind));
    let flows: Vec<Option<x87::Flow>> = striped_with(
        &analysis.functions,
        CLASSIFY_MIN,
        || RefCell::new(InstructionInfoFactory::new()),
        |factory, f| {
            x87::flow(program, 32, &mut factory.borrow_mut(), f, &callee)
                .filter(|flow| flow.takes <= x87::OPERANDS_MAX)
        },
    );
    let mut net: Vec<Option<i32>> = vec![None; flows.len()];
    for _ in 0..PASS_ROUNDS_MAX {
        let mut changed = false;
        for (i, flow) in flows.iter().enumerate() {
            let Some(flow) = flow.as_ref().filter(|_| net[i].is_none()) else {
                continue;
            };
            let handed_on = |c: Option<u64>| match kind(c?) {
                x87::Call::Helper(e) => Some(i32::from(e.gives) - i32::from(e.takes)),
                x87::Call::Kept => Some(0),
                x87::Call::Plain => net[*analysis.entry_index.get(&c?)?],
            };
            if let Some(g) = flow.gives(&handed_on) {
                net[i] = Some(i32::from(g) - i32::from(flow.takes));
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    flows
        .iter()
        .zip(net)
        .map(|(flow, net)| (net? + i32::from(flow.as_ref()?.takes) == 1).then_some(DOUBLE))
        .collect()
}

/// Tells, per function, whether its body returns nothing.
///
/// A function returns nothing when it reaches a `ret` without writing rax
/// ([`Handed::nothing`]), or when some exit hands back what a callee left
/// in rax and that callee leaves nothing there itself, by its declared
/// signature or by these rules without a signature saying otherwise: a
/// call or a jump to a function that produces no value, or hands a float
/// back in xmm0 ([`float_results`]), produces none in rax. A function
/// with a value hands one back on every path, so one path handing back a
/// leftover says it has none, whatever its other exits write (Rust's drop
/// glue sets `eax` to test a discriminant, then calls a drop that
/// returns nothing on the other path).
/// The second rule runs to a fixpoint over chains of wrappers, capped at
/// [`PASS_ROUNDS_MAX`] rounds. A function some caller reads the result of,
/// one that hands rax back untouched and one that hands a float back in
/// xmm0 are never taken to return nothing.
///
/// # Arguments
///
/// * `analysis` - The functions, in the order of the other arguments.
/// * `kept` - Whether each one hands rax back untouched ([`kept`]).
/// * `handed` - What their exits hand back ([`handed_back`]).
/// * `read` - Whether some caller reads each one's result.
/// * `floats` - The float result each hands back ([`float_results`]).
///
/// # Returns
///
/// One flag per function, in order.
fn produces_nothing(
    analysis: &Analysis,
    kept: &[bool],
    handed: &[Handed],
    read: &[bool],
    floats: &[Option<u8>],
) -> Vec<bool> {
    let declared = |j: usize| {
        analysis
            .functions
            .get(j)?
            .signature
            .as_ref()
            .map(|s| s.ret == "void")
    };
    let open: Vec<bool> = (0..handed.len())
        .map(|i| !read[i] && (!kept[i] || !handed[i].calls.is_empty()) && floats[i].is_none())
        .collect();
    let mut nothing: Vec<bool> = open
        .iter()
        .zip(handed)
        .map(|(&open, h)| open && h.nothing)
        .collect();
    for _ in 0..PASS_ROUNDS_MAX {
        let mut changed = false;
        for (i, h) in handed.iter().enumerate() {
            if nothing[i] || !open[i] {
                continue;
            }
            let void = |c: &u64| {
                analysis
                    .entry_index
                    .get(c)
                    .is_some_and(|&j| match declared(j) {
                        Some(void) => void,
                        None => nothing[j] || floats[j].is_some(),
                    })
            };
            if h.calls.iter().any(void) {
                nothing[i] = true;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    nothing
}

/// The functions that hand each result register back untouched, by entry.
#[derive(Debug, Default)]
pub(crate) struct Kept {
    /// Those that leave rax alone.
    rax: BTreeSet<u64>,
    /// Those that leave rdx alone.
    rdx: BTreeSet<u64>,
    /// Those that leave xmm0 alone.
    pub(crate) xmm0: BTreeSet<u64>,
}

/// What one function writes itself, for [`kept`].
struct Own {
    /// The function's entry.
    entry: u64,
    /// The functions it jumps out to ([`Leaving::Through`]).
    targets: Vec<u64>,
    /// It leaves rax alone.
    rax: bool,
    /// It leaves rdx alone.
    rdx: bool,
    /// It leaves xmm0 alone.
    xmm0: bool,
}

/// The functions that hand a result register back untouched.
///
/// On every path out of one nothing writes the register and nothing is
/// called, so a call to it is not a result and the caller's value survives
/// it: a stack-cookie check compares `rcx` with the cookie and returns,
/// jumping to a function that never returns on a mismatch, and the double a
/// caller computed in xmm0 before checking is still there. A path that jumps
/// to another function comes back with what that one wrote, so it has to
/// leave the register alone too ([`closed`]).
///
/// Only functions of at most [`PRESERVE_MAX`] instructions are read, and a
/// cookie check however long the report read as a part of it is, so a
/// jump to a longer one loses the register as a call to it does. One
/// without a `ret` of its own is not listed, and for rax and xmm0 nor is a
/// lone `ret`: a stub says nothing about its callers, as for its arity.
/// Built once per analysis.
///
/// # Arguments
///
/// * `program` - The image the functions are decoded from.
/// * `analysis` - The functions, and those known never to return.
pub(crate) fn kept(program: &Program, analysis: &Analysis) -> Arc<Kept> {
    analysis.derived.get_or_build("kept_results", (), || {
        let Some(bitness) = program.arch.bitness() else {
            return Kept::default();
        };
        let own: Vec<Own> = striped_with(
            &analysis.functions,
            CLASSIFY_MIN,
            || RefCell::new(InstructionInfoFactory::new()),
            |factory, f| {
                let body = Body::new(program, bitness, f);
                if f.instr_count > PRESERVE_MAX && body.cookie_failure().is_none() {
                    return None;
                }
                let (blocks, targets) = match leaving(&body, analysis) {
                    Leaving::Never => (Vec::new(), Vec::new()),
                    Leaving::Through { blocks, targets } => (blocks, targets),
                    Leaving::Unknown => return None,
                };
                let factory = &mut *factory.borrow_mut();
                let mut free = |writes: fn(&mut InstructionInfoFactory, &Instruction) -> bool| {
                    let mut code = blocks.iter().flat_map(|&b| body.code(b));
                    code.all(|i| !writes(factory, i))
                };
                Some(Own {
                    entry: f.entry,
                    rax: free(writes_rax),
                    rdx: free(writes_rdx),
                    xmm0: free(|factory, i| is_call(i) || writes_xmm0(factory, i)),
                    targets,
                })
            },
        )
        .into_iter()
        .flatten()
        .collect();
        let of = |alone: fn(&Own) -> bool, floor: usize| {
            let own = own.iter().filter(|o| alone(o));
            let mut kept = closed(
                &own.map(|o| (o.entry, o.targets.as_slice()))
                    .collect::<Vec<_>>(),
            );
            kept.retain(|&entry| {
                analysis.function(entry).is_some_and(|f| {
                    f.instr_count > floor && f.blocks.iter().any(|b| b.term == BlockTerm::Ret)
                })
            });
            kept
        };
        Kept {
            rax: of(|o| o.rax, 1),
            rdx: of(|o| o.rdx, 0),
            xmm0: of(|o| o.xmm0, 1),
        }
    })
}

/// How a function leaves for its caller.
enum Leaving {
    /// It never does, as discovery proved or its import's name says.
    Never,
    /// By a `ret`, or a jump to a function that returns for it, or by running
    /// on into one.
    Through {
        /// The blocks on a path to a `ret` or to one of the targets, in order.
        blocks: Vec<usize>,
        /// The addresses it jumps out to or runs on into.
        targets: Vec<u64>,
    },
    /// By a way the blocks do not show: a jump through a register or memory
    /// or a far one, code that runs on to where no function is known to
    /// start, or a retpoline ([`Body::replaces_return`]).
    Unknown,
}

/// Returns how a function leaves for its caller.
///
/// A jump to a function that never returns does not, and nor does the one a
/// stack-cookie check makes to its failure report
/// ([`Body::cookie_failure`]), whether or not discovery saw that never to
/// return. Nor does any block after that jump, when the report was read as a
/// part of the check. A thunk of an import that never returns
/// (`ExitProcess`) is such a function itself.
///
/// No way out seen is no proof that there is none, and a retpoline
/// ([`Body::replaces_return`]) is one that the blocks do not show.
///
/// # Arguments
///
/// * `body` - The function's body.
/// * `analysis` - The functions known never to return.
fn leaving(body: &Body<'_>, analysis: &Analysis) -> Leaving {
    let (f, index, preds) = (body.f, body.index(), body.preds());
    let named = f.name.as_deref().filter(|_| f.thunk.is_some());
    if analysis.noreturn.contains(&f.entry)
        || named.is_some_and(|name| is_noreturn_name(bare_name(name)))
    {
        return Leaving::Never;
    }
    if f.callees.iter().any(|&t| body.replaces_return(t)) {
        return Leaving::Unknown;
    }
    let failure = body.cookie_failure();
    let failing = failure
        .and_then(|at| index.get(&at))
        .map_or_else(BTreeSet::new, |&b| {
            let inside = |b: &BasicBlock| {
                let successors = b.successors.iter();
                successors
                    .filter_map(|s| index.get(s).copied())
                    .collect::<Vec<usize>>()
            };
            reached(&f.blocks.iter().map(inside).collect::<Vec<_>>(), vec![b])
        });
    let mut targets: Vec<u64> = Vec::new();
    let mut exits: Vec<usize> = Vec::new();
    for (b, block) in f.blocks.iter().enumerate() {
        if failing.contains(&b) {
            continue;
        }
        let next = runs_on_to(analysis, block);
        let unseen = match block.term {
            BlockTerm::Indirect | BlockTerm::Jmp | BlockTerm::Fall => {
                block.successors.is_empty() && next.is_none()
            }
            BlockTerm::Ret | BlockTerm::Cond | BlockTerm::Call | BlockTerm::Invalid => false,
        };
        if unseen {
            return Leaving::Unknown;
        }
        let known = targets.len();
        targets.extend(block.successors.iter().copied().chain(next).filter(|s| {
            !index.contains_key(s) && !analysis.noreturn.contains(s) && failure != Some(*s)
        }));
        if block.term == BlockTerm::Ret || targets.len() > known {
            exits.push(b);
        }
    }
    if exits.is_empty() {
        return Leaving::Unknown;
    }
    Leaving::Through {
        blocks: reached(preds, exits).into_iter().collect(),
        targets,
    }
}

/// Returns the function a block runs on into: the one that starts where the
/// block ends, when nothing in the block leads elsewhere.
///
/// # Arguments
///
/// * `analysis` - The functions.
/// * `block` - The block.
pub(crate) fn runs_on_to(analysis: &Analysis, block: &BasicBlock) -> Option<u64> {
    let onward = block.term == BlockTerm::Fall && block.successors.is_empty();
    (onward && analysis.function(block.end).is_some()).then_some(block.end)
}

/// Tells whether a function may leave for its caller by a way its blocks do
/// not show ([`Leaving::Unknown`]), so that code nobody read runs before the
/// caller goes on.
///
/// # Arguments
///
/// * `program` - The image.
/// * `analysis` - The functions known never to return.
/// * `bitness` - 32 or 64.
/// * `f` - The function.
pub(crate) fn leaves_unseen(
    program: &Program,
    analysis: &Analysis,
    bitness: u32,
    f: &Function,
) -> bool {
    matches!(
        leaving(&Body::new(program, bitness, f), analysis),
        Leaving::Unknown
    )
}

/// Returns the blocks reached from some blocks along the edges given, those
/// included.
///
/// # Arguments
///
/// * `edges` - Per block, the blocks it leads to: its predecessors for the
///   blocks that come to the given ones, its successors for those after.
/// * `stack` - The blocks to start from.
fn reached(edges: &[Vec<usize>], mut stack: Vec<usize>) -> BTreeSet<usize> {
    let mut found = BTreeSet::new();
    while let Some(b) = stack.pop() {
        if found.insert(b) {
            stack.extend(edges.get(b).into_iter().flatten());
        }
    }
    found
}

/// Returns the functions whose every callee is one of them too: all of them
/// but those a chain of callees leads from to a function not among them.
///
/// Functions that only hand over to each other stay, since no path through
/// them meets a function that is not listed.
///
/// # Arguments
///
/// * `links` - Each function's entry and the functions it hands over to.
fn closed(links: &[(u64, &[u64])]) -> BTreeSet<u64> {
    let mut kept: BTreeSet<u64> = links.iter().map(|(entry, _)| *entry).collect();
    let mut callers: BTreeMap<u64, Vec<u64>> = BTreeMap::new();
    for (entry, callees) in links {
        for callee in *callees {
            callers.entry(*callee).or_default().push(*entry);
        }
    }
    let unlisted = callers.keys().filter(|callee| !kept.contains(callee));
    let mut lost: Vec<u64> = unlisted.copied().collect();
    while let Some(callee) = lost.pop() {
        for caller in callers.get(&callee).into_iter().flatten() {
            if kept.remove(caller) {
                lost.push(*caller);
            }
        }
    }
    kept
}

/// The direct calls a function makes on its way out, and the functions it
/// jumps out to, when nothing there touches the x87 stack.
///
/// # Arguments
///
/// * `body` - The function's body.
/// * `analysis` - The functions known never to return.
/// * `factory` - Register-access facts.
///
/// # Returns
///
/// The callees, none for a function that never returns, or `None` when an
/// x87 instruction or a call through a pointer lies on a path out, the
/// function leaves for where nothing says ([`leaving`]), or it is the thunk
/// of an import that returns.
fn x87_free_calls(
    body: &Body<'_>,
    analysis: &Analysis,
    factory: &mut InstructionInfoFactory,
) -> Option<Vec<u64>> {
    let (blocks, mut calls) = match leaving(body, analysis) {
        Leaving::Never => return Some(Vec::new()),
        Leaving::Through { blocks, targets } => (blocks, targets),
        Leaving::Unknown => return None,
    };
    for b in blocks {
        for i in body.code(b) {
            if x87::touches(factory, i) {
                return None;
            }
            match i.flow_control() {
                FlowControl::Call => calls.push(i.near_branch_target()),
                FlowControl::IndirectCall => return None,
                FlowControl::Next
                | FlowControl::UnconditionalBranch
                | FlowControl::ConditionalBranch
                | FlowControl::IndirectBranch
                | FlowControl::Return
                | FlowControl::Interrupt
                | FlowControl::Exception
                | FlowControl::XbeginXabortXend => {}
            }
        }
    }
    Some(calls)
}

/// The functions that leave the x87 stack as their caller left it.
///
/// Such a function runs no x87 instruction on its way out, and every call
/// it makes there and every jump out goes straight to a function that
/// leaves the stack alone too ([`closed`]), so a value a caller keeps on the
/// stack across a call to it is still there afterwards: a compiler that sees
/// the whole program keeps a `0.0` on the stack across a call to a string
/// compare. Built once per analysis.
///
/// # Arguments
///
/// * `program` - The image the functions are decoded from.
/// * `analysis` - The functions.
///
/// # Returns
///
/// The entries of the functions found.
pub(crate) fn x87_kept(program: &Program, analysis: &Analysis) -> Arc<BTreeSet<u64>> {
    analysis.derived.get_or_build("x87_kept", (), || {
        let Some(bitness) = program.arch.bitness() else {
            return BTreeSet::new();
        };
        let calls: Vec<(u64, Vec<u64>)> = striped_with(
            &analysis.functions,
            CLASSIFY_MIN,
            || RefCell::new(InstructionInfoFactory::new()),
            |factory, f| {
                let body = Body::new(program, bitness, f);
                x87_free_calls(&body, analysis, &mut factory.borrow_mut())
                    .map(|calls| (f.entry, calls))
            },
        )
        .into_iter()
        .flatten()
        .collect();
        let calls = calls
            .iter()
            .map(|(entry, calls)| (*entry, calls.as_slice()));
        closed(&calls.collect::<Vec<_>>())
    })
}

/// What a 32-bit callee does with the vector registers across a call.
///
/// The standard 32-bit conventions pass floats on the stack and return
/// them in `st0`, and every vector register is the callee's to clobber;
/// the C runtime's SSE2 helpers, and functions a whole-program compiler
/// gives a convention of its own, take their floats in `xmm0` and up and
/// hand the result back in `xmm0`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub(crate) struct Sse {
    /// A bit per vector register the callee takes an argument in, `xmm0`
    /// the lowest.
    pub(crate) args: u8,
    /// The callee hands a float back in `xmm0`.
    pub(crate) returns: bool,
}

/// What the C runtime SSE2 helper a name names does with the vector
/// registers.
///
/// `__libm_sse2_*` take their double or float in `xmm0`, `pow` and `atan2`
/// a second in `xmm1`, and return in `xmm0`; `__ltod3` and `__ultod3` turn
/// the integer in `edx:ecx` into a double in `xmm0`; `__dtol3` and its kin
/// turn the float in `xmm0` into an integer in `edx:eax`.
///
/// # Arguments
///
/// * `name` - A function or import name, `dll!` prefix and leading
///   underscores allowed.
///
/// # Returns
///
/// The helper's use, or `None` for any other name.
pub(crate) fn sse_helper(name: &str) -> Option<Sse> {
    let bare = super::bare_name(name).trim_start_matches('_');
    if let Some(rest) = bare.strip_prefix("libm_sse2_") {
        let two = rest.starts_with("pow") || rest.starts_with("atan2");
        return Some(Sse {
            args: if two { 0b11 } else { 0b1 },
            returns: true,
        });
    }
    match bare {
        "ltod3" | "ultod3" => Some(Sse {
            args: 0,
            returns: true,
        }),
        "dtol3" | "dtoui3" | "dtoul3" | "ftol3" | "ftoui3" | "ftoul3" => Some(Sse {
            args: 0b1,
            returns: false,
        }),
        _ => None,
    }
}

/// What a 32-bit function's body does with the vector registers ([`Sse`]).
///
/// It takes an argument in each of `xmm0` to `xmm5`, as many as
/// `__vectorcall` passes, it reads on some path from its entry before
/// writing it, walking at most [`VECTOR_SCAN_MAX`] blocks: the convention
/// leaves nothing in them at a call, and after a call it makes they hold
/// what that call left. It hands a float back
/// in `xmm0` when its body leaves one there and some caller reads it right
/// after the call ([`float_use`]): a body that uses `xmm0` for scratch and
/// returns in rax leaves its last write there too, but no caller reads
/// what the call clobbered. A caller may read rax as well, since a
/// compiler that knows a helper keeps `eax` keeps its own value there
/// across the call. The body leaves one when it hands none back on the x87 stack, at least
/// one exit writes `xmm0`, and every exit's last write of it is the
/// function's own or a call to a helper that returns there
/// ([`sse_helper`]); an exit that writes nothing hands back the argument
/// it was given.
///
/// # Arguments
///
/// * `program` - The image the function is decoded from.
/// * `analysis` - The functions, for the callees' names.
/// * `f` - The function.
pub(crate) fn sse_call(program: &Program, analysis: &Analysis, f: &Function) -> Sse {
    let Some(bitness) = program.arch.bitness() else {
        return Sse::default();
    };
    let mut factory = InstructionInfoFactory::new();
    let vectors = [
        Register::ZMM0,
        Register::ZMM1,
        Register::ZMM2,
        Register::ZMM3,
        Register::ZMM4,
        Register::ZMM5,
    ];
    let body = Body::new(program, bitness, f);
    let idx = body.index();
    let mut open_at: Vec<u8> = vec![0; f.blocks.len()];
    let mut work: Vec<usize> = Vec::new();
    if let Some(&entry) = idx.get(&f.entry) {
        open_at[entry] = ALL_VECTORS;
        work.push(entry);
    }
    let (mut read, mut fuel) = (0u8, VECTOR_SCAN_MAX);
    while let Some(b) = work.pop() {
        if fuel == 0 {
            break;
        }
        fuel -= 1;
        let mut open = open_at[b];
        for i in body.code(b) {
            if is_call(i) {
                open = 0;
                continue;
            }
            for (k, &full) in vectors.iter().enumerate() {
                let bit = 1u8 << k;
                if open & bit != 0 && reads_vector(&mut factory, i, full) {
                    read |= bit;
                }
            }
            for ur in factory.info(i).used_registers() {
                if let Some(k) = vectors
                    .iter()
                    .position(|v| *v == ur.register().full_register())
                    && matches!(ur.access(), OpAccess::Write | OpAccess::ReadWrite)
                {
                    open &= !(1u8 << k);
                }
            }
        }
        for &s in f.blocks[b].successors.iter().filter_map(|s| idx.get(s)) {
            if open_at[s] | open != open_at[s] {
                open_at[s] |= open;
                work.push(s);
            }
        }
    }
    let h = handed_back(&body, analysis, &mut factory, &[], ResultReg::Xmm0);
    let helper = |c: &u64| {
        analysis
            .function(*c)
            .and_then(|g| g.name.as_deref())
            .and_then(sse_helper)
            .is_some_and(|s| s.returns)
    };
    let leaves_float = f.ret_float.is_none()
        && !h.unknown
        && (h.own || !h.calls.is_empty())
        && h.calls.iter().all(helper);
    let sites = Sites::unordered(program, analysis, bitness);
    let mut code = Decoded::default();
    let returns = leaves_float
        && analysis
            .xrefs_to(f.entry)
            .iter()
            .filter(|s| s.kind == RefKind::Call)
            .any(|s| {
                code.clear();
                sites.call(&mut code, s.va).is_some_and(|call| {
                    let used = float_use(&sites, &mut factory, &mut code, &call, &[]);
                    matches!(used, FloatUse::Read(_))
                })
            });
    Sse {
        args: read,
        returns,
    }
}

/// Width in bits of a read of the return register.
///
/// # Arguments
///
/// * `r` - The register read (`al`, `ah`, `ax`, `eax` or `rax`).
fn read_bits(r: Register) -> u8 {
    match r.size() {
        1 if r == Register::AH => 16,
        1 => 8,
        2 => 16,
        4 => 32,
        _ => 64,
    }
}

/// Lane in bits a write of the return register defines.
///
/// A 32-bit write zero-extends, so the register holds a 32-bit value: a
/// function whose every exit writes `eax` returns that wide.
///
/// # Arguments
///
/// * `r` - The register written (`al`, `ah`, `ax`, `eax` or `rax`).
fn write_bits(r: Register) -> u8 {
    match r.size() {
        1 if r == Register::AH => 16,
        1 => 8,
        2 => 16,
        4 => 32,
        _ => 64,
    }
}

/// Width in bits of the value a function's own `ret`s hand back through rax.
///
/// The last write of rax reaching each `ret` decides, as [`lane_before`]
/// does for the decompiled function itself: when every returning path ends
/// its rax writes with a byte (or word) write, or with a value that fits
/// one ([`value_lane`]), the function returns that lane; a returning block
/// entered only when rax is zero (`test eax, eax; je`) returns a byte along
/// that edge ([`zero_edge`]). Only the returning blocks and their
/// predecessors, up to [`RET_LANE_DEPTH`] back, are decoded.
///
/// # Arguments
///
/// * `body` - The function's body.
/// * `factory` - Register-access facts.
///
/// # Returns
///
/// 8 or 16 for a narrow result, 64 for the whole register (a function
/// without a `ret` included).
fn body_lane(body: &Body<'_>, factory: &mut InstructionInfoFactory) -> u8 {
    let f = body.f;
    let mut known = |b: usize, from: Option<usize>| -> Option<u8> {
        match from {
            None => last_rax_write(factory, body.code(b)).map(|(_, value)| value),
            Some(p) => {
                let target = f.blocks.get(b)?.start;
                zero_edge(body.code(p), target).then_some(8)
            }
        }
    };
    let lane = f
        .blocks
        .iter()
        .enumerate()
        .filter(|(_, b)| matches!(b.term, BlockTerm::Ret))
        .map(|(b, _)| lane_before(b, &mut known, body.preds(), RET_LANE_DEPTH))
        .max()
        .unwrap_or(0);
    if lane == 0 { 64 } else { lane }
}

/// Width every write of rax in the function stays at or below, when that
/// is at most a byte or a word.
///
/// A partial write merges into what the caller had in `rax`, so a caller
/// reading the whole register after the call reads its own value with the
/// lane merged in; one full write anywhere (`mov eax, 0x50` zeroes the
/// upper half, `lea rax, [rsp+0xf]` puts a callee value there) or a call
/// replaces those bits with the callee's own, and no caller bit survives.
/// A function that writes rax nowhere passes it through whole, which
/// [`kept`] states instead.
///
/// # Arguments
///
/// * `body` - The function's body.
/// * `factory` - Register-access facts.
///
/// # Returns
///
/// The widest lane written, 8 or 16, or 64 when some write (or a call)
/// covers the register fully or nothing writes it.
fn body_write(body: &Body<'_>, factory: &mut InstructionInfoFactory) -> u8 {
    let mut lane = 0u8;
    for b in 0..body.f.blocks.len() {
        for i in body.code(b) {
            if is_call(i) {
                return 64;
            }
            let Some(r) = rax_write(factory, i) else {
                continue;
            };
            lane = lane.max(write_bits(r));
            if lane > 16 {
                return 64;
            }
        }
    }
    if lane == 0 { 64 } else { lane }
}

/// Tells whether the edge from a block into `target` is taken only when rax
/// is zero.
///
/// The block must end `test eax, eax` (or `cmp eax, 0`, either width)
/// followed by `je target`, or by `jne` elsewhere falling through into
/// `target`. A `loope` or `loopne` there is neither: it leaves on the
/// count register too, with any rax.
///
/// # Arguments
///
/// * `instrs` - The predecessor block.
/// * `target` - Start of the block the edge enters.
fn zero_edge(instrs: &[Instruction], target: u64) -> bool {
    let [.., test, jump] = instrs else {
        return false;
    };
    let whole = |r: Register| r.full_register() == Register::RAX && r.size() >= 4;
    let tests_rax = match test.mnemonic() {
        Mnemonic::Test => {
            test.op0_kind() == OpKind::Register
                && test.op1_kind() == OpKind::Register
                && test.op0_register() == test.op1_register()
                && whole(test.op0_register())
        }
        Mnemonic::Cmp => {
            test.op0_kind() == OpKind::Register
                && whole(test.op0_register())
                && is_imm(test.op1_kind())
                && test.immediate(1) == 0
        }
        _ => false,
    };
    if !tests_rax || !jump.is_jcc_short_or_near() {
        return false;
    }
    match jump.condition_code() {
        ConditionCode::e => jump.near_branch_target() == target,
        ConditionCode::ne => jump.next_ip() == target,
        _ => false,
    }
}

/// Lane of the last write of rax in a block, scanning from its end.
///
/// # Arguments
///
/// * `factory` - Register-access facts.
/// * `instrs` - The block.
///
/// # Returns
///
/// The lane the last writer writes and the lane its value fits
/// ([`value_lane`]), both 64 for a call, `None` when nothing in the block
/// writes rax.
pub(super) fn last_rax_write(
    factory: &mut InstructionInfoFactory,
    instrs: &[Instruction],
) -> Option<(u8, u8)> {
    instrs.iter().rev().find_map(|i| {
        if is_call(i) {
            return Some((64, 64));
        }
        rax_write(factory, i).map(|r| {
            let written = write_bits(r);
            (written, value_lane(i, written))
        })
    })
}

/// Lane in bits the value an instruction leaves in rax fits.
///
/// A constant moved in, a zero from `xor eax, eax`, a zero-extended byte
/// or word (`movzx`), or an `and` with a small mask fits the lane its value
/// names, whatever width the instruction writes; the result of anything
/// else is as wide as the write. Reading such a value as a byte or word is
/// the value itself, so a caller may drop the mask.
///
/// # Arguments
///
/// * `i` - The instruction writing rax.
/// * `written` - The lane it writes ([`write_bits`]).
fn value_lane(i: &Instruction, written: u8) -> u8 {
    let immediate = is_imm(i.op1_kind());
    let bound = match i.mnemonic() {
        Mnemonic::Mov | Mnemonic::And if immediate => Some(i.immediate(1)),
        Mnemonic::Xor
            if i.op1_kind() == OpKind::Register && i.op0_register() == i.op1_register() =>
        {
            Some(0)
        }
        Mnemonic::Movzx => {
            let bytes = match i.op1_kind() {
                OpKind::Register => i.op1_register().size(),
                OpKind::Memory => i.memory_size().size(),
                _ => 8,
            };
            Some(match bytes {
                1 => 0xff,
                2 => 0xffff,
                _ => u64::MAX,
            })
        }
        _ => None,
    };
    match bound {
        Some(c) if c <= 0xff => written.min(8),
        Some(c) if c <= 0xffff => written.min(16),
        _ => written,
    }
}

/// Lane of the last rax write reaching the end of block `b`.
///
/// The block's own write wins; otherwise the widest among its predecessors'
/// up to `depth` blocks back, each predecessor's edge into `b` fixing the
/// lane itself when it can; a block without predecessors, or past the
/// depth, is the whole register.
///
/// # Arguments
///
/// * `b` - Block index.
/// * `known` - `known(b, None)` is the lane of block `b`'s own last rax
///   write; `known(b, Some(p))` the lane the edge from `p` into `b` fixes.
/// * `preds` - Predecessor block indices per block.
/// * `depth` - Blocks left to follow.
pub(super) fn lane_before(
    b: usize,
    known: &mut dyn FnMut(usize, Option<usize>) -> Option<u8>,
    preds: &[Vec<usize>],
    depth: u8,
) -> u8 {
    if let Some(w) = known(b, None) {
        return w;
    }
    let Some(ps) = preds.get(b).filter(|p| !p.is_empty()) else {
        return 64;
    };
    if depth == 0 {
        return 64;
    }
    let mut lane = 0;
    for &p in ps {
        let through = match known(b, Some(p)) {
            Some(w) => w,
            None => lane_before(p, known, preds, depth - 1),
        };
        if through == 64 {
            return 64;
        }
        lane = lane.max(through);
    }
    lane
}

/// A cycle reaches the full register at the depth limit, so later
/// predecessors cannot widen the result.
///
/// # Panics
///
/// When the walk explores the remaining branches of a dense cycle.
#[test]
fn a_full_return_lane_ends_the_predecessor_search() {
    let preds = vec![vec![0, 1, 2]; 3];
    let mut visits = 0;
    let mut known = |_, _| {
        visits += 1;
        None
    };
    assert_eq!(lane_before(0, &mut known, &preds, RET_LANE_DEPTH), 64);
    assert_eq!(visits, 2 * RET_LANE_DEPTH + 1);
}

/// Classifies what the code after a call does with `rax`.
///
/// Every path from the return address is scanned, down both sides of each
/// conditional branch and through each jump within the caller, until rax is
/// read whole, written, clobbered by another call, or handed on by a `ret`
/// (a narrower read goes on, so the widest read is the width); a path
/// ending in `int3` or `ud2` reads nothing. A write of any part ends the
/// path: the byte a caller sets is its own value, and what a wider read
/// merges in around it the code does not use, so `seta dl; test dl, dl`
/// and `setne dl; xor eax, edx; test al, al` use nothing the call left;
/// nor does an idiom that sets the register whatever it held (`or rax,
/// -1`, where MSVC starts a length loop).
/// A path that leaves the caller's blocks, branches indirectly, or runs
/// past [`SCAN_MAX`] instructions is not followed, and nor are more than
/// [`PATHS_MAX`] paths. An instruction is checked for a read of rax before
/// anything else, so `call [rax+0x10]` and `jmp rax` use the value.
///
/// # Arguments
///
/// * `sites` - The image and the callers' block bounds.
/// * `factory` - Reused instruction-info factory.
/// * `code` - What the site's other scans decoded.
/// * `call` - The call ([`Sites::call`]).
/// * `reg` - The result register the caller's use of is classified, `rax`
///   or `rdx`.
///
/// # Returns
///
/// [`Site::Used`] when some path reads the value (with the widest read),
/// else [`Site::Unknown`] when some path could not be followed, else
/// [`Site::Tail`] when some path returns it, else [`Site::Dead`].
fn classify(
    sites: &Sites<'_>,
    factory: &mut InstructionInfoFactory,
    code: &mut Decoded,
    call: &Call<'_>,
    reg: Register,
    rdx_args: &[bool],
) -> Site {
    let (analysis, bitness) = (sites.analysis, sites.bitness);
    let (caller, ordered) = (call.caller, call.ordered);
    let in_caller = |va: u64| block_starting(&caller.blocks, va, ordered).is_some();
    let mut used: Option<u8> = None;
    let mut unknown = false;
    let mut tail = false;
    let mut work = vec![call.after];
    let mut entered: Vec<u64> = Vec::new();
    while let Some(start) = work.pop() {
        if entered.contains(&start) {
            continue;
        }
        if entered.len() == PATHS_MAX {
            unknown = true;
            break;
        }
        entered.push(start);
        let Some(mut block) = block_holding(&caller.blocks, start, ordered) else {
            unknown = true;
            continue;
        };
        let mut va = start;
        let mut ended = false;
        for _ in 0..SCAN_MAX {
            if va >= block.end {
                let Some(next) = block_starting(&caller.blocks, va, ordered) else {
                    break;
                };
                block = next;
            }
            let Some(instr) = code.at(sites, va) else {
                break;
            };
            let mut read = None;
            let mut written = false;
            let set_only = sets_without_reading(&instr).then(|| instr.op0_register());
            for ur in factory.info(&instr).used_registers() {
                if ur.register().full_register() != reg {
                    continue;
                }
                match ur.access() {
                    _ if set_only == Some(ur.register()) => written = true,
                    OpAccess::Read
                    | OpAccess::CondRead
                    | OpAccess::ReadWrite
                    | OpAccess::ReadCondWrite => {
                        read = read.max(Some(read_bits(ur.register())));
                    }
                    OpAccess::Write | OpAccess::CondWrite => written = true,
                    OpAccess::None | OpAccess::NoMemAccess => {}
                }
            }
            ended = true;
            if let Some(bits) = read {
                used = used.max(Some(bits));
                if bits >= 64 {
                    break;
                }
            }
            if written {
                break;
            }
            let target = instr.near_branch_target();
            match instr.flow_control() {
                FlowControl::Return => tail = true,
                FlowControl::Call | FlowControl::IndirectCall | FlowControl::Exception => {
                    if bitness == 64
                        && reg == Register::RDX
                        && target != 0
                        && let Some(&c) = analysis.entry_index.get(&target)
                        && rdx_args[c]
                    {
                        used = used.max(Some(64));
                    }
                }
                FlowControl::Interrupt => unknown |= instr.mnemonic() != Mnemonic::Int3,
                FlowControl::Next => {
                    va = instr.next_ip();
                    ended = false;
                    continue;
                }
                FlowControl::UnconditionalBranch if in_caller(target) => work.push(target),
                FlowControl::ConditionalBranch if in_caller(target) => {
                    work.push(target);
                    work.push(instr.next_ip());
                }
                FlowControl::UnconditionalBranch
                | FlowControl::ConditionalBranch
                | FlowControl::IndirectBranch
                | FlowControl::XbeginXabortXend => unknown = true,
            }
            break;
        }
        unknown |= !ended;
    }
    if let Some(bits) = used {
        Site::Used(bits)
    } else if unknown {
        Site::Unknown
    } else if tail {
        Site::Tail(caller.entry)
    } else {
        Site::Dead
    }
}
