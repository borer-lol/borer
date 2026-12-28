//! The stack words a caller passes a function: how many it reads and which it
//! changes, itself or in the functions it jumps on to.

use super::lift::region::ranges_overlap;
use super::*;

/// What a function does with the stack words its caller passes, itself and in
/// the functions it hands them on to.
#[derive(Debug, Default)]
pub(super) struct StackParams {
    /// How many its own body reads, up to the highest one.
    pub(super) loaded: u32,
    /// How many the functions it hands them on to take.
    pub(super) handed: u32,
    /// Which of them it may change.
    pub(super) changes: Changes,
}

/// Which stack words a function is known to change.
#[derive(Debug, Clone, Copy, Default)]
pub(super) struct Changes {
    /// A bit per word its own body changes.
    pub(super) own: u32,
    /// Whether it jumps on to a function with the words where they stand, which
    /// may then change more of them ([`changed_past`]).
    pub(super) hands_on: bool,
}

/// How a function jumps out to another, those that always do first.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Jump {
    /// By a `jmp`.
    Always,
    /// By a conditional jump.
    OnCondition,
}

/// What a function's own body does to the stack words its caller passes.
///
/// Only what is known counts, so a word this leaves out may change all the
/// same.
#[derive(Debug, Default)]
struct Scan {
    /// How many it reads, up to the highest one.
    loaded: u32,
    /// A bit per word one of its stores writes, from the first word up, at a
    /// known distance from the entry's stack pointer.
    changed: u32,
    /// Where it jumps on to, on a condition or none, with the stack pointer
    /// where it stood at the entry, which leaves the target the same words, at
    /// most [`TARGETS_MAX`] of them, each once, the unconditional ones first.
    tails: BTreeSet<(Jump, u64)>,
}

/// Most functions the stack words are followed to, over all jumps.
const TARGETS_MAX: usize = 16;

/// Reads what a function does with the stack words its caller passes, and how
/// many the functions it hands them on to take ([`handed_to`]).
///
/// Its own unconditional jumps count what the target takes wherever the stack
/// pointer stands. A conditional one, and every one after its own, is followed
/// only from where it stood at the entry ([`Scan::tails`]).
///
/// PERF: a scan decodes the target, so no target is scanned where neither the
/// function nor anything it reaches takes a stack word ([`reaches_taker`]).
///
/// # Arguments
///
/// * `ctx` - The function's context, for the convention and the callees.
/// * `f` - The function.
/// * `code` - Decoded instructions per block.
/// * `succs` - Successor block indices per block.
/// * `entry` - Index of the entry block.
pub(super) fn stack_params(
    ctx: &Ctx<'_>,
    f: &Function,
    code: &[Vec<Instruction>],
    succs: &[Vec<usize>],
    entry: usize,
) -> StackParams {
    let own = scan(ctx, code, succs, entry);
    let tails: BTreeSet<u64> = own.tails.iter().map(|(_, t)| *t).collect();
    let mut jumps = tails.clone();
    jumps.extend(code.iter().filter_map(|b| tail_target(ctx, b)));
    let mut found = StackParams {
        loaded: own.loaded,
        handed: jumps.iter().map(|t| taken(ctx, *t)).max().unwrap_or(0),
        changes: Changes {
            own: own.changed,
            hands_on: !tails.is_empty(),
        },
    };
    let takes_none = f.stack_args.max(found.loaded).max(found.handed) == 0;
    if takes_none && !reaches_taker(ctx, &tails) {
        return found;
    }
    let past = handed_to(ctx, &own);
    let takes = past.difference(&jumps).map(|t| taken(ctx, *t));
    found.handed = found.handed.max(takes.max().unwrap_or(0));
    found
}

/// Returns the functions and import slots a function hands its stack words on
/// to, within [`lift::TAIL_DEPTH`] jumps and [`TARGETS_MAX`] of them.
///
/// The targets of unconditional jumps, at any distance, come before those of
/// conditional ones. One reached again over fewer jumps is followed again. A
/// target's own scan holds nothing of the targets after it, so a cycle of jumps
/// ends.
///
/// # Arguments
///
/// * `ctx` - The function's context, for the callees.
/// * `own` - The function's own scan.
fn handed_to(ctx: &Ctx<'_>, own: &Scan) -> BTreeSet<u64> {
    let after = |scan: &Scan, jumps: u8| -> Vec<(Jump, u8, u64)> {
        let tails = scan.tails.iter();
        tails.map(|&(jump, t)| (jump, jumps, t)).collect()
    };
    let mut work: BTreeSet<_> = after(own, 1).into_iter().collect();
    let mut seen: BTreeMap<u64, u8> = BTreeMap::new();
    while let Some((_, jumps, t)) = work.pop_first() {
        let skipped = match seen.get(&t) {
            Some(&fewest) => fewest <= jumps,
            None => seen.len() >= TARGETS_MAX,
        };
        if skipped {
            continue;
        }
        seen.insert(t, jumps);
        if jumps < lift::TAIL_DEPTH
            && let Some(f) = ctx.analysis.function(t)
        {
            work.extend(after(&scanned(ctx, f), jumps + 1));
        }
    }
    seen.into_keys().collect()
}

/// Returns a bit per stack word that the functions a function hands its words
/// on to are known to change, read once per function and overlay through
/// [`Analysis::derived`].
///
/// It scans them whether or not one is known to take a word: a store behind a
/// call that pops its own arguments shows in the scan alone.
///
/// # Arguments
///
/// * `ctx` - The context of a function that calls it.
/// * `entry` - The function's entry.
pub(super) fn changed_past(ctx: &Ctx<'_>, entry: u64) -> u32 {
    let scan_of = |t: u64| Some(scanned(ctx, ctx.analysis.function(t)?));
    let changed = || {
        let past = scan_of(entry).map_or_else(BTreeSet::new, |own| handed_to(ctx, &own));
        past.into_iter()
            .filter_map(scan_of)
            .fold(0, |bits, scan| bits | scan.changed)
    };
    *ctx.analysis
        .derived
        .get_or_build_item("stack_changed", ctx.overlay_key, entry, changed, |_| 0)
}

/// Tells whether a function past the ones a function jumps to takes a stack
/// word, following the jumps the walk recorded in their blocks.
///
/// It passes over no function [`stack_params`] would scan: a jump counts
/// wherever the stack pointer stands, and more than [`TARGETS_MAX`] functions
/// count as taking one.
///
/// # Arguments
///
/// * `ctx` - The function's context, for the imports.
/// * `tails` - Where the function jumps to, none of which takes a word.
fn reaches_taker(ctx: &Ctx<'_>, tails: &BTreeSet<u64>) -> bool {
    let (mut targets, mut seen) = (tails.clone(), tails.clone());
    for _ in 1..lift::TAIL_DEPTH {
        let past = targets.iter().filter_map(|t| ctx.analysis.function(*t));
        let mut next: BTreeSet<u64> = past.flat_map(|f| jumped_to(ctx, f)).collect();
        next.retain(|t| seen.insert(*t));
        if seen.len() > TARGETS_MAX || next.iter().any(|t| taken(ctx, *t) > 0) {
            return true;
        }
        targets = next;
    }
    false
}

/// Returns the functions and the import slots a function jumps out to.
///
/// A jump through a slot has no successor in its block, so that block is
/// decoded for it. A thunk's slot is left out: the thunk already counts as its
/// import does.
///
/// # Arguments
///
/// * `ctx` - The context of a function that reaches it, for the image.
/// * `f` - The function.
fn jumped_to(ctx: &Ctx<'_>, f: &Function) -> Vec<u64> {
    let unread = |b: &&BasicBlock| {
        f.thunk.is_none() && b.term == BlockTerm::Indirect && b.successors.is_empty()
    };
    let slot = |b| {
        let code = crate::analysis::functions::decode_block(ctx.program, ctx.bitness, b);
        code.last().and_then(lift::static_target)
    };
    let mut out = f.leaves_for(&[BlockTerm::Jmp, BlockTerm::Cond]);
    out.extend(f.blocks.iter().filter(unread).filter_map(slot));
    out
}

/// Returns how many stack words the target of a jump out of a function takes.
///
/// They are the caller's own arguments, above the return address the jump
/// leaves in place, which the callee reads as its parameters: `jmp
/// [__imp_MultiByteToWideChar]` hands on two of its six, so does `if (a1
/// != 0) return f(a1, a2, a3, a4, a5, a6);`.
///
/// # Arguments
///
/// * `ctx` - The function's context, for the imports.
/// * `target` - The target's entry, or the import slot jumped through.
///
/// # Returns
///
/// An import's count by its prototype, a function's by its frame scan.
/// A variadic target ([`variadic_fixed`]) takes none: what its frame scan
/// finds above its return address is the list `va_start` points at, the
/// variable arguments, which the function jumping to it never had.
fn taken(ctx: &Ctx<'_>, target: u64) -> u32 {
    match lift::import_prototype(ctx, Some(target)) {
        Some(p) if ctx.bitness == 32 => u32::from(p.stack_params()),
        Some(p) => {
            let (count, floats) = p.positions();
            ctx.conv.stack_words(count, floats)
        }
        None => ctx
            .analysis
            .function(target)
            .filter(|g| g.instr_count > 1 && variadic_fixed(ctx, target).is_none())
            .map_or(0, |g| g.stack_args),
    }
}

/// Returns the [`Scan`] of a function, read once per function and
/// overlay through [`Analysis::derived`].
///
/// # Arguments
///
/// * `ctx` - The context of a function that reaches it.
/// * `f` - The function.
fn scanned(ctx: &Ctx<'_>, f: &Function) -> std::sync::Arc<Scan> {
    ctx.analysis.derived.get_or_build_item(
        "stack_scan",
        ctx.overlay_key,
        f.entry,
        || {
            let read = body(ctx.program, ctx.analysis, ctx.overlay, f, ctx.bitness);
            scan(&read.ctx, &read.code, &read.succs, read.entry)
        },
        |scan| scan.tails.len() * size_of::<(Jump, u64)>(),
    )
}

/// Returns how far a function's frame pointer stands from where the stack
/// pointer stood at the entry.
///
/// # Arguments
///
/// * `ctx` - The function's context, for the callees.
/// * `code` - Decoded instructions per block.
/// * `entry` - Index of the entry block.
///
/// # Returns
///
/// The bytes, or `None` where `rbp` is not set once, by a copy of the stack
/// pointer in the entry block.
fn frame_pointer(ctx: &Ctx<'_>, code: &[Vec<Instruction>], entry: usize) -> Option<i64> {
    let sets = |i: &&Instruction| {
        i.op0_kind() == OpKind::Register
            && i.op0_register().full_register() == Register::RBP
            && !matches!(
                i.mnemonic(),
                Mnemonic::Push | Mnemonic::Pop | Mnemonic::Cmp | Mnemonic::Test
            )
    };
    let mut set = code.iter().flatten().filter(sets);
    let copy = set.next().filter(|i| {
        i.mnemonic() == Mnemonic::Mov
            && i.op1_kind() == OpKind::Register
            && i.op1_register().full_register() == Register::RSP
    })?;
    if set.next().is_some() {
        return None;
    }
    let mut factory = InstructionInfoFactory::new();
    let block = code.get(entry)?;
    let at = block.iter().position(|i| i.ip() == copy.ip())?;
    block
        .iter()
        .take(at)
        .try_fold(0, |sp, i| Some(sp + sp_move(ctx, &mut factory, i)?))
}

/// Reads which stack-passed arguments the body loads and which it changes,
/// through the stack pointer, followed from the entry, or a frame pointer
/// copied from it.
///
/// The frame scan at discovery places each read against the pushes and
/// pops before it in the image, and misses an argument read after a
/// callee popped what was pushed for it. Here the stack pointer is
/// followed through the blocks while every move of it is known
/// ([`block_depths`]), and what follows a move nothing states is read through
/// the frame pointer alone ([`frame_pointer`]), which counts a load under
/// System V's convention only. A slot read above the return address and the
/// shadow space before its block writes it is an argument; the highest one
/// within [`STACK_PARAMS_MAX`] sets the count, and a read beyond that is no
/// argument. A `pop` to memory stores where the stack pointer stands after
/// it, so it counts as no change. A jump out of the function with the stack
/// pointer back where it stood at the entry hands the words on.
///
/// # Arguments
///
/// * `ctx` - The function's context, for the convention and the callees.
/// * `code` - Decoded instructions per block.
/// * `succs` - Successor block indices per block.
/// * `entry` - Index of the entry block.
fn scan(ctx: &Ctx<'_>, code: &[Vec<Instruction>], succs: &[Vec<usize>], entry: usize) -> Scan {
    let mut factory = InstructionInfoFactory::new();
    let depths = block_depths(ctx, code, succs, entry, None);
    let frame = frame_pointer(ctx, code, entry);
    let word = ctx.conv.word;
    let first = word + ctx.conv.shadow;
    let mut found = Scan::default();
    let (mut always, mut on_condition) = (BTreeSet::new(), BTreeSet::new());
    for (block, at) in code.iter().zip(&depths) {
        let mut sp = *at;
        let mut written: BTreeSet<i64> = BTreeSet::new();
        for i in block {
            let operand = (0..i.op_count()).find(|k| i.op_kind(*k) == OpKind::Memory);
            let (base, loads) = match i.memory_base().full_register() {
                Register::RSP => (sp, true),
                Register::RBP => (frame, *ctx.conv == abi::SYSV_X64),
                _ => (None, false),
            };
            if let Some(k) = operand
                && let Some(base) = base
                && i.memory_index() == Register::None
            {
                let o = base + crate::disasm::displacement(i, ctx.bitness);
                let access = factory.info(i).op_access(k);
                if lift::access_writes(access) && i.mnemonic() != Mnemonic::Pop {
                    let bytes = i64::try_from(i.memory_size().size()).unwrap_or(0);
                    found.changed |= words_over(o.saturating_sub(first), bytes, word);
                }
                match access {
                    OpAccess::Write | OpAccess::CondWrite if loads => {
                        written.insert(o);
                    }
                    OpAccess::Read
                    | OpAccess::CondRead
                    | OpAccess::ReadWrite
                    | OpAccess::ReadCondWrite
                        if loads
                            && o >= first
                            && (o - first) % word == 0
                            && !written.contains(&o) =>
                    {
                        let n = u32::try_from((o - first) / word + 1).unwrap_or(u32::MAX);
                        if n <= STACK_PARAMS_MAX {
                            found.loaded = found.loaded.max(n);
                        }
                    }
                    _ => {}
                }
            }
            sp = sp.and_then(|sp| Some(sp + sp_move(ctx, &mut factory, i)?));
        }
        if sp == Some(0) {
            let jcc = block.last().filter(|i| i.is_jcc_short_or_near());
            let starts =
                |t: &u64| !ctx.block_starts.contains(t) && ctx.analysis.function(*t).is_some();
            on_condition.extend(jcc.and_then(lift::static_target).filter(starts));
            always.extend(tail_target(ctx, block));
        }
    }
    let others = on_condition.difference(&always);
    found.tails = always
        .iter()
        .map(|t| (Jump::Always, *t))
        .chain(others.map(|t| (Jump::OnCondition, *t)))
        .take(TARGETS_MAX)
        .collect();
    found
}

/// Returns a bit per stack word an access touches, of the first
/// [`STACK_PARAMS_MAX`].
///
/// # Arguments
///
/// * `start` - Its offset from the first word.
/// * `bytes` - Its length.
/// * `word` - A word's size in bytes.
fn words_over(start: i64, bytes: i64, word: i64) -> u32 {
    if start.saturating_add(bytes) <= 0 {
        return 0;
    }
    (0..STACK_PARAMS_MAX)
        .filter(|n| ranges_overlap(i64::from(*n) * word, word, start, bytes))
        .fold(0, |bits, n| bits | (1 << n))
}
