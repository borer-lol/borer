//! Register effects and liveness: what an instruction reads and writes, and
//! which values a block needs.

use super::*;
use crate::analysis::decompile::liveness::settle_backward;
use crate::analysis::predecessors;
use crate::analysis::returns::Sse;
use crate::analysis::x87;

/// Width in bits a read or write of `r` covers in its canonical register.
///
/// Byte and word registers cover their own lane (a high byte counts as the
/// word holding it), anything wider the whole register (a 32-bit access
/// counts as whole; documented roughness).
///
/// # Arguments
///
/// * `r` - Any register.
pub(super) fn lane_bits(r: Register) -> u8 {
    match r.size() {
        1 if is_high_byte(r) => 16,
        1 => 8,
        2 => 16,
        _ => 64,
    }
}

/// The lane, below any real one, a call's or a tail jump's read of a
/// vector argument register carries in the liveness ([`reg_effects`]).
///
/// The convention lets any callee take a float in `xmm0`..`xmm3` (`xmm7`
/// on System V), so the register stays live up to the call and a value
/// pending in it is kept; but every call reads it so, whether its callee
/// takes a float or not, so the read says nothing of the value there: a
/// call before it binds its result in `xmm0` only for a read above this
/// lane, or when the callee is known to return a float. Any write clears
/// it ([`transfer`]) and any real read outranks it.
pub(in crate::analysis::decompile) const VECTOR_ARG_LANE: u8 = 1;

/// Canonical registers with the lane width (in bits) accessed.
pub(in crate::analysis::decompile) type Lanes = Vec<(Key, u8)>;
/// One instruction's register reads and writes for liveness.
pub(in crate::analysis::decompile) type Effects = (Lanes, Lanes);

#[cfg(test)]
thread_local! {
    /// How many times [`read_counts`] ran on this thread: a test's evidence
    /// that a block's counts are taken once per decompile.
    pub(super) static COUNTED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Per instruction, how many later instructions of the block read each
/// register it writes before the lanes read are overwritten.
///
/// A backward pass keeps separate counts for byte, word and wider reads.
/// A write consumes only the counts of lanes it covers. An instruction
/// naming a register twice counts once, at the widest lane it reads. A
/// same-width register copy counts as every later read of that copy.
///
/// # Arguments
///
/// * `ctx` - Convention and block starts.
/// * `factory` - Register-access facts.
/// * `instrs` - The block's instructions.
pub(super) fn read_counts(
    ctx: &Ctx<'_>,
    factory: &mut InstructionInfoFactory,
    instrs: &[Instruction],
) -> Vec<FxHashMap<Key, u32>> {
    #[cfg(test)]
    COUNTED.with(|c| c.set(c.get() + 1));
    let mut pending: FxHashMap<Key, [u32; 3]> = FxHashMap::default();
    let lane = |bits: u8| usize::from(bits > 8) + usize::from(bits > 16);
    let mut out: Vec<FxHashMap<Key, u32>> = vec![FxHashMap::default(); instrs.len()];
    for (idx, instr) in instrs.iter().enumerate().rev() {
        let (mut reads, writes) = reg_effects(ctx, factory, instr);
        let copy = register_copy(instr, ctx.bitness);
        let mut weight: Option<(Key, u32)> = None;
        if let Some(counts) = out.get_mut(idx) {
            for (k, bits) in &writes {
                let uses = pending.entry(*k).or_default();
                let n = uses.iter().copied().fold(0u32, u32::saturating_add);
                uses[..=lane(*bits)].fill(0);
                counts.insert(*k, n);
                if let Some((dst, src)) = copy
                    && dst == *k
                {
                    weight = Some((src, n));
                }
            }
        }
        reads.sort_unstable_by_key(|&(k, bits)| (k, std::cmp::Reverse(bits)));
        reads.dedup_by_key(|(k, _)| *k);
        for (k, bits) in reads {
            let add = weight
                .filter(|(src, n)| src == &k && *n > 1)
                .map_or(1, |(_, n)| n);
            let count = &mut pending.entry(k).or_default()[lane(bits)];
            *count = count.saturating_add(add);
        }
    }
    out
}

/// The registers a same-width `mov` copies.
///
/// A byte or word move keeps the rest of the register, so it is not one
/// value's later reads.
///
/// # Arguments
///
/// * `instr` - Any decoded instruction.
/// * `bitness` - Decoder bitness.
///
/// # Returns
///
/// The destination and the source, when both are registers of at least four
/// bytes and they are not the same register.
fn register_copy(instr: &Instruction, bitness: u32) -> Option<(Key, Key)> {
    if instr.mnemonic() != Mnemonic::Mov
        || instr.op0_kind() != OpKind::Register
        || instr.op1_kind() != OpKind::Register
    {
        return None;
    }
    let dst = instr.op0_register();
    let src = instr.op1_register();
    if dst.size() < 4 || src.size() < 4 {
        return None;
    }
    let (dst, src) = (Key::Reg(canon(dst, bitness)), Key::Reg(canon(src, bitness)));
    (dst != src).then_some((dst, src))
}

/// The import symbols by address and by demangled name.
///
/// Built once per analysis ([`import_names`]): [`import_prototype`] runs
/// for every call the lifter executes in every dataflow pass, and
/// demangling every import for each one cost ten milliseconds a call on a
/// mutant whose symbol table was corrupt, seconds for a function of thirty
/// blocks.
pub(crate) struct ImportNames {
    /// The raw symbol name of the first import at each address.
    by_addr: BTreeMap<u64, String>,
    /// The raw symbol name of the first import carrying each demangled name.
    by_name: BTreeMap<String, String>,
    /// The entries of the thunks jumping through each slot, in address
    /// order, so a prototype stated at any of them is found per import
    /// ([`stated_import`]).
    pub(crate) thunks: BTreeMap<u64, Vec<u64>>,
}

/// Returns the import name tables of the program, built the first time.
///
/// PERF: the tables are taken from the memo once per function and kept in
/// its context: the lift asks for them at every call it executes, over a
/// thousand times a function, and each ask locked the memo twice, which
/// the threads of a sweep queued on.
///
/// # Arguments
///
/// * `ctx` - The program and its analysis, whose memo holds the tables.
pub(super) fn import_names<'c>(ctx: &'c Ctx<'_>) -> &'c ImportNames {
    ctx.imports
        .0
        .get_or_init(|| import_tables(ctx.program, ctx.analysis))
}

/// Returns the import name tables of a program, built once per analysis
/// and kept in its memo.
///
/// # Arguments
///
/// * `program` - The loaded image, for its import symbols.
/// * `analysis` - Its analysis, whose memo holds the tables.
pub(crate) fn import_tables(
    program: &Program,
    analysis: &crate::analysis::Analysis,
) -> std::sync::Arc<ImportNames> {
    analysis.derived.get_or_build("import_names", (), || {
        let mut by_addr = BTreeMap::new();
        let mut by_name = BTreeMap::new();
        for s in program
            .symbols
            .iter()
            .filter(|s| s.kind == SymbolKind::Import && s.addr != 0)
        {
            by_addr.entry(s.addr).or_insert_with(|| s.name.clone());
            by_name
                .entry(crate::search::demangled_name(&s.name))
                .or_insert_with(|| s.name.clone());
        }
        let mut thunks: BTreeMap<u64, Vec<u64>> = BTreeMap::new();
        for f in &analysis.functions {
            if let Some(slot) = f.thunk {
                thunks.entry(slot).or_default().push(f.entry);
            }
        }
        for entries in thunks.values_mut() {
            entries.sort_unstable();
        }
        ImportNames {
            by_addr,
            by_name,
            thunks,
        }
    })
}

/// Returns the prototype of the import a call or jump reaches in the
/// function being lifted ([`prototype_at`]).
///
/// # Arguments
///
/// * `ctx` - The program and its analysis.
/// * `target` - The callee's entry when the call is direct, or the import
///   slot it calls through.
pub(in crate::analysis::decompile) fn import_prototype(
    ctx: &Ctx<'_>,
    target: Option<u64>,
) -> Option<crate::analysis::prototypes::Prototype> {
    prototype_at(
        ctx.program,
        ctx.analysis,
        ctx.overlay,
        import_names(ctx),
        &ctx.imports.1,
        ctx.bitness,
        target?,
    )
}

/// Returns the prototype of the import a call or jump reaches: the arity
/// a call passes and who pops it.
///
/// A prototype stated for the import ([`stated_import`]) wins
/// ([`stated_prototype`]). Else the import's raw
/// symbol name carries it: an MSVC-mangled name states the parameters and
/// the calling convention outright, and a C name is looked up in the SDK
/// table ([`crate::analysis::prototypes::declared`]), which says how the
/// target's convention passes it, then in the type library
/// ([`library_prototype`]), which covers POSIX. A thunk names its import
/// by the demangled form, so the raw symbol behind it is found by that.
///
/// # Arguments
///
/// * `program` - The loaded image, for its format and architecture.
/// * `analysis` - Its analysis, for a thunk's name.
/// * `overlay` - The overlay, for stated prototypes and names.
/// * `names` - The import name tables ([`import_tables`]).
/// * `memo` - What the project states, by slot, as this reader found it.
/// * `bitness` - 32 or 64.
/// * `reached` - The callee's entry when the call is direct, or the import
///   slot it calls through.
///
/// # Returns
///
/// The prototype, or `None` when `reached` is neither an import with one
/// nor a compiler runtime helper ([`helper_at`]).
pub(crate) fn prototype_at<'a>(
    program: &Program,
    analysis: &'a crate::analysis::Analysis,
    overlay: &'a crate::analysis::Overlay,
    names: &ImportNames,
    memo: &ImportsStated<'a>,
    bitness: u32,
    reached: u64,
) -> Option<crate::analysis::prototypes::Prototype> {
    prototype_source(program, analysis, overlay, names, memo, bitness, reached).0
}

/// Resolves the prototype and records whether the import has a stated
/// declaration. Both decisions must use the same import and overlay.
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `analysis` - Its analysis.
/// * `overlay` - The stated declarations.
/// * `names` - The import name tables.
/// * `memo` - Project declarations by slot.
/// * `bitness` - The register width.
/// * `reached` - The callee or import slot.
///
/// # Returns
///
/// The prototype, if known, and whether an explicit import declaration applies.
pub(super) fn prototype_source<'a>(
    program: &Program,
    analysis: &'a crate::analysis::Analysis,
    overlay: &'a crate::analysis::Overlay,
    names: &ImportNames,
    memo: &ImportsStated<'a>,
    bitness: u32,
    reached: u64,
) -> (Option<crate::analysis::prototypes::Prototype>, bool) {
    use crate::analysis::prototypes::{declared, msvc_prototype};
    let format = program.format;
    let raw = import_raw(analysis, names, reached);
    let base = raw.map(crate::analysis::bare_name).and_then(|name| {
        msvc_prototype(name)
            .or_else(|| declared(name, bitness))
            .or_else(|| {
                crate::analysis::typelib::declared(name, format)
                    .map(|d| library_prototype(d, bitness, format))
            })
    });
    let stated =
        raw.and_then(|r| stated_import(program, analysis, overlay, names, memo, r, reached));
    let prototype = match stated {
        Some(p) => stated_prototype(p, &overlay.types, bitness, format, base),
        None => base,
    }
    .or_else(|| {
        helper_at(analysis, overlay, names, reached).map(|h| {
            crate::analysis::runtime::prototype(
                h,
                bitness,
                crate::analysis::runtime::microsoft(program.arch, format),
            )
        })
    });
    (prototype, stated.is_some())
}

/// Returns the compiler runtime helper a call or jump reaches in the
/// function being lifted ([`helper_at`]).
///
/// # Arguments
///
/// * `ctx` - The program and its analysis.
/// * `t` - The callee's entry, or the import slot it calls through.
pub(in crate::analysis::decompile) fn runtime_helper(
    ctx: &Ctx<'_>,
    t: u64,
) -> Option<&'static crate::analysis::runtime::Helper> {
    helper_at(ctx.analysis, ctx.overlay, import_names(ctx), t)
}

/// Returns the compiler runtime helper a call or jump reaches
/// ([`crate::analysis::runtime`]), by the name the agent gave the callee,
/// else the import's name, else the name the function it enters has.
///
/// # Arguments
///
/// * `analysis` - The analysis, for a function's name.
/// * `overlay` - The overlay, for the agent's names.
/// * `names` - The import name tables ([`import_tables`]).
/// * `t` - The callee's entry, or the import slot it calls through.
///
/// # Returns
///
/// The helper, or `None` when the callee has no helper's name.
fn helper_at(
    analysis: &crate::analysis::Analysis,
    overlay: &crate::analysis::Overlay,
    names: &ImportNames,
    t: u64,
) -> Option<&'static crate::analysis::runtime::Helper> {
    overlay
        .names
        .get(&t)
        .map(String::as_str)
        .or_else(|| import_raw(analysis, names, t))
        .or_else(|| analysis.function(t)?.name.as_deref())
        .and_then(crate::analysis::runtime::helper)
}

/// Tells whether a call or jump reaches an import of a C runtime, whose
/// exports leave their arguments for the caller to pop (`__cdecl`).
///
/// # Arguments
///
/// * `ctx` - The program and its analysis.
/// * `target` - The callee's entry when the call is direct, or the import
///   slot it calls through.
pub(in crate::analysis::decompile) fn runtime_import(ctx: &Ctx<'_>, target: Option<u64>) -> bool {
    let names = import_names(ctx);
    target
        .and_then(|t| import_raw(ctx.analysis, names, t))
        .is_some_and(|raw| {
            crate::analysis::prototypes::is_c_runtime(raw.split_once('!').map_or("", |(d, _)| d))
        })
}

/// Most tail jumps followed to the `ret` that pops for a function
/// ([`function_pop`]).
const TAIL_DEPTH: u8 = 4;

/// Returns the bytes a function pops on return, as its own `ret imm16`
/// says, or as the functions it ends in a jump to say alike.
///
/// `pop ebp; jmp sub_x` hands the caller's arguments to `sub_x`, whose
/// `ret` then pops for both; a jump through a register or a table names
/// no function, and functions that disagree state nothing.
///
/// # Arguments
///
/// * `analysis` - The analysis holding `f`.
/// * `f` - The function.
///
/// # Returns
///
/// The bytes, or `None` when no `ret` is reached.
pub(in crate::analysis::decompile) fn function_pop(
    analysis: &crate::analysis::Analysis,
    f: &crate::analysis::Function,
) -> Option<u32> {
    pop_within(analysis, f, TAIL_DEPTH)
}

/// Returns what [`function_pop`] does, following at most `left` tail jumps.
///
/// Every call site asks, and every function that jumps to `f`, so what the
/// first blocks do not answer is read once per function and jumps left.
/// Each answer is built from answers with fewer jumps left, so none waits
/// on itself even where the jumps form a cycle.
///
/// # Arguments
///
/// * `analysis` - The analysis holding `f`.
/// * `f` - The function.
/// * `left` - How many more tail jumps may be followed.
///
/// # Returns
///
/// The bytes, or `None` when no `ret` is reached.
fn pop_within(
    analysis: &crate::analysis::Analysis,
    f: &crate::analysis::Function,
    left: u8,
) -> Option<u32> {
    /// Most blocks read for a `ret` before the kept answer is looked up:
    /// a function that returns early takes no lock.
    const HEAD_MAX: usize = 64;
    let returns = |b: &crate::analysis::BasicBlock| b.term == crate::analysis::BlockTerm::Ret;
    if f.blocks.iter().take(HEAD_MAX).any(returns) {
        return Some(f.stack_pop);
    }
    *analysis
        .derived
        .get_or_build("function_pop", (f.entry, left), || {
            tail_pop(analysis, f, left)
        })
}

/// Reads what [`pop_within`] keeps: the function's own `ret`, else what
/// every function it jumps to pops with one jump fewer left.
///
/// Once this thread saw its request cancelled no answer is kept, and
/// following jumps would read shared targets again for each path to them,
/// so none are followed.
///
/// # Arguments
///
/// * `analysis` - The analysis holding `f`.
/// * `f` - The function.
/// * `left` - How many more tail jumps may be followed.
///
/// # Returns
///
/// The bytes, or `None` when no `ret` is reached.
fn tail_pop(
    analysis: &crate::analysis::Analysis,
    f: &crate::analysis::Function,
    left: u8,
) -> Option<u32> {
    use crate::analysis::BlockTerm;
    if f.blocks.iter().any(|b| b.term == BlockTerm::Ret) {
        return Some(f.stack_pop);
    }
    let fewer = left.checked_sub(1)?;
    if crate::cancel::Cancel::seen() {
        return None;
    }
    let mut tails: Vec<u64> = f
        .blocks
        .iter()
        .filter(|b| b.term == BlockTerm::Jmp)
        .flat_map(|b| &b.successors)
        .copied()
        .filter(|s| f.blocks.binary_search_by_key(s, |b| b.start).is_err())
        .collect();
    crate::analysis::dedup_sorted(&mut tails);
    let mut pops = tails
        .into_iter()
        .map(|t| pop_within(analysis, analysis.function(t)?, fewer));
    let pop = pops.next()??;
    pops.all(|p| p == Some(pop)).then_some(pop)
}

/// Returns the raw symbol name of the import at `t`: the address table
/// slot's own, or for a thunk the import its name demangles to.
///
/// # Arguments
///
/// * `analysis` - The analysis, for the thunk's name.
/// * `names` - The import name tables ([`import_tables`]).
/// * `t` - The slot or the thunk's entry.
pub(in crate::analysis::decompile) fn import_raw<'n>(
    analysis: &crate::analysis::Analysis,
    names: &'n ImportNames,
    t: u64,
) -> Option<&'n str> {
    match names.by_addr.get(&t) {
        Some(name) => Some(name),
        None => {
            let named = analysis.function(t)?.name.as_deref()?;
            names.by_name.get(named).map(String::as_str)
        }
    }
}

/// Finds the argument registers a function reads before writing them, and
/// who it passes the rest on to.
///
/// The blocks are decoded in address order up to the first call or 64
/// instructions. A push of an argument register that the first call
/// consumes as one of its arguments reads it; a push beyond the callee's
/// arity only makes room. A function of one instruction that says nothing
/// of its callers' registers ([`body_reads`]) stays unknown, an
/// import thunk among them; one that jumps on to a function's entry
/// forwards to it, and a lone fast fail reads its code.
///
/// # Arguments
///
/// * `ctx` - The program, its analysis and the decoder.
/// * `info` - Register-access facts.
/// * `conv` - The convention whose argument registers are looked for.
/// * `t` - The function's entry address.
///
/// # Returns
///
/// The registers read, and, when the scan stopped at a direct call that no
/// write to an argument register preceded, that call's target; `None` for
/// an unknown function or an import thunk.
pub(in crate::analysis::decompile) fn leading_reads(
    ctx: &Ctx<'_>,
    info: &mut InstructionInfoFactory,
    conv: &Conv,
    t: u64,
) -> Option<Leading> {
    /// Longest prologue examined.
    const INSTRS_MAX: usize = 64;
    let f = ctx.analysis.function(t)?;
    if !body_reads(ctx, f) {
        return None;
    }
    let (mut read, mut written) = (BTreeMap::new(), BTreeSet::new());
    let mut pushed: Vec<Option<(Register, bool)>> = Vec::new();
    let (mut seen, mut forward) = (0usize, None);
    let mut homes = Homes::new(ctx.bitness, conv);
    'blocks: for b in &f.blocks {
        let mut va = b.start;
        while va < b.end {
            let Some(i) = ctx.decode(va).filter(|_| seen < INSTRS_MAX) else {
                break 'blocks;
            };
            seen += 1;
            match homes.step(&i, ctx.bitness) {
                Some(Home::Spill) => {
                    va = i.next_ip();
                    continue;
                }
                Some(Home::Load(r)) => {
                    if conv.slot(r).is_some() && !written.contains(&r) {
                        read.insert(r, ReadAs::Operand);
                    }
                }
                Some(Home::VaStart | Home::Park) | None => {}
            }
            if crate::analysis::render::frame_helper(ctx.analysis, ctx.overlay, &i) {
                written.insert(Register::EAX);
                va = i.next_ip();
                continue;
            }
            if matches!(
                i.flow_control(),
                FlowControl::Call | FlowControl::IndirectCall
            ) {
                let arity =
                    crate::analysis::decompile::call_stack_arity(ctx, &i).unwrap_or(pushed.len());
                for (r, was_written) in pushed.iter().rev().take(arity).flatten() {
                    if !was_written {
                        read.insert(*r, ReadAs::Operand);
                    }
                }
                if i.flow_control() == FlowControl::Call {
                    forward = Some(i.near_branch_target()).filter(|&n| n != 0 && n != t);
                }
                break 'blocks;
            }
            if i.flow_control() == FlowControl::UnconditionalBranch
                && matches!(
                    i.op0_kind(),
                    OpKind::NearBranch16 | OpKind::NearBranch32 | OpKind::NearBranch64
                )
                && let n = i.near_branch_target()
                && n != t
                && ctx.analysis.function(n).is_some_and(|g| g.entry == n)
            {
                forward = Some(n);
                break 'blocks;
            }
            if i.mnemonic() == Mnemonic::Push {
                let reg = (i.op0_kind() == OpKind::Register)
                    .then(|| canon(i.op0_register(), ctx.bitness))
                    .filter(|r| conv.slot(*r).is_some())
                    .map(|r| (r, written.contains(&r)));
                pushed.push(reg);
                va = i.next_ip();
                continue;
            }
            let coded = is_fast_fail(ctx, &i);
            for &r in implicit_reads(ctx, &i) {
                let r = canon(r, ctx.bitness);
                if conv.slot(r).is_some() && !written.contains(&r) {
                    read.entry(r)
                        .or_insert(if coded { ReadAs::Code } else { ReadAs::Operand });
                }
            }
            let set_only = sets_without_reading(&i).then(|| canon(i.op0_register(), ctx.bitness));
            let mut writes: Vec<Register> = Vec::new();
            for u in info.info(&i).used_registers() {
                let (r, access) = (canon(u.register(), ctx.bitness), u.access());
                if conv.slot(r).is_none() {
                    continue;
                }
                if set_only != Some(r) && access_reads(access) && !written.contains(&r) {
                    read.insert(r, ReadAs::Operand);
                }
                if access_writes(access) {
                    writes.push(r);
                }
            }
            written.extend(writes);
            va = i.next_ip();
        }
    }
    let fixed = homes.fixed().or_else(|| late_fixed(ctx, conv, t, &homes));
    if let Some(k) = fixed {
        read.retain(|r, _| conv.slot(*r).is_some_and(|s| s < k));
    }
    Some(Leading {
        read,
        written,
        forward,
        fixed,
    })
}

/// Tells whether a function's body can say which registers its callers
/// pass.
///
/// Any body of more than one instruction can. A body of one instruction
/// can when it calls or jumps on to another function, which reads them in
/// its stead, or is Windows' fast fail ([`is_fast_fail`]), which reads its
/// code. A bare `ret`, a `jmp $` or a lone `syscall` cannot: what a
/// `syscall` reads depends on the function's own name, which a caller
/// does not know. [`leading_reads`] and the callee's shape
/// (`callee_shape`) both ask this, so a caller passes what the callee is
/// read to take.
///
/// # Arguments
///
/// * `ctx` - The program, its analysis and the decoder.
/// * `f` - The function.
pub(in crate::analysis::decompile) fn body_reads(
    ctx: &Ctx<'_>,
    f: &crate::analysis::Function,
) -> bool {
    if f.instr_count > 1 {
        return true;
    }
    ctx.decode(f.entry).is_some_and(|i| {
        near_target(&i).is_some_and(|n| n != f.entry && ctx.analysis.function(n).is_some())
            || is_fast_fail(ctx, &i)
    })
}

/// Tells whether an access reads the register or memory it names, surely
/// or under a condition.
///
/// # Arguments
///
/// * `access` - How the instruction uses it.
pub(in crate::analysis::decompile) fn access_reads(access: OpAccess) -> bool {
    matches!(
        access,
        OpAccess::Read | OpAccess::CondRead | OpAccess::ReadWrite | OpAccess::ReadCondWrite
    )
}

/// Tells whether an access writes the register or memory it names, surely
/// or under a condition.
///
/// # Arguments
///
/// * `access` - How the instruction uses it.
pub(in crate::analysis::decompile) fn access_writes(access: OpAccess) -> bool {
    matches!(
        access,
        OpAccess::Write | OpAccess::ReadWrite | OpAccess::CondWrite | OpAccess::ReadCondWrite
    )
}

/// How a function's walk reads an argument register ([`Leading::read`]).
///
/// An ordinary read wins over a fast fail's code: a register is a code
/// only when every read of the caller's value the walk counts is one. The
/// walk goes by address, not by path, so a write on one path hides a later
/// read on another.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(in crate::analysis::decompile) enum ReadAs {
    /// Only as the code Windows' fast fail ends the process with
    /// ([`is_fast_fail`]): no `this` and no other value the caller means.
    Code,
    /// By an operand, a push a call consumes or a home slot's load.
    Operand,
}

/// What [`leading_reads`] found at the head of a function.
pub(in crate::analysis::decompile) struct Leading {
    /// Argument registers read before being written, with how they are
    /// read; an operand read of one before the walk meets a write of it
    /// makes it [`ReadAs::Operand`].
    pub(in crate::analysis::decompile) read: BTreeMap<Register, ReadAs>,
    /// Argument registers written before the hand-off: what the function
    /// it forwards to reads of these is the wrapper's own value.
    pub(in crate::analysis::decompile) written: BTreeSet<Register>,
    /// The function a wrapper hands its arguments on to.
    pub(in crate::analysis::decompile) forward: Option<u64>,
    /// The fixed argument count of a variadic function: it homed its
    /// argument registers through `r9` for `va_start`, and the registers
    /// from this slot up are the variable ones.
    pub(in crate::analysis::decompile) fixed: Option<usize>,
}

/// Finds the argument registers a call or jump passes on untouched to
/// its target.
///
/// A wrapper that only makes room on the stack and calls, or jumps,
/// straight on hands its callee whatever argument registers the callee
/// reads: `this` reaches a method's wrapper through `ecx` the wrapper
/// never names. An import's prototype says what it reads; a function in
/// the image is scanned ([`leading_reads`]), and a chain of such wrappers
/// is followed up to four links.
///
/// # Arguments
///
/// * `ctx` - The program, its analysis and the decoder.
/// * `info` - Register-access facts.
/// * `instr` - The call or jump.
///
/// # Returns
///
/// The registers the target, or a callee it passes them on to, reads
/// before writing them; none when the target is unknown or reads none. An
/// instruction with no target reads only what it reads unnamed
/// ([`implicit_reads`]): a `syscall` the arguments its number's call
/// takes, Windows' fast fail its code. Each read only ever as a fast
/// fail's code is marked so ([`Forwarded::code`]); an ordinary read of the
/// register on the same walk wins.
pub(in crate::analysis::decompile) fn forwarded_reads(
    ctx: &Ctx<'_>,
    info: &mut InstructionInfoFactory,
    instr: &Instruction,
) -> Forwarded {
    /// Most wrappers followed to the function that reads the arguments.
    const FORWARD_MAX: usize = 4;
    let Some(t) = static_target(instr).filter(|&t| t != 0) else {
        let read: Vec<Register> = implicit_reads(ctx, instr)
            .iter()
            .map(|&r| canon(r, ctx.bitness))
            .collect();
        let code = read.iter().copied().filter(|_| is_fast_fail(ctx, instr));
        return Forwarded {
            code: code.collect(),
            read,
        };
    };
    if let Some(p) = import_prototype(ctx, Some(t)) {
        if ctx.bitness == 32 {
            return Forwarded::plain(if p.this {
                vec![Register::ECX]
            } else {
                Vec::new()
            });
        }
        let floats = p.floats.checked_shl(u32::from(p.this)).unwrap_or(0);
        let count = usize::from(p.params) + usize::from(p.this);
        return Forwarded::plain(
            (0..count.min(ctx.conv.reg_args()))
                .filter_map(|i| ctx.conv.arg_reg(i, floats))
                .collect(),
        );
    }
    let conv: &Conv = if ctx.bitness == 32 {
        &FASTCALL_X86
    } else {
        ctx.conv
    };
    let mut at = t;
    let mut seen: BTreeSet<u64> = BTreeSet::from([t]);
    let mut shadow: BTreeSet<Register> = BTreeSet::new();
    let mut out: BTreeMap<Register, ReadAs> = BTreeMap::new();
    let deep = ctx.bitness == 64;
    while seen.len() <= FORWARD_MAX {
        if at != t
            && let Some(p) = import_prototype(ctx, Some(at))
        {
            if !p.variadic {
                let floats = p.floats.checked_shl(u32::from(p.this)).unwrap_or(0);
                let count = usize::from(p.params) + usize::from(p.this);
                for r in (0..count.min(conv.reg_args())).filter_map(|i| conv.arg_reg(i, floats)) {
                    if !shadow.contains(&r) {
                        out.insert(r, ReadAs::Operand);
                    }
                }
            }
            break;
        }
        let Some(Leading {
            read,
            written,
            forward: onward,
            ..
        }) = leading_reads(ctx, info, conv, at)
        else {
            break;
        };
        for (r, how) in read.into_iter().filter(|(r, _)| !shadow.contains(r)) {
            let held = out.entry(r).or_insert(how);
            *held = (*held).max(how);
        }
        if !deep && !out.is_empty() {
            break;
        }
        shadow.extend(written);
        match onward {
            Some(n) if seen.insert(n) => at = n,
            _ => break,
        }
    }
    Forwarded {
        code: out
            .iter()
            .filter(|(_, how)| **how == ReadAs::Code)
            .map(|(r, _)| *r)
            .collect(),
        read: out.into_keys().collect(),
    }
}

/// The argument registers a call or jump passes on ([`forwarded_reads`]).
pub(in crate::analysis::decompile) struct Forwarded {
    /// The registers read before being written, in register order.
    pub(in crate::analysis::decompile) read: Vec<Register>,
    /// Those of [`Forwarded::read`] only ever read as a fast fail's code
    /// ([`ReadAs::Code`]), by the instruction itself or down the chain.
    pub(in crate::analysis::decompile) code: BTreeSet<Register>,
}

impl Forwarded {
    /// Returns reads of which none is a fast fail's code.
    ///
    /// # Arguments
    ///
    /// * `read` - The registers read.
    pub(in crate::analysis::decompile) fn plain(read: Vec<Register>) -> Self {
        Self {
            read,
            code: BTreeSet::new(),
        }
    }
}

/// Most functions [`call_writes`] reads under one callee, the callee
/// included: past them it gives up and takes every register as written.
const PRESERVED_REACH: usize = 32;

/// What one function's own instructions do to the registers, read once per
/// function and overlay ([`own_writes`]).
#[derive(Debug, Default)]
pub(in crate::analysis::decompile) struct OwnWrites {
    /// It leaves by a way no caller can follow: a call or jump to no
    /// function of the image (an import, a register), an indirect jump that
    /// is no jump table, a trap, or an instruction that does not decode.
    leaves: bool,
    /// The registers its instructions write, as canonical keys.
    written: BTreeSet<Key>,
    /// The function entries it calls or tail-jumps to.
    callees: BTreeSet<u64>,
}

/// Reads what one function's own instructions write ([`OwnWrites`]),
/// without following its calls.
///
/// # Arguments
///
/// * `ctx` - The program, its analysis and the decoder.
/// * `target` - The function's entry.
///
/// # Returns
///
/// Its writes; a function that leaves when no function starts at `target`.
fn own_writes(ctx: &Ctx<'_>, target: u64) -> std::sync::Arc<OwnWrites> {
    ctx.analysis.derived.get_or_build_item(
        "own_writes",
        ctx.overlay_key,
        target,
        || {
            let leaves = OwnWrites {
                leaves: true,
                ..OwnWrites::default()
            };
            let Some(f) = ctx.analysis.function(target).filter(|f| f.entry == target) else {
                return leaves;
            };
            let entry_of = |t: u64| {
                ctx.analysis
                    .function(t)
                    .is_some_and(|g| g.entry == t)
                    .then_some(t)
            };
            let starts: BTreeSet<u64> = f.blocks.iter().map(|b| b.start).collect();
            let mut factory = InstructionInfoFactory::new();
            let mut out = OwnWrites::default();
            for b in &f.blocks {
                let mut va = b.start;
                while va < b.end {
                    let Some(i) = ctx.decode(va) else {
                        return leaves;
                    };
                    va = i.next_ip();
                    let onward = match i.flow_control() {
                        FlowControl::Call | FlowControl::IndirectCall
                            if crate::analysis::render::preserves_registers(
                                ctx.analysis,
                                ctx.overlay,
                                &i,
                            ) =>
                        {
                            Some(None)
                        }
                        FlowControl::Call | FlowControl::IndirectCall => {
                            near_target(&i).and_then(entry_of).map(Some)
                        }
                        FlowControl::UnconditionalBranch => match near_target(&i) {
                            Some(t) if starts.contains(&t) => Some(None),
                            t => t.and_then(entry_of).map(Some),
                        },
                        FlowControl::IndirectBranch => ctx
                            .analysis
                            .jump_tables
                            .contains_key(&i.ip())
                            .then_some(None),
                        FlowControl::Interrupt
                        | FlowControl::Exception
                        | FlowControl::XbeginXabortXend => None,
                        FlowControl::Next
                        | FlowControl::ConditionalBranch
                        | FlowControl::Return => Some(None),
                    };
                    match onward {
                        None => return leaves,
                        Some(Some(t)) => {
                            out.callees.insert(t);
                        }
                        Some(None) => {}
                    }
                    for ur in factory.info(&i).used_registers() {
                        if access_writes(ur.access()) {
                            out.written
                                .insert(Key::Reg(canon(ur.register(), ctx.bitness)));
                        }
                    }
                }
            }
            out
        },
        |w| {
            size_of::<OwnWrites>()
                + w.written.len() * size_of::<Key>()
                + w.callees.len() * size_of::<u64>()
        },
    )
}

/// What a call to a direct callee may write ([`call_writes`]).
pub(super) type CallWrites = std::sync::Arc<(Option<BTreeSet<Key>>, bool)>;

#[cfg(test)]
thread_local! {
    /// How many times [`call_writes`] asked the store on this thread: a
    /// test's evidence that a callee is asked about once per decompile.
    pub(super) static ASKED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Returns what a call to a direct callee may write, whoever makes it.
///
/// The store is asked once per callee and decompile ([`Memo`]): every
/// pass runs each call again, and the asks of many threads at once queued
/// on the store. The first ask notes what the answer read into the
/// decompile's read-set, which a later one would only note again.
///
/// The callee is read with every function it calls or tail-jumps to, each
/// once ([`own_writes`]), up to [`PRESERVED_REACH`] of them. Nothing here
/// is read from the caller, so the result is the callee's alone and each
/// caller holds it against its own convention ([`preserved_volatiles`]).
///
/// # Arguments
///
/// * `ctx` - The program, its analysis and the decoder.
/// * `target` - The callee's entry.
///
/// # Returns
///
/// The registers written among those functions as canonical keys, then
/// whether the callee hands `xmm0` back untouched on every path to a `ret`
/// of 64-bit code ([`keeps_float`]). The registers are `None` when any may
/// be written: an unknown callee or an import thunk; a call (but a stack
/// probe or a cookie check) or jump to no function of the image, a jump
/// through a register that is no jump table, or a trap among the functions
/// read; or more of them than the reach.
fn call_writes(ctx: &Ctx<'_>, target: u64) -> CallWrites {
    if let Some(known) = ctx.memo.call_writes.borrow().get(&target) {
        return std::sync::Arc::clone(known);
    }
    #[cfg(test)]
    ASKED.with(|c| c.set(c.get() + 1));
    let writes = ctx.analysis.derived.get_or_build_item(
        "call_writes",
        ctx.overlay_key,
        target,
        || {
            if ctx
                .analysis
                .function(target)
                .is_none_or(|f| f.entry != target)
            {
                return (None, false);
            }
            let float = ctx.bitness == 64 && keeps_float(ctx, target);
            let mut written: BTreeSet<Key> = BTreeSet::new();
            let mut seen: BTreeSet<u64> = BTreeSet::from([target]);
            let mut todo = vec![target];
            while let Some(t) = todo.pop() {
                let own = own_writes(ctx, t);
                if own.leaves {
                    return (None, float);
                }
                written.extend(own.written.iter().copied());
                for &c in &own.callees {
                    if seen.insert(c) {
                        if seen.len() > PRESERVED_REACH {
                            return (None, float);
                        }
                        todo.push(c);
                    }
                }
            }
            (Some(written), float)
        },
        |(written, _)| written.as_ref().map_or(0, |w| w.len() * size_of::<Key>()),
    );
    ctx.memo
        .call_writes
        .borrow_mut()
        .insert(target, std::sync::Arc::clone(&writes));
    writes
}

/// Returns the volatile registers of the caller's convention a direct
/// callee leaves as it found them.
///
/// A leaf function that never writes `r8` hands the caller's `r8` back, and
/// a compiler that sees the leaf (link-time code generation) keeps using
/// it: `mov r8, rcx; xor edx, edx; call leaf; mov [r8+0C0h], dl`. The same
/// compiler sees through a callee whose callees leave a register alone
/// too: whoami's `mov r10d,eax; ...; call sub_14000d5bc; ...; sub edx,r10d`
/// keeps `r10` across a callee that calls another, and neither writes it.
/// So the volatile registers no instruction under the callee writes
/// survive, and none when any may be written ([`call_writes`]). `rax` is
/// left to [`crate::analysis::Function::preserves_rax`]. `xmm0` also
/// survives a callee that hands it back untouched on every path to a `ret`
/// ([`keeps_float`]): a stack-cookie check jumps out to a function that
/// never returns when the cookie is wrong, and the double the caller
/// computed is still in `xmm0` when it does return.
///
/// Which registers a call may clobber is the caller's convention to say:
/// Go's lists `rbx`, System V's does not, and one callee has callers of
/// both kinds. So the convention is read here, at each call, and no part
/// of what is kept of the callee depends on it.
///
/// # Arguments
///
/// * `ctx` - The caller's convention, with the program, its analysis and
///   the decoder.
/// * `target` - The callee's entry.
///
/// # Returns
///
/// The preserved registers as canonical keys, in the order the convention
/// lists them; empty for an unknown callee, an import thunk or a callee
/// that may clobber them all.
pub(in crate::analysis::decompile) fn preserved_volatiles(ctx: &Ctx<'_>, target: u64) -> Vec<Key> {
    let writes = call_writes(ctx, target);
    let (written, keeps_float) = writes.as_ref();
    let xmm0 = Key::Reg(Register::XMM0);
    let float = (*keeps_float && ctx.conv.volatile.contains(&Register::XMM0)).then_some(xmm0);
    let Some(written) = written else {
        return float.into_iter().collect();
    };
    let rax = Key::Reg(canon(Register::RAX, ctx.bitness));
    ctx.conv
        .volatile
        .iter()
        .map(|r| Key::Reg(canon(*r, ctx.bitness)))
        .filter(|k| *k != rax && (!written.contains(k) || Some(*k) == float))
        .collect()
}

/// What a 32-bit callee does with the vector registers ([`Sse`]).
///
/// A C runtime SSE2 helper is known by its name or its import's
/// ([`crate::analysis::returns::sse_helper`]), any other callee with a body
/// by that body, read once per callee
/// ([`crate::analysis::returns::sse_call`]). An unknown callee takes and
/// returns nothing there.
///
/// # Arguments
///
/// * `ctx` - The program and its analysis.
/// * `target` - The callee's entry, or the import slot the call goes
///   through.
pub(in crate::analysis::decompile) fn sse_callee(ctx: &Ctx<'_>, target: Option<u64>) -> Sse {
    let Some(t) = target else {
        return Sse::default();
    };
    let imports = import_names(ctx);
    let name = match (ctx.overlay.names.get(&t), ctx.analysis.function(t)) {
        (Some(n), _) => Some(n.as_str()),
        (None, Some(f)) => f.name.as_deref(),
        (None, None) => import_raw(ctx.analysis, imports, t),
    };
    if let Some(s) = name.and_then(crate::analysis::returns::sse_helper) {
        return s;
    }
    *ctx.analysis.derived.get_or_build("sse_call", t, || {
        ctx.analysis
            .function(t)
            .filter(|f| f.entry == t && f.thunk.is_none())
            .map_or_else(Sse::default, |f| {
                crate::analysis::returns::sse_call(ctx.program, ctx.analysis, f)
            })
    })
}

/// The vector registers a 32-bit callee takes arguments in, `xmm0` first
/// ([`sse_callee`]).
///
/// # Arguments
///
/// * `sse` - What the callee does with the vector registers.
pub(in crate::analysis::decompile) fn sse_args(sse: Sse) -> impl Iterator<Item = Register> {
    [
        Register::XMM0,
        Register::XMM1,
        Register::XMM2,
        Register::XMM3,
        Register::XMM4,
        Register::XMM5,
    ]
    .into_iter()
    .enumerate()
    .filter(move |(k, _)| sse.args & (1u8 << k) != 0)
    .map(|(_, r)| r)
}

/// Tells whether a direct callee hands the float result register back
/// untouched.
///
/// That is `xmm0` on a 64-bit target, read once per callee
/// ([`crate::analysis::returns::preserves_float`]), and the x87 stack on a
/// 32-bit one ([`crate::analysis::returns::x87_kept`]).
///
/// # Arguments
///
/// * `ctx` - The program and its analysis.
/// * `target` - The callee's entry.
pub(in crate::analysis::decompile) fn keeps_float(ctx: &Ctx<'_>, target: u64) -> bool {
    if ctx.bitness == 32 {
        return crate::analysis::returns::x87_kept(ctx.program, ctx.analysis).contains(&target);
    }
    *ctx.analysis
        .derived
        .get_or_build("keeps_float", target, || {
            ctx.analysis
                .function(target)
                .filter(|f| f.entry == target && f.thunk.is_none())
                .is_some_and(|f| crate::analysis::returns::preserves_float(ctx.program, f))
        })
}

/// What a call does to the x87 stack ([`x87::Call`]).
///
/// A C runtime helper is known by its name or its import's
/// ([`x87::helper`]); a direct callee that leaves the stack alone keeps it
/// ([`keeps_float`]); a direct callee whose body takes values off the
/// stack it is handed is a helper too ([`x87_body`]). Any other callee is
/// plain.
///
/// # Arguments
///
/// * `ctx` - The program and its analysis.
/// * `target` - The callee's entry, or the import slot the call goes
///   through.
pub(in crate::analysis::decompile) fn x87_callee(ctx: &Ctx<'_>, target: Option<u64>) -> x87::Call {
    let Some(t) = target else {
        return x87::Call::Plain;
    };
    let imports = import_names(ctx);
    let name = match (ctx.overlay.names.get(&t), ctx.analysis.function(t)) {
        (Some(n), _) => Some(n.as_str()),
        (None, Some(f)) => f.name.as_deref(),
        (None, None) => import_raw(ctx.analysis, imports, t),
    };
    if let Some(e) = name.and_then(x87::helper) {
        return x87::Call::Helper(e);
    }
    if keeps_float(ctx, t) {
        return x87::Call::Kept;
    }
    match x87_body(ctx, t) {
        Some(e) => x87::Call::Helper(e),
        None => x87::Call::Plain,
    }
}

/// What a direct callee's body takes off the x87 stack it is handed, and
/// leaves there, when it is a helper that calls nothing
/// ([`x87::leaf_helper`]). Read once per callee.
///
/// # Arguments
///
/// * `ctx` - The program and its analysis.
/// * `target` - The callee's entry.
fn x87_body(ctx: &Ctx<'_>, target: u64) -> Option<x87::Effect> {
    *ctx.analysis.derived.get_or_build("x87_body", target, || {
        let f = ctx
            .analysis
            .function(target)
            .filter(|f| f.entry == target && f.thunk.is_none())?;
        x87::leaf_helper(
            ctx.program,
            ctx.analysis,
            &mut InstructionInfoFactory::new(),
            f,
        )
    })
}

/// Tells whether an instruction sets its first operand without reading it.
///
/// The encoding reads the operand, the idiom does not: `xor r, r` and
/// `sub r, r` clear it, `sbb r, r` spreads the carry over it, `or r, -1`
/// sets every bit, `and r, 0` clears it. Comparing a vector of integers
/// with itself for equality sets every bit, independent of lane width.
/// What the register held is not in the result, so the register is
/// written and not read.
///
/// # Arguments
///
/// * `instr` - The instruction.
pub(crate) fn sets_without_reading(instr: &Instruction) -> bool {
    if instr.op_count() != 2 || instr.op0_kind() != OpKind::Register {
        return false;
    }
    let same_register =
        instr.op1_kind() == OpKind::Register && instr.op0_register() == instr.op1_register();
    let immediate = is_imm(instr.op1_kind());
    let mask = match instr.op0_register().size() {
        1 => 0xff,
        2 => 0xffff,
        4 => 0xffff_ffff,
        _ => u64::MAX,
    };
    match instr.mnemonic() {
        Mnemonic::Xor
        | Mnemonic::Sub
        | Mnemonic::Sbb
        | Mnemonic::Xorps
        | Mnemonic::Xorpd
        | Mnemonic::Pxor
        | Mnemonic::Pcmpeqb
        | Mnemonic::Pcmpeqw
        | Mnemonic::Pcmpeqd
        | Mnemonic::Pcmpeqq => same_register,
        Mnemonic::Or => immediate && instr.immediate(1) & mask == mask,
        Mnemonic::And => immediate && instr.immediate(1) & mask == 0,
        _ => false,
    }
}

/// Register reads and writes of one instruction for liveness, as canonical
/// keys with the lane width read or defined.
///
/// A byte or word write defines only its lane and keeps the rest of the
/// register, so a need wider than the lane survives it; a high-byte write
/// (`ah`) keeps bits on both sides and counts as a whole-register read that
/// defines nothing. Calls read the argument registers, on 32-bit the
/// callee's rather than the caller's, and the register a dispatch thunk
/// jumps through ([`Ctx::jumps_through`]), and write the volatile ones, rax
/// excepted for a callee that hands it back untouched; a return reads rax;
/// a tail jump out of the function reads the argument registers; an
/// instruction reads what it reads unnamed ([`implicit_reads`]).
///
/// # Arguments
///
/// * `ctx` - Convention and block starts.
/// * `factory` - Register-access facts.
/// * `instr` - The instruction.
///
/// # Returns
///
/// `(reads, writes)`.
pub(super) fn reg_effects(
    ctx: &Ctx<'_>,
    factory: &mut InstructionInfoFactory,
    instr: &Instruction,
) -> Effects {
    let mut reads: Lanes = Vec::new();
    let mut writes: Lanes = Vec::new();
    let info = factory.info(instr);
    let set_only =
        sets_without_reading(instr).then(|| Key::Reg(canon(instr.op0_register(), ctx.bitness)));
    for ur in info.used_registers() {
        let r = ur.register();
        let k = Key::Reg(canon(r, ctx.bitness));
        let lane = lane_bits(r);
        let (mut rd, wr) = match ur.access() {
            OpAccess::Read | OpAccess::CondRead => (true, false),
            OpAccess::Write => (false, true),
            OpAccess::ReadWrite | OpAccess::ReadCondWrite => (true, true),
            OpAccess::CondWrite | OpAccess::None | OpAccess::NoMemAccess => (false, false),
        };
        if set_only.as_ref() == Some(&k) {
            rd = false;
        }
        if rd {
            reads.push((k, lane));
        }
        if wr {
            if r.size() == 1 && is_high_byte(r) {
                reads.push((k, 64));
            } else {
                writes.push((k, lane));
            }
        }
    }
    for &r in implicit_reads(ctx, instr) {
        reads.push((Key::Reg(canon(r, ctx.bitness)), lane_bits(r)));
    }
    let args = || {
        ctx.conv.args.iter().map(|r| (Key::Reg(*r), 64u8)).chain(
            ctx.conv
                .float_args
                .iter()
                .map(|r| (Key::Reg(*r), VECTOR_ARG_LANE)),
        )
    };
    match instr.flow_control() {
        FlowControl::Call
            if crate::analysis::render::preserves_registers(ctx.analysis, ctx.overlay, instr) => {}
        FlowControl::Call | FlowControl::IndirectCall => {
            reads.extend(args());
            reads.extend(ctx.jumps_through(instr));
            if ctx.bitness == 32 {
                let sse = sse_callee(ctx, x87::named_target(instr));
                reads.extend(sse_args(sse).map(|r| (Key::Reg(r), 64u8)));
            }
            reads.extend(
                [Register::RCX, Register::RDX]
                    .into_iter()
                    .take(arity_registers(ctx, instr))
                    .map(|r| (Key::Reg(canon(r, 32)), 64u8)),
            );
            let rax = canon(Register::RAX, ctx.bitness);
            let keeps_rax = instr.flow_control() == FlowControl::Call
                && ctx
                    .analysis
                    .function(instr.near_branch_target())
                    .is_some_and(|f| f.preserves_rax);
            let kept = near_target(instr).map(|t| preserved_volatiles(ctx, t));
            writes.extend(
                ctx.conv
                    .volatile
                    .iter()
                    .filter(|r| !(keeps_rax && canon(**r, ctx.bitness) == rax))
                    .map(|r| Key::Reg(canon(*r, ctx.bitness)))
                    .filter(|k| kept.as_ref().is_none_or(|kept| !kept.contains(k)))
                    .map(|k| (k, 64u8)),
            );
        }
        FlowControl::Return if !ctx.unused_result => {
            let back = match (ctx.ret_float, ctx.bitness) {
                (true, 32) if !ctx.ret_sse => Register::ST0,
                (true, _) => Register::XMM0,
                (false, _) => canon(Register::RAX, ctx.bitness),
            };
            reads.push((Key::Reg(back), ctx.ret_lane));
        }
        FlowControl::Return => {}
        FlowControl::UnconditionalBranch => {
            if let Some(t) = near_target(instr)
                && !ctx.block_starts.contains(&t)
            {
                reads.extend(args());
            }
        }
        FlowControl::Next
        | FlowControl::ConditionalBranch
        | FlowControl::IndirectBranch
        | FlowControl::Interrupt
        | FlowControl::Exception
        | FlowControl::XbeginXabortXend => {}
    }
    (reads, writes)
}

/// Width in bits a declared return type fills of the return register.
///
/// # Arguments
///
/// * `declared` - The signature's return type.
///
/// # Returns
///
/// 8 for `bool` and the byte types, 16 for the 16-bit integer and character
/// types, 64 for anything else.
pub(in crate::analysis::decompile) fn declared_bits(declared: &str) -> u8 {
    match declared {
        "bool" | "char" | "unsigned char" | "signed char" | "int8_t" | "uint8_t" => 8,
        "short" | "unsigned short" | "int16_t" | "uint16_t" | "wchar_t" | "char16_t" => 16,
        _ => 64,
    }
}

/// Width in bits of the value a function's `ret` hands back through rax.
///
/// A declared `bool`, `char` or 16-bit return type fixes it. Otherwise the
/// last write of rax reaching each `ret` decides: when every returning path
/// ends its rax writes with a byte (or word) write, the function returns
/// that lane and a caller sees nothing wider, so the bits such a write keeps
/// are dead; when every one ends with a write of `eax` or narrower, the
/// value is 32 bits wide. A returning block without a rax write asks its
/// predecessors, up to [`RET_LANE_DEPTH`] blocks back (`mov al, 0; jmp
/// done` shares its `ret`). A call as the last rax writer hands back what
/// its callee returns: the lane its signature or its own exits give it
/// ([`Function::ret_width`](crate::analysis::Function::ret_width)), nothing
/// when it returns nothing, and the whole register when that is not known,
/// so `call is_digit; ret` returns the byte `is_digit` does and the bits
/// above it are the caller's leftovers; a call to a callee that hands `rax`
/// back untouched (a cookie check before the `ret`) writes nothing, and the
/// write before it decides. Anything else is the whole register. A jump out
/// of the function hands back what the function it enters returns the same
/// way, so a 32-bit lane holds only when that is no wider.
///
/// # Arguments
///
/// * `code` - Decoded instructions per block.
/// * `succs` - Successor block indices per block.
/// * `declared` - The signature's return type when one is known.
/// * `analysis` - The functions a jump out of the function may enter.
pub(in crate::analysis::decompile) fn ret_lane(
    code: &[Vec<Instruction>],
    succs: &[Vec<usize>],
    declared: Option<&str>,
    analysis: &crate::analysis::Analysis,
) -> u8 {
    if let Some(d) = declared {
        return declared_bits(d);
    }
    let preds = predecessors(succs);
    let handed_by = |i: &Instruction| match near_target(i)
        .and_then(|t| analysis.function(t))
        .map(|g| (g.signature.as_ref(), g))
    {
        Some((Some(sig), _)) if sig.ret == "void" => 0,
        Some((Some(sig), _)) => declared_bits(&sig.ret),
        Some((None, g)) if g.returns_value == Some(false) => 0,
        Some((None, g)) => g.ret_width.unwrap_or(64),
        None => 64,
    };
    let mut factory = InstructionInfoFactory::new();
    let written: Vec<Option<u8>> = code
        .iter()
        .map(|instrs| {
            instrs.iter().rev().find_map(|i| {
                let (written, _) = last_rax_write(&mut factory, std::slice::from_ref(i))?;
                match i.flow_control() {
                    FlowControl::Call | FlowControl::IndirectCall
                        if near_target(i).is_some_and(|t| {
                            analysis
                                .function(t)
                                .is_some_and(|g| g.entry == t && g.preserves_rax)
                        }) =>
                    {
                        None
                    }
                    FlowControl::Call | FlowControl::IndirectCall => Some(handed_by(i)),
                    _ => Some(written),
                }
            })
        })
        .collect();
    let mut known = |b: usize, from: Option<usize>| match from {
        None => written.get(b).copied().flatten(),
        Some(_) => None,
    };
    let mut lane = 0u8;
    let mut tail = 0u8;
    for (b, instrs) in code.iter().enumerate() {
        let leaves = succs.get(b).is_none_or(Vec::is_empty);
        match instrs.last().map(Instruction::flow_control) {
            Some(FlowControl::Return) => {
                lane = lane.max(lane_before(b, &mut known, &preds, RET_LANE_DEPTH));
            }
            Some(FlowControl::UnconditionalBranch | FlowControl::IndirectBranch) if leaves => {
                tail = tail.max(instrs.last().map_or(64, handed_by));
            }
            _ => {}
        }
    }
    match lane {
        0 => 64,
        32 if tail > 32 => 64,
        lane => lane,
    }
}

/// Moves a need map backwards over one instruction: a write at least as wide
/// as the need ends it, then every read adds its lane.
///
/// # Arguments
///
/// * `need` - Registers needed after the instruction, with the widest lane
///   read; updated to the registers needed before it.
/// * `reads` - The instruction's register reads.
/// * `writes` - The instruction's register writes.
pub(in crate::analysis::decompile) fn transfer(
    need: &mut FxHashMap<Key, u8>,
    reads: &[(Key, u8)],
    writes: &[(Key, u8)],
) {
    for (k, w) in writes {
        if need.get(k).is_some_and(|n| n <= w) {
            need.remove(k);
        }
    }
    add_reads(need, reads);
}

/// Adds the lane of every read to a need map: the widest wins.
///
/// # Arguments
///
/// * `need` - The registers needed.
/// * `reads` - The register reads.
pub(in crate::analysis::decompile) fn add_reads(
    need: &mut FxHashMap<Key, u8>,
    reads: &[(Key, u8)],
) {
    for (k, w) in reads {
        let e = need.entry(*k).or_insert(0);
        *e = (*e).max(*w);
    }
}

/// Joins the needs of a successor into `into`: the widest lane wins.
///
/// # Arguments
///
/// * `into` - The accumulated needs.
/// * `from` - A successor's needs at entry.
pub(in crate::analysis::decompile) fn join_need(
    into: &mut FxHashMap<Key, u8>,
    from: &FxHashMap<Key, u8>,
) {
    #[expect(
        clippy::iter_over_hash_type,
        reason = "a max per key is the same in any order"
    )]
    for (k, w) in from {
        let e = into.entry(*k).or_insert(0);
        *e = (*e).max(*w);
    }
}

/// Returns the canonical registers each instruction of a block reads and
/// writes ([`reg_effects`]).
///
/// # Arguments
///
/// * `ctx` - Convention and block starts.
/// * `instrs` - The block's instructions.
pub(in crate::analysis::decompile) fn block_effects(
    ctx: &Ctx<'_>,
    instrs: &[Instruction],
) -> Vec<Effects> {
    let mut factory = InstructionInfoFactory::new();
    instrs
        .iter()
        .map(|i| reg_effects(ctx, &mut factory, i))
        .collect()
}

/// What one block does to the registers needed at its exit, read back to
/// its entry ([`Through::of`]).
struct Through {
    /// The registers the block reads before a write ends them, with the
    /// widest lane: the needs at its entry when none are needed at its exit.
    adds: FxHashMap<Key, u8>,
    /// Per register, the widest lane the block writes: a need at the exit
    /// no wider than this ends in the block.
    ends: FxHashMap<Key, u8>,
}

impl Through {
    /// Returns the summary of a block's instructions, replayed once.
    ///
    /// Applying it ([`Through::apply`]) gives the same needs as replaying
    /// the instructions with [`transfer`], partial writes included. Per
    /// register, [`transfer`] keeps a need only when it is wider than every
    /// write and then raises it to the widest read, so an instruction maps
    /// a need `n` to `max(g, n if n > t)`, with no `g` when it reads none
    /// and no `t` when it writes none. Two such maps in a row, `(g1, t1)`
    /// nearer the exit, then `(g2, t2)`, make one of the same form: `t` is
    /// the wider of `t1` and `t2`, and `g` is what the second makes of
    /// `g1`. A need at most `t1` ends at the first; one above `t1` and at
    /// most `t2` ends at the second unless `g1` is above `t2`, and then it
    /// is under `g1`, which the second keeps. Folded over the block, `g`
    /// is the needs over an empty exit ([`Self::adds`]) and `t` the widest
    /// write ([`Self::ends`]).
    ///
    /// # Arguments
    ///
    /// * `effects` - The block's instructions' register reads and writes.
    fn of(effects: &[Effects]) -> Self {
        let mut through = Self {
            adds: FxHashMap::default(),
            ends: FxHashMap::default(),
        };
        for (reads, writes) in effects.iter().rev() {
            transfer(&mut through.adds, reads, writes);
            for (k, w) in writes {
                let e = through.ends.entry(*k).or_insert(*w);
                *e = (*e).max(*w);
            }
        }
        through
    }

    /// Moves the needs at the block's exit back to its entry.
    ///
    /// # Arguments
    ///
    /// * `need` - The needs at the exit; updated to those at the entry.
    fn apply(&self, need: &mut FxHashMap<Key, u8>) {
        need.retain(|k, n| self.ends.get(k).is_none_or(|w| *n > *w));
        join_need(need, &self.adds);
    }
}

/// Computes register liveness per block from each instruction's reads and
/// writes, whatever instruction set they were read from.
///
/// Liveness carries the widest lane read: a register whose low byte alone is
/// read before the next write needs 8 bits, so a byte write fully defines it
/// and the value before the write is dead ([`reg_effects`]).
///
/// Each block's instructions are replayed once into a summary
/// ([`Through`]); the blocks then settle from a worklist
/// ([`settle_backward`]), which meets a block again only when a
/// successor's needs rose, never more often than a plain sweep. The needs
/// per register form
/// a lattice of finite height, joined by the widest lane, and the
/// transfer is monotone in it: a wider need at a block's exit is never
/// ended where a narrower one survives, and a read only raises. The
/// answer is the least fixpoint, the one a plain sweep reaches.
///
/// # Arguments
///
/// * `effects` - Per block and instruction, the register reads and writes.
/// * `succs` - Successor block indices per block.
///
/// # Returns
///
/// For every block, the registers live at its entry with the lane width
/// needed, or `None` when the request was cancelled first: no partial
/// answer, which would under-count the needs, is handed on.
pub(in crate::analysis::decompile) fn live_from(
    effects: &[Vec<Effects>],
    succs: &[Vec<usize>],
) -> Option<Vec<FxHashMap<Key, u8>>> {
    let through: Vec<Through> = effects.iter().map(|b| Through::of(b)).collect();
    let mut live: Vec<FxHashMap<Key, u8>> = vec![FxHashMap::default(); effects.len()];
    let mut need = FxHashMap::default();
    settle_backward(succs, |b, next| {
        need.clear();
        for &s in next {
            join_need(&mut need, &live[s]);
        }
        through[b].apply(&mut need);
        let changed = need != live[b];
        if changed {
            std::mem::swap(&mut need, &mut live[b]);
        }
        changed
    })?;
    Some(live)
}

/// Returns the near-branch target when operand 0 is a near branch.
///
/// # Arguments
///
/// * `instr` - Any decoded instruction.
pub(in crate::analysis::decompile) fn near_target(instr: &Instruction) -> Option<u64> {
    match instr.op0_kind() {
        OpKind::NearBranch16 | OpKind::NearBranch32 | OpKind::NearBranch64 => {
            Some(instr.near_branch_target())
        }
        _ => None,
    }
}

/// Returns the address a call or jump names outright: a near branch, or
/// an absolute or rip-relative memory operand (`call [0x...]`, `jmp qword
/// [rel slot]` through an import slot).
///
/// # Arguments
///
/// * `instr` - The call or jump.
pub(in crate::analysis::decompile) fn static_target(instr: &Instruction) -> Option<u64> {
    match instr.op0_kind() {
        OpKind::Memory
            if matches!(instr.memory_base(), Register::None | Register::RIP)
                && instr.memory_index() == Register::None =>
        {
            Some(instr.memory_displacement64())
        }
        _ => near_target(instr),
    }
}

/// An instruction that reads what the machine holds at that moment, which
/// the text spells the same each time.
#[derive(Debug, Clone, Copy)]
pub(super) enum MachineRead {
    /// `rdtsc` or `rdtscp`.
    Time {
        /// `rdtscp`, which also writes `ecx`.
        aux: bool,
    },
    /// `fnstsw ax`.
    Status,
    /// `lahf`.
    Flags,
}

impl MachineRead {
    /// Tells whether a helper is what the instruction read, at any address.
    ///
    /// # Arguments
    ///
    /// * `helper` - The helper.
    fn makes(self, helper: Helper) -> bool {
        match self {
            Self::Time { .. } => matches!(helper, Helper::Rdtsc(..)),
            Self::Status => matches!(helper, Helper::FpuStatus(_)),
            Self::Flags => matches!(helper, Helper::Lahf(_)),
        }
    }
}

impl Exec<'_, '_> {
    /// The number that tells what this instruction read of the machine from
    /// what the same instruction read elsewhere: the low half of its address.
    pub(super) fn nonce(&self) -> u32 {
        crate::num::lo32(self.at)
    }

    /// Notes which instruction the flags come from after `instr`: the
    /// compare itself only while its registers still hold what it compared,
    /// since [`Rebase::Registers`] lifts it again at the block's end.
    ///
    /// # Arguments
    ///
    /// * `instr` - The instruction just lifted.
    pub(super) fn note_flag_source(&mut self, instr: &Instruction) {
        if instr.rflags_modified() != 0 {
            self.flag_src =
                matches!(instr.mnemonic(), Mnemonic::Cmp | Mnemonic::Test).then_some(*instr);
            self.float_flags = matches!(
                instr.mnemonic(),
                Mnemonic::Ucomiss
                    | Mnemonic::Ucomisd
                    | Mnemonic::Comiss
                    | Mnemonic::Comisd
                    | Mnemonic::Vucomiss
                    | Mnemonic::Vucomisd
                    | Mnemonic::Vcomiss
                    | Mnemonic::Vcomisd
                    | Mnemonic::Fcomi
                    | Mnemonic::Fcomip
                    | Mnemonic::Fucomi
                    | Mnemonic::Fucomip
                    | Mnemonic::Sahf
            );
        } else if let Some(src) = self.flag_src
            && self
                .compared_registers(&src)
                .into_iter()
                .any(|r| self.rewrites(instr, r))
        {
            self.flag_src = None;
        }
    }

    /// Models `rdtsc` and `rdtscp` as the registers they write.
    ///
    /// A live store keeps the timestamp. A dead result writes nothing.
    ///
    /// # Arguments
    ///
    /// * `aux` - `rdtscp`, which also writes `ecx`.
    pub(super) fn timestamp(&mut self, aux: bool) {
        self.keep_earlier(MachineRead::Time { aux });
        let base = u8::from(aux) * 2;
        let nonce = self.nonce();
        self.reg_write(
            Register::EAX,
            Expr::Helper(Helper::Rdtsc(base, nonce), Vec::new()),
        );
        self.reg_write(
            Register::EDX,
            Expr::Helper(Helper::Rdtsc(base + 1, nonce), Vec::new()),
        );
        if aux {
            self.reg_write(
                Register::ECX,
                Expr::Helper(Helper::Rdtsc(4, nonce), Vec::new()),
            );
        }
        self.share_timestamp(Register::EAX);
        self.share_timestamp(Register::EDX);
        if aux {
            self.share_timestamp(Register::ECX);
        }
    }

    /// Returns `cpuid`'s `eax` and `ecx` inputs.
    ///
    /// A timestamp in either input is one statement. Each result then names
    /// that statement instead of reading the clock again.
    pub(super) fn cpuid_inputs(&mut self) -> Vec<Expr> {
        let mut args = vec![self.reg_read(Register::EAX), self.reg_read(Register::ECX)];
        for arg in &mut args {
            if Self::saved_time(arg) {
                *arg = self.tmp_of(arg, self.word_ty());
            }
        }
        args
    }

    /// Tells whether `v` holds a timestamp the machine already read.
    ///
    /// The timestamp may sit inside a larger expression. A call between
    /// that read and a later use would print the read after the call.
    pub(super) fn saved_time(v: &Expr) -> bool {
        contains_timestamp(v)
    }

    /// Writes a timestamp out once when the block reads that register again.
    ///
    /// A second store of the same half would otherwise print a second call.
    /// The next timestamp instruction writes an earlier read out on its own.
    ///
    /// # Arguments
    ///
    /// * `r` - `eax`, `edx`, or `ecx` from [`Exec::timestamp`].
    fn share_timestamp(&mut self, r: Register) {
        let key = self.canon(r);
        if self.ahead.reads(key) < 2 {
            return;
        }
        match self.deferred.as_mut() {
            Some(d) => d.push(key),
            None => self.materialize(key, &mut Vec::new(), None),
        }
    }

    /// Writes a live timestamp out before a later store.
    ///
    /// One reader is enough. Leaving the call in that reader prints it
    /// after the store, so the clock looks later than it ran. Copies of one
    /// read share one statement. Each pair is the value written and the
    /// variable that now holds it.
    pub(super) fn park_timestamps(&mut self) -> Vec<(Expr, Expr)> {
        if self.ctx.symbolic_only {
            return Vec::new();
        }
        let prior: Vec<(Key, Expr)> = self
            .env
            .vals
            .iter()
            .filter(|(k, v)| self.still_read(**k) && contains_timestamp(v))
            .map(|(k, v)| (*k, v.clone()))
            .collect();
        self.share_copied_time(&prior);
        let mut parked = Vec::new();
        for (key, old) in prior {
            if !self.env.vals.contains_key(&key) {
                continue;
            }
            self.materialize(key, &mut Vec::new(), None);
            parked.push((old, Expr::Var(key)));
        }
        parked
    }

    /// Binds a timestamp that several parked values share.
    ///
    /// One statement then feeds every copy. Writing the copies out
    /// separately would read the clock once each.
    ///
    /// # Arguments
    ///
    /// * `prior` - Each live value that still contains a timestamp.
    fn share_copied_time(&mut self, prior: &[(Key, Expr)]) {
        let mut helpers = Vec::new();
        for (_, val) in prior {
            reads_in(val, MachineRead::Time { aux: false }, &mut helpers);
        }
        for helper in helpers {
            if prior.iter().filter(|(_, val)| holds(val, &helper)).count() < 2 {
                continue;
            }
            let saved = self.tmp_of(&helper, self.word_ty());
            for (key, _) in prior {
                let Some(val) = self.env.vals.get(key).cloned() else {
                    continue;
                };
                let next = val.subst(&helper, &saved);
                if next != val {
                    self.assign(*key, next);
                }
            }
        }
    }

    /// Writes out an earlier read of the machine a later one still uses.
    ///
    /// Two reads left in one expression run in either order, and print the
    /// same. The earlier read is its own statement, even when that register
    /// is used once.
    ///
    /// # Arguments
    ///
    /// * `read` - The next read.
    pub(super) fn keep_earlier(&mut self, read: MachineRead) {
        if self.ctx.symbolic_only {
            return;
        }
        for helper in self.live_reads(read) {
            self.bind_read(read, &helper);
        }
    }

    /// Returns the earlier reads a later instruction of this block still uses.
    ///
    /// # Arguments
    ///
    /// * `read` - The next read.
    fn live_reads(&self, read: MachineRead) -> Vec<Expr> {
        let mut out = Vec::new();
        for (k, v) in &self.env.vals {
            if self.overwrites(read, *k, v) || !self.still_read(*k) {
                continue;
            }
            reads_in(v, read, &mut out);
        }
        if self.flags_needed != 0 {
            reads_in_flags(&self.flags, read, &mut out);
        }
        if let Some(idx) = &self.switch_idx {
            reads_in(idx, read, &mut out);
        }
        out
    }

    /// Binds `helper` to one statement and points later reads at it.
    ///
    /// A register this instruction overwrites is the home only when no
    /// earlier copy survives. Those reads are written out first.
    ///
    /// # Arguments
    ///
    /// * `read` - The next read.
    /// * `helper` - The earlier read.
    fn bind_read(&mut self, read: MachineRead, helper: &Expr) {
        let stable = self.exact_holder(helper, read, true);
        let doomed = self.exact_holder(helper, read, false);
        if let Some(home) = stable.or(doomed) {
            self.materialize(home, &mut Vec::new(), None);
            self.retarget(read, helper, &Expr::Var(home));
            if doomed == Some(home) {
                self.freeze_mentions(home);
            }
            return;
        }
        self.spill_nested(read, helper);
    }

    /// A register whose value is exactly `helper`.
    ///
    /// # Arguments
    ///
    /// * `helper` - The earlier read.
    /// * `read` - The next read.
    /// * `stable` - A register this instruction does not write, when true.
    fn exact_holder(&self, helper: &Expr, read: MachineRead, stable: bool) -> Option<Key> {
        self.env.vals.iter().find_map(|(k, v)| {
            let keep = if stable {
                !self.overwrites(read, *k, v) && self.still_read(*k)
            } else {
                self.overwrites(read, *k, v)
            };
            (keep && v == helper).then_some(*k)
        })
    }

    /// Whether the next read leaves nothing of what `k` holds.
    ///
    /// `fnstsw ax` and `lahf` write a part of `eax`: an earlier read in the
    /// part they keep is still there after them.
    ///
    /// # Arguments
    ///
    /// * `read` - The next read.
    /// * `k` - A text variable.
    /// * `v` - What it holds.
    fn overwrites(&self, read: MachineRead, k: Key, v: &Expr) -> bool {
        let drops = |field: u64| {
            let mut kept = Vec::new();
            reads_in(&mask(v.clone(), !field), read, &mut kept);
            kept.is_empty()
        };
        let eax = k == self.canon(Register::EAX);
        match read {
            MachineRead::Time { aux } => {
                eax || k == self.canon(Register::EDX) || (aux && k == self.canon(Register::ECX))
            }
            MachineRead::Status => eax && drops(0xffff),
            MachineRead::Flags => eax && drops(0xff00),
        }
    }

    /// Whether a later instruction still reads `k`.
    ///
    /// Unknown liveness counts as a read. A dead register is not saved.
    ///
    /// # Arguments
    ///
    /// * `k` - A text variable.
    fn still_read(&self, k: Key) -> bool {
        self.regs_needed
            .as_ref()
            .is_none_or(|need| need.contains_key(&k))
    }

    /// Points every surviving read of `helper` at `name`.
    ///
    /// # Arguments
    ///
    /// * `read` - The next read.
    /// * `helper` - The earlier read.
    /// * `name` - The variable that statement wrote.
    fn retarget(&mut self, read: MachineRead, helper: &Expr, name: &Expr) {
        let planned: Vec<(Key, Expr)> = self
            .env
            .vals
            .iter()
            .filter_map(|(k, v)| {
                if self.overwrites(read, *k, v) {
                    return None;
                }
                let next = v.subst(helper, name);
                (next != *v).then_some((*k, next))
            })
            .collect();
        for (k, next) in planned {
            self.assign(k, next);
        }
        if self.flags_needed != 0 {
            let next = subst_flags(&self.flags, helper, name);
            if next != self.flags {
                self.flags = next;
            }
        }
        if let Some(idx) = self.switch_idx.take() {
            self.switch_idx = Some(idx.subst(helper, name));
        }
    }

    /// Writes out every value that still names `home`.
    ///
    /// `home` is about to be overwritten, so a later read has to be a
    /// statement that still sees the earlier value.
    ///
    /// # Arguments
    ///
    /// * `home` - The register this instruction writes.
    fn freeze_mentions(&mut self, home: Key) {
        let keys: Vec<Key> = self
            .env
            .vals
            .iter()
            .filter(|(_, v)| v.mentions(home))
            .map(|(k, _)| *k)
            .collect();
        for k in keys {
            self.materialize(k, &mut Vec::new(), None);
        }
        self.protect_flags(&|e: &Expr| e.mentions(home));
    }

    /// Writes out an earlier read that no register holds on its own.
    ///
    /// Every register, live flag, and switch index that names the same read
    /// shares one statement. Writing each copy out on its own would read
    /// the machine again.
    ///
    /// # Arguments
    ///
    /// * `read` - The next read.
    /// * `helper` - The earlier read, nested under another operator.
    fn spill_nested(&mut self, read: MachineRead, helper: &Expr) {
        let keys: Vec<Key> = self
            .env
            .vals
            .iter()
            .filter(|(k, v)| {
                !self.overwrites(read, **k, v) && self.still_read(**k) && holds(v, helper)
            })
            .map(|(k, _)| *k)
            .collect();
        let flags = self.flags_needed != 0 && flags_hold(helper, &self.flags);
        let jumped = self
            .switch_idx
            .as_ref()
            .is_some_and(|idx| holds(idx, helper));
        let shared = keys.len() + usize::from(flags) + usize::from(jumped) > 1;
        if shared || (jumped && keys.is_empty()) {
            let saved = self.tmp_of(helper, self.word_ty());
            self.retarget(read, helper, &saved);
            return;
        }
        for k in &keys {
            self.materialize(*k, &mut Vec::new(), None);
        }
        if flags {
            self.protect_flags(&|e: &Expr| holds(e, helper));
        }
    }
}

/// Whether `v` contains a timestamp helper, including under an operator.
fn contains_timestamp(v: &Expr) -> bool {
    match v {
        Expr::Helper(Helper::Rdtsc(..), _) => true,
        Expr::Helper(_, args) | Expr::Call(_, args) => args.iter().any(contains_timestamp),
        Expr::Bin(_, left, right) => contains_timestamp(left) || contains_timestamp(right),
        Expr::Un(_, inner)
        | Expr::Deref(inner, _)
        | Expr::Sext(inner, _)
        | Expr::Cast(inner, ..)
        | Expr::Bitcast(inner, _) => contains_timestamp(inner),
        Expr::Ternary(cond, left, right) => {
            flags_hold_time(&cond.flags) || contains_timestamp(left) || contains_timestamp(right)
        }
        Expr::Cond(cond) => flags_hold_time(&cond.flags),
        Expr::Const(_) | Expr::Var(_) | Expr::Str(_) | Expr::Sp(_) | Expr::FConst(..) => false,
    }
}

/// Whether a condition's operands contain a timestamp helper.
fn flags_hold_time(flags: &Flags) -> bool {
    match flags {
        Flags::Cmp(left, right, _)
        | Flags::Float(left, right, _)
        | Flags::FCmp(_, left, right, _)
        | Flags::Test(left, right, _)
        | Flags::Add(left, right, _) => contains_timestamp(left) || contains_timestamp(right),
        Flags::Result(inner, _) | Flags::Carry(inner) | Flags::Truth(inner, _) => {
            contains_timestamp(inner)
        }
        Flags::Shift(inner, _, carried) => contains_timestamp(inner) || contains_timestamp(carried),
        Flags::Unknown => false,
    }
}

/// Whether `v` contains `helper`.
fn holds(v: &Expr, helper: &Expr) -> bool {
    v == helper || v.subst(helper, &Expr::Const(0)) != *v
}

/// Whether `flags` contains `helper`.
fn flags_hold(helper: &Expr, flags: &Flags) -> bool {
    subst_flags(flags, helper, &Expr::Const(0)) != *flags
}

/// Appends each distinct helper in `v` that `read` makes to `out`.
fn reads_in(v: &Expr, read: MachineRead, out: &mut Vec<Expr>) {
    match v {
        Expr::Helper(helper, _) if read.makes(*helper) => {
            if !out.contains(v) {
                out.push(v.clone());
            }
        }
        Expr::Helper(_, args) | Expr::Call(_, args) => {
            for arg in args {
                reads_in(arg, read, out);
            }
        }
        Expr::Bin(_, left, right) => {
            reads_in(left, read, out);
            reads_in(right, read, out);
        }
        Expr::Un(_, inner)
        | Expr::Deref(inner, _)
        | Expr::Sext(inner, _)
        | Expr::Cast(inner, ..)
        | Expr::Bitcast(inner, _) => reads_in(inner, read, out),
        Expr::Ternary(cond, left, right) => {
            reads_in_flags(&cond.flags, read, out);
            reads_in(left, read, out);
            reads_in(right, read, out);
        }
        Expr::Cond(cond) => reads_in_flags(&cond.flags, read, out),
        Expr::Const(_) | Expr::Var(_) | Expr::Str(_) | Expr::Sp(_) | Expr::FConst(..) => {}
    }
}

/// Appends each distinct helper in `flags` that `read` makes to `out`.
fn reads_in_flags(flags: &Flags, read: MachineRead, out: &mut Vec<Expr>) {
    match flags {
        Flags::Cmp(left, right, _)
        | Flags::Float(left, right, _)
        | Flags::FCmp(_, left, right, _)
        | Flags::Test(left, right, _)
        | Flags::Add(left, right, _) => {
            reads_in(left, read, out);
            reads_in(right, read, out);
        }
        Flags::Result(inner, _) | Flags::Carry(inner) | Flags::Truth(inner, _) => {
            reads_in(inner, read, out);
        }
        Flags::Shift(inner, _, carried) => {
            reads_in(inner, read, out);
            reads_in(carried, read, out);
        }
        Flags::Unknown => {}
    }
}

/// Replaces `from` with `to` in `flags`.
fn subst_flags(flags: &Flags, from: &Expr, to: &Expr) -> Flags {
    match flags {
        Flags::Cmp(left, right, bits) => {
            Flags::Cmp(left.subst(from, to), right.subst(from, to), *bits)
        }
        Flags::Float(left, right, bits) => {
            Flags::Float(left.subst(from, to), right.subst(from, to), *bits)
        }
        Flags::FCmp(pred, left, right, bits) => {
            Flags::FCmp(*pred, left.subst(from, to), right.subst(from, to), *bits)
        }
        Flags::Test(left, right, bits) => {
            Flags::Test(left.subst(from, to), right.subst(from, to), *bits)
        }
        Flags::Result(inner, bits) => Flags::Result(inner.subst(from, to), *bits),
        Flags::Add(left, right, bits) => {
            Flags::Add(left.subst(from, to), right.subst(from, to), *bits)
        }
        Flags::Carry(inner) => Flags::Carry(inner.subst(from, to)),
        Flags::Shift(inner, bits, carried) => {
            Flags::Shift(inner.subst(from, to), *bits, carried.subst(from, to))
        }
        Flags::Truth(inner, cc) => Flags::Truth(inner.subst(from, to), *cc),
        Flags::Unknown => Flags::Unknown,
    }
}

#[cfg(test)]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
mod tests {
    use super::{Effects, FxHashMap, Key, Lanes, VECTOR_ARG_LANE, join_need, live_from, transfer};
    use crate::analysis::decompile::verify::Rng;

    /// Computes register liveness the plain way, every block swept from
    /// the last until a sweep changes nothing: what [`live_from`] must
    /// agree with.
    ///
    /// # Arguments
    ///
    /// * `effects` - Per block and instruction, the register reads and writes.
    /// * `succs` - Successor block indices per block.
    fn reference(effects: &[Vec<Effects>], succs: &[Vec<usize>]) -> Vec<FxHashMap<Key, u8>> {
        let mut live: Vec<FxHashMap<Key, u8>> = vec![FxHashMap::default(); effects.len()];
        loop {
            let mut changed = false;
            for b in (0..effects.len()).rev() {
                let mut need = FxHashMap::default();
                for &s in &succs[b] {
                    join_need(&mut need, &live[s]);
                }
                for (reads, writes) in effects[b].iter().rev() {
                    transfer(&mut need, reads, writes);
                }
                if need != live[b] {
                    live[b] = need;
                    changed = true;
                }
            }
            if !changed {
                return live;
            }
        }
    }

    /// Returns up to two register accesses over four registers, each of a
    /// drawn lane, the vector argument lane and an empty lane included.
    ///
    /// # Arguments
    ///
    /// * `draw` - The generator.
    fn drawn_lanes(draw: &mut Rng) -> Lanes {
        let widths = [0, VECTOR_ARG_LANE, 8, 16, 32, 64];
        (0..draw.below(3))
            .map(|_| (Key::Tmp(draw.pick(&[0, 1, 2, 3])), draw.pick(&widths)))
            .collect()
    }

    /// The worklist liveness over block summaries agrees with the plain
    /// sweep over drawn graphs and partial reads and writes.
    #[test]
    fn live_from_agrees_with_the_plain_sweep() {
        let mut draw = Rng(0x2545_f491_4f6c_dd1d);
        for _ in 0..500 {
            let n = 1 + draw.below(10);
            let effects: Vec<Vec<Effects>> = (0..n)
                .map(|_| {
                    (0..draw.below(5))
                        .map(|_| (drawn_lanes(&mut draw), drawn_lanes(&mut draw)))
                        .collect()
                })
                .collect();
            let succs: Vec<Vec<usize>> = (0..n)
                .map(|_| (0..draw.below(3)).map(|_| draw.below(n)).collect())
                .collect();
            assert_eq!(
                live_from(&effects, &succs),
                Some(reference(&effects, &succs))
            );
        }
    }
}
