//! Dataflow: liveness, phi placement at joins, and flags carried across blocks.

use std::sync::Arc;

use super::lift::raising::Depths;
use super::lift::region::Escapes;
use super::*;
use handlers::eh_env;
use readers::{close_readers, with_readers};
use rounds::{Lifts, Ran, Round, Start};

mod handlers;
mod readers;
mod rounds;
mod slots;

pub(super) use handlers::settle_slots;

/// Per-block liveness: registers syntactically, slots from the recorded
/// accesses of a first dataflow round.
pub(super) struct Live {
    /// Registers live at each block's entry, with the lane width needed.
    pub(super) regs: Vec<lift::LiveRegs>,
    /// Per block and instruction, the registers read later ([`Lifter::need_after`]).
    pub(super) need: Vec<lift::Needs>,
    /// Slots live at each block's entry; `None` treats every slot as live.
    pub(super) slots: Option<Arc<SlotLive>>,
    /// Slots live at each block's exit, for the call that ends it; `None`
    /// treats every slot as live.
    pub(super) past_calls: Option<PastCalls>,
    /// Which vector registers something in the function reads whole.
    pub(super) lanes: lanes::Lanes,
}

/// The slots live at each block's exit, its handlers' among them.
#[derive(Debug)]
pub(super) struct PastCalls {
    /// Those the function or a later callee handed their address may read:
    /// what a call that loses its slots has to leave in the text
    /// (`Exec::kept_past_call`).
    pub(super) lost: Arc<SlotLive>,
    /// Those of them a read of the function's own names, or its index steps
    /// up to: what a call may not drop of the stack arguments it is stated to
    /// take (`Exec::handed_over`).
    pub(super) passed: Arc<SlotLive>,
}

/// The slots live at one point of each block, its entry
/// ([`slots::slot_liveness`]) or its exit ([`SlotLive::joined`]): one row of
/// bits per block over the offsets the blocks touch.
#[derive(Debug)]
pub(super) struct SlotLive {
    /// The offsets the blocks touch, ascending: bit `i` of a row stands
    /// for `universe[i]`.
    universe: Arc<[i64]>,
    /// Words in one block's row.
    words: usize,
    /// The rows, block after block.
    live: Vec<u64>,
}

impl SlotLive {
    /// Tells whether slot `o` is live in block `b`'s row.
    ///
    /// # Arguments
    ///
    /// * `b` - Block index.
    /// * `o` - The slot's offset.
    pub(super) fn contains(&self, b: usize, o: i64) -> bool {
        self.universe.binary_search(&o).is_ok_and(|i| {
            self.live
                .get(b * self.words + i / 64)
                .is_some_and(|w| w & (1 << (i % 64)) != 0)
        })
    }

    /// Joins rows: one for each list of blocks, with the slots live in any
    /// of them.
    ///
    /// # Arguments
    ///
    /// * `lists` - The lists; a function's successors give what is live at
    ///   each block's exit.
    fn joined(&self, lists: &[Vec<usize>]) -> SlotLive {
        let mut live = vec![0u64; lists.len() * self.words];
        for (row, blocks) in live.chunks_mut(self.words.max(1)).zip(lists) {
            for &b in blocks {
                for (w, l) in row.iter_mut().zip(&self.live[b * self.words..]) {
                    *w |= l;
                }
            }
        }
        SlotLive {
            universe: Arc::clone(&self.universe),
            words: self.words,
            live,
        }
    }
}

impl Live {
    /// Reads the registers' liveness from a function's code, with every
    /// slot live.
    ///
    /// # Arguments
    ///
    /// * `ctx` - The convention and the function's state.
    /// * `code` - Each block's instructions.
    /// * `succs` - Successor block indices per block.
    ///
    /// # Returns
    ///
    /// `None` when the request was cancelled first ([`lift::live_from`]).
    pub(super) fn of<L: Lifter>(
        ctx: &Ctx<'_>,
        code: &[Vec<L::Insn>],
        succs: &[Vec<usize>],
    ) -> Option<Live> {
        let effects: Vec<Vec<lift::Effects>> = code.iter().map(|b| L::effects(ctx, b)).collect();
        let regs = lift::live_from(&effects, succs)?;
        let need = effects
            .into_iter()
            .zip(succs)
            .map(|(effects, succs)| L::need_after(&effects, live_out(succs, &regs)))
            .collect();
        Some(Live {
            regs: regs.iter().map(lift::LiveRegs::of).collect(),
            need,
            slots: None,
            past_calls: None,
            lanes: ctx.lanes,
        })
    }

    /// Tells whether variable `k` is live at the entry of block `b`.
    ///
    /// # Arguments
    ///
    /// * `b` - Block index.
    /// * `k` - The variable; globals and temporaries are never live, and an
    ///   x87 register always is, since the next push or pop moves it.
    pub(super) fn is_live(&self, b: usize, k: Key) -> bool {
        match k {
            Key::Reg(_) => k.is_x87() || self.regs[b].lane(k).is_some(),
            Key::A64(_) | Key::A32(_) | Key::Rv(_) => self.regs[b].lane(k).is_some(),
            Key::Slot(o) => self.slots.as_ref().is_none_or(|s| s.contains(b, o)),
            Key::Global(..) | Key::Tmp(_) | Key::Param(_) => false,
        }
    }
}

/// Returns the registers live at a block's exit: its successors' entries
/// joined.
///
/// # Arguments
///
/// * `succs` - The block's successors.
/// * `regs` - Registers live at each block's entry.
fn live_out(succs: &[usize], regs: &[FxHashMap<Key, u8>]) -> FxHashMap<Key, u8> {
    let mut out = FxHashMap::default();
    for &s in succs {
        lift::join_need(&mut out, &regs[s]);
    }
    out
}

/// Slot accesses of one block as recorded by the lifter.
#[derive(Debug, Default, Clone)]
pub(super) struct SlotRec {
    /// Slots read before being written, filled by [`widen_slots`].
    pub(super) uses: BTreeSet<i64>,
    /// Slots written in full, filled by [`widen_slots`].
    pub(super) defs: BTreeSet<i64>,
    /// The widest read in bits at each offset read before being written.
    pub(super) reads: BTreeMap<i64, u8>,
    /// The longest store in bytes at each offset written.
    pub(super) stores: BTreeMap<i64, i64>,
    /// The block's calls and other reads of the frame, against its
    /// stores; [`widen_slots`] finds the slots those stores cover.
    pub(super) frame_reads: lift::FrameReads,
    /// `(taken, target, fall)` when the block's branch folded to a constant.
    pub(super) branch_const: Option<(bool, u64, u64)>,
    /// The index the block's jump table is read at, when it folded to a
    /// constant.
    pub(super) switch_const: Option<u64>,
    /// Where the block's jump-table jump lands, when its target folds to
    /// an address (the index fixed, the table read from the image).
    pub(super) switch_dest: Option<u64>,
    /// The conditional branch ending the block, for edge assumptions.
    pub(super) branch: Option<Branch>,
    /// The `cmp`/`test` whose flags the block leaves to its successors.
    pub(super) flag_src: Option<Instruction>,
    /// The frame addresses that escaped on some path to the block's end.
    pub(super) escapes: Escapes,
    /// The stack pointer at the block's instructions.
    pub(super) depths: Depths,
}

impl SlotRec {
    /// Returns what the dataflow keeps of one block's run.
    ///
    /// # Arguments
    ///
    /// * `program` - The loaded image, for a jump table's entries.
    /// * `out` - What the run found.
    /// * `escapes` - The frame addresses that escaped by its end.
    fn of(program: &Program, out: BlockOut, escapes: Escapes) -> SlotRec {
        SlotRec {
            uses: BTreeSet::new(),
            defs: BTreeSet::new(),
            reads: out.slot_use,
            stores: out.slot_def,
            frame_reads: out.frame_reads,
            branch_const: out.branch_const,
            switch_const: out.switch_idx.as_ref().and_then(const_index),
            switch_dest: out
                .switch_target
                .as_ref()
                .and_then(|t| fold_static(program, t, FOLD_DEPTH)),
            branch: out.branch,
            flag_src: out.flag_src,
            escapes,
            depths: out.depths,
        }
    }
}

/// Tells whether no other block reads any byte of the frame one block
/// writes, before writing it itself.
///
/// A variadic prologue's vector saves ([`lift::vector_saves`]) are left
/// out of the text only when nothing reads their slots by name: `va_arg`
/// reads them through the list's pointer, never as a slot of the frame.
/// Each read and each store covers its width from its offset, so a word
/// read from the high half of a vector's slot overlaps it.
///
/// # Arguments
///
/// * `recorded` - Each block's slot reads and writes, with their widths.
/// * `save` - The block that writes the slots.
pub(super) fn unread_elsewhere(recorded: &[SlotRec], save: usize) -> bool {
    let read = |(off, bits): (&i64, &u8)| (*off, off.saturating_add(i64::from(*bits / 8)));
    let stored = |(off, bytes): (&i64, &i64)| (*off, off.saturating_add(*bytes));
    let Some(written) = recorded.get(save).map(|r| &r.stores) else {
        return false;
    };
    recorded.iter().enumerate().all(|(b, r)| {
        b == save
            || r.reads.iter().map(read).all(|(lo, hi)| {
                written
                    .iter()
                    .map(stored)
                    .all(|(start, end)| hi <= start || end <= lo)
            })
    })
}

/// What an equality branch establishes on one of its edges: a variable,
/// the constant its low bits hold there, and how many of them, [`WHOLE`]
/// when they are all the variable has.
pub(super) type Fact = (Key, u64, u8);

/// The bits of a [`Fact`] whose constant is its variable's whole value.
pub(super) const WHOLE: u8 = 64;

/// Tells whether a variable is a temporary of one block's dataflow run.
///
/// The dataflow pass numbers such temporaries within one run of a block
/// ([`lift::BLOCK_TMP`]), so the name means nothing in another block,
/// whose own temporaries take the same numbers.
///
/// # Arguments
///
/// * `k` - The variable.
///
/// # Returns
///
/// Whether `k` is such a temporary.
fn block_tmp(k: Key) -> bool {
    matches!(k, Key::Tmp(id) if id >= lift::BLOCK_TMP)
}

/// Returns what an equality branch establishes on the edge to `succ`.
///
/// `if (k == c)` makes `k` equal to `c` on its taken edge, `if (k != c)` on
/// its fall-through edge; `test k, k` compares with zero. Other conditions
/// establish nothing usable. A compare narrower than the variable (`cmp
/// ecx, 5` of a 64-bit `rcx`) establishes only the bits it compared: the
/// rest of the variable is whatever it was. The constant is cut to the
/// bits compared whichever it is: the decoder extends an immediate to 64
/// bits, and `cmp dword [g], -1` makes the four bytes `0xffffffff`, which
/// is what a read of them gives. A compare of a temporary of
/// the block's own run ([`block_tmp`], the copy `cmp qword [g], 0; mov
/// [h], rcx; je` keeps of `g` across the store) establishes nothing the
/// next block can read: there the number names that block's own copies.
///
/// # Arguments
///
/// * `branch` - The branch ending the predecessor.
/// * `succ` - Start address of the successor being entered.
/// * `word` - The register width, 32 or 64: a compare that wide covers
///   any variable.
///
/// # Returns
///
/// The fact to assume, or `None`.
pub(super) fn assumption(branch: &Branch, succ: u64, word: u32) -> Option<Fact> {
    if branch.target == branch.fall || (succ != branch.target && succ != branch.fall) {
        return None;
    }
    let on_taken = succ == branch.target;
    let equal_edge = match branch.cond.cc.0 {
        ConditionCode::e => on_taken,
        ConditionCode::ne => !on_taken,
        _ => return None,
    };
    if !equal_edge {
        return None;
    }
    let cond = branch
        .cond
        .simplify()
        .unwrap_or_else(|| branch.cond.clone());
    let (k, c, bits) = match &cond.flags {
        Flags::Cmp(Expr::Var(k), Expr::Const(c), bits) => (*k, *c, *bits),
        Flags::Test(Expr::Var(k), Expr::Var(k2), bits) if k == k2 => (*k, 0, *bits),
        _ => return None,
    };
    if block_tmp(k) {
        return None;
    }
    let whole =
        u32::from(bits) >= word || expr::known_bits(&Expr::Var(k)) & !expr::mask_bits(bits) == 0;
    let c = c & expr::mask_bits(bits);
    Some((k, c, if whole { WHOLE } else { bits }))
}

/// Computes the assumption each block may use while it executes
/// ([`block_assumption`]).
///
/// # Arguments
///
/// * `ctx` - Per-function state: the entry block and the blocks the
///   exception runtime enters.
/// * `code` - Decoded instructions per block (the first gives the start address).
/// * `preds` - Predecessor block indices per block.
/// * `recorded` - The previous dataflow round's block records (their branches).
///
/// # Returns
///
/// Each block's assumption, in block order; `None` for a block that may
/// use none.
pub(super) fn block_assumptions<L: Lifter>(
    ctx: &Ctx<'_>,
    code: &[Vec<L::Insn>],
    preds: &[Vec<usize>],
    recorded: &[SlotRec],
) -> Vec<Option<Fact>> {
    (0..code.len())
        .map(|b| block_assumption::<L>(ctx, code, preds, recorded, b))
        .collect()
}

/// Computes the assumption one block may use while it executes.
///
/// A block entered from exactly one predecessor through an equality branch
/// knows the compared variable's value ([`assumption`]). The entry block is
/// entered by its caller too, and a block the exception runtime resumes at
/// by the runtime, neither of them an edge: such a block knows nothing from
/// its one predecessor (`L: cmp ecx, 5; je L` at the entry is entered with
/// any `ecx`, not only the 5 its back edge brings). The fact is applied
/// when values are read inside the block, never stored in the environment:
/// stored, it would look like a value to write out at the next join. It is
/// a fact of the value the branch read: where the predecessor assigns the
/// variable at its end (`sub r9, 1; jne L` leaves a loop with `r9` zero,
/// not the one the branch compared it with), [`dataflow`] takes it away.
///
/// # Arguments
///
/// * `ctx` - Per-function state: the entry block and the blocks the
///   exception runtime enters.
/// * `code` - Decoded instructions per block (the first gives the start address).
/// * `preds` - Predecessor block indices per block.
/// * `recorded` - Block records of a dataflow round (their branches).
/// * `b` - The block.
fn block_assumption<L: Lifter>(
    ctx: &Ctx<'_>,
    code: &[Vec<L::Insn>],
    preds: &[Vec<usize>],
    recorded: &[SlotRec],
    b: usize,
) -> Option<Fact> {
    let [p] = preds[b].as_slice() else {
        return None;
    };
    if b == ctx.entry_block || ctx.eh_roots.iter().any(|r| r.block == b) {
        return None;
    }
    let start = L::start(code[b].first()?);
    assumption(recorded[*p].branch.as_ref()?, start, ctx.bitness)
}

/// The fact a block holds in a round of the dataflow: the one the round
/// before found on its edge, where the branch as this round lifts it gives
/// it too.
///
/// A fact names a variable as the round that found it read it. After `mov
/// rdi, rbx` on both sides of a join that also leave `rbx` 5 or a variable
/// known to be 5, the first round compares the join's variable `rbx` with
/// 5; the second carries the constant, assigns no `rbx`, and `rdi` still
/// reads the `rbx` the function was entered with. The name then stands for
/// another value, and the branch, a compare of two constants, says nothing
/// of it.
///
/// # Arguments
///
/// * `ctx` - Per-function state.
/// * `code` - Decoded instructions per block.
/// * `preds` - Predecessor block indices per block.
/// * `recorded` - This round's block records so far.
/// * `edges` - The facts the round before found, per block.
/// * `b` - The block.
///
/// # Returns
///
/// The fact; `None` where the round before found none on the block's edge,
/// or the branch as this round lifts it does not give the same one.
fn held_fact<L: Lifter>(
    ctx: &Ctx<'_>,
    code: &[Vec<L::Insn>],
    preds: &[Vec<usize>],
    recorded: &[SlotRec],
    edges: &[Option<Fact>],
    b: usize,
) -> Option<Fact> {
    let was = edges.get(b).copied().flatten()?;
    (block_assumption::<L>(ctx, code, preds, recorded, b) == Some(was)).then_some(was)
}

/// Widens each block's slot uses and definitions from offsets to the bytes
/// they span.
///
/// Slot liveness is by offset, and an access at one offset reaches what an
/// access at another left wherever their bytes overlap. A read takes in
/// every slot whose bytes it overlaps (`movzx eax, byte [rsp+0xb]` reads
/// what `mov dword [rsp+8], 0` stored): judged by its own offset alone, the
/// store would be dead, dropped at an edge, and the read would see bytes
/// the text never wrote. A store defines every slot whose bytes it covers
/// whole (`mov dword [rsp+8], edx` leaves nothing of an earlier byte at
/// `[rsp+0xb]`), and no slot it covers only in part (`mov word [rsp+8], ax`
/// leaves the dword at `[rsp+8]` half what it was); a call reads the slots
/// its window reaches into, from below its start too, but those the
/// block's stores before it cover whole. A slot spans the widest access to
/// it anywhere in the function.
///
/// PERF: only the first round's final records need the two sets, so they
/// are built here once per block. What the stores cover is found store by store
/// ([`lift::FrameReads::cover`]), and each call reads it by its count of stores
/// before it, so no call holds or scans a set of the frame.
///
/// # Arguments
///
/// * `recorded` - Per-block slot accesses, widened in place.
fn widen_slots(recorded: &mut [SlotRec]) {
    let bytes = |b: u8| i64::from(b / 8).max(1);
    let mut span: BTreeMap<i64, i64> = BTreeMap::new();
    for r in recorded.iter() {
        let read = r.reads.iter().map(|(&o, &b)| (o, bytes(b)));
        for (o, len) in read.chain(r.stores.iter().map(|(&o, &n)| (o, n))) {
            let longest = span.entry(o).or_default();
            *longest = (*longest).max(len);
        }
    }
    let reach = span.values().copied().max().unwrap_or(1);
    let near = |o: i64, n: i64| span.range(o.saturating_sub(reach - 1)..o.saturating_add(n));
    for r in recorded.iter_mut() {
        for (&u, &b) in &r.reads {
            r.uses.insert(u);
            r.uses.extend(
                near(u, bytes(b))
                    .filter(|&(&o, &len)| o != u && o.saturating_add(len) > u)
                    .map(|(&o, _)| o),
            );
        }
        r.defs = r
            .stores
            .iter()
            .flat_map(|(&d, &n)| {
                let end = d.saturating_add(n);
                span.range(d..end)
                    .filter(move |&(&o, &len)| o.saturating_add(len) <= end)
                    .map(|(&o, _)| o)
            })
            .collect();
        if r.frame_reads.reads().is_empty() {
            continue;
        }
        r.frame_reads.cover(&span, reach);
        let covered = r.frame_reads.covered();
        for (seen, before) in r.frame_reads.reads() {
            let lo = match *seen {
                SlotUse::Window(lo, _) | SlotUse::All(lo) | SlotUse::Escaped(lo) => lo,
                SlotUse::Callee => continue,
            };
            r.uses.extend(
                near(lo, 0)
                    .filter(|&(&o, &len)| {
                        o.saturating_add(len) > lo && covered.get(&o).is_none_or(|t| t > before)
                    })
                    .map(|(&o, _)| o),
            );
        }
    }
}

/// Settles a backward dataflow over blocks from a worklist.
///
/// The blocks are taken in the order a plain sweep takes them, the last
/// laid out first, pass after pass, but only those due: every block in the
/// first pass, then a block whose successor changed. The first pass needs
/// no worklist. Each block already sees changes in higher successors.
/// Only an edge to a changed block at or below its source leaves work
/// for another pass, so only then are predecessor lists built.
///
/// The next block taken from the due set is the highest below the last
/// taken or, when there is none, the highest, which starts the next pass. A block
/// made due by itself or by a lower block waits for that pass, as in the
/// sweep. Every visit is then one the plain sweep makes too, on the same
/// states, and a skipped visit is one that would have changed nothing, so
/// no input costs more visits than the plain sweep. A block is due again
/// only after a successor's state rose, so it is visited once, and then
/// at most once per rise of a successor's state.
///
/// The order of the visits cannot change the answer when `visit` is
/// monotone (a larger state at a successor never gives a smaller one at
/// the block) over states of finite height, and every block starts at or
/// below the least fixpoint: each visit then stays at or below it, every
/// change is met again until none is left, and the least fixpoint is
/// unique. A raised cancel flag ([`crate::cancel::Cancel`]) stops it
/// before the next block.
///
/// # Arguments
///
/// * `succs` - Successor block indices, one list per block.
/// * `visit` - Recomputes a block's entry state from its successors', given
///   the block and those successors, and tells whether it changed.
///
/// # Returns
///
/// `Some` once no block changes, `None` when the request was cancelled
/// first and the states are short of the fixpoint.
pub(super) fn settle_backward(
    succs: &[Vec<usize>],
    mut visit: impl FnMut(usize, &[usize]) -> bool,
) -> Option<()> {
    let mut check = |b: usize| (!crate::cancel::Cancel::raised()).then(|| visit(b, &succs[b]));
    let mut changed = vec![false; succs.len()];
    for (b, rose) in changed.iter_mut().enumerate().rev() {
        *rose = check(b)?;
    }
    let mut due: BTreeSet<usize> = (0..succs.len())
        .filter(|&b| succs[b].iter().any(|&s| s <= b && changed[s]))
        .collect();
    drop(changed);
    if due.is_empty() {
        return Some(());
    }
    let preds = crate::analysis::predecessors(succs);
    let mut below = usize::MAX;
    while let Some(&b) = due.range(..below).next_back().or_else(|| due.last()) {
        due.remove(&b);
        below = b;
        if check(b)? {
            due.extend(preds[b].iter().copied());
        }
    }
    Some(())
}

/// The facts the lifter needs about block `b` before it runs it: who reads
/// its flags, what it may assume, what follows a block-ending call, and
/// where it stands in the prologue.
///
/// # Arguments
///
/// * `ctx` - Per-function state (flag readers, the frame, the rebases).
/// * `code` - Decoded instructions per block.
/// * `succs` - Successor block indices per block.
/// * `live` - The registers read after each instruction, and the slots
///   after each block.
/// * `assumes` - Per block, the equality fact it may read under.
/// * `b` - The block.
pub(super) fn block_facts<'n, L: Lifter>(
    ctx: &Ctx<'_>,
    code: &[Vec<L::Insn>],
    succs: &[Vec<usize>],
    live: &'n Live,
    assumes: &[Option<Fact>],
    b: usize,
) -> BlockFacts<'n> {
    BlockFacts {
        need: Some(&live.need[b]),
        past_calls: live.past_calls.as_ref().map(|slots| (slots, b)),
        flags_out: succs[b].iter().any(|&s| ctx.flag_readers[s]),
        assume: assumes.get(b).copied().flatten(),
        after: succs[b].first().and_then(|&s| L::after(code, s)),
        entry: L::prologue_block(ctx, code, b),
        unregistered: ctx.seh_frame && b == ctx.entry_block,
        rebase_flags: ctx.rebase_flags.get(b).copied().flatten(),
    }
}

/// Lists the values a block must write out at its end.
///
/// These are the entries of its OUT environment that some successor does
/// not carry (the meet lost them) and still reads. Successors not yet
/// processed by the dataflow are optimistic (they agree).
///
/// # Arguments
///
/// * `out` - The block's OUT environment.
/// * `succs` - Its successor block indices.
/// * `ins` - IN environments per block.
/// * `live` - Liveness oracle.
/// * `processed` - Which blocks the dataflow has run at least once.
/// * `current` - Overrides one successor's IN with the meet being computed.
///
/// # Returns
///
/// The variables, ascending.
pub(super) fn phi_keys(
    out: &Env,
    succs: &[usize],
    ins: &[Env],
    live: &Live,
    processed: &[bool],
    current: Option<(usize, &Env)>,
) -> Vec<Key> {
    let mut phis: Vec<Key> = Vec::new();
    for &s in succs {
        let succ_in = match current {
            Some((b, m)) if b == s => m,
            _ if processed[s] => &ins[s],
            _ => continue,
        };
        let lost = out.vals.apart(&succ_in.vals).map(|(k, _)| *k);
        phis.extend(lost.filter(|&k| live.is_live(s, k)));
    }
    phis.sort();
    phis.dedup();
    phis
}

/// Returns what a block leaves over the edge to a join, with the variables
/// it assigns at its end.
///
/// Those are the phis ([`phi_keys`]) and, before each, the values that read
/// it. A register no successor reads is forgotten there instead of written,
/// so its text variable keeps the object it had, and nothing that reads it
/// is written on its account.
///
/// # Arguments
///
/// * `out` - The block's OUT environment.
/// * `succs` - Its successor block indices.
/// * `ins` - IN environments per block.
/// * `live` - Liveness oracle.
/// * `processed` - Which blocks the dataflow has run at least once.
/// * `current` - The join and its IN, once nothing more is dropped from it.
fn edge<'e>(
    out: &'e Env,
    succs: &[usize],
    ins: &[Env],
    live: &Live,
    processed: &[bool],
    current: (usize, &Env),
) -> Edge<'e> {
    let phis = phi_keys(out, succs, ins, live, processed, Some(current));
    let mut assigned: BTreeSet<Key> = phis.iter().copied().collect();
    close_readers(out, &phis, |k| {
        (!lift::is_register(k) || succs.iter().any(|&s| live.is_live(s, k))) && assigned.insert(k)
    });
    let written = |k: Key| Some((k, out.vals.get(&k)?));
    Edge {
        out,
        assigned: assigned.into_iter().filter_map(written).collect(),
    }
}

/// Returns what each predecessor of a join leaves over its edge ([`edge`]).
///
/// # Arguments
///
/// * `preds` - The predecessors that have run.
/// * `outs` - OUT environments per block.
/// * `succs` - Successor block indices per block.
/// * `ins` - IN environments per block.
/// * `live` - Liveness oracle.
/// * `processed` - Which blocks the dataflow has run at least once.
/// * `current` - The join and its IN, once nothing more is dropped from it.
fn exits<'e>(
    preds: &[usize],
    outs: &'e [Env],
    succs: &[Vec<usize>],
    ins: &[Env],
    live: &Live,
    processed: &[bool],
    current: (usize, &Env),
) -> Vec<Edge<'e>> {
    preds
        .iter()
        .map(|&p| edge(&outs[p], &succs[p], ins, live, processed, current))
        .collect()
}

/// Forgets variable `k` in an environment, including flags that read it.
///
/// # Arguments
///
/// * `env` - The environment.
/// * `k` - The variable.
pub(super) fn drop_key(env: &mut Env, k: Key) {
    env.vals.remove(&k);
    if let Key::Slot(o) = k {
        env.slot_bits.remove(&o);
    }
    if env.flags.mentions(k) {
        env.flags = Flags::Unknown;
    }
}

/// Forgets every variable whose value `gone` picks ([`drop_key`]).
///
/// # Arguments
///
/// * `env` - The environment.
/// * `gone` - Tells whether a variable holding a value is forgotten.
fn drop_values(env: &mut Env, gone: impl Fn(Key, &Expr) -> bool) {
    let keys: Vec<Key> = env
        .vals
        .iter()
        .filter(|&(&k, v)| gone(k, v))
        .map(|(&k, _)| k)
        .collect();
    for k in keys {
        drop_key(env, k);
    }
}

/// Forgets from a block's IN what one predecessor assigns at its end.
///
/// A variable the predecessor writes out as a phi holds its own text value
/// in the block from then on, unless the value written is a stable constant
/// the block carries as well. Flags that read it hold its text value before
/// that write, constant or not, so they are unknown in the block. The
/// predecessor writes out before such a variable every value of its own
/// that reads it, and before those every value that reads one of them;
/// every value of the block that reads any variable written out is unknown
/// too, and so is every value that reads one of those.
///
/// PERF: the readers of each environment are found by [`close_readers`],
/// which indexes it once when more than one variable is asked about, so a
/// ladder whose joins forget hundreds costs their readers, not a scan per
/// variable. Both closures are least fixpoints, the same whatever order
/// the worklist takes, and the block's values are dropped once the second
/// is known: [`drop_key`] forgets one variable, the same in any order. The
/// constants the block carries are told by the runs of [`Env::vals`] it
/// shares with the predecessor, not by a lookup of each.
///
/// # Arguments
///
/// * `m` - The block's IN as met so far.
/// * `out` - The predecessor's OUT environment.
/// * `phis` - The variables the predecessor writes out ([`phi_keys`]), each
///   with a value in `out`, ascending.
///
/// # Returns
///
/// Every variable the predecessor assigns at its end, ascending: the phis
/// and the values of its own it writes out before them.
fn forget_assigned(m: &mut Env, out: &Env, phis: Vec<Key>) -> Vec<Key> {
    if phis.is_empty() {
        return phis;
    }
    if phis.iter().any(|&k| m.flags.mentions(k)) {
        m.flags = Flags::Unknown;
    }
    let unstable = out.vals.iter().filter(|(_, v)| v.any_var(&|_| true));
    let changed: Vec<Key> = unstable
        .chain(out.vals.apart(&m.vals))
        .map(|(k, _)| *k)
        .filter(|k| phis.binary_search(k).is_ok())
        .collect();
    for k in changed {
        drop_key(m, k);
    }
    let assigned = with_readers(out, phis);
    let mut gone: BTreeSet<Key> = BTreeSet::new();
    close_readers(m, &assigned, |x| gone.insert(x));
    for x in gone {
        drop_key(m, x);
    }
    assigned
}

/// Folds `v = X;` directly followed by `return v;` into `return X;` when
/// `v` is a register, temporary, local or parameter (a global keeps its
/// store).
///
/// # Arguments
///
/// * `lines` - The body lines, edited in place.
///
/// # Returns
///
/// Whether anything changed.
pub(super) fn merge_return_assignments(lines: &mut Vec<String>) -> bool {
    let before = lines.len();
    lines.dedup_by(|next, prev| {
        let (pad, rest) = prev.split_at(indent_of(prev));
        let Some((v, x)) = rest.strip_suffix(';').and_then(|r| r.split_once(" = ")) else {
            return false;
        };
        if !is_plain_var(v)
            || next
                .strip_prefix(pad)
                .and_then(|r| r.strip_prefix("return "))
                .and_then(|r| r.strip_suffix(';'))
                != Some(v)
        {
            return false;
        }
        *prev = format!("{pad}return {x};");
        true
    });
    lines.len() < before
}

/// Returns the class a declared parameter type points or refers to.
///
/// `Foo *`, `const Foo &` and `Foo &` give `Foo`; a value type or a pointer
/// to a pointer gives `None`.
///
/// # Arguments
///
/// * `ty` - The declared type text.
pub(in crate::analysis) fn pointee_class(ty: &str) -> Option<&str> {
    let core = ty
        .strip_suffix('*')
        .or_else(|| ty.strip_suffix('&'))?
        .trim_end();
    let core = core.strip_prefix("const ").unwrap_or(core).trim();
    if core.is_empty() || core.ends_with('*') || core.ends_with('&') {
        return None;
    }
    Some(core)
}

/// Tells whether a block reads a flag before writing it.
///
/// Such a block depends on flags a predecessor left (`cmp; jae A; ... A: jne B`);
/// a shift or rotate by `cl` writes none for sure ([`lift::flags_always_written`]).
///
/// # Arguments
///
/// * `instrs` - The block's instructions.
pub(super) fn reads_inherited_flags(instrs: &[Instruction]) -> bool {
    let mut written = 0u32;
    for i in instrs {
        if i.rflags_read() & !written != 0 {
            return true;
        }
        written |= lift::flags_always_written(i);
    }
    false
}

/// Finds the condition code the first flag reader of a block tests.
///
/// # Arguments
///
/// * `instrs` - The block.
///
/// # Returns
///
/// The code of the first `jcc`, `setcc` or `cmovcc` that reads flags the
/// block inherited, the carry (`b`) for `adc`/`sbb`/`rcl`/`rcr`, or `None`
/// when the block does not read them or reads them in another way (`lahf`).
pub(super) fn join_reader_cc(instrs: &[Instruction]) -> Option<Cc> {
    let mut written = 0u32;
    for i in instrs {
        if i.rflags_read() & !written != 0 {
            let cc = match i.mnemonic() {
                Mnemonic::Adc | Mnemonic::Sbb | Mnemonic::Rcl | Mnemonic::Rcr => {
                    Cc(ConditionCode::b)
                }
                _ => Cc(i.condition_code()),
            };
            return (cc.0 != ConditionCode::None).then_some(cc);
        }
        written |= lift::flags_always_written(i);
    }
    None
}

/// Decides how a join's predecessors can make their flags agree.
///
/// Every predecessor must leave `cmp`/`test` flags from a comparison of the
/// same mnemonic and width whose immediate operands agree, with no memory
/// operand. When all of them name the same registers the answer is
/// [`Rebase::Registers`]. Otherwise each must compare one register, and one
/// register must hold, on every edge, the value that edge compared (the
/// compared register itself, or an alias of it such as the `r15d` in
/// `mov r15d, r13d`): that is [`Rebase::Alias`], the lowest such register.
/// [`Rebase::Truth`] is the caller's fallback when neither applies.
///
/// # Arguments
///
/// * `preds` - The processed predecessors.
/// * `outs` - Their out states.
/// * `recorded` - Their block records, for the comparison instructions.
/// * `bitness` - Register width for canonicalization.
///
/// # Returns
///
/// The agreed form, or `None` when the edges cannot be reconciled.
pub(super) fn join_rebase(
    preds: &[usize],
    outs: &[Env],
    recorded: &[SlotRec],
    bitness: u32,
) -> Option<Rebase> {
    let mut common: Option<BTreeSet<Key>> = None;
    let mut shape: Option<(Mnemonic, Vec<Option<u64>>)> = None;
    let mut width = None;
    let mut reg_lists: Vec<Vec<Register>> = Vec::new();
    for &p in preds {
        let src = recorded[p].flag_src?;
        let out = &outs[p];
        let bits = match &out.flags {
            Flags::Cmp(_, _, b) | Flags::Test(_, _, b) => *b,
            _ => return None,
        };
        if *width.get_or_insert(bits) != bits {
            return None;
        }
        let mut regs: Vec<Register> = Vec::new();
        let mut imms: Vec<Option<u64>> = Vec::new();
        for i in 0..src.op_count() {
            match src.op_kind(i) {
                OpKind::Register => regs.push(lift::canon(src.op_register(i), bitness)),
                OpKind::Memory => return None,
                _ => imms.push(Some(src.try_immediate(i).ok()?)),
            }
        }
        let this_shape = (src.mnemonic(), imms);
        if *shape.get_or_insert_with(|| this_shape.clone()) != this_shape {
            return None;
        }
        let &reg = regs.first()?;
        let single = regs.iter().all(|r| *r == reg);
        reg_lists.push(regs);
        let value = out.get(Key::Reg(reg));
        let mut cands: BTreeSet<Key> = if single {
            out.vals
                .iter()
                .filter(|(k, v)| matches!(k, Key::Reg(_)) && **v == value)
                .map(|(k, _)| *k)
                .collect()
        } else {
            BTreeSet::new()
        };
        if single && value == Expr::Var(Key::Reg(reg)) {
            cands.insert(Key::Reg(reg));
        }
        common = Some(match common {
            None => cands,
            Some(c) => c.intersection(&cands).copied().collect(),
        });
    }
    if reg_lists.iter().all(|l| Some(l) == reg_lists.first()) {
        return Some(Rebase::Registers);
    }
    common?.iter().next().copied().map(Rebase::Alias)
}

/// Decides how the predecessors of a join that reads their flags make them
/// agree: in place of what each compared ([`join_rebase`]), else in a fresh
/// temporary under the join's condition.
///
/// # Arguments
///
/// * `ctx` - Per-function state, whose count a new temporary is taken from.
/// * `active` - The predecessors that ran.
/// * `outs` - OUT environments per block.
/// * `recorded` - Each block's record.
/// * `join` - The join's instructions.
///
/// # Returns
///
/// The way, or `None` when the join's condition is not known.
fn agree_on_flags<L: Lifter>(
    ctx: &mut Ctx<'_>,
    active: &[usize],
    outs: &[Env],
    recorded: &[SlotRec],
    join: &[L::Insn],
) -> Option<Rebase> {
    let shared = (active.len() > 1)
        .then(|| join_rebase(active, outs, recorded, ctx.bitness))
        .flatten();
    shared.or_else(|| {
        let cc = L::join_reader_cc(join)?;
        ctx.tmp_count += 1;
        Some(Rebase::Truth(cc, ctx.tmp_count))
    })
}

/// Returns, per block, whether it reads flags it did not set itself
/// ([`Ctx::flag_readers`]).
///
/// # Arguments
///
/// * `code` - Per block, its decoded instructions.
pub(super) fn flag_readers<L: Lifter>(code: &[Vec<L::Insn>]) -> Arc<Vec<bool>> {
    Arc::new(code.iter().map(|b| L::reads_inherited_flags(b)).collect())
}

/// Decides how flags that read a block's own temporaries reach the
/// successor that reads them, and records it for the block's next lift.
///
/// One value goes to a temporary, the one another predecessor of a reader
/// already holds its flags in, so that the flags agree at the join. The
/// operands of a comparison are evaluated under the reader's condition.
///
/// # Arguments
///
/// * `ctx` - Per-function state, whose count a new temporary is taken from.
/// * `code` - Decoded instructions per block.
/// * `succs` - Successor block indices per block.
/// * `preds` - Predecessor block indices per block.
/// * `b` - The block.
/// * `why` - What the flags are, when they do not cross as they are.
///
/// # Returns
///
/// Whether the block is to be lifted again: not when its flags cross, when
/// their way is already decided, nor for operands whose reader's condition is
/// not known.
fn carry_flags<L: Lifter>(
    ctx: &mut Ctx<'_>,
    code: &[Vec<L::Insn>],
    succs: &[Vec<usize>],
    preds: &[Vec<usize>],
    b: usize,
    why: Option<lift::LocalFlags>,
) -> bool {
    let Some(why) = why.filter(|_| ctx.rebase_flags[b].is_none()) else {
        return false;
    };
    let mut readers = succs[b].iter().filter(|&&s| ctx.flag_readers[s]);
    let how = match why {
        lift::LocalFlags::Value => {
            let shared = readers
                .flat_map(|&s| &preds[s])
                .find_map(|&p| ctx.rebase_flags[p].filter(|how| matches!(how, Rebase::Held(_))));
            shared.unwrap_or(Rebase::Held(ctx.tmp_count + 1))
        }
        lift::LocalFlags::Operands => {
            let Some(cc) = readers.next().and_then(|&s| L::join_reader_cc(&code[s])) else {
                return false;
            };
            Rebase::Truth(cc, ctx.tmp_count + 1)
        }
    };
    if let Rebase::Held(id) | Rebase::Truth(_, id) = how {
        ctx.tmp_count = ctx.tmp_count.max(id);
    }
    Arc::make_mut(&mut ctx.rebase_flags)[b] = Some(how);
    true
}

/// Passes [`dataflow`] runs as plain Kleene iteration before it widens:
/// far above the five a function's p99 needs, so a converging function's
/// facts are exactly those of the fixpoint it reaches.
const WIDEN_AFTER: usize = MAX_PASSES / 4;

#[cfg(test)]
thread_local! {
    /// How many times [`dataflow`] stopped at the pass budget on this
    /// thread instead of converging: a test's evidence that it converged.
    static CAPPED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Runs the forward dataflow to a fixpoint.
///
/// Blocks are visited in address order from the entry block on, wrapping
/// round to the blocks below it, optimistically about predecessors not yet
/// processed (so loop-invariant values survive the first pass over a back
/// edge). The entry block alone starts from the entry state; a block below
/// it (a tail the entry jumps back to) is reached through its
/// predecessors like any other. `IN[b]` is the meet over processed predecessor OUTs, made
/// consistent with phi placement: a variable a predecessor
/// assigns at its end is unknown in `b` (it holds its own text value from then on) unless
/// the assigned value is a stable constant `b` carries as well, so a value
/// written out once is never written again when a later call clobbers what
/// it was copied from. The predecessor writes out before such a variable every
/// value of its own that reads it, and before those every value that reads one
/// of them; every value of `b` that reads any variable written out is unknown
/// too, and so is every value that reads one of those (`ecx = *eax` pending while
/// the `eax` it reads is written out for reading a slot written out; `edx = a2`
/// pending while `a2 = ebx` is written out for `ebx`). A block reruns only when its IN, the
/// equality fact it reads under or the escape floor it last ran under changed; a floor change restarts the
/// pass budget, and a block whose lift never asked for it counts as run again
/// without a lift ([`Ran::repeats`]). `ran` holds what each block last ran
/// under: `None` before it has run and once a flag rebase a join asks of it
/// lands.
///
/// A block whose own flags need a rebase to leave it ([`carry_flags`]) is
/// lifted under it at once: a pass later, a chain of blocks that each read
/// the flags of the one before would need as many passes as it has blocks.
///
/// The transfer is not monotone: phi placement compares a predecessor's
/// OUT with the IN it feeds, so a value a back edge disagrees with can
/// drop out of an IN, which places a phi, which changes the back edge's
/// OUT, which readmits the value, forever (`ecx = ecx - 1` before a `dec
/// ecx` loop is agreed on and refuted on alternate passes). Past
/// [`WIDEN_AFTER`] passes each new IN is therefore met with the one before
/// it (a widening on the flat lattice of each variable): a variable an IN
/// lost or changed stays unknown there, and so does what it points at,
/// every IN only loses facts, the iteration ends, and each fact kept is one
/// every incoming edge re-establishes, never the leftover of an oscillation
/// the pass budget cut short. A function that converges sooner is not touched.
/// A raised cancel flag ([`crate::cancel::Cancel`]) ends the iteration at
/// the next pass; the decompile then answers that it stopped.
///
/// PERF: `IN[b]` reads only its predecessors (their OUT, record, flag
/// rebase and whether they ran) and the IN of their other successors
/// (the phi placement), so every change to one of those is stamped with
/// a clock, and a join none of whose inputs changed since it was last
/// met keeps the IN it has instead of being met again: on a function of
/// a thousand blocks, the passes after the first meet a few joins each.
///
/// # Arguments
///
/// * `ctx` - Per-function state (the escape floor is updated as a side effect).
/// * `code` - Decoded instructions per block.
/// * `succs` - Successor block indices per block.
/// * `preds` - Predecessor block indices per block.
/// * `live` - Liveness oracle for phi placement.
/// * `edges` - Per block, what the equality branch into it establishes
///   ([`block_assumptions`]).
/// * `earlier` - The round before this one over the same blocks. A block it
///   last lifted from the state and facts the block is first reached with
///   here keeps that lift ([`Round::take`]).
///
/// # Returns
///
/// What the round found per block, and what only a next round reads of its
/// lifts. A block's fact is its edge's where this round's branch gives it
/// too ([`held_fact`]), and none where its predecessor assigns the compared
/// variable at its end: the branch read the value the variable held before,
/// and says nothing of the one it holds in the block.
pub(super) fn dataflow<L: Lifter>(
    ctx: &mut Ctx<'_>,
    code: &[Vec<L::Insn>],
    succs: &[Vec<usize>],
    preds: &[Vec<usize>],
    live: &Live,
    edges: &[Option<Fact>],
    earlier: Option<(Round, Lifts)>,
) -> (Round, Lifts) {
    let n = code.len();
    let mut earlier = earlier.filter(|_| Round::holds(ctx));
    let mut ins: Vec<Env> = vec![Env::unknown(); n];
    let mut outs: Vec<Env> = vec![Env::unknown(); n];
    let mut processed = vec![false; n];
    let mut recorded: Vec<SlotRec> = vec![SlotRec::default(); n];
    let mut ran: Vec<Option<Ran>> = vec![None; n];
    let mut assumes = vec![None; n];
    let mut passes = 0usize;
    let mut escapes_seen = ctx.escape_floor;
    let mut clock = 0u64;
    let mut stamp: Vec<u64> = vec![0; n];
    let mut met: Vec<Option<u64>> = vec![None; n];
    loop {
        passes += 1;
        if passes > MAX_PASSES || crate::cancel::Cancel::raised() {
            #[cfg(test)]
            CAPPED.with(|c| c.set(c.get() + 1));
            break;
        }
        let mut changed = false;
        let entry = ctx.entry_block;
        for b in (entry..n).chain(0..entry) {
            let last = (passes > WIDEN_AFTER).then_some(&ins[b]);
            let root = eh_env(ctx, b, &outs, &processed, &recorded, last);
            let joined = b != entry && root.is_none();
            let unchanged = joined
                && met[b].is_some_and(|t| {
                    preds[b].iter().all(|&p| {
                        stamp[p] <= t && succs[p].iter().all(|&s| s == b || stamp[s] <= t)
                    })
                });
            let in_changed = if unchanged {
                false
            } else {
                let mut m: Option<Env> = (b == entry).then(|| L::entry_env(&*ctx)).or(root);
                let active: Vec<usize> =
                    preds[b].iter().copied().filter(|&p| processed[p]).collect();
                for &p in &active {
                    m = Some(match m {
                        None => outs[p].clone(),
                        Some(cur) => cur.meet(&outs[p]),
                    });
                }
                let Some(mut m) = m else { continue };
                drop_values(&mut m, |_, v| v.any_var(&block_tmp));
                let last = (met[b].is_some() && passes > WIDEN_AFTER).then_some(&ins[b]);
                if let Some(last) = last {
                    drop_values(&mut m, |k, v| last.vals.get(&k) != Some(v));
                }
                met[b] = Some(clock);
                let mut held = held_fact::<L>(ctx, code, preds, &recorded, edges, b);
                for &p in &active {
                    let phis = phi_keys(&outs[p], &succs[p], &ins, live, &processed, Some((b, &m)));
                    let assigned = forget_assigned(&mut m, &outs[p], phis);
                    held = held.filter(|(k, ..)| assigned.binary_search(k).is_err());
                }
                let left = |m: &Env| exits(&active, &outs, succs, &ins, live, &processed, (b, m));
                if joined && active.iter().any(|&p| outs[p].knows_object(ctx)) {
                    m.join_objects(ctx, &left(&m), last);
                }
                let moved = active.iter().any(|&p| outs[p].moves_pointer(&m));
                let paths = moved.then(|| left(&m));
                m.join_pointers(paths.as_deref(), last);
                if m.flags == Flags::Unknown
                    && ctx.flag_readers[b]
                    && !active.is_empty()
                    && active
                        .iter()
                        .any(|&p| matches!(ctx.rebase_flags[p], None | Some(Rebase::Held(_))))
                    && active.iter().all(|&p| outs[p].flags != Flags::Unknown)
                {
                    let how = agree_on_flags::<L>(ctx, &active, &outs, &recorded, &code[b]);
                    if let Some(how) = how {
                        for &p in &active {
                            Arc::make_mut(&mut ctx.rebase_flags)[p] = Some(how);
                            ran[p] = None;
                            clock += 1;
                            stamp[p] = clock;
                        }
                        changed = true;
                    }
                }
                let differs = ins[b].settle(m) || assumes[b] != held;
                if differs {
                    assumes[b] = held;
                    changed = true;
                    clock += 1;
                    stamp[b] = clock;
                }
                differs
            };
            if !processed[b] {
                processed[b] = true;
                clock += 1;
                stamp[b] = clock;
            }
            let now = Ran::now(ctx, &ins[b]);
            let last = ran[b].filter(|_| !in_changed);
            if last.is_some_and(|last| last.floor == now.floor) {
                continue;
            }
            let start = Start::<L> {
                code,
                succs,
                preds,
                live,
                assumes: &assumes,
                b,
                at_entry: &ins[b],
                now,
            };
            if let Some(last) = last.filter(|last| last.repeats(ctx, &now)) {
                start.check(ctx, &last, &recorded[b], &outs[b]);
                ran[b] = Some(last.under(now.floor));
            } else {
                let lifted = start.run(ctx, earlier.as_mut());
                (ran[b], recorded[b]) = (Some(lifted.ran), lifted.record);
                changed |= outs[b].settle(lifted.out);
            }
            clock += 1;
            stamp[b] = clock;
        }
        if ctx.escape_floor != escapes_seen {
            escapes_seen = ctx.escape_floor;
            passes = 0;
            changed = true;
        }
        if !changed {
            break;
        }
    }
    let round = Round {
        ins,
        processed,
        recorded,
        assumes,
    };
    (round, Lifts { outs, ran })
}

#[cfg(test)]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
mod tests {
    use std::collections::{BTreeMap, BTreeSet};
    use std::sync::Arc;

    use super::{
        Cc, Env, Expr, Flags, FxHashMap, Key, Lifter, Live, SlotLive, SlotRec, SlotUse, Ty,
        drop_key, forget_assigned, live_out, new_ctx, settle_backward, slots::slot_liveness,
        widen_slots,
    };
    use crate::analysis::decompile::arch::{A32, A64, Rv, X86};
    use crate::analysis::decompile::expr::{CastKind, Cond, IntCast, Op, UnOp};
    use crate::analysis::decompile::fcmp::FPred;
    use crate::analysis::decompile::helper::Helper;
    use crate::analysis::decompile::lift::{self, BLOCK_TMP, Edge, FrameReads, edges};
    use crate::analysis::decompile::verify::Rng;
    use crate::analysis::decompile::verify_testing::{AT, image};
    use crate::analysis::{Analysis, Overlay};
    use crate::isa::x86::ConditionCode;
    use crate::program::Arch;

    mod phis;

    /// The registers needed at each instruction of a function.
    type Rows = Vec<FxHashMap<Key, u8>>;

    /// Returns the full map of the registers needed at each instruction of a
    /// block, each worked out from a copy of the needs after it.
    ///
    /// # Arguments
    ///
    /// * `effects` - What each instruction reads and writes.
    /// * `need` - Each register live at the block's exit, with its lane.
    /// * `own` - Whether an instruction needs what it reads itself.
    fn rows_of(effects: &[lift::Effects], mut need: FxHashMap<Key, u8>, own: bool) -> Rows {
        let mut rows = Rows::new();
        for (reads, writes) in effects.iter().rev() {
            let mut row = need.clone();
            if own {
                lift::add_reads(&mut row, reads);
            }
            rows.push(row);
            lift::transfer(&mut need, reads, writes);
        }
        rows.reverse();
        rows
    }

    /// Returns the needs of the function `words` hold, block after block,
    /// as [`Live`] walks them and as the full rows they stand for.
    ///
    /// # Arguments
    ///
    /// * `arch` - The instruction set.
    /// * `bitness` - Its register width in bits.
    /// * `words` - The code, in order.
    fn needs_of<L: Lifter>(
        arch: Arch,
        bitness: u32,
        words: &[u32],
    ) -> Option<(Vec<lift::Needed>, Rows)> {
        let p = image(arch, words);
        let a = Analysis::compute(&p);
        let f = a.function(AT)?;
        let overlay = Overlay::default();
        let starts = f.blocks.iter().map(|b| b.start).collect();
        let ctx = new_ctx(&p, &a, &overlay, f, bitness, starts, &[]);
        let code = L::decode_blocks(&ctx, f);
        let (succs, _) = edges(f);
        let live = Live::of::<L>(&ctx, &code, &succs)?;
        let effects: Vec<Vec<lift::Effects>> = code.iter().map(|b| L::effects(&ctx, b)).collect();
        let regs = lift::live_from(&effects, &succs)?;
        let (mut walked, mut full) = (Vec::new(), Rows::new());
        for ((effects, succs), need) in effects.iter().zip(&succs).zip(&live.need) {
            let mut walk = need.walk();
            walked.extend((0..effects.len()).filter_map(|idx| walk.at(idx).copied()));
            assert_eq!(walk.at(effects.len()), None);
            full.extend(rows_of(
                effects,
                live_out(succs, &regs),
                arch != Arch::X86_64,
            ));
        }
        Some((walked, full))
    }

    /// The stored changes give the full map of needed registers at every
    /// instruction, on each instruction set.
    ///
    /// Each function loads a value, stores it, tests it and may add to it
    /// before it returns, so registers enter and leave the needs.
    #[test]
    fn stored_needs_equal_the_full_map_at_every_instruction() {
        // ASM: mov eax, [rcx]; mov [rdx], al; test eax, eax; je +5; add rax, rdx; mov [rcx], eax; ret
        let x64 = [0x0288_018b, 0x0574_c085, 0x89d0_0148, 0xcccc_c301];
        // ASM: ldr w9, [x2]; str w9, [x1]; ldr w8, [x0]; str w8, [x1]; cbz x8, +8; add x0, x0, x1; ret
        let a64 = [
            0xb940_0049,
            0xb900_0029,
            0xb940_0008,
            0xb900_0028,
            0xb400_0048,
            0x8b01_0000,
            0xd65f_03c0,
        ];
        // ASM: ldr r3, [r0]; str r3, [r1]; cmp r3, #0; addne r0, r0, r1; bx lr
        let a32 = [
            0xe590_3000,
            0xe581_3000,
            0xe353_0000,
            0x1080_0001,
            0xe12f_ff1e,
        ];
        // ASM: ld a5, 0(a0); sd a5, 0(a1); add a0, a0, a1; ret
        let rv = [0x0005_3783, 0x00f5_b023, 0x00b5_0533, 0x0000_8067];
        for (arch, needs) in [
            (Arch::X86_64, needs_of::<X86>(Arch::X86_64, 64, &x64)),
            (Arch::Arm64, needs_of::<A64>(Arch::Arm64, 64, &a64)),
            (Arch::Arm, needs_of::<A32>(Arch::Arm, 32, &a32)),
            (Arch::RiscV64, needs_of::<Rv>(Arch::RiscV64, 64, &rv)),
        ] {
            let (walked, full) = needs.expect("the entry is a function");
            assert!(full.windows(2).any(|w| w[0] != w[1]), "{arch:?}: {full:?}");
            assert_eq!(walked.len(), full.len(), "{arch:?}");
            for (n, (now, row)) in walked.iter().zip(&full).enumerate() {
                assert!(now.holds(row), "{arch:?} instruction {n}: {row:?}");
            }
        }
    }

    impl SlotLive {
        /// Returns the slots live at each block's entry as sets.
        ///
        /// # Arguments
        ///
        /// * `blocks` - How many blocks the rows hold.
        fn sets(&self, blocks: usize) -> Vec<BTreeSet<i64>> {
            (0..blocks)
                .map(|b| {
                    self.universe
                        .iter()
                        .copied()
                        .filter(|&o| self.contains(b, o))
                        .collect()
                })
                .collect()
        }
    }

    /// Computes slot liveness the plain way, sets merged block by block
    /// until nothing changes: what [`slot_liveness`] must agree with.
    ///
    /// # Arguments
    ///
    /// * `recorded` - Per-block slot accesses, widened.
    /// * `succs` - Successor block indices per block.
    /// * `as_read` - What a read counts as, `None` for one that does not.
    fn reference(
        recorded: &[SlotRec],
        succs: &[Vec<usize>],
        as_read: &dyn Fn(&SlotUse) -> Option<SlotUse>,
    ) -> Vec<BTreeSet<i64>> {
        let universe: BTreeSet<i64> = recorded
            .iter()
            .flat_map(|r| r.uses.iter().chain(&r.defs).copied())
            .collect();
        let uses: Vec<BTreeSet<i64>> = recorded
            .iter()
            .map(|r| {
                let mut u = r.uses.clone();
                for (cu, n) in r.frame_reads.reads() {
                    let Some(cu) = as_read(cu) else {
                        continue;
                    };
                    let before: BTreeSet<i64> = r
                        .frame_reads
                        .covered()
                        .iter()
                        .filter(|&(_, t)| t <= n)
                        .map(|(&o, _)| o)
                        .collect();
                    let seen: Vec<i64> = match cu {
                        SlotUse::All(_) | SlotUse::Callee => universe.iter().copied().collect(),
                        SlotUse::Escaped(lo) => universe.range(lo..).copied().collect(),
                        SlotUse::Window(lo, hi) => universe.range(lo..hi).copied().collect(),
                    };
                    u.extend(seen.into_iter().filter(|o| !before.contains(o)));
                }
                u
            })
            .collect();
        let mut live = uses.clone();
        loop {
            let mut changed = false;
            for b in (0..recorded.len()).rev() {
                let out: BTreeSet<i64> = succs[b].iter().flat_map(|&s| live[s].clone()).collect();
                let mut inn = uses[b].clone();
                inn.extend(out.difference(&recorded[b].defs).copied());
                if inn != live[b] {
                    live[b] = inn;
                    changed = true;
                }
            }
            if !changed {
                return live;
            }
        }
    }

    /// Checks the liveness of every reader against the plain one, each found
    /// alone over the reads narrowed for it, and returns it.
    ///
    /// # Arguments
    ///
    /// * `recorded` - Per-block slot accesses, widened.
    /// * `succs` - Successor block indices per block.
    /// * `floor` - The lowest slot whose address escaped.
    fn agrees(
        recorded: &[SlotRec],
        succs: &[Vec<usize>],
        floor: Option<i64>,
    ) -> [Arc<SlotLive>; 3] {
        let handed = |seen: &SlotUse| match seen {
            SlotUse::Callee => floor.map(SlotUse::Escaped),
            SlotUse::All(_) | SlotUse::Escaped(_) | SlotUse::Window(..) => Some(seen.clone()),
        };
        let own = |seen: &SlotUse| match *seen {
            SlotUse::Escaped(_) | SlotUse::Callee => None,
            SlotUse::All(start) if start > i64::MIN => Some(SlotUse::Window(start, i64::MAX)),
            SlotUse::All(_) | SlotUse::Window(..) => Some(seen.clone()),
        };
        let found = slot_liveness(recorded, succs, floor).unwrap();
        assert_eq!(
            found.each_ref().map(|live| live.sets(recorded.len())),
            [
                reference(recorded, succs, &|seen| Some(seen.clone())),
                reference(recorded, succs, &handed),
                reference(recorded, succs, &own),
            ]
        );
        found
    }

    /// Returns reads that each see a window after a one-byte store to each
    /// slot of `covered`, which they then cover whole, as [`widen_slots`]
    /// leaves them.
    ///
    /// # Arguments
    ///
    /// * `reads` - What each read sees.
    /// * `covered` - The slots the stores cover whole.
    fn frame(reads: &[SlotUse], covered: &[i64]) -> FrameReads {
        let mut frame = FrameReads::default();
        for &o in covered {
            frame.push_store(o, 1);
        }
        for seen in reads {
            frame.push_read(seen.clone());
        }
        frame.cover(&covered.iter().map(|&o| (o, 1)).collect(), 1);
        frame
    }

    /// The bit-vector liveness agrees with the plain one over loops, calls
    /// reading a window or everything, and more slots than one word holds.
    #[test]
    fn slot_liveness_agrees_with_the_plain_fixpoint() {
        let set = |offs: &[i64]| offs.iter().copied().collect::<BTreeSet<i64>>();
        let mut recorded: Vec<SlotRec> = (0..12)
            .map(|b: i64| SlotRec {
                uses: set(&[-8 * b, -8 * b - 4, -600 + b, -1000 - 3 * b]),
                defs: set(&[-8 * (b + 1), -8 * b - 300, -600 + 2 * b]),
                ..SlotRec::default()
            })
            .collect();
        recorded[2].frame_reads = frame(&[SlotUse::Window(-40, -8)], &[-16]);
        recorded[5].frame_reads = frame(&[SlotUse::All(-200)], &[-48, -340]);
        recorded[8].frame_reads = frame(&[SlotUse::Callee], &[-64]);
        let succs: Vec<Vec<usize>> = (0..12)
            .map(|b| match b {
                3 => vec![4, 1],
                7 => vec![8, 4],
                10 => vec![11, 2],
                11 => vec![],
                _ => vec![b + 1],
            })
            .collect();
        agrees(&recorded, &succs, None);
        agrees(&recorded, &succs, Some(-100));
        let empty = vec![SlotRec::default(); 3];
        let shared = slot_liveness(&empty, &[vec![1], vec![2], vec![0]], None).unwrap();
        for live in &shared {
            assert_eq!(live.sets(3), vec![BTreeSet::new(); 3]);
            assert!(Arc::ptr_eq(live, &shared[0]));
        }
    }

    /// Two readers share one answer exactly where each read counts as the
    /// same for both, and the answer shared is the one each has alone.
    #[test]
    fn readers_share_an_answer_where_every_read_counts_the_same() {
        /// A read of the slots it names.
        const WINDOW: SlotUse = SlotUse::Window(-24, -8);
        /// A read at an index that only steps up.
        const FROM: SlotUse = SlotUse::All(-24);
        /// A read that may see any slot.
        const ANY: SlotUse = SlotUse::All(i64::MIN);
        /// A callee's read through an address it was handed.
        const ESCAPED: SlotUse = SlotUse::Escaped(-24);
        let cases: [(&[SlotUse], Option<i64>, [bool; 3]); 9] = [
            (&[], None, [true, true, true]),
            (&[WINDOW], Some(-24), [true, true, true]),
            (&[WINDOW, ANY], None, [true, true, true]),
            (&[ESCAPED], None, [true, false, false]),
            (&[WINDOW, ESCAPED], Some(-24), [true, false, false]),
            (&[FROM], None, [true, false, false]),
            (&[SlotUse::Callee], None, [false, true, false]),
            (&[WINDOW, SlotUse::Callee], None, [false, true, false]),
            (&[SlotUse::Callee], Some(-24), [false, false, false]),
        ];
        let set = |offs: &[i64]| offs.iter().copied().collect::<BTreeSet<i64>>();
        for (reads, floor, shared) in cases {
            let recorded = [
                SlotRec {
                    defs: set(&[-40, -16]),
                    ..SlotRec::default()
                },
                SlotRec {
                    uses: set(&[-32]),
                    frame_reads: frame(reads, &[-20]),
                    ..SlotRec::default()
                },
                SlotRec {
                    uses: set(&[-20, -8]),
                    ..SlotRec::default()
                },
            ];
            let succs = [vec![1], vec![2, 0], vec![]];
            let [any, handed, own] = agrees(&recorded, &succs, floor);
            let same = [
                Arc::ptr_eq(&any, &handed),
                Arc::ptr_eq(&handed, &own),
                Arc::ptr_eq(&any, &own),
            ];
            assert_eq!(same, shared, "{reads:?} {floor:?}");
        }
    }

    /// Returns block `b`'s bits from its successors': its own, and theirs
    /// less those it ends.
    ///
    /// # Arguments
    ///
    /// * `live` - Each block's bits so far.
    /// * `graph` - Per block, its successors, its own bits and the bits it
    ///   ends.
    /// * `b` - The block.
    fn bits_at(live: &[u64], graph: &[(Vec<usize>, u64, u64)], b: usize) -> u64 {
        let (succs, own, ends) = &graph[b];
        own | (succs.iter().fold(0, |out, &s| out | live[s]) & !ends)
    }

    /// Settles the bits of `graph` through [`settle_backward`], counting
    /// the visits.
    ///
    /// # Arguments
    ///
    /// * `graph` - Per block, its successors, its own bits and the bits it
    ///   ends.
    fn settled(graph: &[(Vec<usize>, u64, u64)]) -> (Vec<u64>, usize) {
        let succs: Vec<Vec<usize>> = graph.iter().map(|(s, ..)| s.clone()).collect();
        let mut live = vec![0u64; graph.len()];
        let mut visits = 0;
        settle_backward(&succs, |b, _| {
            visits += 1;
            let inn = bits_at(&live, graph, b);
            let changed = inn != live[b];
            live[b] = inn;
            changed
        })
        .unwrap();
        (live, visits)
    }

    /// Settles the bits of `graph` the plain way, every block swept from
    /// the last until a sweep changes nothing, counting the visits.
    ///
    /// # Arguments
    ///
    /// * `graph` - Per block, its successors, its own bits and the bits it
    ///   ends.
    fn swept(graph: &[(Vec<usize>, u64, u64)]) -> (Vec<u64>, usize) {
        let mut live = vec![0u64; graph.len()];
        let mut visits = 0;
        loop {
            let mut changed = false;
            for b in (0..graph.len()).rev() {
                visits += 1;
                let inn = bits_at(&live, graph, b);
                changed |= inn != live[b];
                live[b] = inn;
            }
            if !changed {
                return (live, visits);
            }
        }
    }

    /// Only changes on backward edges and self-loops survive the first pass.
    #[test]
    fn settle_backward_revisits_only_blocks_that_missed_a_change() {
        let succs = [vec![2], vec![1], vec![0, 0], vec![2], vec![4, usize::MAX]];
        let mut order = Vec::new();
        settle_backward(&succs, |b, _| {
            order.push(b);
            order.len() <= succs.len() && b < 3
        })
        .unwrap();
        assert_eq!(order, [4, 3, 2, 1, 0, 3, 2, 1]);
    }

    /// The worklist reaches the plain sweep's states in no more visits.
    ///
    /// The graphs are drawn ones and a hub over arms that all jump to the
    /// top of a chain laid out backwards. A backward chain alone costs it
    /// under three visits per block.
    #[test]
    fn settle_backward_visits_no_more_than_the_plain_sweep() {
        let mut draw = Rng(0x9e37_79b9_7f4a_7c15);
        let mut graphs: Vec<Vec<(Vec<usize>, u64, u64)>> = (0..300)
            .map(|_| {
                let n = 1 + draw.below(12);
                (0..n)
                    .map(|_| {
                        let succs = (0..draw.below(3)).map(|_| draw.below(n)).collect();
                        (succs, draw.next() & draw.next(), draw.next() & draw.next())
                    })
                    .collect()
            })
            .collect();
        let chain = |b: usize| (b.checked_sub(1).into_iter().collect(), 1 << (b % 64), 0);
        let mut hub: Vec<(Vec<usize>, u64, u64)> = (0..64).map(chain).collect();
        hub.extend((0..64).map(|_| (vec![63], 0, 0)));
        hub.push(((64..128).collect(), 0, 0));
        graphs.push(hub);
        for graph in &graphs {
            let (live, visits) = settled(graph);
            let (plain, plain_visits) = swept(graph);
            assert_eq!(live, plain);
            assert!(visits <= plain_visits, "{visits} > {plain_visits}");
        }
        let backward: Vec<(Vec<usize>, u64, u64)> = (0..200)
            .map(|b: usize| (b.checked_sub(1).into_iter().collect(), u64::from(b == 0), 0))
            .collect();
        let (live, visits) = settled(&backward);
        assert_eq!(live, swept(&backward).0);
        assert!(visits < 3 * 200, "{visits}");
    }

    /// What one block's frame reads hold.
    struct Held {
        /// For each frame read, the slots the stores before it cover whole.
        covers: Vec<BTreeSet<i64>>,
        /// The slots the reads see that those stores do not cover.
        seen: BTreeSet<i64>,
    }

    /// What each block's frame reads hold, found the plain way, each read
    /// holding every frame byte written before it: what [`widen_slots`]
    /// must agree with.
    ///
    /// # Arguments
    ///
    /// * `recorded` - Per-block slot accesses as the lifter records them.
    fn held_plain(recorded: &[SlotRec]) -> Vec<Held> {
        let width = |bits: u8| i64::from(bits / 8).max(1);
        let mut span: BTreeMap<i64, i64> = BTreeMap::new();
        for r in recorded {
            let read = r.reads.iter().map(|(&o, &bits)| (o, width(bits)));
            for (o, bytes) in read.chain(r.stores.iter().map(|(&o, &n)| (o, n))) {
                span.entry(o)
                    .and_modify(|len| *len = (*len).max(bytes))
                    .or_insert(bytes);
            }
        }
        let mut out = Vec::new();
        for r in recorded {
            let mut covers = Vec::new();
            let mut seen_by_reads = BTreeSet::new();
            for (seen, n) in r.frame_reads.reads() {
                let mut written = BTreeSet::new();
                for &(o, bytes) in r.frame_reads.first_stores(*n) {
                    written.extend(o..o.saturating_add(bytes));
                }
                let whole =
                    |o: i64, len: i64| (o..o.saturating_add(len)).all(|x| written.contains(&x));
                let covered: BTreeSet<i64> = span
                    .iter()
                    .filter(|&(&o, &len)| whole(o, len))
                    .map(|(&o, _)| o)
                    .collect();
                if let SlotUse::Window(lo, _) | SlotUse::All(lo) | SlotUse::Escaped(lo) = *seen {
                    for (&o, &len) in span.range(..lo) {
                        if o.saturating_add(len) > lo && !covered.contains(&o) {
                            seen_by_reads.insert(o);
                        }
                    }
                }
                covers.push(covered);
            }
            out.push(Held {
                covers,
                seen: seen_by_reads,
            });
        }
        out
    }

    /// Draws one block's slot accesses as a dataflow round records them:
    /// reads, a run of stores, and frame reads between the stores.
    ///
    /// # Arguments
    ///
    /// * `draw` - The generator.
    fn drawn_block(draw: &mut Rng) -> SlotRec {
        const OFFSETS: [i64; 20] = [
            i64::MIN + 2,
            -72,
            -64,
            -61,
            -56,
            -52,
            -48,
            -44,
            -40,
            -33,
            -32,
            -24,
            -20,
            -16,
            -9,
            -8,
            -4,
            0,
            i64::MAX - 3,
            i64::MAX,
        ];
        const BITS: [u8; 7] = [0, 8, 16, 32, 64, 128, 255];
        const BYTES: [i64; 7] = [1, 2, 4, 8, 16, 32, 64];
        let mut r = SlotRec::default();
        for _ in 0..draw.below(4) {
            let (o, b) = (draw.pick(&OFFSETS), draw.pick(&BITS));
            let w = r.reads.entry(o).or_default();
            *w = (*w).max(b);
        }
        let stores = draw.below(9);
        for k in 0..=stores {
            while draw.below(3) == 0 {
                let seen = match draw.below(5) {
                    0 => SlotUse::All(draw.pick(&OFFSETS)),
                    1 => SlotUse::All(i64::MIN),
                    2 => SlotUse::Escaped(draw.pick(&OFFSETS)),
                    3 => SlotUse::Callee,
                    _ => {
                        let lo = draw.pick(&OFFSETS);
                        SlotUse::Window(lo, lo.saturating_add(draw.pick(&[4, 16, 40])))
                    }
                };
                r.frame_reads.push_read(seen);
            }
            if k < stores {
                let (o, n) = (draw.pick(&OFFSETS), draw.pick(&BYTES));
                r.frame_reads.push_store(o, n);
                let longest = r.stores.entry(o).or_default();
                *longest = (*longest).max(n);
            }
        }
        r.uses = r.reads.keys().copied().collect();
        r.defs = r.stores.keys().copied().collect();
        r
    }

    /// Only widening builds the slot sets. A read keeps its own offset
    /// even where its end saturates, and a partial store defines no whole
    /// slot at its own offset.
    #[test]
    fn slot_sets_are_built_only_when_widened() {
        let p = crate::program::Program::raw_x64(&[]);
        let out = lift::BlockOut {
            slot_use: BTreeMap::from([(0, 64), (i64::MAX, 8)]),
            slot_def: BTreeMap::from([(0, 2), (4, 4)]),
            ..lift::BlockOut::default()
        };
        let mut recorded = [SlotRec::of(&p, out, super::Escapes::default())];
        assert!(recorded[0].uses.is_empty() && recorded[0].defs.is_empty());
        widen_slots(&mut recorded);
        assert_eq!(recorded[0].uses, BTreeSet::from([0, 4, i64::MAX]));
        assert_eq!(recorded[0].defs, BTreeSet::from([4]));
    }

    /// Widening by stores counted agrees with widening by the bytes read.
    ///
    /// The liveness over it agrees with the plain fixpoint too. The blocks
    /// are drawn: overlapping and partial stores, windows from below a slot,
    /// and offsets at both ends of the range.
    #[test]
    fn widen_slots_agrees_with_the_bytes_each_read_held() {
        let mut draw = Rng(0x9e37_79b9_7f4a_7c15);
        for _ in 0..300 {
            let n = 1 + draw.below(8);
            let mut recorded: Vec<SlotRec> = (0..n).map(|_| drawn_block(&mut draw)).collect();
            let plain = held_plain(&recorded);
            let mut bare = recorded.clone();
            for r in &mut bare {
                r.frame_reads = FrameReads::default();
            }
            widen_slots(&mut bare);
            widen_slots(&mut recorded);
            for ((r, b), held) in recorded.iter().zip(&bare).zip(&plain) {
                assert_eq!(r.defs, b.defs);
                assert_eq!(
                    r.uses,
                    b.uses.union(&held.seen).copied().collect::<BTreeSet<i64>>()
                );
                let counted: Vec<BTreeSet<i64>> = r
                    .frame_reads
                    .reads()
                    .iter()
                    .map(|(_, n)| {
                        r.frame_reads
                            .covered()
                            .iter()
                            .filter(|&(_, t)| t <= n)
                            .map(|(&o, _)| o)
                            .collect()
                    })
                    .collect();
                assert_eq!(counted, held.covers);
            }
            let succs: Vec<Vec<usize>> = (0..n)
                .map(|_| (0..draw.below(3)).map(|_| draw.below(n)).collect())
                .collect();
            let floor = (draw.below(3) > 0).then(|| -8 * i64::try_from(draw.below(10)).unwrap());
            agrees(&recorded, &succs, floor);
        }
    }

    /// Forgets what a predecessor assigns the plain way, every known
    /// value scanned for each variable written out: what
    /// [`forget_assigned`] must agree with.
    ///
    /// # Arguments
    ///
    /// * `m` - The block's IN as met so far.
    /// * `out` - The predecessor's OUT environment.
    /// * `phis` - The variables the predecessor writes out.
    fn forget_assigned_plain(m: &mut Env, out: &Env, phis: Vec<Key>) -> Vec<Key> {
        if phis.iter().any(|&k| m.flags.mentions(k)) {
            m.flags = Flags::Unknown;
        }
        let changed: Vec<Key> = phis
            .iter()
            .copied()
            .filter(|k| {
                let kept = out.vals.get(k).filter(|v| !v.any_var(&|_| true));
                kept.is_none() || m.vals.get(k) != kept
            })
            .collect();
        for k in changed {
            drop_key(m, k);
        }
        let mut marked: BTreeSet<Key> = phis.iter().copied().collect();
        let mut written = phis;
        for at in 0.. {
            let Some(&k) = written.get(at) else {
                break;
            };
            let readers: Vec<Key> = out
                .vals
                .iter()
                .filter(|(x, e)| **x != k && !marked.contains(*x) && e.may_read(k, &out.pointers))
                .map(|(x, _)| *x)
                .collect();
            marked.extend(readers.iter().copied());
            written.extend(readers);
        }
        while let Some(k) = written.pop() {
            let readers: Vec<Key> = m
                .vals
                .iter()
                .filter(|(x, e)| **x != k && e.may_read(k, &m.pointers))
                .map(|(x, _)| *x)
                .collect();
            for x in readers {
                drop_key(m, x);
                written.push(x);
            }
        }
        marked.into_iter().collect()
    }

    /// The variables the drawn environments name: slots, temporaries and
    /// parameters.
    const KEYS: [Key; 12] = [
        Key::Slot(-48),
        Key::Slot(-40),
        Key::Slot(-32),
        Key::Slot(-24),
        Key::Slot(-16),
        Key::Slot(-8),
        Key::Tmp(1),
        Key::Tmp(2),
        Key::Tmp(3),
        Key::Param(0),
        Key::Param(1),
        Key::Slot(8),
    ];

    /// Draws a value of any form that holds variables, or a constant.
    ///
    /// Among them are a slot read whole and a read through a computed frame
    /// address that may or may not reach below its base.
    ///
    /// # Arguments
    ///
    /// * `draw` - The generator.
    /// * `depth` - How many more levels a value may nest.
    fn drawn_value(draw: &mut Rng, depth: u8) -> Expr {
        let base = Box::new(Expr::Sp(draw.pick(&[-48, -32, -24, -8])));
        if depth == 0 {
            return match draw.below(2) {
                0 => Expr::Const(u64::try_from(draw.below(4)).unwrap()),
                _ => Expr::Var(draw.pick(&KEYS)),
            };
        }
        let inner = |draw: &mut Rng| Box::new(drawn_value(draw, depth - 1));
        match draw.below(14) {
            0 => Expr::Const(u64::try_from(draw.below(4)).unwrap()),
            1 => Expr::Var(draw.pick(&KEYS)),
            2 => Expr::Bin(Op::Add, inner(draw), inner(draw)),
            3 => Expr::Deref(base, Ty::U64),
            4 => {
                let index = Expr::Bin(
                    Op::And,
                    Box::new(Expr::Var(draw.pick(&KEYS))),
                    Box::new(Expr::Const(0xff)),
                );
                Expr::Deref(Box::new(Expr::Bin(Op::Add, base, Box::new(index))), Ty::U32)
            }
            5 => {
                let index = Expr::Var(draw.pick(&KEYS));
                Expr::Deref(Box::new(Expr::Bin(Op::Add, base, Box::new(index))), Ty::U32)
            }
            6 => Expr::Un(UnOp::Neg, inner(draw)),
            7 => Expr::Sext(inner(draw), 8),
            8 => Expr::Cast(inner(draw), Ty::U32, CastKind::Int(IntCast::Trunc)),
            9 => Expr::Bitcast(inner(draw), Ty::F64),
            10 => Expr::Call("f".to_owned(), vec![*inner(draw), *inner(draw)]),
            11 => Expr::Helper(Helper::Rotl(32), vec![*inner(draw), *inner(draw)]),
            12 => Expr::Cond(Box::new(drawn_cond(draw, depth - 1))),
            _ => {
                let cond = Box::new(drawn_cond(draw, depth - 1));
                Expr::Ternary(cond, inner(draw), inner(draw))
            }
        }
    }

    /// Draws flags of each shape, their operands drawn values.
    ///
    /// # Arguments
    ///
    /// * `draw` - The generator.
    /// * `depth` - How many more levels the operands may nest.
    fn drawn_flags(draw: &mut Rng, depth: u8) -> Flags {
        let operand = |draw: &mut Rng| drawn_value(draw, depth);
        match draw.below(7) {
            0 => Flags::Cmp(operand(draw), operand(draw), 32),
            1 => Flags::Test(operand(draw), operand(draw), 32),
            2 => Flags::FCmp(FPred::Oeq, operand(draw), operand(draw), 64),
            3 => Flags::Shift(operand(draw), 1, operand(draw)),
            4 => Flags::Carry(operand(draw)),
            5 => Flags::Truth(operand(draw), Cc(ConditionCode::ne)),
            _ => Flags::Unknown,
        }
    }

    /// Draws a condition over drawn flags.
    ///
    /// # Arguments
    ///
    /// * `draw` - The generator.
    /// * `depth` - How many more levels the operands may nest.
    fn drawn_cond(draw: &mut Rng, depth: u8) -> Cond {
        Cond {
            cc: Cc(ConditionCode::e),
            flags: drawn_flags(draw, depth),
        }
    }

    /// Draws an environment of known values, with slot widths and, at
    /// times, flags that read a variable and one that holds a frame address.
    ///
    /// # Arguments
    ///
    /// * `draw` - The generator.
    fn drawn_env(draw: &mut Rng) -> Env {
        let mut env = Env::unknown();
        for _ in 0..draw.below(10) {
            let k = draw.pick(&KEYS);
            env.vals.insert(k, drawn_value(draw, 2));
            if let Key::Slot(o) = k {
                env.slot_bits.insert(o, 64);
            }
        }
        if draw.below(2) == 0 {
            env.flags = drawn_flags(draw, 1);
        }
        if draw.below(2) == 0 {
            let at = env.pointers.of(&Expr::Sp(draw.pick(&[-48, -32, -24, -8])));
            env.pointers.join(draw.pick(&KEYS), at);
        }
        env
    }

    /// Forgetting through the index of readers agrees with the plain scans.
    ///
    /// The environments are drawn: chains of readers, slots read through
    /// computed addresses, constants written out that the block carries too,
    /// and flags that read what is forgotten.
    #[test]
    fn forget_assigned_agrees_with_the_plain_scans() {
        let mut draw = Rng(0x2545_f491_4f6c_dd1d);
        for _ in 0..2000 {
            let out = drawn_env(&mut draw);
            let mut m = drawn_env(&mut draw);
            for (k, v) in &out.vals {
                if draw.below(3) == 0 {
                    m.vals.insert(*k, v.clone());
                }
            }
            let phis: Vec<Key> = out
                .vals
                .keys()
                .copied()
                .filter(|_| draw.below(3) == 0)
                .collect();
            let mut plain = m.clone();
            let marked = forget_assigned_plain(&mut plain, &out, phis.clone());
            assert_eq!(forget_assigned(&mut m, &out, phis), marked);
            assert_eq!(m, plain);
        }
    }

    /// A join no edge moves a pointer over keeps what the meet joined, which
    /// is what its edges would give, less the blocks' own temporaries. Met
    /// again in a loop, it loses no pointer it had.
    #[test]
    fn a_join_that_moves_no_pointer_keeps_what_the_meet_joined() {
        let mut draw = Rng(0x2545_f491_4f6c_dd1d);
        let own = Key::Tmp(BLOCK_TMP);
        let mut kept = 0;
        for _ in 0..2000 {
            let mut outs = [drawn_env(&mut draw), drawn_env(&mut draw)];
            let at = outs[0].pointers.of(&Expr::Sp(-8));
            outs[0].pointers.join(own, at);
            let met = outs[0].clone().meet(&outs[1]);
            if outs.iter().any(|out| out.moves_pointer(&met)) {
                continue;
            }
            let edges = outs.each_ref().map(|out| Edge {
                out,
                assigned: out
                    .vals
                    .iter()
                    .filter(|&(k, v)| met.vals.get(k) != Some(v))
                    .map(|(&k, v)| (k, v))
                    .collect(),
            });
            let had = drawn_env(&mut draw);
            let last = (draw.below(2) == 0).then_some(&had);
            let (mut from_meet, mut from_edges) = (met.clone(), met);
            from_meet.join_pointers(None, last);
            from_edges.join_pointers(Some(&edges), last);
            let points = |k: Key| from_meet.pointers.of(&Expr::Var(k)).is_some();
            assert!(last.is_none_or(|l| l.pointers.entries().all(|(k, _)| points(k))));
            assert_eq!(from_meet.pointers, from_edges.pointers);
            assert_eq!(from_meet.pointers.of(&Expr::Var(own)), None);
            kept += usize::from(from_meet.pointers != Env::unknown().pointers);
        }
        assert!(kept > 0);
    }

    /// The dataflow converges on a loop that swaps two pointers, instead of
    /// passing the class of one between them until its pass budget runs out.
    ///
    /// `rsi` and `rdi` start null, which says nothing of a class. An object
    /// read from a field that holds a `Foo` goes to `rsi` in one arm, the
    /// two are swapped, and the class each has at the loop's head is the
    /// one the other had there a pass before.
    #[test]
    fn a_swapped_class_converges_without_the_pass_budget() {
        use crate::analysis::{Analysis, Overlay, decompile::decompile};
        let mut code = vec![
            0x56, // ASM: push rsi
            0x57, // ASM: push rdi
            0x53, // ASM: push rbx
            0x48, 0x83, 0xec, 0x20, // ASM: sub rsp,0x20
            0x33, 0xf6, // ASM: xor esi,esi
            0x33, 0xff, // ASM: xor edi,edi
            0x33, 0xdb, // ASM: xor ebx,ebx
            0x48, 0x85, 0xdb, // ASM: test rbx,rbx
            0x74, 0x04, // ASM: je 0x1016
            0x48, 0x8b, 0x73, 0x08, // ASM: mov rsi,[rbx+8]
            0x48, 0x87, 0xfe, // ASM: xchg rsi,rdi
            0xe8, 0x22, 0x00, 0x00, 0x00, // ASM: call 0x1040
            0x48, 0x8b, 0xd8, // ASM: mov rbx,rax
            0x48, 0x85, 0xc0, // ASM: test rax,rax
            0x75, 0xe7, // ASM: jne 0x100d
            0x48, 0x8b, 0xc6, // ASM: mov rax,rsi
            0x48, 0x83, 0xc4, 0x20, // ASM: add rsp,0x20
            0x5b, // ASM: pop rbx
            0x5f, // ASM: pop rdi
            0x5e, // ASM: pop rsi
            0xc3, // ASM: ret
        ];
        code.resize(0x40, 0xcc);
        code.extend([0x48, 0x8b, 0x01, 0xc3]); // ASM: mov rax,[rcx]; ret
        let p = crate::program::Program::raw_x64(&code);
        let mut a = Analysis::compute(&p);
        let foo = || "Foo".to_owned();
        a.classes.field_hints.insert((foo(), 8), foo());
        for f in a.functions.iter_mut().filter(|f| f.entry == 0x1040) {
            f.ret_hint = Some(foo());
        }
        super::CAPPED.with(|c| c.set(0));
        let text = decompile(&p, &a, &Overlay::default(), 0x1000).unwrap_or_default();
        assert_eq!(super::CAPPED.with(std::cell::Cell::get), 0, "{text}");
        assert!(text.contains("while"), "{text}");
    }

    /// The dataflow converges on a counted loop entered with the counter
    /// one less than a variable, instead of running out its pass budget.
    ///
    /// `lea eax, [ecx-1]; mov ecx, eax` before a `dec ecx; jne` loop: the
    /// loop head's `ecx = ecx - 1` agrees with the back edge only while it
    /// is not assumed, so without sticky drops every pass flips it and the
    /// text kept whichever phase the budget ended on (d3dx9's `ecx -= 2`
    /// for a loop that steps by one). The head here has no `ecx` fact, and
    /// the loop steps by one.
    ///
    /// `mov ecx,[esp+4]; mov esi,[esp+8]; test ecx,ecx; je +1; inc ecx;
    /// cmp ecx,1; jbe out; lea eax,[ecx-1]; mov ecx,eax; L: mov [esi],cl;
    /// mov al,[esi+1]; inc esi; dec ecx; mov [esi],al; jne L; out: ret`.
    #[test]
    fn a_counted_loop_converges_without_the_pass_budget() {
        use crate::analysis::{Analysis, Overlay, decompile::decompile};
        use crate::program::{Arch, Program, Section};
        let code: [u8; 34] = [
            0x8b, 0x4c, 0x24, 0x04, 0x8b, 0x74, 0x24, 0x08, 0x85, 0xc9, 0x74, 0x01, 0x41, 0x83,
            0xf9, 0x01, 0x76, 0x10, 0x8d, 0x41, 0xff, 0x8b, 0xc8, 0x88, 0x0e, 0x8a, 0x46, 0x01,
            0x46, 0x49, 0x88, 0x06, 0x75, 0xf5,
        ];
        let mut bytes = vec![0u8; 0x2000];
        bytes[..code.len()].copy_from_slice(&code);
        bytes[code.len()] = 0xc3;
        let p = Program::raw(
            bytes,
            Arch::X86,
            0x40_0000,
            Some(0x40_1000),
            vec![
                Section::mapped(".text", 0x40_1000, 0, 0x1000, false, true),
                Section::mapped(".rdata", 0x40_2000, 0x1000, 0x1000, false, false),
            ],
        );
        let a = Analysis::compute(&p);
        super::CAPPED.with(|c| c.set(0));
        let text = decompile(&p, &a, &Overlay::default(), 0x40_1000).unwrap_or_default();
        assert_eq!(super::CAPPED.with(std::cell::Cell::get), 0, "{text}");
        assert!(!text.contains("var1 -= 2"), "{text}");
        assert_eq!(text.matches("var1 -= 1;").count(), 2, "{text}");
    }
}
