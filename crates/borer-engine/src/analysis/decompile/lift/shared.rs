//! What the lifters share with the executor.
//!
//! The arm and RISC-V lifters take, beyond what the x86 lifter uses, a
//! function's edges, the registers each instruction needs, a call's slot
//! uses and a tail call's line; every lifter takes the comment line.

use super::*;
use crate::analysis::Function;

/// A block's reads of the frame beyond its reads of named slots: its
/// calls and its reads through a computed frame address, each against the
/// block's stores to the frame before it.
///
/// A read counts the stores before it rather than keeping the bytes they
/// wrote: the stores only grow, so the bytes written before a read are
/// those of a prefix of [`FrameReads::stores`].
#[derive(Debug, Clone, Default)]
pub(in crate::analysis::decompile) struct FrameReads {
    /// The block's slot stores in order: offset and length in bytes.
    stores: Vec<(i64, i64)>,
    /// Each read in order: the slots it may see, and how many of
    /// [`FrameReads::stores`] precede it.
    reads: Vec<(SlotUse, StoreCount)>,
    /// Each slot the stores cover whole, with how many of them first do;
    /// empty until [`FrameReads::cover`] and after a later store.
    covered: BTreeMap<i64, StoreCount>,
}

/// How many of a block's frame stores come first: the length of a prefix
/// of [`FrameReads::stores`], never a slot's index.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(in crate::analysis::decompile) struct StoreCount(usize);

impl FrameReads {
    /// Records the block's next slot store.
    ///
    /// A store clears what [`FrameReads::cover`] found, which held for the
    /// stores before it: no slot then counts as covered, which keeps every
    /// read of it.
    ///
    /// # Arguments
    ///
    /// * `offset` - The slot's frame offset.
    /// * `bytes` - The store's length.
    pub(in crate::analysis::decompile) fn push_store(&mut self, offset: i64, bytes: i64) {
        self.stores.push((offset, bytes));
        self.covered.clear();
    }

    /// Records the block's next frame read, after the stores so far.
    ///
    /// # Arguments
    ///
    /// * `seen` - The slots the read may see.
    pub(in crate::analysis::decompile) fn push_read(&mut self, seen: SlotUse) {
        self.reads.push((seen, StoreCount(self.stores.len())));
    }

    /// Tells whether another block run stored and read the same in the same
    /// order, whether or not [`FrameReads::cover`] ran on either.
    ///
    /// # Arguments
    ///
    /// * `other` - What the other run recorded.
    pub(in crate::analysis::decompile) fn same_accesses(&self, other: &Self) -> bool {
        self.stores == other.stores && self.reads == other.reads
    }

    /// Finds after how many of the block's stores each slot is first
    /// covered whole ([`FrameReads::covered`]).
    ///
    /// The bytes written grow store by store, kept as merged runs. A slot
    /// the runs hold whole after a store but not before overlaps that
    /// store, so only the slots near each store are looked at. A slot at
    /// `i64::MAX` spans no byte an offset names, so it is covered before
    /// any store.
    ///
    /// # Arguments
    ///
    /// * `span` - Every slot of the function with its length in bytes.
    /// * `reach` - The longest length in `span`.
    pub(in crate::analysis::decompile) fn cover(&mut self, span: &BTreeMap<i64, i64>, reach: i64) {
        let mut covered: BTreeMap<i64, StoreCount> = span
            .range(i64::MAX..)
            .map(|(&o, _)| (o, StoreCount(0)))
            .collect();
        let mut runs: BTreeMap<i64, i64> = BTreeMap::new();
        for (n, &(o, bytes)) in self.stores.iter().enumerate() {
            let end = o.saturating_add(bytes);
            if end <= o {
                continue;
            }
            let (mut lo, mut hi) = (o, end);
            if let Some((&s, &e)) = runs.range(..=lo).next_back()
                && e >= lo
            {
                lo = s;
            }
            while let Some((&s, &e)) = runs.range(lo..=hi).next() {
                runs.remove(&s);
                hi = hi.max(e);
            }
            runs.insert(lo, hi);
            for (&s, &len) in span.range(o.saturating_sub(reach - 1)..end) {
                if s >= lo && s.saturating_add(len) <= hi {
                    covered.entry(s).or_insert(StoreCount(n + 1));
                }
            }
        }
        self.covered = covered;
    }

    /// Returns the block's first `count` slot stores in order, each with
    /// its offset and length in bytes.
    ///
    /// # Arguments
    ///
    /// * `count` - How many stores.
    #[cfg(test)]
    pub(in crate::analysis::decompile) fn first_stores(&self, count: StoreCount) -> &[(i64, i64)] {
        &self.stores[..count.0]
    }

    /// Returns each read in order with the stores before it.
    pub(in crate::analysis::decompile) fn reads(&self) -> &[(SlotUse, StoreCount)] {
        &self.reads
    }

    /// Returns each slot the stores cover whole, with how many of them
    /// first do; empty until [`FrameReads::cover`].
    pub(in crate::analysis::decompile) fn covered(&self) -> &BTreeMap<i64, StoreCount> {
        &self.covered
    }
}

/// Returns a function's control-flow edges as block indices, and its entry
/// block's index.
///
/// # Arguments
///
/// * `f` - The function.
///
/// # Returns
///
/// Each block's successors that are blocks of the function, by index in
/// [`Function::blocks`], and the index of the block at the entry (0 when
/// none starts there).
pub(in crate::analysis::decompile) fn edges(f: &Function) -> (Vec<Vec<usize>>, usize) {
    let idx: BTreeMap<u64, usize> = f
        .blocks
        .iter()
        .enumerate()
        .map(|(i, b)| (b.start, i))
        .collect();
    let succs = f
        .blocks
        .iter()
        .map(|b| {
            b.successors
                .iter()
                .filter_map(|s| idx.get(s).copied())
                .collect()
        })
        .collect();
    (succs, idx.get(&f.entry).copied().unwrap_or(0))
}

/// Follows the stack pointer from a function's entry to the start of every
/// block, while every move of it is known.
///
/// # Arguments
///
/// * `code` - Each block's instructions.
/// * `succs` - Successor block indices per block.
/// * `entry` - Index of the entry block.
/// * `moved` - The bytes an instruction adds to the stack pointer, `None`
///   when nothing says.
///
/// # Returns
///
/// Per block, how many bytes the stack pointer stands from where it stood
/// at the entry when the block starts; `None` for a block reached at two
/// depths, after a move nothing says, or not at all.
pub(in crate::analysis::decompile) fn depths<I>(
    code: &[Vec<I>],
    succs: &[Vec<usize>],
    entry: usize,
    mut moved: impl FnMut(&I) -> Option<i64>,
) -> Vec<Option<i64>> {
    /// Where the stack pointer stands at a block's start.
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Depth {
        /// No path from the entry reached the block yet.
        Unreached,
        /// This many bytes from where it stood at the entry.
        At(i64),
        /// Paths disagree, or a move nothing states came first.
        Unknown,
    }
    let mut depth = vec![Depth::Unreached; code.len()];
    if let Some(start) = depth.get_mut(entry) {
        *start = Depth::At(0);
    }
    let mut work = vec![entry];
    while let Some(b) = work.pop() {
        let mut sp = match depth.get(b) {
            Some(Depth::At(sp)) => Some(*sp),
            _ => None,
        };
        for i in code.get(b).into_iter().flatten() {
            sp = sp.and_then(|sp| Some(sp + moved(i)?));
        }
        for &s in succs.get(b).into_iter().flatten() {
            let Some(d) = depth.get_mut(s) else { continue };
            *d = match (*d, sp) {
                (Depth::Unreached, Some(sp)) => Depth::At(sp),
                (Depth::At(at), Some(sp)) if at == sp => continue,
                (Depth::Unknown, _) => continue,
                _ => Depth::Unknown,
            };
            work.push(s);
        }
    }
    depth
        .into_iter()
        .map(|d| match d {
            Depth::At(sp) => Some(sp),
            Depth::Unreached | Depth::Unknown => None,
        })
        .collect()
}

/// Fewest leading words of a table that must start functions for a jump
/// read from it to be a tail call ([`Exec::function_table`]).
const FN_TABLE_MIN: usize = 2;

/// Most entries of a function table read ([`Exec::function_table`]).
const FN_TABLE_MAX: u64 = 64;

/// Returns a piece of the text in the emission pass, and none in the
/// dataflow pass, which prints nothing.
///
/// # Arguments
///
/// * `emit` - The block is lifted for the emission.
/// * `render` - Renders the text.
pub(in crate::analysis::decompile) fn printed(
    emit: bool,
    render: impl FnOnce() -> String,
) -> String {
    if emit { render() } else { String::new() }
}

impl Exec<'_, '_> {
    /// Writes a register out for an instruction without a model that reads
    /// it, so its assembly line names a value the text holds.
    ///
    /// A register that points into the frame keeps that address for the
    /// block's later reads, or an access through it would no longer name the
    /// slot it reaches (`mov r7, sp; msr psp, r7; str r2, [r7, #4]`). So does
    /// every other register whose frame address reads the shown one: what an
    /// address reads beside its frame base is held in a temporary where the
    /// write-out changes it. A constant, a parameter or a temporary is kept
    /// too, so later reads say it and not the register. A kept value the text
    /// already holds is not written again. The x86 stack pointer stays
    /// pending, since later moves of it are tracked from that value.
    ///
    /// # Arguments
    ///
    /// * `key` - The register.
    fn show(&mut self, key: Key) {
        if self.shown.contains(&key) || !self.env.vals.contains_key(&key) {
            return;
        }
        let written: Vec<Key> = self.written_with(&|k, _| k == key).into_iter().collect();
        for &k in &written {
            let address = self.env.vals.get(&k);
            let address = address.filter(|v| v.frame_base(&self.env.pointers).is_some());
            if let Some(address) = address.cloned() {
                let held = self.hold_index(address, &written);
                self.put([(k, held)]);
            }
        }
        let keeps = |v: &&Expr| {
            matches!(v, Expr::Const(_) | Expr::Var(Key::Param(_) | Key::Tmp(_)))
                || v.frame_base(&self.env.pointers).is_some()
        };
        let kept = self.env.vals.get(&key).filter(keeps).cloned();
        self.materialize(key, &mut Vec::new(), None);
        let Some(at) = kept else {
            return;
        };
        self.put([(key, at)]);
        if self.emit && !self.ctx.symbolic_only {
            self.shown.insert(key);
        }
    }

    /// Writes out the registers an instruction without a model reads
    /// ([`Exec::show`]), once the memory it touches is settled and before
    /// what it writes is forgotten.
    ///
    /// # Arguments
    ///
    /// * `reads` - The registers.
    /// * `kept` - What [`Exec::keep_reads`] returned for them before memory
    ///   was settled: a register nothing reads later is dropped where
    ///   another's write-out changes a variable it reads, and the
    ///   instruction still reads it.
    pub(in crate::analysis::decompile) fn show_reads(&mut self, reads: &[Key], kept: &[Key]) {
        let rsp = self.canon(self.rsp());
        for &r in reads.iter().filter(|r| **r != rsp) {
            self.show(r);
        }
        self.release_reads(kept);
    }

    /// Writes an instruction without a model as its assembly, in the emission
    /// only, and records what it reads: the line need not name it, and an
    /// assignment only the instruction reads is no dead one.
    ///
    /// # Arguments
    ///
    /// * `text` - Its assembly.
    /// * `reads` - The variables it may read.
    pub(in crate::analysis::decompile) fn asm_line(
        &mut self,
        text: impl FnOnce() -> String,
        reads: impl IntoIterator<Item = Key>,
    ) {
        if self.emit {
            self.lines.push(format!("/* asm: {} */", text()));
            self.ctx.memo.asm_reads.extend(reads);
            self.record(EffectKind::Unmodeled);
        }
    }

    /// Writes the comment the overlay holds at `va` as a line, in the
    /// emission only: the dataflow writes no text, so it neither reads
    /// nor formats one.
    ///
    /// # Arguments
    ///
    /// * `va` - The instruction's address.
    pub(in crate::analysis::decompile) fn comment(&mut self, va: u64) {
        if self.emit
            && let Some(c) = self.ctx.overlay.comments.get(&va)
        {
            self.lines.push(format!("// {c}"));
        }
    }

    /// Records the stack slots a call's callee may read
    /// ([`Exec::note_callee_reads`]). The bytes it may have written are no
    /// wide store's after it ([`Exec::end_exposed_tails`]).
    pub(in crate::analysis::decompile) fn note_call_slots(&mut self) {
        self.note_callee_reads();
        self.end_exposed_tails();
    }

    /// Records the stack slots a callee may read, for slot liveness: those
    /// from the lowest escaped one up while the stack pointer is a tracked
    /// offset, every slot when it is not.
    pub(super) fn note_callee_reads(&mut self) {
        match (self.env.sp, self.escape_floor()) {
            (Some(_), Some(f)) => self.note_frame_read(SlotUse::Escaped(f)),
            (Some(_), None) => {}
            (None, _) => self.note_frame_read(SlotUse::Callee),
        }
    }

    /// The functions of the table an indirect jump's target is read from:
    /// a load from an address built on a constant whose first
    /// [`FN_TABLE_MIN`] words each start a function, and as many words after
    /// them as start one, up to [`FN_TABLE_MAX`].
    ///
    /// Such a jump leaves the function for one of them, a tail call through
    /// the table (`return ops[k](a, b);`), where a table of the function's
    /// own code addresses would be a switch. A target that is the name of a
    /// register written out early ([`Self::early_value`]), as an entry read
    /// at an index too long to read inline is, is the read it was written
    /// out as. On ARM an entry's Thumb bit is cleared, as a pointer to a
    /// Thumb function carries one.
    ///
    /// # Arguments
    ///
    /// * `target` - The jump's target value.
    ///
    /// # Returns
    ///
    /// The table's functions, in table order; empty when the target is no
    /// read from such a table.
    pub(in crate::analysis::decompile) fn function_table(&self, target: &Expr) -> Vec<u64> {
        /// Deepest an address expression is searched for its base.
        const DEPTH_MAX: u8 = 4;
        fn bases(e: &Expr, depth: u8, out: &mut Vec<u64>) {
            match e {
                Expr::Const(c) => out.push(*c),
                Expr::Bin(_, l, r) if depth > 0 => {
                    bases(l, depth - 1, out);
                    bases(r, depth - 1, out);
                }
                _ => {}
            }
        }
        let read = match target {
            Expr::Var(k) => self.early_value(*k).unwrap_or(target),
            other => other,
        };
        let Expr::Deref(addr, _) = read else {
            return Vec::new();
        };
        let mut found = Vec::new();
        bases(addr, DEPTH_MAX, &mut found);
        let program = self.ctx.program;
        let width = if program.is_64 { 8 } else { 4 };
        let thumb = program.arch == crate::program::Arch::Arm;
        let word = |base: u64, k: u64| {
            crate::analysis::read_word(program, base.wrapping_add(k * width))
                .map(|w| if thumb { w & !1 } else { w })
                .filter(|&w| self.ctx.analysis.function(w).is_some())
        };
        found
            .into_iter()
            .map(|base| {
                (0..FN_TABLE_MAX)
                    .map_while(|k| word(base, k))
                    .collect::<Vec<u64>>()
            })
            .find(|run| run.len() >= FN_TABLE_MIN)
            .unwrap_or_default()
    }

    /// The function of a table a tail call through it takes its arguments
    /// as: the one taking the most registers, when every function's are
    /// known, its registers hold every other function's, they all return
    /// alike, returning no integer wider than the image's word, and each of
    /// the registers holds a value here. The call's integer pointer passes
    /// and returns the image's words, one a register. Of the 32-bit images
    /// only ARM32 takes one, whose members' bodies are read for stack
    /// arguments; an RV32 body's are not, and a call would drop them.
    ///
    /// # Arguments
    ///
    /// * `entries` - The table's functions ([`Self::function_table`]).
    /// * `args` - A function's argument registers and what it returns,
    ///   `None` when unknown or not a plain integer call.
    ///
    /// # Returns
    ///
    /// That function, or `None` to keep the jump a computed `goto`.
    pub(in crate::analysis::decompile) fn table_callee(
        &self,
        entries: &[u64],
        args: impl Fn(u64) -> Option<(Vec<Key>, Returns)>,
    ) -> Option<u64> {
        if !self.ctx.program.is_64 && self.ctx.program.arch != crate::program::Arch::Arm {
            return None;
        }
        let shapes: Vec<(u64, Vec<Key>, Returns)> = entries
            .iter()
            .map(|&e| args(e).map(|(r, back)| (e, r, back)))
            .collect::<Option<_>>()?;
        let (like, regs, back) = shapes.iter().max_by_key(|(_, r, _)| r.len())?;
        let word = if self.ctx.program.is_64 { 64 } else { 32 };
        let alike = !matches!(back, Returns::Int(bits) if *bits > word)
            && shapes
                .iter()
                .all(|(_, r, b)| b == back && r.iter().all(|k| regs.contains(k)));
        (alike && regs.iter().all(|k| self.env.vals.contains_key(k))).then_some(*like)
    }

    /// Returns the bare name of a function.
    ///
    /// # Arguments
    ///
    /// * `entry` - The function's entry.
    pub(in crate::analysis::decompile) fn callee_name(&self, entry: u64) -> String {
        bare(&name_of(self.ctx.analysis, self.ctx.overlay, entry)).into_owned()
    }

    /// Returns the bare name the text calls a function by ([`printed`]).
    ///
    /// # Arguments
    ///
    /// * `entry` - The function's entry.
    pub(in crate::analysis::decompile) fn callee_text(&self, entry: u64) -> String {
        printed(self.emit, || self.callee_name(entry))
    }

    /// Returns the text an ARM32 or RISC-V call names its callee by
    /// ([`printed`]), and the import slot its stub reaches, else its entry,
    /// or `None` for a call through a value or of a built-in.
    ///
    /// # Arguments
    ///
    /// * `callee` - What it calls.
    pub(in crate::analysis::decompile) fn callee_named(
        &self,
        callee: &Callee,
    ) -> (String, Option<u64>) {
        match callee {
            Callee::Direct(t) => {
                let f = self.ctx.analysis.function(*t).filter(|f| f.entry == *t);
                let reached = f.and_then(|f| f.thunk);
                (self.callee_text(*t), reached.or(Some(*t)))
            }
            Callee::Through(e) => {
                let text = printed(self.emit, || format!("(*{})", e.render(&self.names())));
                (text, None)
            }
            Callee::Builtin(..) => (String::new(), None),
        }
    }

    /// Emits a tail call as the function's return: `return f(a);` when
    /// the callee hands a value back and the function returns it, else the
    /// call and a bare `return;` ([`Ctx::unused_result`]).
    ///
    /// # Arguments
    ///
    /// * `call` - The call's text.
    /// * `hands_back` - The callee may return a value.
    pub(in crate::analysis::decompile) fn return_call(&mut self, call: &str, hands_back: bool) {
        if hands_back && !self.ctx.unused_result {
            emit_line!(self, format!("return {call};"));
        } else {
            emit_line!(self, format!("{call};"));
            emit_line!(self, "return;".to_owned());
        }
    }

    /// Emits a tail call's line: `return f(args);` when the function hands
    /// the callee's result back, else the call and a bare `return;`.
    ///
    /// # Arguments
    ///
    /// * `text` - How the call names its callee.
    /// * `args` - The arguments it passes.
    /// * `reached` - The import slot it reaches, for argument names.
    /// * `returns` - What the callee hands back.
    pub(in crate::analysis::decompile) fn emit_tail(
        &mut self,
        text: &str,
        args: &[(ArgAt, Expr)],
        reached: Option<u64>,
        returns: Returns,
    ) {
        if !self.emit {
            return;
        }
        let names = self.names();
        let mut rendered: Vec<String> = args.iter().map(|(_, e)| e.render(&names)).collect();
        self.name_arguments(reached, &mut rendered);
        self.return_call(
            &abi::call_text(text, &rendered),
            returns != Returns::Nothing,
        );
    }

    /// Returns the stack words a call passes, read where the stack
    /// pointer stands at the call; none while it is no tracked offset.
    ///
    /// # Arguments
    ///
    /// * `words` - How many words the callee takes on the stack.
    /// * `word` - A word's size in bytes, 4 or 8.
    pub(in crate::analysis::decompile) fn stack_arguments(
        &mut self,
        words: i64,
        word: i64,
    ) -> Vec<(ArgAt, Expr)> {
        let Some(sp) = self.env.sp.filter(|_| words > 0) else {
            return Vec::new();
        };
        let bits = u8::try_from(word.saturating_mul(8)).unwrap_or(64);
        (0..words)
            .map(|n| {
                let o = sp.saturating_add(word * n);
                let k = Key::Slot(o);
                if !self.slot_def.contains_key(&o) {
                    let width = self.slot_use.entry(o).or_default();
                    *width = (*width).max(bits);
                }
                let v = self
                    .env
                    .vals
                    .get(&k)
                    .cloned()
                    .unwrap_or_else(|| self.env.get(k));
                (ArgAt::Stack(word * n, bits), self.assumed(v, bits))
            })
            .collect()
    }

    /// Writes a system call out as the call its number names:
    /// `tmp_1 = write(r0, r1, r2);`.
    ///
    /// # Arguments
    ///
    /// * `name` - The call's name.
    /// * `args` - Its arguments, in order.
    /// * `ty` - The type of its result.
    ///
    /// # Returns
    ///
    /// The variable that holds the result.
    pub(in crate::analysis::decompile) fn syscall_line(
        &mut self,
        name: &str,
        args: &[Expr],
        ty: Ty,
    ) -> Expr {
        let t = self.fresh_tmp(ty);
        if self.emit {
            let names = self.names();
            let shown: Vec<String> = args.iter().map(|a| a.render(&names)).collect();
            self.lines
                .push(format!("{} = {name}({});", names.key(t), shown.join(", ")));
            self.record(EffectKind::Unmodeled);
        }
        Expr::Var(t)
    }
}

#[cfg(test)]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
mod tests {
    use super::{BlockFacts, Env, Pass, exec_block};
    use crate::analysis::decompile::new_ctx;
    use crate::analysis::reads::{Edit, recording};
    use crate::analysis::{Analysis, Overlay};
    use crate::program::Program;

    /// A comment is a line of the emission only: the dataflow, which
    /// writes no text, neither reads it nor writes it, so a comment edit
    /// touches nothing the dataflow read.
    #[test]
    fn only_the_emission_reads_a_comment() {
        let code = [
            0xb8, 0x01, 0x00, 0x00, 0x00, // ASM: mov eax, 1
            0xc3, // ASM: ret
        ];
        let p = Program::raw_x64(&code);
        let a = Analysis::compute(&p);
        let mut overlay = Overlay::default();
        overlay.comments.insert(0x1000, "the one".to_owned());
        let f = a.function(0x1000).expect("the entry is a function");
        let lift = |pass| {
            let starts = f.blocks.iter().map(|b| b.start).collect();
            let mut ctx = new_ctx(&p, &a, &overlay, f, 64, starts, &[]);
            let instrs: Vec<_> = [0x1000, 0x1005]
                .into_iter()
                .filter_map(|va| ctx.decode(va))
                .collect();
            let mut env = Env::entry();
            let facts = BlockFacts::default();
            recording(|| exec_block(&mut ctx, &instrs, None, &mut env, pass, None, facts).lines)
        };
        let mut after = overlay.clone();
        after.comments.insert(0x1000, "another".to_owned());
        let edit = Edit::between(&a, &overlay, &after).expect("an edit of comments");
        let (lines, read) = lift(Pass::Dataflow);
        assert!(lines.is_empty(), "{lines:?}");
        assert!(!edit.touches(&read));
        let (lines, read) = lift(Pass::Emission);
        assert!(lines.contains(&"// the one".to_owned()), "{lines:?}");
        assert!(edit.touches(&read));
    }
}
