//! What one decompile's lift learns once and keeps for its later passes:
//! each callee's register arguments and writes, and each straight line's
//! later reads.
//!
//! Every dataflow pass, the emission and each prove lift run a block again
//! over the same instructions, so what depends only on them and on the
//! function is worked out at the first run.

use super::*;

/// Per instruction of a straight line, how many later instructions read
/// each register it writes ([`read_counts`]).
pub(super) type ReadCounts = std::sync::Arc<[FxHashMap<Key, u32>]>;

/// What the lift learns once per decompile ([`Ctx::memo`]).
#[derive(Default)]
pub(in crate::analysis::decompile) struct Memo {
    /// What each callee looked at so far takes (see
    /// [`Exec::callee_reg_params`]), set once ([`Memo::learn_arity`]).
    callee_arity: BTreeMap<u64, (usize, u8, bool)>,
    /// The [`ReadCounts`] of each straight line lifted so far, by its first
    /// address and its length, with how many of its calls go to a callee of
    /// known arity they were counted under ([`block_read_counts`]).
    read_counts: FxHashMap<(u64, usize), (usize, ReadCounts)>,
    /// What each direct callee asked about so far may write, as the store
    /// answered (`effects::call_writes`).
    pub(super) call_writes: std::cell::RefCell<BTreeMap<u64, CallWrites>>,
    /// What each callee asked about so far takes, by its entry
    /// ([`abi::callee`]).
    pub(in crate::analysis::decompile) shapes:
        std::cell::RefCell<BTreeMap<u64, std::sync::Arc<super::super::Shape>>>,
    /// The variables the instructions the emission left as `/* asm */` read
    /// ([`Exec::asm_line`]).
    pub(in crate::analysis::decompile) asm_reads: BTreeSet<Key>,
    /// The lifts the emission made and did not write ([`Lifted::hold`]),
    /// until its last block is written ([`Memo::drop_refused`]).
    pub(super) refused: Vec<refused::Held>,
    /// How often a note on a callee's result took the place of another
    /// ([`Exec::note_result_type`]).
    pub(super) results_replaced: usize,
}

impl Memo {
    /// Returns what the lift learnt `target` takes: its register-argument
    /// count, the argument slots it reads as floating point, one bit each,
    /// and whether it is variadic.
    ///
    /// # Arguments
    ///
    /// * `target` - The callee's entry.
    ///
    /// # Returns
    ///
    /// `None` before the lift looked at the callee.
    pub(super) fn arity(&self, target: u64) -> Option<(usize, u8, bool)> {
        self.callee_arity.get(&target).copied()
    }

    /// Drops the lifts held for a next one, once no block is lifted for the
    /// emission again.
    pub(in crate::analysis::decompile) fn drop_refused(&mut self) {
        self.refused = Vec::new();
    }

    /// Returns how many callees' arities the lift learnt.
    pub(super) fn arities(&self) -> usize {
        self.callee_arity.len()
    }

    /// Notes what `target` takes, unless the lift already learnt it: an
    /// arity never changes once learnt ([`block_read_counts`]).
    ///
    /// # Arguments
    ///
    /// * `target` - The callee's entry.
    /// * `arity` - As [`Memo::arity`] returns it.
    pub(super) fn learn_arity(&mut self, target: u64, arity: (usize, u8, bool)) {
        self.callee_arity.entry(target).or_insert(arity);
    }
}

/// Copies the callees' arities and what the assembly lines read, and starts
/// the caches empty: a copy is the replay's snapshot to undo a failed proof
/// with, and the caches it would carry are only rebuilt from the arities it
/// keeps.
impl Clone for Memo {
    fn clone(&self) -> Self {
        Self {
            callee_arity: self.callee_arity.clone(),
            asm_reads: self.asm_reads.clone(),
            ..Self::default()
        }
    }
}

/// The later reads of the instruction a block's lift is at.
#[derive(Default)]
pub(super) struct Ahead {
    /// The block's [`ReadCounts`]; `None` before its instructions run.
    pub(super) counts: Option<ReadCounts>,
    /// Index in the block of the instruction being lifted.
    pub(super) step: usize,
}

impl Ahead {
    /// Returns how many later instructions of the block read `key` as the
    /// current instruction writes it.
    ///
    /// # Arguments
    ///
    /// * `key` - A register the current instruction writes.
    pub(super) fn reads(&self, key: Key) -> u32 {
        self.counts
            .as_deref()
            .and_then(|counts| counts.get(self.step))
            .and_then(|counts| counts.get(&key))
            .copied()
            .unwrap_or(0)
    }

    /// Tells whether the current instruction is the block's last: a system
    /// call the walk goes on past has more of its block after it.
    ///
    /// # Returns
    ///
    /// `false` as well where the block's instructions were not counted.
    pub(super) fn is_last(&self) -> bool {
        self.counts
            .as_deref()
            .is_some_and(|counts| counts.len() == self.step + 1)
    }
}

/// Returns [`read_counts`] of `instrs`, counted once per decompile.
///
/// The counts depend only on the instructions and the function's facts,
/// except that in 32-bit code ([`reads_by_arity`]) a call reads as many
/// register arguments as [`Memo::arity`] knows its callee takes. Counts
/// taken before a callee of the line's own calls was looked at are counted
/// again ([`arities_read`]); any other callee's arity changes none of them.
/// The replay's undo puts back a copy with fewer arities, but a copy starts
/// with no counts, so no count outlives the arities it was taken under.
///
/// # Arguments
///
/// * `ctx` - Convention, block starts and what the lift learnt so far.
/// * `factory` - Register-access facts.
/// * `instrs` - A straight line of instructions: a block, or any run of
///   its instructions.
pub(super) fn block_read_counts(
    ctx: &mut Ctx<'_>,
    factory: &mut InstructionInfoFactory,
    instrs: &[Instruction],
) -> ReadCounts {
    let line = (instrs.first().map_or(0, Instruction::ip), instrs.len());
    let arities = arities_read(ctx, instrs);
    if let Some((known, counts)) = ctx.memo.read_counts.get(&line)
        && *known == arities
    {
        return std::sync::Arc::clone(counts);
    }
    let counts = ReadCounts::from(read_counts(ctx, factory, instrs));
    ctx.memo
        .read_counts
        .insert(line, (arities, std::sync::Arc::clone(&counts)));
    counts
}

/// Returns how many direct calls of a straight line go to a callee whose
/// arity the lift learnt, where the line's later reads depend on that
/// ([`reads_by_arity`]), else 0.
///
/// A learnt arity never changes ([`Memo::learn_arity`]), so while the number
/// stays the same, the line's calls read the same registers.
///
/// # Arguments
///
/// * `ctx` - The lift's context.
/// * `instrs` - The line.
pub(in crate::analysis::decompile) fn arities_read(ctx: &Ctx<'_>, instrs: &[Instruction]) -> usize {
    if !reads_by_arity(ctx) {
        return 0;
    }
    instrs
        .iter()
        .filter(|i| i.flow_control() == FlowControl::Call)
        .filter_map(near_target)
        .filter(|&t| ctx.memo.arity(t).is_some())
        .count()
}

/// Tells whether a call in `ctx`'s code reads `ecx` and `edx` only as far
/// as its callee takes them ([`arity_registers`]).
///
/// 32-bit code does, other code reads its convention's argument registers
/// whatever the callee.
///
/// # Arguments
///
/// * `ctx` - The lift's context, for its bitness.
fn reads_by_arity(ctx: &Ctx<'_>) -> bool {
    ctx.bitness == 32
}

/// Returns how many of `ecx` and `edx`, in that order, a call reads beyond
/// its convention's argument registers.
///
/// In 32-bit code ([`reads_by_arity`]) that is as many as [`Memo::arity`]
/// knows the direct callee takes, else both; other code reads none.
///
/// # Arguments
///
/// * `ctx` - The lift's context and what it learnt so far.
/// * `instr` - The call.
pub(super) fn arity_registers(ctx: &Ctx<'_>, instr: &Instruction) -> usize {
    if !reads_by_arity(ctx) {
        return 0;
    }
    near_target(instr)
        .and_then(|t| ctx.memo.arity(t))
        .map_or(2, |(n, _, _)| n)
}

#[cfg(test)]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
mod tests {
    use super::super::effects::{ASKED, COUNTED};
    use super::{
        Ctx, Instruction, InstructionInfoFactory, Key, Memo, ReadCounts, Register, arities_read,
        block_read_counts, preserved_volatiles, read_counts,
    };
    use crate::analysis::decompile::params::callee_shape;
    use crate::analysis::decompile::verify_testing::on_a_worker;
    use crate::analysis::decompile::{decompile, new_ctx};
    use crate::analysis::reads::{Edit, recording};
    use crate::analysis::{Analysis, Overlay};
    use crate::program::{Arch, Program};

    /// A copy of the memo, the replay's undo snapshot, keeps the arities
    /// and none of the counts.
    #[test]
    fn a_copied_memo_keeps_no_counts() {
        let mut m = Memo::default();
        m.learn_arity(0x1100, (0, 0, false));
        m.read_counts
            .insert((0x1000, 1), (1, ReadCounts::from(Vec::new())));
        let copy = m.clone();
        assert!(copy.read_counts.is_empty());
        assert_eq!(copy.callee_arity, m.callee_arity);
    }

    /// A callee's arity, once learnt, keeps its first value, and the
    /// number learnt that counts are stamped with stays the same.
    #[test]
    fn a_learnt_arity_never_changes() {
        let mut m = Memo::default();
        m.learn_arity(0x1100, (1, 0, false));
        m.learn_arity(0x1100, (2, 1, true));
        assert_eq!(m.arity(0x1100), Some((1, 0, false)));
        assert_eq!(m.callee_arity.len(), 1);
    }

    /// A block's later reads are counted once per decompile, however often
    /// the dataflow passes and the emission run it.
    ///
    /// The loop's body is run by both dataflows, at least twice each for
    /// its back edge, and by the emission.
    #[test]
    fn a_block_counts_its_later_reads_once_per_decompile() {
        let code = [
            0x31, 0xc0, // ASM: xor eax, eax
            0x01, 0xc8, // ASM: add eax, ecx
            0xff, 0xc9, // ASM: dec ecx
            0x75, 0xfa, // ASM: jnz 0x1002
            0xc3, // ASM: ret
        ];
        let p = Program::raw_x64(&code);
        let a = Analysis::compute(&p);
        let (counted, text) = on_a_worker(|| {
            COUNTED.with(|c| c.set(0));
            let text = decompile(&p, &a, &Overlay::default(), 0x1000);
            (COUNTED.with(std::cell::Cell::get), text)
        });
        let text = text.expect("decompiles");
        assert_eq!(counted, 3, "{text}");
    }

    /// Runs `f` over a 32-bit straight line, `mov ecx, 1; mov edx, 2; call
    /// 0x1100; ret`, whose callee reads its argument off the stack.
    ///
    /// # Arguments
    ///
    /// * `f` - The check, given the lift's context, a factory and the line.
    fn on_a_call_line(f: impl FnOnce(&mut Ctx<'_>, &mut InstructionInfoFactory, &[Instruction])) {
        let mut code = vec![
            0xb9, 0x01, 0x00, 0x00, 0x00, // ASM: mov ecx, 1
            0xba, 0x02, 0x00, 0x00, 0x00, // ASM: mov edx, 2
            0xe8, 0xf1, 0x00, 0x00, 0x00, // ASM: call 0x1100
            0xc3, // ASM: ret
        ];
        code.resize(0x100, 0xcc);
        code.extend([
            0x8b, 0x44, 0x24, 0x04, // ASM: mov eax, [esp+4]
            0xc3, // ASM: ret
        ]);
        let mut p = Program::raw_x64(&code);
        p.arch = Arch::X86;
        p.is_64 = false;
        let a = Analysis::compute(&p);
        let overlay = Overlay::default();
        let entry = a.function(0x1000).expect("the entry is a function");
        let starts = entry.blocks.iter().map(|b| b.start).collect();
        let mut ctx = new_ctx(&p, &a, &overlay, entry, 32, starts, &[]);
        let instrs: Vec<_> = [0x1000, 0x1005, 0x100a, 0x100f]
            .into_iter()
            .filter_map(|va| ctx.decode(va))
            .collect();
        f(&mut ctx, &mut InstructionInfoFactory::new(), &instrs);
    }

    /// A byte write covers the byte reader, leaving two wider readers
    /// for the first definition. A full overwrite covers all three.
    #[test]
    fn read_counts_stop_at_the_write_that_covers_each_lane() {
        use crate::isa::x86::{Decoder, DecoderOptions};
        on_a_call_line(|ctx, factory, _| {
            for (write, remaining) in [(0x88, 2), (0x89, 0)] {
                let code = [
                    0x89, 0xd1, // ASM: mov ecx,edx
                    write, 0xc1, // ASM: mov cl,al or mov ecx,eax
                    0x00, 0xc8, // ASM: add al,cl
                    0x66, 0x01, 0xcb, // ASM: add bx,cx
                    0x01, 0xce, // ASM: add esi,ecx
                ];
                let block: Vec<_> = Decoder::with_ip(32, &code, 0, DecoderOptions::NONE)
                    .into_iter()
                    .collect();
                let counts = read_counts(ctx, factory, &block);
                let key = Key::Reg(Register::ECX);
                assert_eq!(counts[0].get(&key), Some(&remaining));
                assert_eq!(counts[1].get(&key), Some(&3));
            }
        });
    }

    /// A 32-bit block's counts taken before a callee's arity was learnt are
    /// counted again, as a fresh count gives them.
    ///
    /// Unknown, the callee reads `ecx` and `edx`, so `mov ecx, 1` has one
    /// later read; known to take nothing in registers, it has none.
    #[test]
    fn counts_taken_before_a_callee_arity_was_learnt_are_counted_again() {
        on_a_call_line(|ctx, factory, instrs| {
            let ecx = Key::Reg(Register::ECX);
            let before = block_read_counts(ctx, factory, instrs);
            assert_eq!(before[0].get(&ecx), Some(&1));
            ctx.memo.learn_arity(0x1100, (0, 0, false));
            let after = block_read_counts(ctx, factory, instrs);
            assert_eq!(after[0].get(&ecx), Some(&0));
            assert_eq!(*after, *read_counts(ctx, factory, instrs));
        });
    }

    /// A line that calls nothing keeps its counts when a callee's arity is
    /// learnt, and the number its counts are taken under stays zero.
    #[test]
    fn a_line_without_a_call_is_not_counted_again_for_an_arity() {
        on_a_call_line(|ctx, factory, instrs| {
            let line = &instrs[..2];
            let before = block_read_counts(ctx, factory, line);
            let counted = COUNTED.with(std::cell::Cell::get);
            ctx.memo.learn_arity(0x1100, (0, 0, false));
            assert_eq!((arities_read(ctx, line), arities_read(ctx, instrs)), (0, 1));
            let after = block_read_counts(ctx, factory, line);
            assert_eq!(COUNTED.with(std::cell::Cell::get), counted);
            assert_eq!(*after, *before);
            assert_eq!(*after, *read_counts(ctx, factory, line));
        });
    }

    /// A line's start is counted apart from the whole line it starts, as
    /// a fresh count gives it: `mov ecx, 1` alone has no later read of
    /// `ecx`, where the whole line has the call's.
    #[test]
    fn a_line_and_its_start_are_counted_apart() {
        on_a_call_line(|ctx, factory, instrs| {
            let ecx = Key::Reg(Register::ECX);
            let whole = block_read_counts(ctx, factory, instrs);
            assert_eq!(whole[0].get(&ecx), Some(&1));
            let start = &instrs[..1];
            let counts = block_read_counts(ctx, factory, start);
            assert_eq!(*counts, *read_counts(ctx, factory, start));
            assert_eq!(counts[0].get(&ecx), Some(&0));
        });
    }

    /// Three calls to one callee ask the store once what it may write, over
    /// every pass of the decompile.
    #[test]
    fn calls_to_one_callee_ask_the_store_once() {
        let mut code = vec![
            0x48, 0x83, 0xec, 0x28, // ASM: sub rsp, 0x28
            0xe8, 0x37, 0x00, 0x00, 0x00, // ASM: call 0x1040
            0xe8, 0x32, 0x00, 0x00, 0x00, // ASM: call 0x1040
            0xe8, 0x2d, 0x00, 0x00, 0x00, // ASM: call 0x1040
            0x48, 0x83, 0xc4, 0x28, // ASM: add rsp, 0x28
            0xc3, // ASM: ret
        ];
        code.resize(0x40, 0xcc);
        code.extend([
            0xb8, 0x02, 0x00, 0x00, 0x00, // ASM: mov eax, 2
            0xc3, // ASM: ret
        ]);
        let p = Program::raw_x64(&code);
        let a = Analysis::compute(&p);
        let (asked, text) = on_a_worker(|| {
            ASKED.with(|c| c.set(0));
            let text = decompile(&p, &a, &Overlay::default(), 0x1000);
            (ASKED.with(std::cell::Cell::get), text)
        });
        let text = text.expect("decompiles");
        assert_eq!(text.matches("sub_1040()").count(), 3, "{text}");
        assert_eq!(asked, 1, "{text}");
    }

    /// Runs `check` over the lift's context of the entry at 0x1000 and an
    /// edit that changes what its callee may write.
    ///
    /// 0x1000 calls 0x1040, which calls 0x1080, which clears `r8`. The edit
    /// renames 0x1080 to the stack probe `__chkstk`.
    ///
    /// # Arguments
    ///
    /// * `check` - The check, given the program, the context and the edit.
    fn on_a_callee_chain(check: impl FnOnce(&Program, Ctx<'_>, &Edit)) {
        let mut code = vec![
            0xe8, 0x3b, 0x00, 0x00, 0x00, // ASM: call 0x1040
            0xc3, // ASM: ret
        ];
        code.resize(0x40, 0xcc);
        code.extend([
            0xe8, 0x3b, 0x00, 0x00, 0x00, // ASM: call 0x1080
            0xc3, // ASM: ret
        ]);
        code.resize(0x80, 0xcc);
        code.extend([
            0x45, 0x31, 0xc0, // ASM: xor r8d, r8d
            0xc3, // ASM: ret
        ]);
        let p = Program::raw_x64(&code);
        let a = Analysis::compute(&p);
        let before = Overlay::default();
        let mut after = before.clone();
        after.names.insert(0x1080, "__chkstk".to_owned());
        let edit = Edit::between(&a, &before, &after).expect("an edit of names");
        let entry = a.function(0x1000).expect("the entry is a function");
        let starts = entry.blocks.iter().map(|b| b.start).collect();
        check(&p, new_ctx(&p, &a, &before, entry, 64, starts, &[]), &edit);
    }

    /// The one ask of what a callee may write notes what the answer read,
    /// and a later ask in the same decompile notes nothing more.
    ///
    /// The rename must touch the first ask's read-set, and the read-set of
    /// a whole decompile of the caller on a fresh analysis.
    #[test]
    fn the_one_ask_of_a_callees_writes_notes_what_it_read() {
        on_a_callee_chain(|p, ctx, edit| {
            let (first, read) = recording(|| preserved_volatiles(&ctx, 0x1040));
            let (again, read_again) = recording(|| preserved_volatiles(&ctx, 0x1040));
            assert!(edit.touches(&read));
            assert!(read_again.is_empty());
            assert_eq!(first, again);
            assert!(!first.contains(&Key::Reg(Register::R8)), "{first:?}");
            let fresh = Analysis::compute(p);
            let overlay = Overlay::default();
            let (text, whole) = recording(|| decompile(p, &fresh, &overlay, 0x1000));
            assert!(edit.touches(&whole), "{text:?}");
        });
    }

    /// The one ask of what a callee takes notes what the answer read, and a
    /// later ask in the same decompile hands the same shape back and notes
    /// nothing more. A copy of the context asks the store again.
    #[test]
    fn the_one_ask_of_a_callees_shape_notes_what_it_read() {
        on_a_callee_chain(|_, ctx, _| {
            let ask = |ctx: &Ctx<'_>| {
                recording(|| callee_shape(ctx, 0x1040).expect("the callee has a shape"))
            };
            let (first, read) = ask(&ctx);
            let (again, read_again) = ask(&ctx);
            let (_, read_by_copy) = ask(&ctx.clone());
            assert!(!read.is_empty());
            assert!(read_again.is_empty());
            assert!(!read_by_copy.is_empty());
            assert!(std::sync::Arc::ptr_eq(&first, &again));
        });
    }

    /// A copy of the lift's context, a structure probe's or the replay's
    /// undo snapshot, keeps the arities learnt and asks the store again
    /// what a callee may write, noting what the answer read.
    #[test]
    fn a_copied_context_notes_a_callees_writes_again() {
        on_a_callee_chain(|_, mut ctx, edit| {
            ctx.memo.learn_arity(0x1040, (0, 0, false));
            let first = preserved_volatiles(&ctx, 0x1040);
            let copy = ctx.clone();
            let (again, read) = recording(|| preserved_volatiles(&copy, 0x1040));
            assert!(edit.touches(&read));
            assert_eq!(first, again);
            assert_eq!(copy.memo.arity(0x1040), Some((0, 0, false)));
        });
    }
}
