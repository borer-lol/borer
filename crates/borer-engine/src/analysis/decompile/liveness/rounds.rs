//! When a block's lift would only repeat its last one: what a lift reads that
//! changes while the dataflow runs, beside the block's own state.

use super::{Fact, Live, SlotRec, block_facts, carry_flags};
use crate::analysis::decompile::Ctx;
use crate::analysis::decompile::arch::Lifter;
use crate::analysis::decompile::lift::region::Asked;
use crate::analysis::decompile::lift::{self, Env};

#[cfg(test)]
thread_local! {
    /// The blocks [`Start::run`] lifted on this thread, by index: a test's
    /// evidence of how often each was. [`Start::check`] counts none.
    static LIFTED: std::cell::RefCell<Vec<usize>> = const { std::cell::RefCell::new(Vec::new()) };
    /// Lifts every block again, as if no lift ever repeated another: the
    /// plain answer a test holds the shorter way to.
    static PLAIN: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// What one round of the dataflow found, per block.
#[derive(Debug)]
pub(in crate::analysis::decompile) struct Round {
    /// The state at each block's entry.
    pub(in crate::analysis::decompile) ins: Vec<Env>,
    /// Which blocks the round reached.
    pub(in crate::analysis::decompile) processed: Vec<bool>,
    /// What each block's lift recorded.
    pub(in crate::analysis::decompile) recorded: Vec<SlotRec>,
    /// The equality fact each block ran under.
    pub(in crate::analysis::decompile) assumes: Vec<Option<Fact>>,
}

/// The rest of each block's last lift in a round, which only the next round
/// reads ([`Round::take`]).
#[derive(Debug)]
pub(in crate::analysis::decompile) struct Lifts {
    /// The state at each block's end.
    pub(super) outs: Vec<Env>,
    /// What each block last ran under; `None` for one that never ran, or is
    /// owed a lift that carries its flags another way.
    pub(super) ran: Vec<Option<Ran>>,
}

impl Round {
    /// Tells whether a round's lifts may hold in the next: nothing was
    /// settled between the two that a lift reads without saying so.
    ///
    /// Those are the slots solved as floats, which a constant's store
    /// follows, the parameters that arrive as floats and the slots the
    /// function's handlers read.
    ///
    /// # Arguments
    ///
    /// * `ctx` - Per-function state.
    pub(super) fn holds(ctx: &Ctx<'_>) -> bool {
        ctx.frame.floats().next().is_none()
            && ctx.float_params.is_empty()
            && ctx.handler_slots.is_empty()
    }

    /// Takes a block's last lift out of this round, for the next round to
    /// keep where lifting the block again would repeat it.
    ///
    /// Whether it is kept or not, the round holds nothing of the block
    /// after, so two rounds are never held whole.
    ///
    /// # Arguments
    ///
    /// * `lifts` - The rest of this round's lifts.
    /// * `b` - The block.
    /// * `at_entry` - The state the next round enters it with, and the
    ///   equality fact it runs under there.
    /// * `now` - What the lift would run under.
    ///
    /// # Returns
    ///
    /// The lift, or `None` when it has to be done: this round lifted the
    /// block from another state or under other facts, or the lift asked what
    /// is read after the block, which only the next round knows.
    pub(super) fn take(
        &mut self,
        lifts: &mut Lifts,
        b: usize,
        (at_entry, assume): (&Env, Option<Fact>),
        now: &Ran,
    ) -> Option<Lifted> {
        let was = std::mem::replace(&mut self.ins[b], Env::unknown());
        let out = std::mem::replace(&mut lifts.outs[b], Env::unknown());
        let record = std::mem::take(&mut self.recorded[b]);
        let last = lifts.ran[b].take()?;
        let same = last.repeats(now)
            && !last.asked.past_calls
            && !(out.rounding.sp || out.rounding.fp)
            && self.assumes[b] == assume
            && was == *at_entry;
        same.then(|| Lifted {
            ran: last.under(now.floor),
            record,
            out,
        })
    }
}

/// One block's lift, as the dataflow keeps it.
pub(super) struct Lifted {
    /// What it ran under.
    pub(super) ran: Ran,
    /// What it recorded.
    pub(super) record: SlotRec,
    /// The state at the block's end.
    pub(super) out: Env,
}

/// Where one lift of a block starts from.
pub(super) struct Start<'s, L: Lifter> {
    /// Per block, its decoded instructions.
    pub(super) code: &'s [Vec<L::Insn>],
    /// Per block, its successors.
    pub(super) succs: &'s [Vec<usize>],
    /// Per block, its predecessors.
    pub(super) preds: &'s [Vec<usize>],
    /// The liveness oracle.
    pub(super) live: &'s Live,
    /// Per block, the equality fact it runs under.
    pub(super) assumes: &'s [Option<Fact>],
    /// The block.
    pub(super) b: usize,
    /// The state at its entry.
    pub(super) at_entry: &'s Env,
    /// What the lift runs under.
    pub(super) now: Ran,
}

impl<L: Lifter> Start<'_, L> {
    /// Returns the block's lift: the one the round before leaves it, else a
    /// fresh one.
    ///
    /// # Arguments
    ///
    /// * `ctx` - Per-function state.
    /// * `earlier` - The round before, where its lifts may hold.
    pub(super) fn run(&self, ctx: &mut Ctx<'_>, earlier: Option<&mut (Round, Lifts)>) -> Lifted {
        let under = (self.at_entry, self.assumes[self.b]);
        if let Some(kept) =
            earlier.and_then(|(round, lifts)| round.take(lifts, self.b, under, &self.now))
        {
            self.check(ctx, &kept.ran, &kept.record, &kept.out);
            return kept;
        }
        #[cfg(test)]
        LIFTED.with(|l| l.borrow_mut().push(self.b));
        self.lift(ctx)
    }

    /// Lifts the block, again when its flags need another way to its
    /// successors ([`carry_flags`]).
    ///
    /// # Arguments
    ///
    /// * `ctx` - Per-function state.
    fn lift(&self, ctx: &mut Ctx<'_>) -> Lifted {
        let (code, succs, preds) = (self.code, self.succs, self.preds);
        let b = self.b;
        loop {
            let mut env = self.at_entry.clone();
            let facts = block_facts::<L>(ctx, code, succs, self.live, self.assumes, b);
            let before = b.checked_sub(1).map(|p| code[p].as_slice());
            let out = L::exec_block(
                ctx,
                &code[b],
                before,
                &mut env,
                lift::Pass::Dataflow,
                None,
                facts,
            );
            if !carry_flags::<L>(ctx, code, succs, preds, b, out.local_flags) {
                return Lifted {
                    ran: Ran {
                        asked: out.asked,
                        ..self.now
                    },
                    record: SlotRec::of(ctx.program, out, env.escapes),
                    out: env,
                };
            }
        }
    }

    /// Holds a lift that is kept to the fresh one it stands for, in a build
    /// with debug assertions ([`lift::lifted_again`]); any other build does
    /// nothing.
    ///
    /// # Arguments
    ///
    /// * `ctx` - Per-function state.
    /// * `ran` - What the kept lift ran under.
    /// * `record` - What it recorded.
    /// * `out` - The state it left at the block's end. Its rounding may join
    ///   that of lifts before it ([`Env::settle`]).
    pub(super) fn check(&self, ctx: &mut Ctx<'_>, ran: &Ran, record: &SlotRec, out: &Env) {
        let at = self.code[self.b].first().map_or(0, L::start);
        let Some(fresh) = lift::lifted_again(ctx, at, |copy| self.lift(copy)) else {
            return;
        };
        debug_assert!(
            fresh.out == *out,
            "block {at:#x} kept the state {out:?}, its lift gives {:?}",
            fresh.out
        );
        let (kept, new) = (out.rounding, fresh.out.rounding);
        let joined = kept.join(new);
        debug_assert!(
            (joined.sp, joined.fp) == (kept.sp, kept.fp),
            "block {at:#x} kept {kept:?}, its lift gives {new:?}"
        );
        debug_assert!(
            fresh.record.repeats(record),
            "block {at:#x} kept the record {record:?}, its lift gives {:?}",
            fresh.record
        );
        debug_assert!(
            fresh.ran.asked == ran.asked,
            "block {at:#x} kept {ran:?}, its lift gives {:?}",
            fresh.ran
        );
        let arities = L::arities_read(ctx, &self.code[self.b]);
        debug_assert!(
            self.now.beside.arities == arities,
            "block {at:#x} had {:?}, its lift leaves {arities} arities known",
            self.now
        );
    }
}

impl SlotRec {
    /// Tells whether two runs of a block recorded the same.
    ///
    /// The slots in `uses` and `defs` are those of `reads` and `stores`,
    /// until [`widen_slots`](super::widen_slots) widens them, as one of the two may have been.
    ///
    /// # Arguments
    ///
    /// * `other` - What the other run recorded.
    fn repeats(&self, other: &Self) -> bool {
        let Self {
            uses: _,
            defs: _,
            reads,
            stores,
            frame_reads,
            branch_const,
            switch_const,
            switch_dest,
            branch,
            flag_src,
            escapes,
            depths,
        } = self;
        *reads == other.reads
            && *stores == other.stores
            && frame_reads.same_accesses(&other.frame_reads)
            && *branch_const == other.branch_const
            && *switch_const == other.switch_const
            && *switch_dest == other.switch_dest
            && *branch == other.branch
            && *flag_src == other.flag_src
            && *escapes == other.escapes
            && *depths == other.depths
    }
}

/// What a block's lift ran under, beside its entry state and its facts.
#[derive(Debug, Clone, Copy)]
pub(super) struct Ran {
    /// The escape floor before the lift.
    pub(super) floor: Option<i64>,
    /// How often a register's type had changed before the lift
    /// ([`RegTypes::changes`](crate::analysis::decompile::reg_types::RegTypes::changes)).
    types: usize,
    /// The rest of what other blocks' lifts change.
    beside: Beside,
    /// What the lift asked.
    asked: Asked,
}

/// What any lift may read that other blocks' lifts change and that no
/// [`Asked`] tells apart.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Beside {
    /// The stack and the frame pointer's rounding at the block's entry
    /// ([`lift::Rounding`]), which the states' own equality leaves out.
    rounded: (bool, bool),
    /// Where an address reaches the stack parameters from
    /// (`Frame::reaches_parameters_from`).
    parameters_from: i64,
    /// How many of the block's calls had a callee of known arity, by which
    /// its later reads were counted ([`Lifter::arities_read`]).
    arities: usize,
}

impl Ran {
    /// Returns what a lift from `at_entry` would run under now, asking
    /// nothing yet.
    ///
    /// # Arguments
    ///
    /// * `ctx` - Per-function state.
    /// * `at_entry` - The state at the block's entry.
    /// * `instrs` - The block's instructions.
    pub(super) fn now<L: Lifter>(ctx: &Ctx<'_>, at_entry: &Env, instrs: &[L::Insn]) -> Self {
        Self {
            floor: ctx.escape_floor,
            types: ctx.reg_ty.changes(),
            beside: Beside {
                rounded: (at_entry.rounding.sp, at_entry.rounding.fp),
                parameters_from: ctx.frame.reaches_parameters_from(ctx.conv),
                arities: L::arities_read(ctx, instrs),
            },
            asked: Asked::default(),
        }
    }

    /// Returns this under another escape floor, which the lift did not ask.
    ///
    /// # Arguments
    ///
    /// * `floor` - The floor.
    pub(super) fn under(self, floor: Option<i64>) -> Self {
        Self { floor, ..self }
    }

    /// Tells whether a lift under `now`, from the same entry state and facts,
    /// would give what this one gave and note nothing it did not.
    ///
    /// A lift that read or replaced a register's type repeats only while no
    /// type changed since before it, its own notes among them.
    ///
    /// # Arguments
    ///
    /// * `now` - What the lift would run under.
    pub(super) fn repeats(&self, now: &Self) -> bool {
        #[cfg(test)]
        if PLAIN.with(std::cell::Cell::get) {
            return false;
        }
        (!self.asked.floor || self.floor == now.floor)
            && (!self.asked.types || self.types == now.types)
            && self.beside == now.beside
    }
}

#[cfg(test)]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
mod tests {
    use std::collections::BTreeMap;
    use std::sync::Arc;

    use super::super::{block_assumptions, dataflow, flag_readers, settle_slots};
    use super::{Ctx, LIFTED, Lifter, Lifts, Live, PLAIN, Ran, Round, lift};
    use crate::analysis::decompile::arch::{A32, X86};
    use crate::analysis::decompile::expr::{Expr, Key, Ty};
    use crate::analysis::decompile::frame::{Access, Frame};
    use crate::analysis::decompile::guarded::Plan;
    use crate::analysis::decompile::replay::{Replayed, replay_function};
    use crate::analysis::decompile::verify::function_ctx;
    use crate::analysis::decompile::verify_testing::{AT, image, on_a_worker};
    use crate::analysis::decompile::{WHOLE, decompile};
    use crate::analysis::reads::{Reads, recording};
    use crate::analysis::{Analysis, Overlay};
    use crate::isa::x86::Register;
    use crate::program::{Arch, Program};

    /// What a function gives with lifts kept, or without.
    struct Given {
        /// The blocks the dataflow lifted, by index.
        blocks: Vec<usize>,
        /// The text.
        text: String,
        /// What the decompile read.
        reads: Arc<Reads>,
        /// What the replay of the text found.
        replayed: Replayed,
    }

    /// Decompiles and replays the function at [`AT`] of `body`, with one
    /// that stores through its first argument at 0x1040.
    ///
    /// # Arguments
    ///
    /// * `body` - The function's code, at most 0x40 bytes.
    /// * `plain` - Lift every block again, as [`PLAIN`] says.
    fn given(body: &[u8], plain: bool) -> Given {
        let mut code = body.to_vec();
        code.resize(0x40, 0xcc);
        code.extend([
            0xc7, 0x01, 0x05, 0x00, 0x00, 0x00, // ASM: mov dword [rcx], 5
            0xc3, // ASM: ret
        ]);
        let p = Program::raw_x64(&code);
        let a = Analysis::compute(&p);
        on_a_worker(|| {
            PLAIN.with(|c| c.set(plain));
            let (text, reads) = recording(|| decompile(&p, &a, &Overlay::default(), AT));
            Given {
                blocks: LIFTED.with(std::cell::RefCell::take),
                text: text.expect("decompiles"),
                reads,
                replayed: replay_function(&p, &a, AT, 1),
            }
        })
    }

    /// Builds a program of a routine at [`AT`] out of its bytes.
    ///
    /// # Arguments
    ///
    /// * `arch` - The instruction set.
    /// * `bytes` - The code.
    fn placed(arch: Arch, bytes: &[u8]) -> Program {
        let mut code = bytes.to_vec();
        code.resize(bytes.len().next_multiple_of(4), 0xcc);
        let words = code.as_chunks::<4>().0.iter().copied();
        image(arch, &words.map(u32::from_le_bytes).collect::<Vec<_>>())
    }

    /// Returns how often each of `n` blocks was lifted on this thread since
    /// the last ask.
    ///
    /// # Arguments
    ///
    /// * `n` - How many blocks the function has.
    fn times(n: usize) -> Vec<usize> {
        let lifted = LIFTED.with(std::cell::RefCell::take);
        (0..n)
            .map(|b| lifted.iter().filter(|&&x| x == b).count())
            .collect()
    }

    /// Runs both dataflow rounds over the function at [`AT`].
    ///
    /// # Arguments
    ///
    /// * `p` - The program.
    /// * `between` - Looks at or changes what the first round leaves the
    ///   second.
    ///
    /// # Returns
    ///
    /// How often each round lifted each block.
    fn both_rounds<L: Lifter>(
        p: &Program,
        between: impl FnOnce(&mut Ctx<'_>, &mut Round, &mut Lifts),
    ) -> [Vec<usize>; 2] {
        let a = Analysis::compute(p);
        let overlay = Overlay::default();
        let f = a.function(AT).expect("the entry is a function");
        let mut ctx = function_ctx(p, &a, &overlay, f);
        ctx.symbolic_only = false;
        let code = L::decode_blocks(&ctx, f);
        let (succs, entry) = lift::edges(f);
        let mut preds = vec![Vec::new(); code.len()];
        for (b, next) in succs.iter().enumerate() {
            for &s in next {
                preds[s].push(b);
            }
        }
        let shape = L::shape(&mut ctx, f, &code, &succs, entry);
        ctx.conv = shape.conv;
        ctx.params.clone_from(&shape.params);
        ctx.flag_readers = flag_readers::<L>(&code);
        let mut live = Live::of::<L>(&ctx, &code, &succs).expect("nothing cancels it");
        times(0);
        let (mut round, mut lifts) =
            dataflow::<L>(&mut ctx, &code, &succs, &preds, &live, &[], None);
        let first = times(code.len());
        ctx.frame.solve(&overlay.choices);
        settle_slots(
            &mut ctx,
            &mut live,
            &mut round.recorded,
            &succs,
            &Plan::default(),
        )
        .expect("nothing cancels it");
        let edges = block_assumptions::<L>(&ctx, &code, &preds, &round.recorded);
        between(&mut ctx, &mut round, &mut lifts);
        let earlier = Some((round, lifts));
        dataflow::<L>(&mut ctx, &code, &succs, &preds, &live, &edges, earlier);
        [first, times(code.len())]
    }

    /// Hands out a local's address in its third block, after two blocks
    /// without a call.
    const HANDS_OUT_A_LOCAL: [u8; 25] = [
        0x48, 0x83, 0xec, 0x38, // ASM: sub rsp, 0x38
        0x85, 0xc9, // ASM: test ecx, ecx
        0x74, 0x02, // ASM: je 0x100a
        0xff, 0xc1, // ASM: inc ecx
        0x48, 0x8d, 0x4c, 0x24, 0x20, // ASM: lea rcx, [rsp+0x20]
        0xe8, 0x2c, 0x00, 0x00, 0x00, // ASM: call 0x1040
        0x48, 0x83, 0xc4, 0x38, // ASM: add rsp, 0x38
        0xc3, // ASM: ret
    ];

    /// A block that makes no call is not lifted again when a later one hands
    /// out a local's address, which only a call asks about. The block with
    /// the call is.
    #[test]
    fn a_lowered_floor_lifts_again_only_the_block_that_asked_it() {
        let mut code = HANDS_OUT_A_LOCAL.to_vec();
        code.resize(0x40, 0xcc);
        code.extend([
            0xc7, 0x01, 0x05, 0x00, 0x00, 0x00, // ASM: mov dword [rcx], 5
            0xc3, // ASM: ret
        ]);
        let [first, second] = both_rounds::<X86>(&placed(Arch::X86_64, &code), |ctx, _, _| {
            assert!(ctx.escape_floor.is_some(), "no address escaped");
        });
        assert_eq!(first, [1, 1, 2, 1]);
        assert_eq!(second[..2], [0, 0], "{second:?}");
    }

    /// Returns what the second block's last lift of the first round ran
    /// under.
    ///
    /// # Arguments
    ///
    /// * `lifts` - The round's lifts.
    fn second_ran(lifts: &mut Lifts) -> &mut Ran {
        lifts.ran[1].as_mut().expect("the second block ran")
    }

    /// One change between the rounds: its name, the change, and how often
    /// the second round then lifts each of three blocks.
    type Trip = (
        &'static str,
        fn(&mut Ctx<'_>, &mut Round, &mut Lifts),
        [usize; 3],
    );

    /// Three blocks whose lifts ask nothing, and whose join reads nothing
    /// the blocks before it hold.
    const THREE_BLOCKS: [u8; 9] = [
        0x85, 0xc9, // ASM: test ecx, ecx
        0x74, 0x02, // ASM: je 0x1006
        0xff, 0xc1, // ASM: inc ecx
        0x31, 0xc0, // ASM: xor eax, eax
        0xc3, // ASM: ret
    ];

    /// Each condition a lift is kept under keeps none when it alone fails:
    /// one of the function's for every block, one of a block's for that
    /// block. With none failing, every lift is kept.
    #[test]
    fn each_condition_alone_lifts_a_block_again() {
        let p = placed(Arch::X86_64, &THREE_BLOCKS);
        let trips: [Trip; 15] = [
            ("nothing", |_, _, _| {}, [0, 0, 0]),
            (
                "a float slot",
                |ctx, _, _| {
                    ctx.frame = Frame::default();
                    ctx.frame.note(-8, Access::Load(Ty::F64));
                    ctx.frame.solve(&ctx.overlay.choices);
                    assert_eq!(ctx.frame.floats().count(), 1);
                },
                [1, 1, 1],
            ),
            (
                "a float parameter",
                |ctx, _, _| ctx.float_params = Arc::new(BTreeMap::from([(0, Ty::F64)])),
                [1, 1, 1],
            ),
            (
                "a handler's slot",
                |ctx, _, _| {
                    ctx.handler_slots.insert(-8);
                },
                [1, 1, 1],
            ),
            (
                "a register's type, asked",
                |ctx, _, lifts| {
                    ctx.reg_ty.note(Key::Reg(Register::XMM0), Ty::F64);
                    second_ran(lifts).asked.types = true;
                },
                [0, 1, 0],
            ),
            (
                "the entry state",
                |_, round, _| {
                    let rbx = Key::Reg(Register::RBX);
                    round.ins[1].vals.insert(rbx, Expr::Const(5));
                },
                [0, 1, 0],
            ),
            (
                "the equality fact",
                |_, round, _| {
                    round.assumes[1] = Some((Key::Reg(Register::RBX), 5, WHOLE));
                },
                [0, 1, 0],
            ),
            (
                "the rounding at the entry",
                |_, _, lifts| second_ran(lifts).beside.rounded.1 = true,
                [0, 1, 0],
            ),
            (
                "the rounding at the end",
                |_, _, lifts| lifts.outs[1].rounding.sp = true,
                [0, 1, 0],
            ),
            (
                "where the parameters are reached from",
                |_, _, lifts| second_ran(lifts).beside.parameters_from -= 8,
                [0, 1, 0],
            ),
            (
                "the arities learnt",
                |_, _, lifts| second_ran(lifts).beside.arities += 1,
                [0, 1, 0],
            ),
            (
                "the slots read later",
                |_, _, lifts| second_ran(lifts).asked.past_calls = true,
                [0, 1, 0],
            ),
            (
                "another floor, asked",
                |_, _, lifts| {
                    second_ran(lifts).floor = Some(-8);
                    second_ran(lifts).asked.floor = true;
                },
                [0, 1, 0],
            ),
            (
                "another floor, not asked",
                |_, _, lifts| second_ran(lifts).floor = Some(-8),
                [0, 0, 0],
            ),
            ("a lift owed", |_, _, lifts| lifts.ran[1] = None, [0, 1, 0]),
        ];
        let wrong: Vec<_> = trips
            .into_iter()
            .map(|(name, trip, want)| (name, both_rounds::<X86>(&p, trip), want))
            .filter(|(_, rounds, want)| rounds[0] != [1, 1, 1] || rounds[1] != *want)
            .collect();
        assert!(
            wrong.is_empty(),
            "(change, lifts per round, lifts wanted in the second): {wrong:?}"
        );
    }

    /// A block entered before the join after it is met holds a value the
    /// block before it assigns for that join, and loses it once the join is
    /// met.
    ///
    /// Each round lifts it from both states, since the second reaches it
    /// with the first of them. The blocks around it are kept.
    #[test]
    fn a_block_beside_a_join_is_lifted_from_both_its_states_again() {
        let code = [
            0x85, 0xc9, // ASM: test ecx, ecx
            0x74, 0x02, // ASM: je 0x1006
            0xff, 0xc1, // ASM: inc ecx
            0x89, 0xc8, // ASM: mov eax, ecx
            0xc3, // ASM: ret
        ];
        let rounds = both_rounds::<X86>(&placed(Arch::X86_64, &code), |_, _, _| {});
        assert_eq!(rounds, [[1, 2, 1], [0, 2, 0]]);
    }

    /// A call that takes the frame above it asks which slots are read after,
    /// which only the second round knows.
    ///
    /// `edx` is stored in the home area of the call, whose callee does
    /// something: a call of a bare `ret` is left out and asks nothing.
    #[test]
    fn a_call_that_loses_a_slot_is_lifted_again() {
        let mut code = vec![
            0x48, 0x83, 0xec, 0x28, // ASM: sub rsp, 0x28
            0x89, 0x14, 0x24, // ASM: mov [rsp], edx
            0xe8, 0x34, 0x00, 0x00, 0x00, // ASM: call 0x1040
            0x48, 0x83, 0xc4, 0x28, // ASM: add rsp, 0x28
            0xc3, // ASM: ret
        ];
        code.resize(0x40, 0xcc);
        code.extend([
            0xc7, 0x01, 0x05, 0x00, 0x00, 0x00, // ASM: mov dword [rcx], 5
            0xc3, // ASM: ret
        ]);
        let [first, second] = both_rounds::<X86>(&placed(Arch::X86_64, &code), |ctx, _, lifts| {
            let ran = lifts.ran[0].expect("the block ran");
            assert!(
                ran.asked.past_calls,
                "block 0 {ran:?} left {:?}",
                lifts.outs[0]
            );
            assert_eq!(ran.floor, ctx.escape_floor, "block 0 {ran:?}");
        });
        assert_eq!([first[0], second[0]], [1, 1], "{first:?} {second:?}");
    }

    /// A lift that only notes a register's float type is kept: noted again,
    /// the type stays.
    #[test]
    fn a_lift_that_types_a_register_is_kept() {
        let code = [
            0xf2, 0x0f, 0x2a, 0xc1, // ASM: cvtsi2sd xmm0, ecx
            0xf2, 0x0f, 0x58, 0xc0, // ASM: addsd xmm0, xmm0
            0xc3, // ASM: ret
        ];
        let rounds = both_rounds::<X86>(&placed(Arch::X86_64, &code), |ctx, _, _| {
            assert_ne!(ctx.reg_ty.changes(), 0, "no register has a type");
            assert_eq!(ctx.frame.floats().count(), 0, "{:?}", ctx.frame);
        });
        assert_eq!(rounds, [[1], [0]]);
    }

    /// A block that reads a register's type is lifted again once a later
    /// block noted one: `xmm6` converts as a float only from then on.
    #[test]
    fn a_lift_that_read_a_registers_type_is_not_kept_past_a_note() {
        let code = [
            0xf2, 0x0f, 0x2c, 0xc6, // ASM: cvttsd2si eax, xmm6
            0x85, 0xc9, // ASM: test ecx, ecx
            0x74, 0x04, // ASM: je 0x100c
            0xf2, 0x0f, 0x2a, 0xf1, // ASM: cvtsi2sd xmm6, ecx
            0xc3, // ASM: ret
        ];
        let [first, second] = both_rounds::<X86>(&placed(Arch::X86_64, &code), |ctx, _, lifts| {
            let ran = lifts.ran[0].expect("the block ran");
            assert!(ran.asked.types, "block 0 {ran:?}");
            assert_eq!((ran.types, ctx.reg_ty.changes()), (0, 1), "block 0 {ran:?}");
        });
        assert_eq!([first[0], second[0]], [1, 1], "{first:?} {second:?}");
    }

    /// A loop's body is first reached in the second round as in the first,
    /// before its back edge says what it changes, so it is lifted as often.
    /// What runs before the loop is kept.
    #[test]
    fn a_loop_is_lifted_from_its_first_state_again() {
        let code = [
            0x31, 0xc0, // ASM: xor eax, eax
            0x01, 0xc8, // ASM: add eax, ecx
            0xff, 0xc9, // ASM: dec ecx
            0x75, 0xfa, // ASM: jnz 0x1002
            0xc3, // ASM: ret
        ];
        let [first, second] = both_rounds::<X86>(&placed(Arch::X86_64, &code), |_, _, _| {});
        assert_eq!(second[0], 0, "{first:?} {second:?}");
        assert!(first[1] > 1, "{first:?}");
        assert_eq!(second[1], first[1], "{first:?} {second:?}");
    }

    /// A block an equality branch leads to runs under a fact only the second
    /// round has. The blocks around it are kept.
    #[test]
    fn a_block_with_a_new_fact_is_lifted_again() {
        let code = [
            0x48, 0x83, 0xf9, 0x07, // ASM: cmp rcx, 7
            0x75, 0x05, // ASM: jne 0x100b
            0x48, 0x8d, 0x41, 0x01, // ASM: lea rax, [rcx+1]
            0xc3, // ASM: ret
            0x48, 0x89, 0xc8, // ASM: mov rax, rcx
            0xc3, // ASM: ret
        ];
        let rounds = both_rounds::<X86>(&placed(Arch::X86_64, &code), |_, _, _| {});
        assert_eq!(rounds, [[1, 1, 1], [0, 1, 0]]);
    }

    /// A block that rounds the stack pointer is lifted again.
    #[test]
    fn a_block_that_rounds_the_stack_is_lifted_again() {
        let code = [
            0x48, 0x83, 0xec, 0x18, // ASM: sub rsp, 0x18
            0x48, 0x83, 0xe4, 0xf0, // ASM: and rsp, -16
            0xc3, // ASM: ret
        ];
        let rounds = both_rounds::<X86>(&placed(Arch::X86_64, &code), |_, _, lifts| {
            assert!(lifts.outs[0].rounding.sp, "{:?}", lifts.outs[0].rounding);
        });
        assert_eq!(rounds, [[1], [1]]);
    }

    /// A 32-bit block lifted before a callee's arity was learnt is lifted
    /// again, since its later reads may count otherwise. The block after the
    /// calls is kept.
    #[test]
    fn a_32_bit_block_lifted_before_an_arity_is_lifted_again() {
        let mut code = vec![
            0xe8, 0x3b, 0x00, 0x00, 0x00, // ASM: call 0x1040
            0xc3, // ASM: ret
        ];
        code.resize(0x40, 0xcc);
        code.extend([
            0x31, 0xc0, // ASM: xor eax, eax
            0xc3, // ASM: ret
        ]);
        let rounds = both_rounds::<X86>(&placed(Arch::X86, &code), |ctx, _, lifts| {
            let ran = lifts.ran[0].expect("the block ran");
            let call = ctx.decode(AT).expect("the call");
            assert_eq!(
                (ran.beside.arities, lift::arities_read(ctx, &[call])),
                (0, 1),
                "block 0 {ran:?}"
            );
            assert!(!ran.asked.past_calls, "block 0 {ran:?}");
        });
        assert_eq!(rounds, [[1, 1], [1, 0]]);
    }

    /// A 32-bit block without a call is kept when a later one learns its
    /// callee's arity. The block with the call is lifted again.
    #[test]
    fn a_32_bit_block_without_a_call_is_kept_past_an_arity() {
        let mut code = vec![
            0x85, 0xc9, // ASM: test ecx, ecx
            0x74, 0x05, // ASM: je 0x1009
            0xe8, 0x37, 0x00, 0x00, 0x00, // ASM: call 0x1040
            0xc3, // ASM: ret
        ];
        code.resize(0x40, 0xcc);
        code.extend([
            0x31, 0xc0, // ASM: xor eax, eax
            0xc3, // ASM: ret
        ]);
        let [first, second] = both_rounds::<X86>(&placed(Arch::X86, &code), |ctx, _, _| {
            let call = ctx.decode(AT + 4).expect("the call");
            assert_eq!(lift::arities_read(ctx, &[call]), 1);
        });
        assert_eq!(first[..2], [1, 1], "{first:?}");
        assert_eq!(second[..2], [0, 1], "{second:?}");
    }

    /// An arm32 prologue that saves a register right below the stack
    /// parameters moves where an address reaches them from, so the block is
    /// lifted again.
    #[test]
    fn a_register_saved_on_top_lifts_its_block_again() {
        let words = [
            0xe92d_4010, // ASM: push {r4, lr}
            0xe3a0_0001, // ASM: mov r0, #1
            0xe8bd_8010, // ASM: pop {r4, pc}
        ];
        let rounds = both_rounds::<A32>(&image(Arch::Arm, &words), |ctx, _, lifts| {
            let ran = lifts.ran[0].expect("the block ran");
            assert!(ctx.frame.saved_on_top, "{:?}", ctx.frame);
            assert_ne!(ran.beside.parameters_from, 0, "block 0 {ran:?}");
        });
        assert_eq!(rounds, [[1], [1]]);
    }

    /// Keeping lifts gives the text, the reads and the replay's findings
    /// that lifting every block again gives.
    ///
    /// In these bodies the second round knows more: which slots a call's
    /// arguments leave read, what an equality branch states, which slots
    /// hold floats, and what a loop changes.
    ///
    /// Each body is given with whether some lift of it is kept: none is
    /// where a slot holds a float.
    #[test]
    fn a_kept_lift_gives_what_a_fresh_one_does() {
        let bodies: [(bool, &[u8]); 6] = [
            (true, &HANDS_OUT_A_LOCAL),
            (
                true,
                &[
                    0x48, 0x83, 0xec, 0x38, // ASM: sub rsp, 0x38
                    0x89, 0x54, 0x24, 0x20, // ASM: mov [rsp+0x20], edx
                    0x48, 0x8d, 0x4c, 0x24, 0x20, // ASM: lea rcx, [rsp+0x20]
                    0xe8, 0x2e, 0x00, 0x00, 0x00, // ASM: call 0x1040
                    0x85, 0xc0, // ASM: test eax, eax
                    0x74, 0x04, // ASM: je 0x101a
                    0x8b, 0x44, 0x24, 0x20, // ASM: mov eax, [rsp+0x20]
                    0x48, 0x83, 0xc4, 0x38, // ASM: add rsp, 0x38
                    0xc3, // ASM: ret
                ],
            ),
            (
                true,
                &[
                    0x83, 0xf9, 0x07, // ASM: cmp ecx, 7
                    0x75, 0x04, // ASM: jne 0x1009
                    0x8d, 0x41, 0x01, // ASM: lea eax, [rcx+1]
                    0xc3, // ASM: ret
                    0x89, 0xc8, // ASM: mov eax, ecx
                    0xc3, // ASM: ret
                ],
            ),
            (
                true,
                &[
                    0x0f, 0x57, 0xc0, // ASM: xorps xmm0, xmm0
                    0xf2, 0x0f, 0x2a, 0xc1, // ASM: cvtsi2sd xmm0, ecx
                    0x85, 0xc9, // ASM: test ecx, ecx
                    0x74, 0x04, // ASM: je 0x100f
                    0xf2, 0x0f, 0x58, 0xc0, // ASM: addsd xmm0, xmm0
                    0xf2, 0x0f, 0x2c, 0xc0, // ASM: cvttsd2si eax, xmm0
                    0xc3, // ASM: ret
                ],
            ),
            (
                false,
                &[
                    0x48, 0x83, 0xec, 0x18, // ASM: sub rsp, 0x18
                    0xc7, 0x04, 0x24, 0x00, 0x00, 0x80,
                    0x3f, // ASM: mov dword [rsp], 0x3f800000
                    0x85, 0xc9, // ASM: test ecx, ecx
                    0x74, 0x05, // ASM: je 0x1014
                    0xf3, 0x0f, 0x11, 0x04, 0x24, // ASM: movss [rsp], xmm0
                    0xf3, 0x0f, 0x10, 0x04, 0x24, // ASM: movss xmm0, [rsp]
                    0x48, 0x83, 0xc4, 0x18, // ASM: add rsp, 0x18
                    0xc3, // ASM: ret
                ],
            ),
            (
                true,
                &[
                    0x31, 0xc0, // ASM: xor eax, eax
                    0x01, 0xc8, // ASM: add eax, ecx
                    0xff, 0xc9, // ASM: dec ecx
                    0x75, 0xfa, // ASM: jnz 0x1002
                    0xc3, // ASM: ret
                ],
            ),
        ];
        for (keeps, body) in bodies {
            let (kept, plain) = (given(body, false), given(body, true));
            assert_eq!(kept.text, plain.text);
            assert_eq!(kept.reads, plain.reads, "{}", kept.text);
            assert_eq!(kept.replayed, plain.replayed, "{}", kept.text);
            assert!(kept.replayed.checked > 0, "{}", kept.text);
            let fewer = kept.blocks.len() < plain.blocks.len();
            assert_eq!(fewer, keeps, "{:?} {:?}", kept.blocks, plain.blocks);
        }
    }
}
