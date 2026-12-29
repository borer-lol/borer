//! When a block's lift would only repeat its last one: what a lift reads that
//! changes while the dataflow runs, beside the block's own state.

use super::{Fact, Live, SlotRec, block_facts, carry_flags};
use crate::analysis::decompile::Ctx;
use crate::analysis::decompile::arch::Lifter;
use crate::analysis::decompile::lift::region::Asked;
use crate::analysis::decompile::lift::{self, Env, Rebase};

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
    /// The next round may reach a block from other states before the one this
    /// round ended with, so a lift made from another state stays here for a
    /// later visit. One that no visit can repeat is dropped at once
    /// ([`Ran::may_repeat`]).
    ///
    /// # Arguments
    ///
    /// * `lifts` - The rest of this round's lifts.
    /// * `ctx` - Per-function state, for which [`Round::holds`].
    /// * `b` - The block.
    /// * `at_entry` - The state the next round enters it with, and the
    ///   equality fact it runs under there.
    /// * `now` - What the lift would run under.
    ///
    /// # Returns
    ///
    /// The lift, or `None` when it has to be done: this round lifted the
    /// block from another state or under other facts, the lift asked what
    /// is read after the block, which only the next round knows, or it was
    /// taken before.
    pub(super) fn take(
        &mut self,
        lifts: &mut Lifts,
        ctx: &Ctx<'_>,
        b: usize,
        (at_entry, assume): (&Env, Option<Fact>),
        now: &Ran,
    ) -> Option<Lifted> {
        let rounding = lifts.outs[b].rounding;
        let last = lifts.ran[b]
            .filter(|last| last.may_repeat(ctx, b, now) && !(rounding.sp || rounding.fp));
        let Some(last) = last else {
            self.release(lifts, b);
            return None;
        };
        if !(last.repeats(ctx, now) && self.assumes[b] == assume && self.ins[b] == *at_entry) {
            lifts.ran[b] = Some(Ran {
                passed_over: true,
                ..last
            });
            return None;
        }
        let (record, out) = self.release(lifts, b);
        Some(Lifted {
            ran: Ran {
                passed_over: false,
                ..last.under(now.floor)
            },
            record,
            out,
        })
    }

    /// Lets go of all this round holds of a block's lift.
    ///
    /// # Arguments
    ///
    /// * `lifts` - The rest of this round's lifts.
    /// * `b` - The block.
    ///
    /// # Returns
    ///
    /// What the lift recorded and the state at the block's end.
    fn release(&mut self, lifts: &mut Lifts, b: usize) -> (SlotRec, Env) {
        lifts.ran[b] = None;
        self.ins[b] = Env::unknown();
        let out = std::mem::replace(&mut lifts.outs[b], Env::unknown());
        (std::mem::take(&mut self.recorded[b]), out)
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
            earlier.and_then(|(round, lifts)| round.take(lifts, ctx, self.b, under, &self.now))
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
            let rebase = facts.rebase_flags;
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
                        rebase,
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
        let arities = lift::arities_read(ctx);
        debug_assert!(
            self.now.beside.arities == arities,
            "block {at:#x} had {:?}, its lift learnt arities up to {arities}",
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
    /// The rest of what other blocks' lifts change.
    beside: Beside,
    /// What the lift asked.
    asked: Asked,
    /// How the block's flags left it.
    rebase: Option<Rebase>,
    /// Whether the round after this lift's lifted the block since, from
    /// another state.
    passed_over: bool,
}

/// What any lift may read that other blocks' lifts change and that no
/// [`Asked`] tells apart.
///
/// The types noted for registers ([`Ctx::reg_ty`]) are the one more such
/// fact: they are only ever added, so none now means none then.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Beside {
    /// The stack and the frame pointer's rounding at the block's entry
    /// ([`lift::Rounding`]), which the states' own equality leaves out.
    rounded: (bool, bool),
    /// Where an address reaches the stack parameters from
    /// (`Frame::reaches_parameters_from`).
    parameters_from: i64,
    /// How many callees' arities a block's later reads were counted by
    /// ([`lift::arities_read`]).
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
    pub(super) fn now(ctx: &Ctx<'_>, at_entry: &Env) -> Self {
        Self {
            floor: ctx.escape_floor,
            beside: Beside {
                rounded: (at_entry.rounding.sp, at_entry.rounding.fp),
                parameters_from: ctx.frame.reaches_parameters_from(ctx.conv),
                arities: lift::arities_read(ctx),
            },
            asked: Asked::default(),
            rebase: None,
            passed_over: false,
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

    /// Tells whether the next round may still reach the block with what makes
    /// a lift there repeat this one.
    ///
    /// The entry state, its rounding and the equality fact may come back.
    /// All else only moves away from what this lift ran under: the escape
    /// floor falls, arities and types are learnt, and a block is told once
    /// how its flags leave it, or told another way.
    ///
    /// A lift notes the types of its callees' results over those noted
    /// before. Another state's lift noted some since a passed over one, so
    /// that one stands only while no note ever replaced a different one.
    ///
    /// # Arguments
    ///
    /// * `ctx` - Per-function state.
    /// * `b` - The block.
    /// * `now` - What a lift would run under.
    fn may_repeat(&self, ctx: &Ctx<'_>, b: usize, now: &Self) -> bool {
        let entered_alike = Self {
            beside: Beside {
                rounded: self.beside.rounded,
                ..now.beside
            },
            ..*now
        };
        self.repeats(ctx, &entered_alike)
            && !self.asked.past_calls
            && self.rebase == ctx.rebase_flags[b]
            && (!self.passed_over || ctx.memo.results_replaced == 0)
    }

    /// Tells whether a lift under `now`, from the same entry state and facts,
    /// would give what this one gave and note nothing it did not.
    ///
    /// # Arguments
    ///
    /// * `ctx` - Per-function state.
    /// * `now` - What the lift would run under.
    pub(super) fn repeats(&self, ctx: &Ctx<'_>, now: &Self) -> bool {
        #[cfg(test)]
        if PLAIN.with(std::cell::Cell::get) {
            return false;
        }
        (!self.asked.floor || self.floor == now.floor)
            && self.beside == now.beside
            && ctx.reg_ty.is_empty()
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
    use super::{Ctx, Env, LIFTED, Lifter, Lifts, Live, PLAIN, Ran, Round, lift};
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
                "a register's type",
                |ctx, _, _| {
                    ctx.reg_ty.insert(Key::Reg(Register::XMM0), Ty::F64);
                },
                [1, 1, 1],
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
    /// The second round reaches it with both states too, lifts it from the
    /// first and keeps the lift of the second. The blocks around it are kept.
    #[test]
    fn a_block_beside_a_join_keeps_the_lift_of_its_last_state() {
        let code = [
            0x85, 0xc9, // ASM: test ecx, ecx
            0x74, 0x02, // ASM: je 0x1006
            0xff, 0xc1, // ASM: inc ecx
            0x89, 0xc8, // ASM: mov eax, ecx
            0xc3, // ASM: ret
        ];
        let rounds = both_rounds::<X86>(&placed(Arch::X86_64, &code), |_, _, _| {});
        assert_eq!(rounds, [[1, 2, 1], [0, 1, 0]]);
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

    /// A register the lift gave a float type stops its function's lifts from
    /// being kept, with no float in the frame.
    #[test]
    fn a_float_register_is_lifted_again() {
        let code = [
            0xf2, 0x0f, 0x2a, 0xc1, // ASM: cvtsi2sd xmm0, ecx
            0xf2, 0x0f, 0x58, 0xc0, // ASM: addsd xmm0, xmm0
            0xc3, // ASM: ret
        ];
        let rounds = both_rounds::<X86>(&placed(Arch::X86_64, &code), |ctx, _, _| {
            assert!(!ctx.reg_ty.is_empty(), "no register has a type");
            assert_eq!(ctx.frame.floats().count(), 0, "{:?}", ctx.frame);
        });
        assert_eq!(rounds, [[1], [1]]);
    }

    /// A loop's body is first reached in the second round as in the first,
    /// before its back edge says what it changes, so it is lifted from that
    /// state again.
    ///
    /// The lift of its last state is kept, as is what runs before the loop.
    #[test]
    fn a_loop_keeps_the_lift_of_its_last_state() {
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
        assert_eq!(second[1] + 1, first[1], "{first:?} {second:?}");
    }

    /// A lift passed over for another state stays for the state it was made
    /// from, is given once, and is dropped with its states once it cannot
    /// come back.
    #[test]
    fn a_lift_passed_over_is_held_until_it_is_taken_or_cannot_return() {
        let p = placed(Arch::X86_64, &THREE_BLOCKS);
        both_rounds::<X86>(&p, |ctx, round, lifts| {
            let own = round.ins[1].clone();
            let mut other = own.clone();
            other.vals.insert(Key::Reg(Register::RBX), Expr::Const(5));
            let now = Ran::now(ctx, &own);
            assert!(round.take(lifts, ctx, 1, (&other, None), &now).is_none());
            assert_eq!(round.ins[1], own);
            let kept = round.take(lifts, ctx, 1, (&own, None), &now);
            assert!(!kept.expect("the state came back").ran.passed_over);
            assert!(round.take(lifts, ctx, 1, (&own, None), &now).is_none());

            let own = round.ins[2].clone();
            let now = Ran::now(ctx, &own);
            assert!(round.take(lifts, ctx, 2, (&other, None), &now).is_none());
            ctx.memo.results_replaced += 1;
            assert!(round.take(lifts, ctx, 2, (&own, None), &now).is_none());
            assert!(lifts.ran[2].is_none());
            assert_eq!(round.ins[2], Env::unknown());
        });
    }

    /// A block a join asks to leave its flags another way, after the second
    /// round passed its kept lift over, is lifted again from the state that
    /// lift was made from.
    ///
    /// The change between the rounds forgets the ways the first one gave, so
    /// the second gives them anew and lifts as often as the first.
    #[test]
    fn a_kept_lift_is_dropped_once_its_flags_leave_another_way() {
        let own_flags = [
            0x85, 0xc9, // ASM: test ecx, ecx
            0x74, 0x02, // ASM: je 0x1006
            0xff, 0xc1, // ASM: inc ecx
            0x0f, 0x94, 0xc0, // ASM: sete al
            0x0f, 0xb6, 0xc0, // ASM: movzx eax, al
            0x01, 0xc8, // ASM: add eax, ecx
            0xc3, // ASM: ret
        ];
        let compared = [
            0x85, 0xc9, // ASM: test ecx, ecx
            0x74, 0x05, // ASM: je 0x1009
            0xff, 0xc1, // ASM: inc ecx
            0x83, 0xfa, 0x03, // ASM: cmp edx, 3
            0x0f, 0x94, 0xc0, // ASM: sete al
            0x0f, 0xb6, 0xc0, // ASM: movzx eax, al
            0x01, 0xc8, // ASM: add eax, ecx
            0xc3, // ASM: ret
        ];
        for code in [own_flags.as_slice(), &compared] {
            let [first, second] =
                both_rounds::<X86>(&placed(Arch::X86_64, code), |ctx, _, lifts| {
                    let ways = ctx.rebase_flags.clone();
                    assert!(ways[0].is_some() && ways[1].is_some(), "{ways:?}");
                    ctx.rebase_flags = Arc::new(vec![None; ways.len()]);
                    lifts.ran[0] = None;
                    second_ran(lifts).rebase = None;
                });
            assert!(first[1] > 1, "{first:?}");
            assert_eq!(second[..2], first[..2], "{code:x?}");
        }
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
            assert_eq!(
                (ran.beside.arities, lift::arities_read(ctx)),
                (0, 1),
                "block 0 {ran:?}"
            );
            assert!(!ran.asked.past_calls, "block 0 {ran:?}");
        });
        assert_eq!(rounds, [[1, 1], [1, 0]]);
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
    /// where a register holds a float.
    #[test]
    fn a_kept_lift_gives_what_a_fresh_one_does() {
        let bodies: [(bool, &[u8]); 5] = [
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
