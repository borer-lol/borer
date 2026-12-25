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
    /// Returns the block's lift.
    ///
    /// # Arguments
    ///
    /// * `ctx` - Per-function state.
    pub(super) fn run(&self, ctx: &mut Ctx<'_>) -> Lifted {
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
    /// with debug assertions; any other build does nothing.
    ///
    /// The fresh lift runs on a copy of the function's state, which it must
    /// leave as it was, and notes no read. It takes what the lift learnt
    /// once ([`lift::Memo`]) along, as a lift in place would find it. Once
    /// the request is cancelled an answer may be cut short, so nothing is
    /// compared.
    ///
    /// # Arguments
    ///
    /// * `ctx` - Per-function state.
    /// * `ran` - What the kept lift ran under.
    /// * `record` - What it recorded.
    /// * `out` - The state it left at the block's end. Its rounding may join
    ///   that of lifts before it ([`Env::settle`]).
    pub(super) fn check(&self, ctx: &mut Ctx<'_>, ran: &Ran, record: &SlotRec, out: &Env) {
        if !cfg!(debug_assertions) {
            return;
        }
        let mut copy = ctx.clone();
        std::mem::swap(&mut copy.memo, &mut ctx.memo);
        let fresh = crate::analysis::reads::unnoted(|| self.lift(&mut copy));
        std::mem::swap(&mut copy.memo, &mut ctx.memo);
        if crate::cancel::Cancel::raised() {
            return;
        }
        let at = self.code[self.b].first().map_or(0, L::start);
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
        let noted = noted_apart(&copy, ctx);
        debug_assert!(
            noted.is_empty(),
            "block {at:#x} kept a lift whose repetition changes {noted:?}"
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

/// Returns which of all a lift may note in a function's state differ between
/// two states: its votes on the frame, the temporaries it numbered, the ways
/// it gave flags and what it says of calls and results.
///
/// # Arguments
///
/// * `a` - One state.
/// * `b` - The other.
///
/// # Returns
///
/// The names of the fields of [`Ctx`] that differ.
fn noted_apart(a: &Ctx<'_>, b: &Ctx<'_>) -> Vec<&'static str> {
    [
        ("frame", a.frame == b.frame),
        ("escape_floor", a.escape_floor == b.escape_floor),
        ("tmp_count", a.tmp_count == b.tmp_count),
        ("rebase_flags", a.rebase_flags == b.rebase_flags),
        ("reg_ty", a.reg_ty == b.reg_ty),
        ("declared", a.declared == b.declared),
        ("globals", a.globals == b.globals),
        ("realigned", a.realigned == b.realigned),
        ("ret_bits", a.ret_bits == b.ret_bits),
        ("sites", a.sites == b.sites),
        ("vcalls", a.vcalls == b.vcalls),
        ("empty_calls", a.empty_calls == b.empty_calls),
        ("read_in_place", a.read_in_place == b.read_in_place),
        ("dispatches", a.dispatches == b.dispatches),
        (
            "pointer_dispatches",
            a.pointer_dispatches == b.pointer_dispatches,
        ),
        ("result_types", a.result_types == b.result_types),
        ("result_groups", a.result_groups == b.result_groups),
        ("effects", a.effects == b.effects),
    ]
    .into_iter()
    .filter_map(|(name, same)| (!same).then_some(name))
    .collect()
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
    use super::{LIFTED, PLAIN};
    use crate::analysis::decompile::decompile;
    use crate::analysis::decompile::verify_testing::{AT, on_a_worker};
    use crate::analysis::{Analysis, Overlay};
    use crate::program::Program;

    /// Decompiles the function at [`AT`] of `body`, with one that stores
    /// through its first argument at 0x1040.
    ///
    /// # Arguments
    ///
    /// * `body` - The function's code, at most 0x40 bytes.
    /// * `plain` - Lift every block again, as [`PLAIN`] says.
    ///
    /// # Returns
    ///
    /// The blocks the dataflow lifted, by index, and the text.
    fn lifted(body: &[u8], plain: bool) -> (Vec<usize>, String) {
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
            let text = decompile(&p, &a, &Overlay::default(), AT).expect("decompiles");
            (LIFTED.with(std::cell::RefCell::take), text)
        })
    }

    /// Hands out a local's address in its last block, after two blocks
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
    fn a_lowered_escape_floor_lifts_only_the_blocks_that_asked_it() {
        let (blocks, text) = lifted(&HANDS_OUT_A_LOCAL, false);
        let (every, plain) = lifted(&HANDS_OUT_A_LOCAL, true);
        let times = |blocks: &[usize], b: usize| blocks.iter().filter(|&&x| x == b).count();
        assert_eq!([0, 1].map(|b| times(&blocks, b)), [2, 2], "{blocks:?}");
        assert_eq!([0, 1].map(|b| times(&every, b)), [3, 3], "{every:?}");
        assert_eq!(times(&blocks, 2), times(&every, 2), "{blocks:?}");
        assert!(times(&blocks, 2) > 2, "{blocks:?}");
        assert_eq!(text, plain);
    }
}
