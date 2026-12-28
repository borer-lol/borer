//! Lifts the emission made and did not write, kept for the next lift of the
//! same block.
//!
//! The structurer lifts a block to see whether it folds into the condition
//! before it, and lifts it again to write it where it does not. A lift is a
//! function of the block's own state and of what the lifts before it noted
//! in [`Ctx`] ([`Noted`]), so it stands for the next one while neither moved.

use super::{BlockOut, Ctx, Env, lifted_again};

/// Most lifts held at once: a branch's two arms and the test each falls into.
const HELD_MAX: usize = 4;

#[cfg(test)]
thread_local! {
    /// How many lifts [`Lifted::held`] handed out on this thread.
    static REUSED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    /// Lifts every block again: the plain answer a test holds the shorter
    /// way to.
    static PLAIN: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// What a lift for the emission reads that the lifts before it change.
///
/// Every map here only gains entries and every other value moves one way
/// only, so two equal answers mean nothing moved between them.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::analysis::decompile) struct Noted {
    /// The temporaries numbered ([`Ctx::tmp_count`]).
    temporaries: u32,
    /// How many variables are declared, the stack slots among them.
    declared: usize,
    /// How many globals have a type.
    globals: usize,
    /// How many callees' arities are learnt.
    arities: usize,
    /// How often a callee's result was noted as something else
    /// ([`Memo::results_replaced`](super::Memo::results_replaced)).
    replaced: usize,
    /// The lowest stack offset whose address escaped.
    escape_floor: Option<i64>,
    /// Whether a register is saved right below the stack parameters.
    saved_on_top: bool,
}

impl Noted {
    /// Returns what a lift made now would read.
    ///
    /// # Arguments
    ///
    /// * `ctx` - Per-function state.
    ///
    /// # Returns
    ///
    /// `None` once a register's type is noted: a later lift may replace one,
    /// which no count tells.
    pub(in crate::analysis::decompile) fn of(ctx: &Ctx<'_>) -> Option<Self> {
        (ctx.reg_ty.changes() == 0).then(|| Self {
            temporaries: ctx.tmp_count,
            declared: ctx.declared.len(),
            globals: ctx.global_types.len(),
            arities: ctx.memo.arities(),
            replaced: ctx.memo.results_replaced,
            escape_floor: ctx.escape_floor,
            saved_on_top: ctx.frame.saved_on_top,
        })
    }
}

/// One block's lift for the emission.
#[derive(Debug)]
pub(in crate::analysis::decompile) struct Lifted {
    /// The block's index.
    pub(in crate::analysis::decompile) block: usize,
    /// What the block wrote.
    pub(in crate::analysis::decompile) out: BlockOut,
    /// The state at its end.
    pub(in crate::analysis::decompile) env: Env,
    /// What was noted before the lift ([`Noted::of`]).
    pub(in crate::analysis::decompile) under: Option<Noted>,
}

/// A lift held for the next one of its block.
#[derive(Debug)]
pub(super) struct Held {
    /// The lift.
    lifted: Lifted,
    /// The block's successors when it was made.
    succs: Vec<usize>,
}

impl Lifted {
    /// Takes the held lift of a block that a lift made now would repeat.
    ///
    /// # Arguments
    ///
    /// * `ctx` - Per-function state, which holds it.
    /// * `block` - The block's index.
    /// * `succs` - Its successors now.
    ///
    /// # Returns
    ///
    /// `None` when none is held, or the block's successors or what a lift
    /// reads ([`Noted`]) moved since.
    pub(in crate::analysis::decompile) fn held(
        ctx: &mut Ctx<'_>,
        block: usize,
        succs: &[usize],
    ) -> Option<Self> {
        #[cfg(test)]
        if PLAIN.get() {
            return None;
        }
        if ctx.memo.refused.is_empty() {
            return None;
        }
        let now = Noted::of(ctx)?;
        let at = ctx.memo.refused.iter().position(|h| {
            h.lifted.block == block && h.lifted.under == Some(now) && h.succs == succs
        })?;
        #[cfg(test)]
        REUSED.set(REUSED.get() + 1);
        Some(ctx.memo.refused.remove(at).lifted)
    }

    /// Holds a lift nobody wrote for the block's next one, where that would
    /// repeat it: the lift itself noted nothing it reads.
    ///
    /// Lifts that can no longer repeat go, and the oldest goes past
    /// [`HELD_MAX`].
    ///
    /// # Arguments
    ///
    /// * `ctx` - Per-function state, which holds it.
    /// * `succs` - The block's successors, as the lift read them.
    pub(in crate::analysis::decompile) fn hold(self, ctx: &mut Ctx<'_>, succs: &[usize]) {
        let now = Noted::of(ctx);
        let held = &mut ctx.memo.refused;
        held.retain(|h| h.lifted.under == now && h.lifted.block != self.block);
        if now.is_none() || self.under != now {
            return;
        }
        if held.len() == HELD_MAX {
            held.remove(0);
        }
        held.push(Held {
            lifted: self,
            succs: succs.to_vec(),
        });
    }

    /// Holds a held lift to the fresh one it stands for, in a build with
    /// debug assertions ([`lifted_again`]); any other build does nothing.
    ///
    /// # Arguments
    ///
    /// * `ctx` - Per-function state.
    /// * `at` - The block's address.
    /// * `lift` - Lifts the block again.
    pub(in crate::analysis::decompile) fn check<'a>(
        &self,
        ctx: &mut Ctx<'a>,
        at: u64,
        lift: impl FnOnce(&mut Ctx<'a>) -> (BlockOut, Env),
    ) {
        let Some((out, env)) = lifted_again(ctx, at, lift) else {
            return;
        };
        debug_assert_eq!(
            format!("{:?}", self.out),
            format!("{out:?}"),
            "block {at:#x} held another text than its lift writes"
        );
        debug_assert!(
            self.env == env,
            "block {at:#x} held the state {:?}, its lift gives {env:?}",
            self.env
        );
        debug_assert_eq!(
            self.under,
            Noted::of(ctx),
            "block {at:#x}'s lift changed what it reads"
        );
    }
}

#[cfg(test)]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
mod tests {
    use super::super::{BlockFacts, Pass, arity_registers, exec_block};
    use super::{BlockOut, Ctx, Env, Lifted, Noted, PLAIN, REUSED};
    use crate::analysis::decompile::verify::Rng;
    use crate::analysis::decompile::verify_testing::on_a_worker;
    use crate::analysis::decompile::{decompile, new_ctx};
    use crate::analysis::protos::Proto;
    use crate::analysis::{Analysis, Overlay};
    use crate::program::{Arch, Program, Section};

    /// Bytes each block of a drawn function takes.
    const BLOCK: usize = 16;

    /// Decompiles the function `code` starts with.
    ///
    /// # Arguments
    ///
    /// * `code` - The code, at 0x1000.
    /// * `plain` - Lift every block again, as [`PLAIN`] says.
    ///
    /// # Returns
    ///
    /// The text, and how many lifts were reused.
    fn given(code: &[u8], plain: bool) -> (String, usize) {
        let p = Program::raw_x64(code);
        let a = Analysis::compute(&p);
        on_a_worker(|| {
            PLAIN.set(plain);
            let text = decompile(&p, &a, &Overlay::default(), 0x1000);
            (text.expect("decompiles"), REUSED.take())
        })
    }

    /// Returns a drawn function: blocks of one statement and one test, each
    /// jumping ahead to another or to the `ret`, with a callee behind it.
    ///
    /// # Arguments
    ///
    /// * `draw` - The generator.
    fn drawn(draw: &mut Rng) -> Vec<u8> {
        const STATEMENTS: [&[u8]; 8] = [
            &[],
            &[0x83, 0xc0, 0x01],             // ASM: add eax, 1
            &[0xc6, 0x02, 0x05],             // ASM: mov byte [rdx], 5
            &[0x88, 0x4c, 0x24, 0x08],       // ASM: mov [rsp+8], cl
            &[0x8b, 0x44, 0x24, 0x08],       // ASM: mov eax, [rsp+8]
            &[0xf0, 0x0f, 0xc1, 0x0a],       // ASM: lock xadd [rdx], ecx
            &[0xf3, 0x0f, 0x10, 0x02],       // ASM: movss xmm0, [rdx]
            &[0xe8, 0x00, 0x00, 0x00, 0x00], // ASM: call the callee
        ];
        let blocks = 2 + draw.below(5);
        let mut code = Vec::new();
        for b in 0..blocks {
            let at = code.len();
            code.extend(draw.pick(&STATEMENTS));
            if code.get(at) == Some(&0xe8) {
                let callee = (blocks + 1) * BLOCK;
                let rel = u32::try_from(callee - (at + 5)).expect("a short function");
                code[at + 1..].copy_from_slice(&rel.to_le_bytes());
            }
            code.resize(at + 7, 0x90);
            let test = [0x83, 0xf9, draw.pick(&[0u8, 7, 9])]; // ASM: cmp ecx, imm8
            code.extend(test);
            let target = b + 1 + draw.below(blocks - b);
            let rel = u32::try_from((target - b - 1) * BLOCK).expect("a short function");
            code.extend([0x0f, draw.pick(&[0x82u8, 0x84, 0x85])]); // ASM: jb, je or jne
            code.extend(rel.to_le_bytes());
        }
        code.push(0xc3); // ASM: ret
        code.resize((blocks + 1) * BLOCK, 0xcc);
        code.extend([0xc6, 0x01, 0x05, 0xc3]); // ASM: mov byte [rcx], 5; ret
        code
    }

    /// A function reads the same whether a block's lift is reused or made
    /// again, whatever its lifts note: a temporary, a slot's or a register's
    /// type, a callee.
    #[test]
    fn a_reused_lift_writes_what_a_fresh_one_does() {
        let mut draw = Rng(11);
        let mut reused = 0;
        for _ in 0..200 {
            let code = drawn(&mut draw);
            let (text, kept) = given(&code, false);
            assert_eq!((text, 0), given(&code, true), "{code:02x?}");
            reused += kept;
        }
        assert!(reused > 0, "no lift was reused");
    }

    /// Lifts the instructions at some addresses for the emission, as one
    /// block.
    ///
    /// # Arguments
    ///
    /// * `ctx` - Per-function state.
    /// * `at` - The addresses.
    fn lift(ctx: &mut Ctx<'_>, at: &[u64]) -> BlockOut {
        let instrs: Vec<_> = at.iter().filter_map(|&va| ctx.decode(va)).collect();
        assert_eq!(instrs.len(), at.len(), "{at:x?}");
        let facts = BlockFacts::default();
        let mut env = Env::entry();
        exec_block(ctx, &instrs, None, &mut env, Pass::Emission, None, facts)
    }

    /// Runs `check` over the lift's context of the entry at 0x1000.
    ///
    /// # Arguments
    ///
    /// * `p` - The program.
    /// * `overlay` - Its names and prototypes.
    /// * `bitness` - Its code's.
    /// * `check` - The check.
    fn in_entry(p: &Program, overlay: &Overlay, bitness: u32, check: impl FnOnce(&mut Ctx<'_>)) {
        let a = Analysis::compute(p);
        let f = a.function(0x1000).expect("the entry is a function");
        let starts = f.blocks.iter().map(|b| b.start).collect();
        check(&mut new_ctx(p, &a, overlay, f, bitness, starts, &[]));
    }

    /// Checks that a held lift is let go of once a later lift moved one
    /// value it read.
    ///
    /// The later lift runs on a copy, and only that value is carried back,
    /// so nothing else it notes can let the held lift go.
    ///
    /// # Arguments
    ///
    /// * `ctx` - Per-function state.
    /// * `after` - The addresses of the later lift's instructions.
    /// * `carry` - Copies the value from the later lift's state.
    fn goes_once(ctx: &mut Ctx<'_>, after: &[u64], carry: impl FnOnce(&mut Ctx<'_>, &Ctx<'_>)) {
        let lifted = |ctx: &Ctx<'_>| Lifted {
            block: 0,
            out: BlockOut::default(),
            env: Env::entry(),
            under: Noted::of(ctx),
        };
        lifted(ctx).hold(ctx, &[]);
        assert!(Lifted::held(ctx, 0, &[]).is_some(), "nothing moved");
        lifted(ctx).hold(ctx, &[]);
        let mut later = ctx.clone();
        lift(&mut later, after);
        carry(ctx, &later);
        assert!(Lifted::held(ctx, 0, &[]).is_none(), "{after:x?}");
    }

    /// Checks [`goes_once`] in a function that calls two callees named `f`,
    /// stores a frame address and pushes a register.
    ///
    /// # Arguments
    ///
    /// * `before` - The addresses of the instructions lifted before the hold.
    /// * `after` - Those of the later lift.
    /// * `carry` - Copies the value from the later lift's state.
    fn goes_once_moved(before: &[u64], after: &[u64], carry: impl FnOnce(&mut Ctx<'_>, &Ctx<'_>)) {
        const CALLEES: [(u64, &str); 2] = [(0x1020, "void *f(void)"), (0x1030, "char *f(void)")];
        let mut code = vec![
            0xe8, 0x1b, 0x00, 0x00, 0x00, // ASM: call 0x1020
            0x48, 0x89, 0x06, // ASM: mov [rsi], rax
            0xe8, 0x23, 0x00, 0x00, 0x00, // ASM: call 0x1030
            0x48, 0x89, 0x06, // ASM: mov [rsi], rax
            0x48, 0x8d, 0x44, 0x24, 0x08, // ASM: lea rax, [rsp+8]
            0x48, 0x89, 0x01, // ASM: mov [rcx], rax
            0x53, // ASM: push rbx
            0x5b, // ASM: pop rbx
            0xc3, // ASM: ret
        ];
        let mut overlay = Overlay::default();
        for (at, proto) in CALLEES {
            code.resize(usize::try_from(at - 0x1000).expect("an offset"), 0xcc);
            code.extend([0x48, 0x8b, 0x01]); // ASM: mov rax, [rcx]
            code.extend([0xc6, 0x01, 0x05, 0xc3]); // ASM: mov byte [rcx], 5; ret
            overlay.names.insert(at, "f".to_owned());
            let proto = Proto::parse(proto).expect("a prototype");
            overlay.prototypes.insert(at, proto);
        }
        in_entry(&Program::raw_x64(&code), &overlay, 64, |ctx| {
            lift(ctx, before);
            goes_once(ctx, after, carry);
        });
    }

    /// Two callees print as `f` and return different types, so the second
    /// call replaces what the first noted for the name.
    #[test]
    fn a_held_lift_goes_once_a_callees_result_is_noted_as_another() {
        goes_once_moved(&[0x1000, 0x1005], &[0x1008, 0x100d], |ctx, later| {
            ctx.memo.results_replaced = later.memo.results_replaced;
        });
    }

    /// A stored frame address lowers the escape floor.
    #[test]
    fn a_held_lift_goes_once_a_frame_address_escapes() {
        goes_once_moved(&[], &[0x1010, 0x1015], |ctx, later| {
            ctx.escape_floor = later.escape_floor;
        });
    }

    /// A push at the entry saves a register below the stack parameters.
    #[test]
    fn a_held_lift_goes_once_a_register_is_saved_on_top() {
        goes_once_moved(&[], &[0x1018], |ctx, later| {
            ctx.frame.saved_on_top = later.frame.saved_on_top;
        });
    }

    /// A load types a global whose address the held block stores, and the
    /// address is spelled by that type: `&g64_2000` before, `&g32_2000`
    /// after.
    #[test]
    fn a_held_lift_goes_once_a_global_it_names_is_typed() {
        const STORE: [u64; 2] = [0x1000, 0x1007];
        let mut code = vec![
            0x48, 0x8d, 0x05, 0xf9, 0x0f, 0x00, 0x00, // ASM: lea rax, [rip+0xff9]
            0x48, 0x89, 0x01, // ASM: mov [rcx], rax
            0x8b, 0x05, 0xf0, 0x0f, 0x00, 0x00, // ASM: mov eax, [rip+0xff0]
            0xc3, // ASM: ret
        ];
        code.resize(0x1000, 0xcc);
        let text = Section::mapped(".text", 0x1000, 0, 0x1000, false, true);
        let bss = Section {
            file_size: 0,
            ..Section::mapped(".bss", 0x2000, 0x1000, 0x1000, true, false)
        };
        let p = Program::raw(code, Arch::X86_64, 0, Some(0x1000), vec![text, bss]);
        in_entry(&p, &Overlay::default(), 64, |ctx| {
            let under = Noted::of(ctx);
            let held = lift(ctx, &STORE).lines;
            assert_eq!(Noted::of(ctx), under, "the store's lift can be held");
            goes_once(ctx, &[0x100a], |ctx, later| {
                ctx.global_types = later.global_types.clone();
            });
            let fresh = lift(ctx, &STORE).lines;
            assert!(held.concat().contains("&g64_2000"), "{held:?}");
            assert!(fresh.concat().contains("&g32_2000"), "{fresh:?}");
        });
    }

    /// A 32-bit call to a callee not yet looked at reads `ecx` and `edx`.
    /// Once a later call learnt that the callee takes its argument on the
    /// stack, it reads neither.
    #[test]
    fn a_held_lift_goes_once_a_callees_arity_is_learnt() {
        const CALLEE: u64 = 0x1010;
        let mut code = vec![
            0xe8, 0x0b, 0x00, 0x00, 0x00, // ASM: call 0x1010
            0xc3, // ASM: ret
        ];
        code.resize(0x10, 0xcc);
        code.extend([
            0x8b, 0x44, 0x24, 0x04, // ASM: mov eax, [esp+4]
            0xc3, // ASM: ret
        ]);
        let mut p = Program::raw_x64(&code);
        p.arch = Arch::X86;
        p.is_64 = false;
        in_entry(&p, &Overlay::default(), 32, |ctx| {
            let call = ctx.decode(0x1000).expect("the call");
            assert_eq!(arity_registers(ctx, &call), 2);
            goes_once(ctx, &[0x1000], |ctx, later| {
                let arity = later.memo.arity(CALLEE).expect("the call learns it");
                ctx.memo.learn_arity(CALLEE, arity);
            });
            assert_eq!(arity_registers(ctx, &call), 0);
        });
    }
}
