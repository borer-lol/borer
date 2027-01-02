//! Register draws and writes across the instruction sets replay checks.

use super::super::{
    Expr, FxHashMap, FxHashSet, Key, Replay, Seeded, TRIALS, Text, arch, mix, word_limits,
};
use super::packed_agrees;
use crate::emulate::Emulator;
use crate::program::Program;
use std::collections::BTreeMap;

/// Every register reads its original draw until a write replaces it.
/// A lost or cleared vector must never fall back to its seeded lane.
#[test]
fn register_draws_survive_only_until_replaced() {
    let p = Program::raw_x64(&[0xc3]);
    let template = Emulator::new(&p, 0).expect("emulator");
    let base = Seeded {
        lo: 0,
        run: Vec::new(),
        other: FxHashMap::default(),
    };
    for (width, regs, vectors) in [
        (32, arch::X86::regs(32), arch::X86::vectors()),
        (64, arch::X86::regs(64), arch::X86::vectors()),
        (32, arch::A32::regs(32), arch::A32::vectors()),
        (64, arch::A64::regs(64), arch::A64::vectors()),
    ] {
        let limits = word_limits(width);
        let mut forced = FxHashMap::default();
        forced.insert(regs[0].1, u64::MAX);
        if let Some(&v) = vectors.first() {
            forced.insert(v, 42);
        }
        for trial in 0..TRIALS {
            let mut text = Text {
                vars: FxHashMap::default(),
                unknown: FxHashSet::default(),
                vecs: FxHashMap::default(),
                vectors: &[],
                whole_lanes: trial != 1,
                mem: FxHashMap::default(),
                lost: FxHashSet::default(),
                lost_all: false,
                base: &base,
                template: &template,
                thread: None,
                fill: 0,
                sp0: 0,
                width,
                seed: mix(1 ^ 0x1000 ^ trial.rotate_left(40)),
                pool: if trial == 0 { &[] } else { &limits },
                forced: &forced,
                at: 0x1000,
                rsp: None,
                writers: FxHashMap::default(),
                lanes: FxHashMap::default(),
                names: FxHashMap::default(),
                slot_bits: &BTreeMap::new(),
                reg_ty: &BTreeMap::new(),
                result_ty: FxHashMap::default(),
                flag_setters: (&[], &[]),
            };
            for &(_, k) in &regs {
                assert_eq!(text.var(k), Some(text.drawn(k)));
                assert_eq!(text.vec_var(k), None);
                text.assign(k, &Expr::Const(0x1234), 8);
                assert_eq!(text.var(k), Some(0x34));
            }
            assert!(vectors.iter().all(|&k| text.vec_var(k).is_none()));
            text.vectors = &vectors;
            for &k in &vectors {
                let lo = text.drawn(k);
                let hi = if text.whole_lanes { mix(lo) } else { 0 };
                let lane = u128::from(lo) | (u128::from(hi) << 64);
                assert_eq!(text.var(k), Some(lo));
                assert_eq!(text.vec_var(k), Some(lane));
                text.assign(k, &Expr::Const(7), 32);
                assert_eq!(text.var(k), Some(7));
                assert_eq!(text.vec_var(k), matches!(k, Key::A64(_)).then_some(lane));
                text.assign(k, &Expr::Var(Key::Tmp(1)), 128);
                assert_eq!(text.var(k), None);
                assert_eq!(text.vec_var(k), None);
                text.assign(k, &Expr::Const(9), 32);
                assert_eq!(text.var(k), Some(9));
                assert_eq!(text.vec_var(k), None);
                text.assign(k, &Expr::Const(0), 128);
                assert_eq!(text.var(k), Some(0));
                assert_eq!(text.vec_var(k), Some(0));
            }
        }
    }
}

/// A store of a vector the block never assigns reads both seeded halves.
#[test]
fn a_store_reads_the_drawn_vector() {
    packed_agrees(&[
        0xf3, 0x0f, 0x7f, 0x71, 0x10, // ASM: movdqu [rcx+0x10],xmm6
        0xc3, // ASM: ret
    ]);
}
