//! The search for a state that tells a claim's two sides apart.

use std::collections::BTreeMap;

use super::super::super::expr::Key;
use super::super::super::verify::{FRAME_SPAN, low};
use super::super::Witness;
use super::super::term::{self, LANES, Points};
use super::Claimed;
use crate::fxmap::FxHashMap;
use crate::num::{from_usize, saturating_usize};

/// The states tried per claim whose two sides differ, looking for one that
/// tells them apart, by the batches of at most [`LANES`] they are evaluated
/// in.
///
/// The first two go alone, so sides that differ in one of them cost no
/// evaluation of the rest.
const BATCHES: [std::ops::Range<u64>; 4] = [0..2, 2..64, 64..128, 128..192];

/// What the search adds to a value it starts from: nothing, or the sign
/// bit of a byte, a word, a doubleword or a quadword, so a value that
/// agrees with a constant only in its low bits is tried too.
const SIGNS: [u64; 6] = [0, 0, 1 << 7, 1 << 15, 1 << 31, 1 << 63];

/// The stack a replayed function owns, where no variable starts.
///
/// It runs from [`FRAME_SPAN`] below a block's stack pointer, through the
/// frame the function allocates after its entry, up past the return
/// address, the shadow space its convention gives it and the stack slots
/// the text names above them (its stack arguments).
///
/// The frame's addresses are constants of the terms (the replay's stack
/// pointer is fixed), so the search would start variables at them, but
/// no state the replay draws does: a caller cannot pass the address of a
/// frame allocated after the call, nor of the return address and the
/// arguments it hands over, and the sampled states draw variables at
/// random or from the block's own constants. A pointer into the frame
/// that the lift keeps as a bare variable, its tie to the stack pointer
/// lost, stays outside what the replay checks, in the samples and the
/// proof alike.
#[derive(Debug, Clone, Copy)]
pub(super) struct Owned {
    /// The lowest address.
    lo: u64,
    /// Bytes from `lo` to the first the function does not own.
    len: u64,
    /// The mask of the register width.
    mask: u64,
}

impl Owned {
    /// Returns the stack owned at a block whose stack pointer is `rsp` at
    /// its start, in a function entered with `sp0`.
    ///
    /// # Arguments
    ///
    /// * `rsp` - The stack pointer at the block's start.
    /// * `sp0` - The stack pointer at the function's entry.
    /// * `w` - The function's witness: its convention and named slots.
    /// * `mask` - The mask of the register width.
    pub(super) fn of(rsp: u64, sp0: u64, w: &Witness, mask: u64) -> Self {
        let named = w
            .slot_bits
            .iter()
            .map(|(&o, &bits)| o.saturating_add(i64::from(bits / 8)))
            .max()
            .unwrap_or(0);
        let above = named
            .max(w.conv.word.saturating_add(w.conv.shadow))
            .cast_unsigned();
        let lo = rsp.wrapping_sub(FRAME_SPAN) & mask;
        Self {
            lo,
            len: sp0.wrapping_add(above).wrapping_sub(lo) & mask,
            mask,
        }
    }

    /// Tells whether an address lies in the stack the function owns.
    ///
    /// # Arguments
    ///
    /// * `at` - The address.
    fn holds(self, at: u64) -> bool {
        (at.wrapping_sub(self.lo) & self.mask) < self.len
    }
}

/// Looks for a state in which two terms differ in their low bits.
///
/// The variables start next to the constants the terms are built with,
/// at zero, one and the signed and unsigned limits, or at random. Redraw
/// a variable inside the function's own frame ([`Owned`]) once before
/// rejecting the state, preserving all the other variables' draws.
///
/// # Arguments
///
/// * `c` - The claim.
/// * `width` - The register width.
/// * `owned` - The function's own frame.
///
/// # Returns
///
/// The variables' values in the first such state, if one is found.
pub(super) fn search(c: &Claimed, width: u8, owned: Owned) -> Option<FxHashMap<Key, u64>> {
    let mut inputs = BTreeMap::new();
    c.text.inputs(&mut inputs);
    c.machine.inputs(&mut inputs);
    let mut consts = Vec::new();
    c.text.constants(&mut consts);
    c.machine.constants(&mut consts);
    let mut near: Vec<u64> = vec![0, 1, u64::MAX, 0x7fff_ffff, 0x8000_0000, 0xffff_ffff];
    for k in consts {
        near.extend([k, k.wrapping_add(1), k.wrapping_sub(1), k.wrapping_neg()]);
    }
    near.sort_unstable();
    near.dedup();
    let mut ins: Vec<(Key, [u64; LANES])> = inputs.keys().map(|&k| (k, [0; LANES])).collect();
    for batch in BATCHES {
        let states = saturating_usize(batch.end - batch.start);
        let mut seeds = [0; LANES];
        for (seed, p) in seeds.iter_mut().zip(batch.clone()) {
            *seed = splitmix(p);
        }
        let mut lanes = u64::MAX >> (LANES - states);
        for (((_, values), &bits), j) in ins.iter_mut().zip(inputs.values()).zip(0..) {
            for (lane, (value, p)) in values.iter_mut().zip(batch.clone()).enumerate() {
                match draw(p, j, &near, low(bits), owned) {
                    Some(v) => *value = v,
                    None => lanes &= !(1 << lane),
                }
            }
        }
        let at = Points {
            ins: &ins,
            seeds: &seeds[..states],
            width,
            lanes,
        };
        let differ = term::values(&c.text, &at)
            .compare(&term::values(&c.machine, &at), |x, y| {
                (x ^ y) & low(c.bits) != 0
            })
            .holding();
        if let Some(lane) = (0..LANES).find(|lane| differ >> lane & 1 == 1) {
            return Some(ins.iter().map(|(k, values)| (*k, values[lane])).collect());
        }
    }
    None
}

/// Draws one variable's value in one state of the search.
///
/// # Arguments
///
/// * `p` - The state's number.
/// * `j` - The variable's place among the claim's.
/// * `near` - The values to start next to, at least one.
/// * `mask` - The mask of the bits the variable fits in.
/// * `owned` - The function's own frame.
///
/// # Returns
///
/// The value, `None` when it lies in the frame and so does its redraw.
fn draw(p: u64, j: u64, near: &[u64], mask: u64, owned: Owned) -> Option<u64> {
    let h = splitmix(p.wrapping_mul(0x9e37) ^ j.rotate_left(17));
    let pick = |from: &[u64], h: u64| from[saturating_usize(h % from_usize(from.len()))];
    let v = if p > 0 && h & 3 == 0 {
        h
    } else {
        pick(near, h >> 2)
    };
    let value = v.wrapping_add(pick(&SIGNS, h >> 3)) & mask;
    [value, splitmix(h) & mask]
        .into_iter()
        .find(|&value| !owned.holds(value))
}

/// Mixes bits for the search's draws.
///
/// # Arguments
///
/// * `x` - The input.
fn splitmix(mut x: u64) -> u64 {
    x = x.wrapping_add(0x9e37_79b9_7f4a_7c15);
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^ (x >> 31)
}

/// The batches hold every state from the first to the 192nd once, in order,
/// and none more than are evaluated at once.
///
/// # Panics
///
/// When a state is left out, tried twice or out of order.
#[test]
fn the_batches_try_each_state_once_in_order() {
    assert!(
        BATCHES
            .iter()
            .all(|b| saturating_usize(b.end - b.start) <= LANES)
    );
    assert!(BATCHES.into_iter().flatten().eq(0..192));
}

/// Near draws at zero and the sign boundaries all fall inside the frame.
/// A redraw still finds two distinct input values outside it.
///
/// # Panics
///
/// When the search loses the counterexample or accepts a frame address.
#[test]
fn redraws_frame_addresses_without_admitting_them() {
    let owned = Owned {
        lo: 0,
        len: 200,
        mask: u64::MAX,
    };
    let claim = Claimed {
        text: term::Term::In(Key::Tmp(0), 8),
        machine: term::Term::In(Key::Tmp(1), 8),
        bits: 8,
    };
    let point = search(&claim, 64, owned).expect("a counterexample");
    assert_eq!(point.len(), 2);
    for k in [Key::Tmp(0), Key::Tmp(1)] {
        assert!(point.get(&k).is_some_and(|x| (200..=255).contains(x)));
    }
    assert_ne!(point.get(&Key::Tmp(0)), point.get(&Key::Tmp(1)));
}

/// A state found after others were given up gives every variable a value of
/// its own drawing, outside the frame, that tells the sides apart.
///
/// The frames turn away from none to nearly all of the draws.
///
/// # Panics
///
/// When a state lacks a variable, holds a frame address or refutes nothing.
#[test]
fn a_state_found_after_rejected_ones_is_whole() {
    let keys = [0, 1, 2].map(Key::Tmp);
    let [x, y, z] = keys.map(|k| term::Term::In(k, 8));
    let claim = Claimed {
        text: term::add(64, &x, &z),
        machine: term::add(64, &y, &z),
        bits: 8,
    };
    let mut found = 0;
    for len in 0..=255 {
        let owned = Owned {
            lo: 0,
            len,
            mask: u64::MAX,
        };
        let Some(point) = search(&claim, 64, owned) else {
            continue;
        };
        found += 1;
        assert_eq!(point.len(), keys.len(), "{point:?}");
        assert!(point.values().all(|&v| v >= len), "{len}: {point:?}");
        assert_ne!(point.get(&keys[0]), point.get(&keys[1]), "{len}");
    }
    assert!(found > 128, "{found}");
}

/// The search gives the first state that tells the sides apart, wherever
/// among the states tried it comes: the seventh, the ninth and the 134th.
///
/// The sides differ where every variable has its sign bit set.
///
/// # Panics
///
/// When a later state, another one or none is given.
#[test]
fn the_first_state_that_differs_is_given() {
    let keys = [0, 1, 2].map(Key::Tmp);
    let first: [&[u64]; 3] = [
        &[0x8000_0000_ffff_ffff],
        &[0xbf07_eac4_5722_07d4, 0x8000_0000_ffff_ffff],
        &[
            0x8000_0000_ffff_ffff,
            0xe50c_be66_449a_fb98,
            0xaf77_ba7c_48a1_0c7c,
        ],
    ];
    let owned = Owned {
        lo: 0,
        len: 0,
        mask: u64::MAX,
    };
    for values in first {
        let signs = keys[..values.len()].iter().map(|&k| term::Term::In(k, 64));
        let all = term::logic(term::Logic::And, 64, signs.collect());
        let claim = Claimed {
            text: term::truth(term::bit(63, &all)),
            machine: term::Term::Const(0),
            bits: 64,
        };
        let want: FxHashMap<Key, u64> = keys.into_iter().zip(values.iter().copied()).collect();
        assert_eq!(search(&claim, 64, owned), Some(want));
    }
}

/// A claim about a value deeper than the proof's budget lets a block of
/// `bswap rax; add rax, rcx` write is searched on the stack a check runs
/// on, called from a small one.
///
/// Every pair makes `rax` two levels deeper, and the proof spends the whole
/// value at each instruction.
///
/// # Panics
///
/// When the budget holds more pairs, the search overflows the stack or it
/// finds no state.
#[test]
fn a_claim_deeper_than_the_budget_is_searched() {
    use super::super::super::expr::UnOp;
    /// Pairs of a swap and an addition.
    const PAIRS: usize = 600;
    let search_deep = || {
        let mut left = super::PROOF_NODES;
        let mut fits = true;
        let mut deep = term::Term::In(Key::Tmp(0), 64);
        for _ in 0..PAIRS {
            let swapped = term::un(UnOp::Bswap, 64, &deep);
            deep = term::add(64, &swapped, &term::Term::In(Key::Tmp(1), 64));
            fits = fits && swapped.spend(&mut left) && deep.spend(&mut left);
        }
        assert!(!fits, "a block may write a deeper value: {left} nodes left");
        let claim = Claimed {
            machine: term::add(64, &deep, &term::Term::Const(1)),
            text: deep,
            bits: 64,
        };
        let owned = Owned {
            lo: 0,
            len: 0,
            mask: u64::MAX,
        };
        search(&claim, 64, owned).map(|state| state.len())
    };
    let found = std::thread::Builder::new()
        .stack_size(128 << 10)
        .spawn(move || super::super::super::stack::roomy(search_deep))
        .expect("a thread")
        .join();
    assert_eq!(found.expect("no panic"), Some(2));
}

/// Claims made twice find the states they find made once, and the same
/// state found through two claims is given once.
///
/// # Panics
///
/// When a repeated claim or state changes the states given.
#[test]
fn a_claim_made_twice_gives_its_state_once() {
    let owned = Owned {
        lo: 0,
        len: 0,
        mask: u64::MAX,
    };
    let claim = |text: u32, machine: u32| Claimed {
        text: term::Term::In(Key::Tmp(text), 64),
        machine: term::Term::In(Key::Tmp(machine), 64),
        bits: 64,
    };
    let states = |claims: &[Claimed]| {
        if let super::Proof::Differ(states) = super::decide(claims, 64, owned) {
            states
        } else {
            Vec::new()
        }
    };
    let once = states(&[claim(0, 1)]);
    assert_eq!(once.len(), 1);
    assert_eq!(states(&[claim(0, 1), claim(0, 1)]), once);
    assert_eq!(states(&[claim(0, 1), claim(1, 0)]), once);
    assert_eq!(states(&[claim(0, 1), claim(0, 2)]).len(), 2);
}
