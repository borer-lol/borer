//! The search for a state that tells a claim's two sides apart.

use std::collections::BTreeMap;

use super::super::super::expr::Key;
use super::super::super::verify::{FRAME_SPAN, low};
use super::super::Witness;
use super::super::term::{self, Owned, Point};
use super::Claimed;
use crate::fxmap::FxHashMap;
use crate::num::from_usize;

/// States tried per claim whose two sides differ, looking for one that
/// tells them apart.
const SEARCH_POINTS: u64 = 192;

/// What the search adds to a value it starts from: nothing, or the sign
/// bit of a byte, a word, a doubleword or a quadword, so a value that
/// agrees with a constant only in its low bits is tried too.
const SIGNS: [u64; 6] = [0, 0, 1 << 7, 1 << 15, 1 << 31, 1 << 63];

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
}

/// Looks for a state in which two terms differ in their low bits.
///
/// The variables start next to the constants the terms are built with,
/// at zero, one and the signed and unsigned limits, or at random. Redraw
/// a variable inside the function's own frame ([`Owned`]) once before
/// rejecting the state, preserving all the other variables' draws. A state
/// in which a pointer built of variables lands there is none either
/// ([`Owned::strays`]).
///
/// # Arguments
///
/// * `c` - The claim.
/// * `width` - The register width.
/// * `owned` - The function's own frame.
///
/// # Returns
///
/// The variables' values in such a state, if one is found.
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
    let len = from_usize(near.len()).max(1);
    let mut ins: FxHashMap<Key, u64> = FxHashMap::default();
    'points: for p in 0..SEARCH_POINTS {
        for ((k, bits), j) in inputs.iter().zip(0u64..) {
            let h = splitmix(p.wrapping_mul(0x9e37) ^ j.rotate_left(17));
            let v = if p > 0 && h & 3 == 0 {
                h
            } else {
                near[usize::try_from((h >> 2) % len).unwrap_or(0)]
            };
            let lift = SIGNS[usize::try_from((h >> 3) % from_usize(SIGNS.len())).unwrap_or(0)];
            let mut value = v.wrapping_add(lift) & low(*bits);
            if owned.holds(value) {
                value = splitmix(h) & low(*bits);
                if owned.holds(value) {
                    continue 'points;
                }
            }
            ins.insert(*k, value);
        }
        let at = Point {
            ins: &ins,
            seed: splitmix(p),
            width,
            owned: Some(owned),
        };
        if let (Some(x), Some(y)) = (term::value(&c.text, &at), term::value(&c.machine, &at))
            && (x ^ y) & low(c.bits) != 0
        {
            return Some(ins);
        }
    }
    None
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

/// Two sides that differ only in the function's own stack are told apart by
/// an address built on the stack pointer, and by no sum of two pointers.
///
/// `mov [ebp-0xc],eax; mov dx,[eax+edx]` with a store the text leaves out
/// was refuted by an `eax + edx` that pointed at `[ebp-0xc]`.
///
/// # Panics
///
/// When a stray pointer refutes the claim, or no index into the frame does.
#[test]
fn only_an_address_built_on_the_frame_reads_it() {
    let owned = Owned {
        lo: 0x100,
        len: 0x100,
        mask: u64::MAX,
    };
    let [x, y] = [0, 1].map(|k| term::Term::In(Key::Tmp(k), 8));
    let stored: Vec<(u64, term::Term)> = (0x100..0x200)
        .map(|at| (at, term::Term::Const(1)))
        .collect();
    let claim = |address: &term::Term| {
        let read = |written: &[(u64, term::Term)]| {
            term::Term::Mem(std::rc::Rc::new(address.clone()), 1, written.into())
        };
        Claimed {
            text: read(&[]),
            machine: read(&stored),
            bits: 8,
        }
    };
    let pointers = term::add(64, &x, &y);
    assert_eq!(search(&claim(&pointers), 64, owned), None);
    let slot = term::add(64, &x, &term::Term::Const(0x100));
    assert!(search(&claim(&slot), 64, owned).is_some());
    let widened = term::Term::Sext(std::rc::Rc::new(slot), 32);
    assert!(search(&claim(&widened), 64, owned).is_some());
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
