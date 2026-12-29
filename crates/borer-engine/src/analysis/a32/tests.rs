//! Tests of the ARM32 walk's own bookkeeping, on Thumb code laid out in a
//! raw image.

use std::collections::{BTreeMap, BTreeSet};

use super::{GUESS_MAX, Walks, walk};
use crate::cancel::Cancel;
use crate::isa::a32::{Mode, Modes};
use crate::num::from_usize;
use crate::program::{Arch, Program, Section};

/// Where the code is mapped.
const BASE: u64 = 0x1000;

/// Returns a raw image holding `code` at [`BASE`], all of it Thumb.
///
/// # Arguments
///
/// * `code` - The halfwords.
fn thumb(code: &[u16]) -> Program {
    let bytes: Vec<u8> = code.iter().flat_map(|h| h.to_le_bytes()).collect();
    let text = Section::mapped(".text", BASE, 0, from_usize(bytes.len()), false, true);
    let mut p = Program::raw(bytes, Arch::Arm, 0, Some(BASE), vec![text]);
    p.modes = Modes(vec![(BASE, Mode::Thumb)]);
    p
}

/// A walk under a raised cancel flag ends at its next look at it, marked as cut.
///
/// # Panics
///
/// When it runs on, or is not marked.
#[test]
fn a_raised_flag_ends_a_walk_under_way() {
    let mut code = vec![0xbf00; 5_000]; // ASM: nop
    code.push(0x4770); // ASM: bx lr
    let p = thumb(&code);
    let none = BTreeSet::new();
    let walked = || walk(&p, BASE, &none, &none, None);
    let flag = Cancel::new();
    let whole = flag.within(walked);
    assert_eq!((whole.seen.len(), whole.cut), (5_001, false));
    flag.raise();
    let cut = flag.within(walked);
    assert_eq!((cut.seen.len(), cut.cut), (0, true));
}

/// A guess of few instructions whose switches hold more cases than a guess may
/// hold instructions is walked whole.
///
/// Seventeen switches dispatch through one table of 1,021 cases, whose one
/// offset takes each to a return of its own.
///
/// # Panics
///
/// When the walk is cut, or a table is left out.
#[test]
fn a_guess_with_many_cases_is_kept() {
    const TABLE: u16 = 17 * 14 + 2;
    let mut code = Vec::new();
    for k in 0..17 {
        code.extend([
            0xf5b0,
            0x7f7f, // ASM: cmp.w r0, #1020
            0xd803, // ASM: bhi next
            0xf20f,
            0x0100 | (TABLE - ((k * 14 + 10) & !3)), // ASM: adr.w r1, table
            0xe8d1,
            0xf010, // ASM: tbh [r1, r0, lsl #1]
        ]);
    }
    code.push(0x4770); // ASM: bx lr
    code.extend([TABLE / 2 + 1_021; 1_021]);
    code.extend([0x4770; 256]); // ASM: bx lr
    let none = BTreeMap::new();
    let w = walk(
        &thumb(&code),
        BASE,
        &BTreeSet::new(),
        &BTreeSet::new(),
        Some(&none),
    );
    assert!(!w.bad && w.cost() > GUESS_MAX);
    assert_eq!(w.tables.len(), 17);
}

/// A forward chain needs another pass to carry the leaf's return width
/// back to the first jump.
///
/// # Panics
///
/// When propagation stops before the first function gets its result.
#[test]
fn float_returns_reach_the_start_of_a_tail_chain() {
    let mut p = thumb(&[
        0xe000, 0xbf00, // ASM: b 0x4; nop
        0xe000, 0xbf00, // ASM: b 0x8; nop
        0xee30, 0x0b01, // ASM: vadd.f64 d0, d0, d1
        0x4770, // ASM: bx lr
    ]);
    p.function_ranges = vec![
        (BASE, BASE + 2),
        (BASE + 4, BASE + 6),
        (BASE + 8, BASE + 14),
    ];
    let mut analysis = super::discover(&p);
    super::infer_returns(&p, &mut analysis);
    for entry in [BASE, BASE + 4, BASE + 8] {
        assert_eq!(analysis.function(entry).and_then(|f| f.ret_float), Some(64));
    }
}

/// A walk made again, its call stopped at the literal after it, costs both
/// times it was made.
///
/// # Panics
///
/// When the walk is not made again or costs only its last time.
#[test]
fn a_walk_made_again_costs_every_time() {
    let p = thumb(&[
        0xb508, // ASM: push {r3, lr}
        0x4901, // ASM: ldr r1, [pc, #4]
        0xf000, 0xf802, // ASM: bl 0xc
        0x0000, 0x2000, // ASM: .word 0x20000000
        0xe7fe, // ASM: b .
    ]);
    let w = walk(&p, BASE, &BTreeSet::new(), &BTreeSet::new(), None);
    assert_eq!(w.seen.len(), 3, "push, ldr and bl, nothing after them");
    assert!(w.spent > w.seen.len(), "spent {}", w.spent);
    assert!(w.ends.contains(&(BASE + 0xc)));
}

/// A stop an earlier walk found through a call it decoded from data is
/// dropped when no call of the last walk runs into it: the code a real
/// branch reaches there is walked.
///
/// # Panics
///
/// When the branch target is left out of the walk.
#[test]
fn a_stop_no_call_runs_into_ends_no_path() {
    let p = thumb(&[
        0xb508, // ASM: push {r3, lr}
        0x4902, // ASM: ldr r1, [pc, #8]
        0x4a02, // ASM: ldr r2, [pc, #8]
        0xb118, // ASM: cbz r0, 0x10
        0xf000, 0xf805, // ASM: bl 0x16
        0xf000, 0xf802, // ASM: .word (reads as bl 0x14)
        0x2005, // ASM: movs r0, #5
        0xbd08, // ASM: pop {r3, pc}
        0x4770, // ASM: bx lr
        0xe7fe, // ASM: b .
    ]);
    let w = walk(&p, BASE, &BTreeSet::new(), &BTreeSet::new(), None);
    assert!(w.seen.contains_key(&(BASE + 0x10)), "{:x?}", w.seen.keys());
    assert!(!w.seen.contains_key(&(BASE + 0xc)));
}

/// A function marked never to return on evidence no walk holds any more
/// is unmarked, and its caller cut at the call walked again.
///
/// # Panics
///
/// When the mark stays or the caller's code after the call stays out.
#[test]
fn a_noreturn_mark_without_evidence_goes() {
    let p = thumb(&[
        0xb508, // ASM: push {r3, lr}
        0xf000, 0xf802, // ASM: bl 0xa
        0x2005, // ASM: movs r0, #5
        0xbd08, // ASM: pop {r3, pc}
        0x4770, // ASM: bx lr
    ]);
    let callee = BASE + 0xa;
    let marked = BTreeSet::from([callee]);
    let caller = walk(&p, BASE, &BTreeSet::new(), &marked, None);
    assert!(
        !caller.seen.contains_key(&(BASE + 6)),
        "cut at the call first"
    );
    let ret = walk(&p, callee, &BTreeSet::new(), &BTreeSet::new(), None);
    let imports = BTreeMap::new();
    let mut walks = Walks {
        starts: BTreeSet::from([BASE, callee]),
        guessed: BTreeSet::new(),
        labels: BTreeMap::new(),
        noreturn: marked,
        named: BTreeSet::new(),
        walked: BTreeMap::from([(BASE, caller), (callee, ret)]),
        covered: BTreeMap::new(),
        data: BTreeMap::new(),
        fuel: 1 << 20,
        room: crate::analysis::functions::room::Room::of(&p),
        incomplete: false,
        imports: &imports,
    };
    walks.settle(&p);
    assert!(walks.noreturn.is_empty());
    assert!(walks.walked[&BASE].seen.contains_key(&(BASE + 6)));
}
