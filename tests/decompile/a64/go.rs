//! Go arm64 stack guards and the retry after the runtime grows the stack.

use super::{Analysis, Overlay, Program, decompile};
use crate::{decompiled, elfgen};

/// The function under test.
const ENTRY: u64 = 0x1000;
/// The runtime function called by the slow path.
const MORESTACK: &str = "runtime.morestack_noctxt";

/// Go's small-frame opening around a sum, with a paired spill on retry.
const SUM: [u32; 11] = [
    0xf940_0b90, // ASM: ldr x16, [x28, #16]
    0xeb30_63ff, // ASM: cmp sp, x16
    0x5400_0069, // ASM: b.ls +12
    0x8b01_0000, // ASM: add x0, x0, x1
    0xd65f_03c0, // ASM: ret
    0xa900_87e0, // ASM: stp x0, x1, [sp, #8]
    0xaa1e_03e3, // ASM: mov x3, x30
    0x9400_0003, // ASM: bl +12
    0xa940_87e0, // ASM: ldp x0, x1, [sp, #8]
    0x17ff_fff7, // ASM: b -36
    0xd65f_03c0, // ASM: ret (runtime function)
];

/// Loads a function and its one callee, the last instruction.
///
/// # Arguments
///
/// * `words` - The two routines.
/// * `callee` - The name the Go table gives the callee.
fn image(words: &[u32], callee: &str) -> Program {
    let offset = u32::try_from(words.len() - 1).expect("short routine") * 4;
    let bytes = elfgen::go_arm64(words, &[(0, "main.sum"), (offset, callee)]);
    Program::from_bytes("stack.elf".into(), bytes).expect("the image loads")
}

/// The retry loop disappears while the sum still reads both arguments.
#[test]
fn a_go_stack_retry_folds_to_one_note() {
    let text = decompiled(&image(&SUM, MORESTACK), ENTRY);
    assert!(
        text.contains("go stack check folded: ldr x16, [x28, #0x10]; cmp sp, x16; b.ls runtime.morestack_noctxt"),
        "{text}"
    );
    assert!(text.contains("return a1 + a2;"), "{text}");
    assert_eq!(text.matches("morestack").count(), 1, "{text}");
    assert!(!text.contains("while ("), "{text}");
}

/// A medium frame checks the adjusted stack pointer. Its body tests
/// the input separately and both results must survive the fold.
#[test]
fn a_go_frame_adjustment_leaves_the_body_test() {
    let words = [
        0xf940_0b90, // ASM: ldr x16, [x28, #16]
        0xd105_43f1, // ASM: sub x17, sp, #336
        0xeb10_023f, // ASM: cmp x17, x16
        0x5400_00c9, // ASM: b.ls +24
        0xb400_0060, // ASM: cbz x0, +12
        0xd280_00e0, // ASM: mov x0, #7
        0xd65f_03c0, // ASM: ret
        0xd280_0060, // ASM: mov x0, #3
        0xd65f_03c0, // ASM: ret
        0xf900_07e0, // ASM: str x0, [sp, #8]
        0xaa1e_03e3, // ASM: mov x3, x30
        0x9400_0003, // ASM: bl +12
        0xf940_07e0, // ASM: ldr x0, [sp, #8]
        0x17ff_fff3, // ASM: b -52
        0xd65f_03c0, // ASM: ret (runtime function)
    ];
    let text = decompiled(&image(&words, MORESTACK), ENTRY);
    assert!(
        text.contains("sub x17, sp, #0x150; cmp x17, x16; b.ls runtime.morestack_noctxt"),
        "{text}"
    );
    let body = |s| {
        text.lines()
            .any(|line| !line.starts_with("//") && line.contains(s))
    };
    assert!(body("a1") && body("7") && body("3"), "{text}");
    assert!(!body("morestack"), "{text}");
}

/// A different guard, condition, spill, link, restore or retry destination
/// leaves the slow path visible.
#[test]
fn a_partial_go_stack_retry_preserves_the_call() {
    for (i, word) in [
        (0, 0xf940_0f90), // ASM: ldr x16, [x28, #24]
        (1, 0xeb10_001f), // ASM: cmp x0, x16
        (2, 0x5400_0068), // ASM: b.hi +12
        (5, 0xa900_8400), // ASM: stp x0, x1, [x0, #8]
        (6, 0xaa1e_03e4), // ASM: mov x4, x30
        (8, 0xa941_07e0), // ASM: ldp x0, x1, [sp, #16]
        (9, 0x17ff_fffa), // ASM: b -24 (body)
    ] {
        let mut words = SUM;
        words[i] = word;
        let text = decompiled(&image(&words, MORESTACK), ENTRY);
        assert!(!text.contains("go stack check folded"), "{i}: {text}");
        assert!(text.contains("morestack_noctxt("), "{i}: {text}");
    }
}

/// A name alone and a rename of an unrelated callee cannot authorize a fold.
#[test]
fn a_go_retry_needs_the_table_and_the_runtime_target() {
    let mut p = image(&SUM, MORESTACK);
    p.go = None;
    let text = decompiled(&p, ENTRY);
    assert!(text.contains("morestack_noctxt("), "{text}");
    let p = image(&SUM, "runtime.morestack_sample");
    let a = Analysis::compute(&p);
    let mut o = Overlay::default();
    for rename in [false, true] {
        if rename {
            o.names.insert(ENTRY + 40, MORESTACK.to_owned());
        }
        let text = decompile(&p, &a, &o, ENTRY).expect("sum decompiles");
        assert!(!text.contains("go stack check folded"), "{text}");
        assert!(text.contains("morestack"), "{text}");
    }
}
