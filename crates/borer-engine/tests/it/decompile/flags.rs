//! Flags set from the flags before them: a short run reads as one
//! condition, and a long one through a temporary.

use borer_engine::program::Arch;

use super::overlaps::{lifted, lifted_words};
use super::program64;
use super::thumb::agreed_in;
use crate::a32_emulate::Code;

/// Returns an A32 function that compares `r1` with 1, then with each number
/// up to `last` while none has matched, and returns 7 when one did.
///
/// # Arguments
///
/// * `last` - The last number, at most 255.
fn matched(last: u32) -> Vec<u32> {
    let mut code = vec![0xe351_0001]; // ASM: cmp r1, #1
    code.extend((2..=last).map(|k| 0x1351_0000 | k)); // ASM: cmpne r1, #k
    code.push(0x03a0_0007); // ASM: moveq r0, #7
    code.push(0xe12f_ff1e); // ASM: bx lr
    code
}

/// A run of two or three conditional compares is one condition in the
/// text, with no temporary.
#[test]
fn a_short_run_of_conditional_compares_is_one_condition() {
    let two = "(a2 != 1 ? a2 == 2 : a2 == 1)";
    let unmatched = "(a2 != 1 ? a2 != 2 : a2 != 1)";
    let three = format!("({unmatched} ? a2 == 3 : !{unmatched})");
    for (last, condition) in [(2, two), (3, three.as_str())] {
        let text = lifted_words(Arch::Arm, &matched(last));
        assert!(text.contains(condition), "{text}");
        assert!(!text.contains("tmp_"), "{text}");
    }
}

/// A longer run names the condition so far, keeps every compare and agrees
/// with the emulator.
#[test]
fn a_long_run_of_conditional_compares_agrees_with_the_emulator() {
    let code = matched(9);
    let text = lifted_words(Arch::Arm, &code);
    assert!(text.contains("tmp_"), "{text}");
    assert!(text.contains("a2 == 9"), "{text}");
    agreed_in(Code::Arm(&code));
}

/// A run of `ccmp` nests each condition in the next, so a long one names
/// the condition so far.
#[test]
fn a_long_run_of_arm64_conditional_compares_names_its_condition() {
    let run = |each: u32| {
        let mut code = vec![0xf100_041f]; // ASM: cmp x0, #1
        for register in 0..2 {
            // ASM: ccmp x0, #k, #4, ne / ccmp x1, #k, #4, ne
            code.extend((2..2 + each).map(|k| 0xfa40_1804 | (k << 16) | (register << 5)));
        }
        code.push(0x1a9f_17e0); // ASM: cset w0, eq
        code.push(0xd65f_03c0); // ASM: ret
        lifted_words(Arch::Arm64, &code)
    };
    let (short, long) = (run(2), run(30));
    assert!(!short.contains("tmp_"), "{short}");
    assert!(long.contains("tmp_"), "{long}");
}

/// A run of `inc` that passes the carry on nests each reading of it in the
/// next, so a long one names the carry.
#[test]
fn a_long_run_that_passes_the_carry_on_names_it() {
    let run = |increments: usize| {
        let mut code = vec![0x39, 0xd1]; // ASM: cmp ecx, edx
        for _ in 0..increments {
            code.extend([0x41, 0xff, 0xc0]); // ASM: inc r8d
        }
        code.extend([0x0f, 0x92, 0xc0]); // ASM: setb al
        code.extend([0x0f, 0xb6, 0xc0]); // ASM: movzx eax, al
        code.push(0xc3); // ASM: ret
        lifted(&program64(&code), 0x1_4000_1000)
    };
    let (short, long) = (run(2), run(300));
    assert!(!short.contains("tmp_"), "{short}");
    assert!(long.contains("tmp_"), "{long}");
}
