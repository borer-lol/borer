//! Flags set from the flags before them: a short run reads as one
//! condition, and a long one through a temporary.

use borer_engine::program::Arch;

use crate::a32::thumb::agreed_in;
use crate::a32_image::Code;
use crate::values::overlaps::{lifted, lifted_words};
use crate::{program32, program64, runs_agree};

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

/// A run of `inc` keeps the carry whole, however long: the reader after it
/// tests the compare itself.
#[test]
fn a_long_run_that_keeps_the_carry_leaves_the_compare() {
    let mut code = vec![0x39, 0xd1]; // ASM: cmp ecx, edx
    code.extend([0x41, 0xff, 0xc0].repeat(300)); // ASM: inc r8d
    code.extend([0x0f, 0x92, 0xc0]); // ASM: setb al
    code.extend([0x0f, 0xb6, 0xc0]); // ASM: movzx eax, al
    code.push(0xc3); // ASM: ret
    let text = lifted(&program64(&code), 0x1_4000_1000);
    assert!(
        text.contains("return (uint32_t)a1 < (uint32_t)a2;"),
        "{text}"
    );
    assert!(!text.contains("tmp_"), "{text}");
}

/// A run of `adc` nests each carry in the next, with an `inc` between them
/// that keeps it, so a long one names the carry. Each sum starts from the
/// same two arguments and is dropped, so only the carry grows.
#[test]
fn a_long_run_that_nests_the_carry_names_it() {
    let run = |sums: usize| {
        let mut code = vec![0x44, 0x39, 0xc2]; // ASM: cmp edx, r8d
        for _ in 0..sums {
            code.extend([0x89, 0xd0]); // ASM: mov eax, edx
            code.extend([0x44, 0x11, 0xc0]); // ASM: adc eax, r8d
            code.extend([0x41, 0xff, 0xc1]); // ASM: inc r9d
        }
        code.extend([0x0f, 0x92, 0xc0]); // ASM: setb al
        code.extend([0x0f, 0xb6, 0xc0]); // ASM: movzx eax, al
        code.push(0xc3); // ASM: ret
        program64(&code)
    };
    let (short, long) = (run(2), run(300));
    let text = lifted(&short, 0x1_4000_1000);
    assert!(!text.contains("tmp_"), "{text}");
    let text = lifted(&long, 0x1_4000_1000);
    assert!(text.contains("tmp_"), "{text}");
    assert_flags_known(&text);
    runs_agree(&long, 0x1_4000_1000);
}

/// Checks that a text answers every condition, from temporaries it assigns.
///
/// # Arguments
///
/// * `text` - The text.
///
/// # Panics
///
/// When it reads a temporary no line assigns, or leaves a reader of the
/// flags as an instruction or as unknown flags.
fn assert_flags_known(text: &str) {
    for (at, _) in text.match_indices("tmp_") {
        let name: String = text[at..]
            .chars()
            .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
            .collect();
        assert!(text.contains(&format!("{name} = ")), "{name}: {text}");
    }
    for unknown in ["FLAGS_UNKNOWN", "flags_", "mov", "cset", "asm:"] {
        assert!(!text.contains(unknown), "{unknown}: {text}");
    }
}

/// A block after a long run of conditional compares reads the condition
/// the run named, whether one block or two lead to it.
#[test]
fn a_later_block_reads_the_condition_a_long_run_named() {
    let mut after_branch = vec![0xe351_0001]; // ASM: cmp r1, #1
    after_branch.extend((2..=9).map(|k| 0x1351_0000 | k)); // ASM: cmpne r1, #k
    let mut after_join = after_branch.clone();
    after_branch.extend([
        0x0a00_0000, // ASM: beq past the movne
        0x13a0_0007, // ASM: movne r0, #7
        0xe12f_ff1e, // ASM: bx lr
    ]);
    after_join.extend([
        0x0a00_0000, // ASM: beq past the mov
        0xe3a0_2003, // ASM: mov r2, #3
        0x13a0_0007, // ASM: movne r0, #7
        0xe080_0002, // ASM: add r0, r0, r2
        0xe12f_ff1e, // ASM: bx lr
    ]);
    for code in [after_branch, after_join] {
        let text = lifted_words(Arch::Arm, &code);
        assert!(text.contains("tmp_"), "{text}");
        assert!(text.contains("a2 == 9"), "{text}");
        assert_flags_known(&text);
        agreed_in(Code::Arm(&code));
    }
}

/// Two long runs that lead to one reader name their conditions alike, so
/// the reader answers for the run that led to it. Each has a reader of its
/// own, whose condition is the one the run leaves.
#[test]
fn two_long_runs_that_meet_name_one_condition() {
    let mut code = vec![
        0xe352_0000, // ASM: cmp r2, #0
        0x0a00_000a, // ASM: beq to the second run
        0xe351_0001, // ASM: cmp r1, #1
    ];
    code.extend((2..=9).map(|k| 0x1351_0000 | k)); // ASM: cmpne r1, #k
    code.push(0x03a0_3003); // ASM: moveq r3, #3
    code.push(0xea00_0009); // ASM: b to the movne
    code.push(0xe350_0001); // ASM: cmp r0, #1
    code.extend((2..=9).map(|k| 0x1350_0000 | k)); // ASM: cmpne r0, #k
    code.push(0x03a0_3003); // ASM: moveq r3, #3
    code.push(0x13a0_0007); // ASM: movne r0, #7
    code.push(0xe080_0003); // ASM: add r0, r0, r3
    code.push(0xe12f_ff1e); // ASM: bx lr
    let text = lifted_words(Arch::Arm, &code);
    assert!(text.contains("tmp_"), "{text}");
    assert!(text.contains("a2 == 9"), "{text}");
    assert!(text.contains("a1 == 9"), "{text}");
    assert_flags_known(&text);
    agreed_in(Code::Arm(&code));
}

/// The flags word of a long addition with carry answers a branch and then
/// another condition in the block after it.
#[test]
fn a_later_block_asks_another_condition_of_a_long_carry_chain() {
    let mut code = vec![0xe090_0001]; // ASM: adds r0, r0, r1
    code.extend([0xe0b0_0002, 0xe0b0_0003].repeat(3)); // ASM: adcs r0, r0, r2 / adcs r0, r0, r3
    code.extend([
        0x0a00_0000, // ASM: beq past the movhs
        0x23a0_0007, // ASM: movhs r0, #7
        0xe12f_ff1e, // ASM: bx lr
    ]);
    let text = lifted_words(Arch::Arm, &code);
    assert!(text.contains("tmp_"), "{text}");
    assert_flags_known(&text);
    agreed_in(Code::Arm(&code));
}

/// Each block of a long chain reads the carry the one before it leaves,
/// however many there are.
#[test]
fn every_block_of_a_long_chain_reads_the_carry_before_it() {
    /// Blocks in the chain, more than the dataflow runs passes.
    const BLOCKS: u32 = 150;
    let mut code = vec![0xe090_0001]; // ASM: adds r0, r0, r1
    for block in 0..BLOCKS {
        code.extend([0xe0b0_0002, 0xe0b0_0003].repeat(3)); // ASM: adcs r0, r0, r2 / adcs r0, r0, r3
        code.push(0x0a00_0000 | (7 * (BLOCKS - 1 - block))); // ASM: beq to the return
    }
    code.push(0x23a0_0007); // ASM: movhs r0, #7
    code.push(0xe12f_ff1e); // ASM: bx lr
    let text = lifted_words(Arch::Arm, &code);
    assert!(text.contains("tmp_"), "{text}");
    assert_flags_known(&text);
}

/// A block after a long run of `ccmp` asks again for the condition the run
/// named for its branch.
#[test]
fn a_later_arm64_block_reads_the_condition_a_long_run_named() {
    let mut code = vec![0xf100_041f]; // ASM: cmp x0, #1
    for register in 0..2 {
        // ASM: ccmp x0, #k, #4, ne / ccmp x1, #k, #4, ne
        code.extend((2..32).map(|k| 0xfa40_1804 | (k << 16) | (register << 5)));
    }
    code.extend([
        0x5400_0040, // ASM: b.eq past the mov
        0xd280_0062, // ASM: mov x2, #3
        0x1a9f_17e0, // ASM: cset w0, eq
        0x8b02_0000, // ASM: add x0, x0, x2
        0xd65f_03c0, // ASM: ret
    ]);
    let text = lifted_words(Arch::Arm64, &code);
    assert!(text.contains("tmp_"), "{text}");
    assert_flags_known(&text);
}

/// The carry a long run of `adc` leaves reads the same in a later block as
/// on the machine.
#[test]
fn a_later_block_reads_the_carry_a_long_run_leaves() {
    let mut code = vec![0x01, 0xd1]; // ASM: add ecx, edx
    code.extend([0x11, 0xd1].repeat(300)); // ASM: adc ecx, edx
    code.extend([0x72, 0x06]); // ASM: jb past the mov
    code.extend([0x41, 0xb9, 0x03, 0x00, 0x00, 0x00]); // ASM: mov r9d, 3
    code.extend([0x0f, 0x92, 0xc0]); // ASM: setb al
    code.extend([0x0f, 0xb6, 0xc0]); // ASM: movzx eax, al
    code.extend([0x44, 0x01, 0xc8]); // ASM: add eax, r9d
    code.push(0xc3); // ASM: ret
    let p = program64(&code);
    let text = lifted(&p, 0x1_4000_1000);
    assert!(text.contains("tmp_"), "{text}");
    assert_flags_known(&text);
    runs_agree(&p, 0x1_4000_1000);
}

/// The carry two paths set apart, with `stc` and `clc`, is known where they
/// meet, to a reader and to a `cmc` before it.
#[test]
fn a_carry_two_paths_set_is_known_where_they_meet() {
    for flip in [&[][..], &[0xf5_u8]] {
        let mut code = vec![
            0x85, 0xc9, // ASM: test ecx, ecx
            0x74, 0x03, // ASM: je to the clc
            0xf9, // ASM: stc
            0xeb, 0x01, // ASM: jmp past the clc
            0xf8, // ASM: clc
        ];
        code.extend(flip); // ASM: cmc
        code.extend([0x0f, 0x92, 0xc0]); // ASM: setb al
        code.extend([0x0f, 0xb6, 0xc0]); // ASM: movzx eax, al
        code.push(0xc3); // ASM: ret
        let p = program64(&code);
        assert_flags_known(&lifted(&p, 0x1_4000_1000));
        runs_agree(&p, 0x1_4000_1000);
    }
}

/// `xor` clears the carry, so the `jae` after it is always taken and the
/// text holds no branch and nothing of the block it skips.
#[test]
fn a_branch_on_the_carry_a_logic_operation_clears_is_decided() {
    let code = [
        0x8b, 0xc1, // ASM: mov eax, ecx
        0x31, 0xd0, // ASM: xor eax, edx
        0x73, 0x02, // ASM: jae 0x140001008
        0xff, 0xc0, // ASM: inc eax
        0xc3, // ASM: ret
    ];
    let text = runs_agree(&program64(&code), 0x1_4000_1000);
    assert!(text.contains("return a1 ^ a2;"), "{text}");
    assert!(!text.contains("if ("), "{text}");
}

/// `adc` after `xor` adds no carry: the text is the sum alone.
#[test]
fn an_add_with_carry_after_a_logic_operation_is_a_plain_sum() {
    let code = [
        0x8b, 0xc1, // ASM: mov eax, ecx
        0x44, 0x31, 0xc2, // ASM: xor edx, r8d
        0x11, 0xd0, // ASM: adc eax, edx
        0xc3, // ASM: ret
    ];
    let text = runs_agree(&program64(&code), 0x1_4000_1000);
    assert!(text.contains("return a1 + (a2 ^ a3);"), "{text}");
}

/// `sbb` after an ordered compare of doubles spreads the compare's carry.
#[test]
fn a_subtract_with_borrow_after_a_float_compare_reads_the_compare() {
    let code = [
        0x66, 0x0f, 0x2f, 0xc1, // ASM: comisd xmm0, xmm1
        0x1b, 0xc0, // ASM: sbb eax, eax
        0xc3, // ASM: ret
    ];
    let text = runs_agree(&program64(&code), 0x1_4000_1000);
    assert_flags_known(&text);
}

/// A branch on the zero flag of an `adc` that adds no carry reads the sum
/// where it lands, not a copy of the count from before.
#[test]
fn a_zero_test_of_an_add_with_a_clear_carry_reads_the_sum() {
    let code = [
        0xb8, 0xf8, 0xff, 0xff, 0xff, // ASM: mov eax, -8
        0x01, 0xd1, // ASM: add ecx, edx
        0x45, 0x31, 0xc0, // ASM: xor r8d, r8d
        0x83, 0xd0, 0x01, // ASM: adc eax, 1
        0x75, 0xf6, // ASM: jne 0x140001005
        0x8b, 0xc1, // ASM: mov eax, ecx
        0xc3, // ASM: ret
    ];
    let text = runs_agree(&program64(&code), 0x1_4000_1000);
    assert!(!text.contains("tmp_"), "{text}");
}

/// A branch on the carry after `inc` reads the compare before it, where a
/// later block reads the zero flag of the `inc`.
#[test]
fn a_carry_kept_over_inc_reaches_its_branch_beside_a_later_zero_test() {
    let code = [
        0x8b, 0x4c, 0x24, 0x04, // ASM: mov ecx, [esp+4]
        0x8b, 0x54, 0x24, 0x08, // ASM: mov edx, [esp+8]
        0x8b, 0x44, 0x24, 0x0c, // ASM: mov eax, [esp+0xc]
        0x66, 0x39, 0xd0, // ASM: cmp ax, dx
        0xfe, 0xc1, // ASM: inc cl
        0x72, 0x03, // ASM: jb 0x401016
        0x80, 0xc8, 0xff, // ASM: or al, 0xff
        0x0f, 0x44, 0xc8, // ASM: cmove ecx, eax
        0xc3, // ASM: ret
    ];
    let text = runs_agree(&program32(&code), 0x40_1000);
    assert!(!text.contains("uaddo"), "{text}");
}

/// The carry passes a block that only tests the zero flag of the `inc` and
/// reaches the `jb` after it.
#[test]
fn a_carry_kept_over_inc_passes_a_block_that_reads_another_flag() {
    let code = [
        0x39, 0xd1, // ASM: cmp ecx, edx
        0x41, 0xff, 0xc0, // ASM: inc r8d
        0x78, 0x0a, // ASM: js 0x140001011
        0x74, 0x08, // ASM: je 0x140001011
        0x72, 0x09, // ASM: jb 0x140001014
        0xb8, 0x01, 0x00, 0x00, 0x00, // ASM: mov eax, 1
        0xc3, // ASM: ret
        0x33, 0xc0, // ASM: xor eax, eax
        0xc3, // ASM: ret
        0x8b, 0xc2, // ASM: mov eax, edx
        0xc3, // ASM: ret
    ];
    let text = runs_agree(&program64(&code), 0x1_4000_1000);
    assert!(!text.contains("uaddo"), "{text}");
    assert_flags_known(&text);
}

/// The carry `xor` clears stays clear past a `dec` that would borrow, into
/// the block after the `jz`.
#[test]
fn a_carry_cleared_before_dec_is_clear_in_the_next_block() {
    let code = [
        0x83, 0xe1, 0x01, // ASM: and ecx, 1
        0x31, 0xc0, // ASM: xor eax, eax
        0xff, 0xc9, // ASM: dec ecx
        0x74, 0x04, // ASM: jz 0x14000100d
        0x0f, 0x92, 0xc0, // ASM: setb al
        0xc3, // ASM: ret
        0xc3, // ASM: ret
    ];
    let text = runs_agree(&program64(&code), 0x1_4000_1000);
    assert_flags_known(&text);
}

/// A loop that counts down with `dec` hands the carry of its `adc` to the
/// next round and to the `adc` after it.
#[test]
fn a_carry_chain_through_a_counted_loop_keeps_the_carry() {
    let code = [
        0x8b, 0xc1, // ASM: mov eax, ecx
        0x41, 0xb8, 0x05, 0x00, 0x00, 0x00, // ASM: mov r8d, 5
        0x85, 0xc0, // ASM: test eax, eax
        0x11, 0xd0, // ASM: adc eax, edx
        0x41, 0xff, 0xc8, // ASM: dec r8d
        0x75, 0xf9, // ASM: jne 0x14000100a
        0x83, 0xd0, 0x00, // ASM: adc eax, 0
        0xc3, // ASM: ret
    ];
    let text = runs_agree(&program64(&code), 0x1_4000_1000);
    assert_flags_known(&text);
}

/// A register that adds up the carries of a loop reads the carry each round
/// starts with, not the one the round leaves for the next.
#[test]
fn a_sum_of_the_carries_of_a_loop_reads_each_before_the_next() {
    let code = [
        0x31, 0xc0, // ASM: xor eax, eax
        0x41, 0xb8, 0x00, 0x00, 0x00, 0x00, // ASM: mov r8d, 0
        0x41, 0x83, 0xd0, 0x00, // ASM: adc r8d, 0
        0x01, 0xca, // ASM: add edx, ecx
        0xff, 0xc9, // ASM: dec ecx
        0x75, 0xf6, // ASM: jne 0x140001008
        0x41, 0x8b, 0xc0, // ASM: mov eax, r8d
        0xc3, // ASM: ret
    ];
    let text = runs_agree(&program64(&code), 0x1_4000_1000);
    assert_flags_known(&text);
}

/// A signed branch on `dec` reads the count before it, though the next round
/// reads the carry the `dec` kept.
#[test]
fn a_signed_branch_on_dec_beside_a_kept_carry_is_a_comparison() {
    let code = [
        0x85, 0xc9, // ASM: test ecx, ecx
        0x11, 0xd0, // ASM: adc eax, edx
        0xff, 0xc9, // ASM: dec ecx
        0x7f, 0xfa, // ASM: jg 0x140001002
        0xc3, // ASM: ret
    ];
    let text = lifted(&program64(&code), 0x1_4000_1000);
    assert_flags_known(&text);
    assert!(text.contains("> 1"), "{text}");
}

/// The zero, signed and carry branches after `dec`, each in a block of its
/// own, read the count, the count before it and the compare.
#[test]
fn later_blocks_read_each_source_of_the_flags_after_dec() {
    let code = [
        0x39, 0xd1, // ASM: cmp ecx, edx
        0x41, 0xff, 0xc8, // ASM: dec r8d
        0x74, 0x0a, // ASM: je 0x140001011
        0x7f, 0x0b, // ASM: jg 0x140001014
        0x72, 0x0c, // ASM: jb 0x140001017
        0xb8, 0x01, 0x00, 0x00, 0x00, // ASM: mov eax, 1
        0xc3, // ASM: ret
        0x33, 0xc0, // ASM: xor eax, eax
        0xc3, // ASM: ret
        0x8b, 0xc2, // ASM: mov eax, edx
        0xc3, // ASM: ret
        0x8b, 0xc1, // ASM: mov eax, ecx
        0xc3, // ASM: ret
    ];
    let text = runs_agree(&program64(&code), 0x1_4000_1000);
    assert_flags_known(&text);
    assert!(text.contains("> 1"), "{text}");
}

/// A signed branch reads the count `dec` left after its register is written
/// again.
#[test]
fn a_signed_branch_reads_the_count_of_a_register_written_since() {
    let code = [
        0x39, 0xd1, // ASM: cmp ecx, edx
        0x41, 0xff, 0xc8, // ASM: dec r8d
        0x44, 0x8b, 0xc2, // ASM: mov r8d, edx
        0x7f, 0x05, // ASM: jg 0x14000100f
        0x72, 0x07, // ASM: jb 0x140001013
        0x8b, 0xc1, // ASM: mov eax, ecx
        0xc3, // ASM: ret
        0x41, 0x8b, 0xc0, // ASM: mov eax, r8d
        0xc3, // ASM: ret
        0x33, 0xc0, // ASM: xor eax, eax
        0xc3, // ASM: ret
    ];
    let text = runs_agree(&program64(&code), 0x1_4000_1000);
    assert_flags_known(&text);
}

/// The signed codes and the overflow after a narrow `dec` or `inc` that
/// keeps the carry read the count at its own width.
///
/// The overflow cases count from the last positive value or the one after
/// it, so half the runs set it. The `setl` case counts up to 0x7f or past
/// it, where the sign alone would say less.
#[test]
fn signed_conditions_after_a_narrow_step_that_keeps_the_carry_agree() {
    let greater_byte = [
        0x39, 0xd1, // ASM: cmp ecx, edx
        0x41, 0xfe, 0xc8, // ASM: dec r8b
        0x0f, 0x9f, 0xc0, // ASM: setg al
        0x19, 0xd2, // ASM: sbb edx, edx
        0x0f, 0xb6, 0xc0, // ASM: movzx eax, al
        0xc3, // ASM: ret
    ];
    let greater_word = [
        0x39, 0xd1, // ASM: cmp ecx, edx
        0x66, 0x41, 0xff, 0xc8, // ASM: dec r8w
        0x0f, 0x9f, 0xc0, // ASM: setg al
        0x19, 0xd2, // ASM: sbb edx, edx
        0x0f, 0xb6, 0xc0, // ASM: movzx eax, al
        0xc3, // ASM: ret
    ];
    let overflow_byte = [
        0x41, 0x80, 0xe0, 0x01, // ASM: and r8b, 1
        0x41, 0x80, 0xc0, 0x7f, // ASM: add r8b, 0x7f
        0x39, 0xd1, // ASM: cmp ecx, edx
        0x41, 0xfe, 0xc8, // ASM: dec r8b
        0x0f, 0x90, 0xc0, // ASM: seto al
        0x19, 0xd2, // ASM: sbb edx, edx
        0x0f, 0xb6, 0xc0, // ASM: movzx eax, al
        0xc3, // ASM: ret
    ];
    let overflow_word = [
        0x66, 0x41, 0x83, 0xe0, 0x01, // ASM: and r8w, 1
        0x66, 0x41, 0x81, 0xc0, 0xff, 0x7f, // ASM: add r8w, 0x7fff
        0x39, 0xd1, // ASM: cmp ecx, edx
        0x66, 0x41, 0xff, 0xc0, // ASM: inc r8w
        0x0f, 0x90, 0xc0, // ASM: seto al
        0x19, 0xd2, // ASM: sbb edx, edx
        0x0f, 0xb6, 0xc0, // ASM: movzx eax, al
        0xc3, // ASM: ret
    ];
    let less_byte = [
        0x41, 0x80, 0xe0, 0x01, // ASM: and r8b, 1
        0x41, 0x80, 0xc0, 0x7e, // ASM: add r8b, 0x7e
        0x39, 0xd1, // ASM: cmp ecx, edx
        0x41, 0xfe, 0xc0, // ASM: inc r8b
        0x0f, 0x9c, 0xc0, // ASM: setl al
        0x19, 0xd2, // ASM: sbb edx, edx
        0x0f, 0xb6, 0xc0, // ASM: movzx eax, al
        0xc3, // ASM: ret
    ];
    for code in [
        &less_byte[..],
        &greater_byte,
        &greater_word,
        &overflow_byte,
        &overflow_word,
    ] {
        let text = runs_agree(&program64(code), 0x1_4000_1000);
        assert_flags_known(&text);
    }
}

/// A carry kept over an `inc` of a compared operand reads that operand as
/// the compare saw it.
#[test]
fn a_kept_carry_reads_a_compared_operand_from_before_the_inc() {
    let memory = [
        0x8b, 0xc2, // ASM: mov eax, edx
        0x3b, 0x01, // ASM: cmp eax, [rcx]
        0xff, 0x01, // ASM: inc dword [rcx]
        0x0f, 0x92, 0xc0, // ASM: setb al
        0x0f, 0xb6, 0xc0, // ASM: movzx eax, al
        0xc3, // ASM: ret
    ];
    let register = [
        0x8b, 0xc1, // ASM: mov eax, ecx
        0x39, 0xd0, // ASM: cmp eax, edx
        0xff, 0xc0, // ASM: inc eax
        0x0f, 0x92, 0xc1, // ASM: setb cl
        0x0f, 0xb6, 0xc9, // ASM: movzx ecx, cl
        0x01, 0xc8, // ASM: add eax, ecx
        0xc3, // ASM: ret
    ];
    for code in [&memory[..], &register] {
        let text = runs_agree(&program64(code), 0x1_4000_1000);
        assert_flags_known(&text);
    }
}

/// `adc` after a join whose first reader asks for a clear carry takes in the
/// carry that answer says is set.
#[test]
fn an_add_with_carry_after_a_join_that_asked_for_a_clear_one_reads_it() {
    let code = [
        0x8b, 0xc1, // ASM: mov eax, ecx
        0x45, 0x85, 0xc0, // ASM: test r8d, r8d
        0x74, 0x04, // ASM: je 0x14000100b
        0x39, 0xd1, // ASM: cmp ecx, edx
        0xeb, 0x03, // ASM: jmp 0x14000100e
        0x44, 0x39, 0xc2, // ASM: cmp edx, r8d
        0x41, 0x0f, 0x93, 0xc1, // ASM: setae r9b
        0x11, 0xd0, // ASM: adc eax, edx
        0xc3, // ASM: ret
    ];
    let text = runs_agree(&program64(&code), 0x1_4000_1000);
    assert_flags_known(&text);
}
