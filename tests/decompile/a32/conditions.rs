//! ARM32 instructions under a condition: what they read is read as they
//! found it, whatever their access writes out.

use borer_engine::program::Arch;

use crate::a32::thumb::{AT, agreed_in};
use crate::a32_image::{Code, image};
use crate::values::overlaps::{holds_lines, lifted, lifted_words, reads_the_old};

/// A load over the register an `IT` block's store asks of.
const IT_STORE: [u16; 12] = [
    0x469c, // ASM: mov r12, r3
    0x2a00, // ASM: cmp r2, #0
    0xd000, // ASM: beq 0x20008
    0x4694, // ASM: mov r12, r2
    0xf1bc, 0x0f00, // ASM: cmp.w r12, #0
    0xf8d1, 0xc000, // ASM: ldr.w r12, [r1]
    0xbf18, // ASM: it ne
    0x6002, // ASM: strne r2, [r0]
    0x4660, // ASM: mov r0, r12
    0x4770, // ASM: bx lr
];

/// Returns the lifted text of an A32 function whose `r12` holds one of two
/// arguments, so the text names it, when `body` starts.
///
/// # Arguments
///
/// * `body` - The instructions after the two paths join.
fn joined(body: &[u32]) -> String {
    lifted_words(Arch::Arm, &joined_words(body))
}

/// Returns the instructions [`joined`] lifts.
///
/// # Arguments
///
/// * `body` - The instructions after the two paths join.
fn joined_words(body: &[u32]) -> Vec<u32> {
    let mut words = vec![
        0xe1a0_c003, // ASM: mov r12, r3
        0xe352_0000, // ASM: cmp r2, #0
        0x0a00_0000, // ASM: beq 0x401010
        0xe1a0_c002, // ASM: mov r12, r2
    ];
    words.extend_from_slice(body);
    words
}

/// Returns how many temporaries a text assigns.
///
/// # Arguments
///
/// * `text` - The text.
fn temporaries(text: &str) -> usize {
    let assigned = |l: &&str| l.trim_start().starts_with("tmp_");
    text.lines().filter(assigned).count()
}

/// A store under a condition asks of the register compared, not of what a
/// load has put in it since.
#[test]
fn a_store_asks_of_the_register_its_compare_read() {
    let text = joined(&[
        0xe35c_0000, // ASM: cmp r12, #0
        0xe591_c000, // ASM: ldr r12, [r1]
        0x1580_2000, // ASM: strne r2, [r0]
        0xe1a0_000c, // ASM: mov r0, r12
        0xe12f_ff1e, // ASM: bx lr
    ]);
    reads_the_old(&text, "r12", "*(uint32_t*)a2", "if (");
}

/// So does a store in a Thumb `IT` block.
#[test]
fn a_store_in_an_it_block_asks_of_the_register_its_compare_read() {
    let text = lifted(&image(AT, Code::Thumb(&IT_STORE)), AT);
    reads_the_old(&text, "r12", "*(uint32_t*)a2", "if (");
}

/// That store agrees with the emulator.
#[test]
fn a_store_in_an_it_block_agrees_with_the_emulator() {
    agreed_in(Code::Thumb(&IT_STORE));
}

/// So does a store through a computed frame address, which writes out a
/// register loaded from a slot it may reach.
#[test]
fn a_store_to_the_frame_asks_of_the_register_its_compare_read() {
    let words = [
        0xe24d_d010, // ASM: sub sp, sp, #0x10
        0xe1a0_c003, // ASM: mov r12, r3
        0xe352_0000, // ASM: cmp r2, #0
        0x0a00_0000, // ASM: beq 0x401014
        0xe1a0_c002, // ASM: mov r12, r2
        0xe35c_0000, // ASM: cmp r12, #0
        0xe59d_c00c, // ASM: ldr r12, [sp, #0xc]
        0x178d_1102, // ASM: strne r1, [sp, r2, lsl #2]
        0xe1a0_000c, // ASM: mov r0, r12
        0xe28d_d010, // ASM: add sp, sp, #0x10
        0xe12f_ff1e, // ASM: bx lr
    ];
    let text = lifted_words(Arch::Arm, &words);
    reads_the_old(&text, "r12", "local_4", "if (");
}

/// A value loaded over its own address and then compared is asked for by
/// the register's name once that is written, not loaded again through it.
#[test]
fn a_store_asks_of_a_load_over_its_own_address_by_name() {
    let text = joined(&[
        0xe59c_c000, // ASM: ldr r12, [r12]
        0xe35c_0000, // ASM: cmp r12, #0
        0x1580_2000, // ASM: strne r2, [r0]
        0xe1a0_000c, // ASM: mov r0, r12
        0xe12f_ff1e, // ASM: bx lr
    ]);
    assert!(text.contains("if (r12 != 0) {"), "{text}");
    assert!(temporaries(&text) <= 1, "{text}");
}

/// A condition no write-out touches is asked as it stands: the one
/// temporary is what memory held, which every such store reads.
#[test]
fn a_store_under_an_untouched_condition_copies_no_operand() {
    let text = joined(&[
        0xe353_0000, // ASM: cmp r3, #0
        0xe591_c000, // ASM: ldr r12, [r1]
        0x1580_2000, // ASM: strne r2, [r0]
        0xe1a0_000c, // ASM: mov r0, r12
        0xe12f_ff1e, // ASM: bx lr
    ]);
    assert!(text.contains("if (a4 != 0) {"), "{text}");
    assert!(temporaries(&text) <= 1, "{text}");
}

/// A load under a condition on the slot it reads, with a byte stored there
/// between.
const SLOT_LOAD: [u32; 7] = [
    0xe24d_d008, // ASM: sub sp, sp, #8
    0xe59d_2004, // ASM: ldr r2, [sp, #4]
    0xe352_0000, // ASM: cmp r2, #0
    0xe5cd_3004, // ASM: strb r3, [sp, #4]
    0x159d_0004, // ASM: ldrne r0, [sp, #4]
    0xe28d_d008, // ASM: add sp, sp, #8
    0xe12f_ff1e, // ASM: bx lr
];

/// Returns the value the lifted text of an A32 function returns, from its
/// one `return` line.
///
/// # Arguments
///
/// * `words` - The function.
///
/// # Panics
///
/// When the function returns nothing, or in two places.
fn returned(words: &[u32]) -> String {
    let text = lifted_words(Arch::Arm, words);
    let mut back = text
        .lines()
        .filter_map(|l| l.trim_start().strip_prefix("return "));
    let value = back.next();
    assert!(value.is_some() && back.next().is_none(), "{text}");
    value.unwrap_or_default().to_owned()
}

/// A load under a condition asks of the slot as its compare read it, not
/// of the byte stored there since, which the load writes out.
#[test]
fn a_load_asks_of_the_slot_its_compare_read() {
    let value = returned(&SLOT_LOAD);
    assert!(value.contains("tmp_"), "{value}");
}

/// That load agrees with the emulator.
#[test]
fn a_load_of_a_partly_stored_slot_agrees_with_the_emulator() {
    agreed_in(Code::Arm(&SLOT_LOAD));
}

/// A load under a condition keeps what its register held, not what the
/// slot that came from holds once a byte of it is written out.
#[test]
fn a_load_keeps_the_register_a_slot_was_read_into() {
    let value = returned(&[
        0xe24d_d008, // ASM: sub sp, sp, #8
        0xe59d_0004, // ASM: ldr r0, [sp, #4]
        0xe5cd_3004, // ASM: strb r3, [sp, #4]
        0xe351_0000, // ASM: cmp r1, #0
        0x159d_0004, // ASM: ldrne r0, [sp, #4]
        0xe28d_d008, // ASM: add sp, sp, #8
        0xe12f_ff1e, // ASM: bx lr
    ]);
    assert!(value.contains('?') && value.contains("r0"), "{value}");
}

/// So does the second register of a pair.
#[test]
fn a_pair_load_keeps_the_register_a_slot_was_read_into() {
    let value = returned(&[
        0xe24d_d008, // ASM: sub sp, sp, #8
        0xe59d_1004, // ASM: ldr r1, [sp, #4]
        0xe5cd_3004, // ASM: strb r3, [sp, #4]
        0xe352_0000, // ASM: cmp r2, #0
        0x11cd_00d0, // ASM: ldrdne r0, r1, [sp]
        0xe1a0_0001, // ASM: mov r0, r1
        0xe28d_d008, // ASM: add sp, sp, #8
        0xe12f_ff1e, // ASM: bx lr
    ]);
    assert!(value.contains('?') && value.contains("r1"), "{value}");
}

/// A word stored whole is what the load under a condition reads, and
/// nothing is copied for it.
#[test]
fn a_load_of_a_whole_store_copies_no_operand() {
    let text = lifted_words(
        Arch::Arm,
        &[
            0xe24d_d008, // ASM: sub sp, sp, #8
            0xe59d_2004, // ASM: ldr r2, [sp, #4]
            0xe352_0000, // ASM: cmp r2, #0
            0xe58d_3004, // ASM: str r3, [sp, #4]
            0x159d_0004, // ASM: ldrne r0, [sp, #4]
            0xe28d_d008, // ASM: add sp, sp, #8
            0xe12f_ff1e, // ASM: bx lr
        ],
    );
    assert!(text.contains("a4"), "{text}");
    assert_eq!(temporaries(&text), 0, "{text}");
}

/// Code that leaves in `r1` a value a little too small to be written out
/// for its size, so what uses it is.
const LONG: [u32; 3] = [
    0xe080_1181, // ASM: add r1, r0, r1, lsl #3
    0xe081_1283, // ASM: add r1, r1, r3, lsl #5
    0xe021_13a0, // ASM: eor r1, r1, r0, lsr #7
];

/// An addition of [`LONG`] under a condition, whose flags are read.
const LONG_SUM: [u32; 5] = [
    0xe35c_0000, // ASM: cmp r12, #0
    0x109c_c001, // ASM: addsne r12, r12, r1
    0x03a0_0007, // ASM: moveq r0, #7
    0xe582_c000, // ASM: str r12, [r2]
    0xe12f_ff1e, // ASM: bx lr
];

/// A load at an address made of [`LONG`], under a condition.
const LONG_LOAD: [u32; 4] = [
    0xe35c_0000, // ASM: cmp r12, #0
    0x179c_c101, // ASM: ldrne r12, [r12, r1, lsl #2]
    0xe1a0_000c, // ASM: mov r0, r12
    0xe12f_ff1e, // ASM: bx lr
];

/// Returns [`LONG`] and the instructions that use it.
///
/// # Arguments
///
/// * `rest` - Those instructions.
fn long_then(rest: &[u32]) -> Vec<u32> {
    LONG.iter().chain(rest).copied().collect()
}

/// The flags an addition under a condition leaves are chosen by the
/// register as it was, though its long sum is written out at once.
#[test]
fn the_flags_of_a_long_sum_ask_of_the_register_before_it() {
    let value = returned(&joined_words(&long_then(&LONG_SUM)));
    assert!(value.contains('?') && !value.contains("r12"), "{value}");
}

/// Those flags agree with the emulator.
#[test]
fn the_flags_of_a_long_sum_agree_with_the_emulator() {
    agreed_in(Code::Arm(&joined_words(&long_then(&LONG_SUM))));
}

/// A load under a condition stays under it when its long address has the
/// value written out at once.
#[test]
fn a_load_at_a_long_address_stays_under_its_condition() {
    let text = joined(&long_then(&LONG_LOAD));
    let mut loads = text.lines().filter(|l| l.contains("(uint32_t*)"));
    let load = loads.next();
    assert!(load.is_some_and(|l| l.contains('?')), "{text}");
    assert_eq!(loads.next(), None, "{text}");
}

/// That load agrees with the emulator.
#[test]
fn a_load_at_a_long_address_agrees_with_the_emulator() {
    agreed_in(Code::Arm(&joined_words(&long_then(&LONG_LOAD))));
}

/// Returns an A32 function that compares what `[sp]` held before a store
/// there, and under that condition runs `access` at `[r1, r2, lsl #2]`:
/// `r1` is `sp + 8` and `r2` the low bit of an `r12` loaded over since.
///
/// # Arguments
///
/// * `access` - The access.
fn above_a_store(access: u32) -> [u32; 15] {
    [
        0xe24d_d010, // ASM: sub sp, sp, #0x10
        0xe1a0_c003, // ASM: mov r12, r3
        0xe352_0000, // ASM: cmp r2, #0
        0x0a00_0000, // ASM: beq 0x401014
        0xe1a0_c002, // ASM: mov r12, r2
        0xe59d_3000, // ASM: ldr r3, [sp]
        0xe58d_1000, // ASM: str r1, [sp]
        0xe20c_2001, // ASM: and r2, r12, #1
        0xe591_c000, // ASM: ldr r12, [r1]
        0xe28d_1008, // ASM: add r1, sp, #8
        0xe353_0000, // ASM: cmp r3, #0
        access,
        0xe020_000c, // ASM: eor r0, r0, r12
        0xe28d_d010, // ASM: add sp, sp, #0x10
        0xe12f_ff1e, // ASM: bx lr
    ]
}

/// An access whose small index is copied out still reaches only up from
/// its base, so a store below it is not written out around the condition.
///
/// # Panics
///
/// When the store stands in the text before the slot's old value is read,
/// or the emulator disagrees.
#[test]
fn a_store_below_an_access_stays_after_the_condition_on_its_slot() {
    // ASM: strne r0, [r1, r2, lsl #2] / ldrne r0, [r1, r2, lsl #2]
    for access in [0x1781_0102, 0x1791_0102] {
        let words = above_a_store(access);
        let text = lifted_words(Arch::Arm, &words);
        assert!(text.contains("local_10 != 0"), "{text}");
        assert!(!text.contains("local_10 = a2;"), "{text}");
        agreed_in(Code::Arm(&words));
    }
}

/// An access whose index register its own settling writes out may reach any
/// slot by that register's name, so the condition is held before the store
/// over the slot it asks of.
///
/// # Panics
///
/// When the condition reads the slot after the store, or the emulator
/// disagrees.
#[test]
fn a_condition_is_held_before_a_store_an_index_written_out_may_reach() {
    // ASM: strne r0, [r1, r2, lsl #2] / ldrne r0, [r1, r2, lsl #2]
    for access in [0x1781_0102, 0x1791_0102] {
        let words = [
            0xe24d_d010, // ASM: sub sp, sp, #0x10
            0xe59d_3000, // ASM: ldr r3, [sp]
            0xe58d_1000, // ASM: str r1, [sp]
            0xe59d_200c, // ASM: ldr r2, [sp, #0xc]
            0xe202_2001, // ASM: and r2, r2, #1
            0xe58d_000c, // ASM: str r0, [sp, #0xc]
            0xe28d_1008, // ASM: add r1, sp, #8
            0xe353_0000, // ASM: cmp r3, #0
            access,
            0xe28d_d010, // ASM: add sp, sp, #0x10
            0xe12f_ff1e, // ASM: bx lr
        ];
        let text = lifted_words(Arch::Arm, &words);
        holds_lines(&text, &["r2 = local_4 & 1;", "local_4 = a1;"]);
        let copied = |l: &str| l.trim().strip_suffix(" = local_10;").map(str::to_owned);
        let held = text.lines().find_map(copied).unwrap_or_default();
        assert!(held.starts_with("tmp_"), "{text}");
        holds_lines(&text, &[&format!("{held} = local_10;"), "local_10 = a2;"]);
        let after = text.split_once("local_10 = a2;").map(|(_, after)| after);
        assert!(
            after.is_some_and(|l| l.contains(&held) && !l.contains("local_10")),
            "{text}"
        );
        agreed_in(Code::Arm(&words));
    }
}
