//! ARM32 instructions under a condition: what they read is read as they
//! found it, whatever their access writes out.

use borer_engine::program::Arch;

use super::overlaps::{lifted, lifted_words, reads_the_old};
use super::thumb::{AT, agreed_in};
use crate::a32_emulate::{Code, image};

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
    let mut words = vec![
        0xe1a0_c003, // ASM: mov r12, r3
        0xe352_0000, // ASM: cmp r2, #0
        0x0a00_0000, // ASM: beq 0x401010
        0xe1a0_c002, // ASM: mov r12, r2
    ];
    words.extend_from_slice(body);
    lifted_words(Arch::Arm, &words)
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
