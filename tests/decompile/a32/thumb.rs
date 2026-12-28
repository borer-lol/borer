//! T32 shapes an unoptimized build leaves: `IT` selects and compare trees.

use crate::a32_image::{Code, image};
use crate::*;
use borer_engine::analysis::decompile::replay::{Claim, Replayed, replay_function, replay_tsv};
use borer_engine::analysis::decompile::verify::{verify, verify_tsv};
use borer_engine::analysis::decompile::warnings;

/// Where each routine is placed and entered.
pub(crate) const AT: u64 = 0x2_0000;

/// Decompiles a T32 routine at [`AT`] and requires its lift and its text
/// to agree with the ARM32 machine.
///
/// # Arguments
///
/// * `code` - The routine.
///
/// # Returns
///
/// The text.
fn agreed(code: &[u16]) -> String {
    agreed_in(Code::Thumb(code))
}

/// Decompiles an ARM32 routine at [`AT`] and requires its lift and its
/// text to agree with the ARM32 machine, on at least one block of the text.
///
/// # Arguments
///
/// * `code` - The routine, in the instruction set it starts in.
///
/// # Returns
///
/// The text.
pub(crate) fn agreed_in(code: Code<'_>) -> String {
    let (text, r) = replayed(code);
    assert!(r.checked > 0, "{}", replay_tsv(&r));
    text
}

/// Decompiles an ARM32 routine at [`AT`] and requires its lift to agree
/// with the ARM32 machine, and its text where the replay can compare it.
///
/// # Arguments
///
/// * `code` - The routine, in the instruction set it starts in.
///
/// # Returns
///
/// The text, and what the replay compared and skipped.
fn replayed(code: Code<'_>) -> (String, Replayed) {
    let p = image(AT, code);
    let a = Analysis::compute(&p);
    for seed in 1..=8 {
        let v = verify(&p, &a, &[AT], seed);
        assert!(v.mismatches.is_empty(), "seed {seed}: {}", verify_tsv(&v));
        assert!(v.checked > 0, "seed {seed}: {}", verify_tsv(&v));
    }
    let r = replay_function(&p, &a, AT, 1);
    assert!(r.wrong().is_empty(), "{}", replay_tsv(&r));
    let text = decompile(&p, &a, &Overlay::default(), AT).unwrap_or_default();
    (text, r)
}

/// Reading `d0` after replacing `s1` still consumes the incoming `s0`.
///
/// The replay compares no block with a float move, so only the lift is held
/// against the emulator.
///
/// # Panics
///
/// If the emulator and the lifted code read different values, or the replay
/// skips the block for another reason.
#[test]
fn reading_a_partly_written_double_agrees_with_the_emulator() {
    let (text, r) = replayed(Code::Thumb(&[
        0xee00, 0x0a90, // ASM: vmov s1, r0
        0xec51, 0x0b10, // ASM: vmov r0, r1, d0
        0x4770, // ASM: bx lr
    ]));
    let skipped = r.skipped.get("an instruction outside the checked subset");
    assert_eq!((r.blocks, skipped), (1, Some(&1)), "{}", replay_tsv(&r));
    assert!(text.contains("float a2"), "{text}");
}

/// `ite ne; movne; moveq` setting 1 or 0 is the compare itself, and agrees
/// with the emulator.
///
/// The second move's select holds the first's under the inverse
/// condition, whose other side is never read.
#[test]
fn an_it_pair_of_moves_agrees_with_the_emulator_as_a_compare() {
    let text = agreed(&[
        0x4603, // ASM: mov r3, r0
        0xf003, 0x7300, // ASM: and r3, r3, #0x2000000
        0x2b00, // ASM: cmp r3, #0
        0xbf14, // ASM: ite ne
        0x2301, // ASM: movne r3, #1
        0x2300, // ASM: moveq r3, #0
        0xb2db, // ASM: uxtb r3, r3
        0x4618, // ASM: mov r0, r3
        0x4770, // ASM: bx lr
    ]);
    assert!(text.contains("(a1 & 0x2000000) != 0"), "{text}");
    assert!(!text.contains('?'), "{text}");
}

/// `ite eq; biceq; orrne` on one word stored back is the `if`/`else` of
/// the bit, and agrees with the emulator.
///
/// Each move's select reads the other's under the inverse condition,
/// where the other is not taken.
#[test]
fn an_it_pair_of_bit_updates_agrees_with_the_emulator_as_an_if() {
    let text = agreed(&[
        0x68c3, // ASM: ldr r3, [r0, #0xc]
        0x2908, // ASM: cmp r1, #8
        0xbf0c, // ASM: ite eq
        0xf423, 0x5380, // ASM: biceq r3, r3, #0x1000
        0xf443, 0x5380, // ASM: orrne r3, r3, #0x1000
        0x60c3, // ASM: str r3, [r0, #0xc]
        0x4770, // ASM: bx lr
    ]);
    assert!(text.contains("if (a2 != 8) {"), "{text}");
    assert!(text.contains("} else {"), "{text}");
    assert!(!text.contains('?'), "{text}");
}

/// GCC's remainder by a power of two through the magnitude (`rsbs`, two
/// masks, `it pl; rsbpl`) is the signed `%` and agrees with the emulator.
#[test]
fn a_signed_remainder_by_a_power_of_two_agrees_with_the_emulator() {
    let text = agreed(&[
        0x4603, // ASM: mov r3, r0
        0x3301, // ASM: adds r3, #1
        0x425a, // ASM: rsbs r2, r3, #0
        0xf003, 0x037f, // ASM: and r3, r3, #0x7f
        0xf002, 0x027f, // ASM: and r2, r2, #0x7f
        0xbf58, // ASM: it pl
        0x4253, // ASM: rsbpl r3, r2, #0
        0x4618, // ASM: mov r0, r3
        0x4770, // ASM: bx lr
    ]);
    assert!(text.contains("% 128"), "{text}");
    assert!(!text.contains('?'), "{text}");
}

/// A compare tree whose last miss jumps to the default through a block
/// holding only that jump is one `switch`: the jump is a detour to the one
/// default the range split also reaches.
#[test]
fn a_compare_tree_through_a_jump_to_its_default_is_a_switch() {
    let text = agreed(&[
        0x2804, // ASM: cmp r0, #4
        0xd00a, // ASM: beq 0x1a
        0x2804, // ASM: cmp r0, #4
        0xdc0a, // ASM: bgt 0x1e
        0x2800, // ASM: cmp r0, #0
        0xd002, // ASM: beq 0x12
        0x2803, // ASM: cmp r0, #3
        0xd002, // ASM: beq 0x16
        0xe005, // ASM: b 0x1e
        0x200a, // ASM: movs r0, #10
        0x4770, // ASM: bx lr
        0x201e, // ASM: movs r0, #30
        0x4770, // ASM: bx lr
        0x2028, // ASM: movs r0, #40
        0x4770, // ASM: bx lr
        0x2000, // ASM: movs r0, #0
        0x4770, // ASM: bx lr
    ]);
    assert!(text.contains("switch (a1) {"), "{text}");
    for case in ["case 0:", "case 3:", "case 4:"] {
        assert!(text.contains(case), "{text}");
    }
    assert!(!text.contains("if ("), "{text}");
}

/// Selects on the carry after an `ands`, under two different carries, keep
/// every arm and agree with the emulator.
///
/// `ands` sets N and Z from its result and leaves C as the compare before
/// it set it, so two `movcs` after two `ands` of one value test different
/// carries though their flags name the same result.
#[test]
fn carry_selects_after_ands_keep_every_arm_and_each_agrees_with_the_emulator() {
    let text = agreed(&[
        0x429a, // ASM: cmp r2, r3
        0x4008, // ASM: ands r0, r1
        0xbf08, // ASM: it eq
        0x2501, // ASM: moveq r5, #1
        0xbf28, // ASM: it cs
        0x2502, // ASM: movcs r5, #2
        0x42b2, // ASM: cmp r2, r6
        0x4008, // ASM: ands r0, r1
        0xbf08, // ASM: it eq
        0x2503, // ASM: moveq r5, #3
        0xbf28, // ASM: it cs
        0x2504, // ASM: movcs r5, #4
        0x4628, // ASM: mov r0, r5
        0x4770, // ASM: bx lr
    ]);
    for k in ["r5 = 1;", "r5 = 2;", "r5 = 3;", "? 4 :"] {
        assert!(text.contains(k), "{text}");
    }
}

/// A store below its base by an index is compared through the slot it lands
/// on, whether the index is bounded or may reach any slot.
#[test]
fn a_store_an_index_below_its_base_is_compared() {
    let bounded = [
        0xe1a0_0000, // ASM: mov r0, r0
        0xe703_0102, // ASM: str r0, [r3, -r2, lsl #2]
    ];
    let any = [
        0xe242_2001, // ASM: sub r2, r2, #1
        0xe783_0102, // ASM: str r0, [r3, r2, lsl #2]
    ];
    for [index, store] in [bounded, any] {
        let (_, r) = replayed(Code::Arm(&[
            0xe24d_d010, // ASM: sub sp, sp, #0x10
            0xe58d_1004, // ASM: str r1, [sp, #4]
            0xe202_2001, // ASM: and r2, r2, #1
            0xe28d_3008, // ASM: add r3, sp, #8
            index,
            store,
            0xe59d_0004, // ASM: ldr r0, [sp, #4]
            0xe28d_d010, // ASM: add sp, sp, #0x10
            0xe12f_ff1e, // ASM: bx lr
        ]));
        assert_eq!(r.unreadable.get(&Claim::Return), None, "{}", replay_tsv(&r));
        let compared = r.compared.get(&Claim::Return).copied();
        assert!(compared.is_some_and(|n| n > 0), "{}", replay_tsv(&r));
    }
}

/// A switch of more than a thousand cases keeps every one of them, up to the
/// 4,096 a table may hold, and one of 4,097 keeps none.
///
/// Its last case returns 7 and every other 0, so a table cut short loses the
/// last.
///
/// # Panics
///
/// When a case is missing from the table or from the text, or a table past the
/// cap is read.
#[test]
fn a_large_arm32_switch_keeps_every_case() {
    for (guard, cases) in [
        ([0xe350_0e41, 0x8a00_0000], 1_041_usize), // ASM: cmp r0, #1040; bhi 0x2000c
        ([0xe350_0a01, 0x2a00_0000], 4_096),       // ASM: cmp r0, #4096; bhs 0x2000c
        ([0xe350_0a01, 0x8a00_0000], 4_097),       // ASM: cmp r0, #4096; bhi 0x2000c
    ] {
        let mut words: Vec<u32> = guard.to_vec();
        words.extend([
            0xe79f_f100, // ASM: ldr pc, [pc, r0, lsl #2]
            0xe12f_ff1e, // ASM: bx lr
        ]);
        let zero = 0x2_0010 + 4 * u32::try_from(cases).expect("fits");
        words.extend(vec![zero; cases - 1]);
        words.extend([
            zero + 8,
            0xe3a0_0000, // ASM: mov r0, #0
            0xe12f_ff1e, // ASM: bx lr
            0xe3a0_0007, // ASM: mov r0, #7
            0xe12f_ff1e, // ASM: bx lr
        ]);
        let p = image(AT, Code::Arm(&words));
        let a = Analysis::compute(&p);
        let table = a.jump_tables.get(&(AT + 8));
        let whole = cases <= 4_096;
        assert_eq!(table.map(Vec::len), whole.then_some(cases));
        let last = table.and_then(|t| t.last()).copied();
        assert_eq!(last, whole.then_some(u64::from(zero + 8)));
        let text = decompile(&p, &a, &Overlay::default(), AT).expect("decompiles");
        for case in [0, 1_023, 1_024, cases - 1] {
            let label = format!("case {case}:");
            assert_eq!(text.contains(&label), whole, "{label}");
        }
        assert_eq!(text.contains("goto *"), !whole, "{cases} cases");
    }
}

/// An import thunk of a Windows on ARM image on disk agrees with the machine.
///
/// Its slot holds the address of a name there, `0x2c3e`, which is no
/// instruction's, so where the jump goes counts as not readable. A bound slot
/// holds a Thumb function's address with its low bit set, and the text keeps
/// the bit.
///
/// # Panics
///
/// When the text and the machine disagree.
#[test]
fn an_import_thunk_on_disk_agrees_with_the_emulator() {
    for (slot, readable) in [(0x2c3e, false), (0x2c3f, true)] {
        let (text, r) = replayed(Code::Thumb(&[
            0xf240, 0x0c0c, // ASM: movw r12, #0xc
            0xf2c0, 0x0c02, // ASM: movt r12, #0x2
            0xf8dc, 0xf000, // ASM: ldr.w pc, [r12]
            slot, 0x0000, // ASM: .word slot
        ]));
        assert!(text.contains("goto *"), "{text}");
        let compared = r.compared.contains_key(&Claim::Target);
        let unreadable = r.unreadable.contains_key(&Claim::Target);
        assert_eq!(
            (compared, unreadable),
            (readable, !readable),
            "{}",
            replay_tsv(&r)
        );
    }
}

/// A jump that loads its own target may leave the function with the argument
/// registers, so what each path before it puts in one is written out.
///
/// # Panics
///
/// When a value is missing from the text, or disagrees with the emulator.
#[test]
fn an_argument_set_before_a_loaded_jump_is_kept() {
    let text = agreed_in(Code::Arm(&[
        0xe350_0000, // ASM: cmp r0, #0
        0x1a00_0001, // ASM: bne 0x20010
        0xe3a0_1007, // ASM: mov r1, #7
        0xea00_0000, // ASM: b 0x20014
        0xe3a0_1009, // ASM: mov r1, #9
        0xe593_f000, // ASM: ldr pc, [r3]
    ]));
    assert!(text.contains("goto *"), "{text}");
    for set in [" = 7;", " = 9;"] {
        assert!(text.contains(set), "{text}");
    }
}

/// An instruction that goes back to a caller in a form not lifted as a return
/// reads the result and no argument register.
///
/// # Panics
///
/// When the text loses the result, or keeps what only a callee would read.
#[test]
fn a_return_in_another_form_reads_the_result_alone() {
    for back in [
        0xe25e_f004, // ASM: subs pc, lr, #4
        0xe91b_a810, // ASM: ldmdb r11, {r4, r11, sp, pc}
    ] {
        let p = image(
            AT,
            Code::Arm(&[
                0xe350_0000, // ASM: cmp r0, #0
                0x1a00_0002, // ASM: bne 0x20014
                0xe3a0_0007, // ASM: mov r0, #7
                0xe3a0_1005, // ASM: mov r1, #5
                0xea00_0001, // ASM: b 0x2001c
                0xe3a0_0009, // ASM: mov r0, #9
                0xe3a0_1006, // ASM: mov r1, #6
                back,
            ]),
        );
        let a = Analysis::compute(&p);
        let text = decompile(&p, &a, &Overlay::default(), AT).expect("decompiles");
        assert!(text.contains(" = 7;") && text.contains(" = 9;"), "{text}");
        assert!(!text.contains(" = 5;") && !text.contains(" = 6;"), "{text}");
    }
}

/// A switch of more cases than a table may hold is shown as a jump whose
/// targets were not recovered, and the jump agrees with the emulator.
///
/// Every form of dispatch is guarded by a compare with 4,096, one case too
/// many.
///
/// # Panics
///
/// When a table is read in part, or the text does not say so.
#[test]
fn an_arm32_switch_past_the_cap_is_told() {
    let forms = [
        Code::Arm(&[
            0xe350_0a01, // ASM: cmp r0, #4096
            0x8a00_0000, // ASM: bhi 0x2000c
            0xe79f_f100, // ASM: ldr pc, [pc, r0, lsl #2]
            0xe12f_ff1e, // ASM: bx lr
            0x0002_000c, // ASM: .word 0x2000c
        ]),
        Code::Arm(&[
            0xe350_0a01, // ASM: cmp r0, #4096
            0x8a00_0002, // ASM: bhi 0x20014
            0xe28f_1008, // ASM: adr r1, 0x20018
            0xe791_2100, // ASM: ldr r2, [r1, r0, lsl #2]
            0xe081_f002, // ASM: add pc, r1, r2
            0xe12f_ff1e, // ASM: bx lr
            0xffff_fffc, // ASM: .word -4
        ]),
        Code::Thumb(&[
            0xf5b0, 0x5f80, // ASM: cmp.w r0, #4096
            0xd802, // ASM: bhi 0x2000c
            0xe8df, 0xf010, // ASM: tbh [pc, r0, lsl #1]
            0x0001, // ASM: .short 1
            0x4770, // ASM: bx lr
        ]),
    ];
    for code in forms {
        let p = image(AT, code);
        let a = Analysis::compute(&p);
        assert!(a.jump_tables.is_empty(), "{:?}", a.jump_tables);
        let text = agreed_in(code);
        assert!(text.contains("goto *"), "{text}");
        let told = warnings(&p, &a, &Overlay::default(), AT, &text, None);
        assert!(
            told.is_some_and(|w| w.contains("targets were not recovered")),
            "{text}"
        );
        assert!(!text.contains("switch ("), "{text}");
    }
}
