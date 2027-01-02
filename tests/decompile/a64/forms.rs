//! What the plain arm64 forms print: loads and stores of each width, index
//! forms, pairs, bitfield moves and conditional selects.
//!
//! [`states`] holds each text to its lines and to the machine.

use super::*;
use crate::raw;

/// `ret`, the last word of every routine here.
const RET: u32 = 0xd65f_03c0;

/// Asserts that a routine's text holds every line and that its values and
/// statements agree with the machine.
///
/// # Arguments
///
/// * `cases` - The words before the `ret`, and what the text holds.
fn states(cases: &[(&[u32], &[&str])]) {
    for (body, lines) in cases {
        let words = [*body, &[RET]].concat();
        let (p, a, text) = decompiled_words(&words);
        for line in *lines {
            assert!(text.contains(line), "no {line} in {text}");
        }
        agrees(&words);
        crate::replays_clean(&p, &a, &[0x40_1000]);
    }
}

/// A load prints the width it reads, signed when it extends the sign.
#[test]
fn a_load_states_its_width_and_sign() {
    const WORD: u32 = 0xb900_0028; // ASM: str w8, [x1]
    const WHOLE: u32 = 0xf900_0028; // ASM: str x8, [x1]
    states(&[
        (
            // ASM: ldrb w8, [x0]
            &[0x3940_0008, WHOLE],
            &["*(uint64_t*)a2 = *(uint8_t*)a1;"],
        ),
        (
            // ASM: ldrh w8, [x0]
            &[0x7940_0008, WHOLE],
            &["*(uint64_t*)a2 = *(uint16_t*)a1;"],
        ),
        (
            // ASM: ldr w8, [x0]
            &[0xb940_0008, WHOLE],
            &["*(uint64_t*)a2 = *(uint32_t*)a1;"],
        ),
        (
            // ASM: ldr x8, [x0]
            &[0xf940_0008, WHOLE],
            &["*(uint64_t*)a2 = *(uint64_t*)a1;"],
        ),
        (
            // ASM: ldrsb x8, [x0]
            &[0x3980_0008, WHOLE],
            &["*(uint64_t*)a2 = *(int8_t*)a1;"],
        ),
        (
            // ASM: ldrsh x8, [x0]
            &[0x7980_0008, WHOLE],
            &["*(uint64_t*)a2 = *(int16_t*)a1;"],
        ),
        (
            // ASM: ldrsw x8, [x0]
            &[0xb980_0008, WHOLE],
            &["*(uint64_t*)a2 = *(int32_t*)a1;"],
        ),
        (
            // ASM: ldrsb w8, [x0]
            &[0x39c0_0008, WORD],
            &["*(uint32_t*)a2 = *(int8_t*)a1;"],
        ),
        (
            // ASM: ldrsh w8, [x0]
            &[0x79c0_0008, WORD],
            &["*(uint32_t*)a2 = *(int16_t*)a1;"],
        ),
    ]);
}

/// A sign extended to a `w` register leaves the upper half zero, so a
/// whole store of it is not the plain signed load.
#[test]
fn a_sign_extended_to_a_word_stops_there() {
    for (load, signed) in [
        (0x39c0_0008, "int8_t"),  // ASM: ldrsb w8, [x0]
        (0x79c0_0008, "int16_t"), // ASM: ldrsh w8, [x0]
    ] {
        let words = [load, 0xf900_0028, RET]; // ASM: str x8, [x1]
        let (_, _, text) = decompiled_words(&words);
        assert!(text.contains(&format!("*({signed}*)a1")), "{text}");
        assert!(
            !text.contains(&format!("*(uint64_t*)a2 = *({signed}*)a1;")),
            "{text}"
        );
        agrees(&words);
    }
}

/// A store prints the width it writes and no mask of the register.
#[test]
fn a_store_states_its_width() {
    states(&[
        // ASM: strb w1, [x0]
        (&[0x3900_0001], &["*(uint8_t*)a1 = a2;"]),
        // ASM: strh w1, [x0]
        (&[0x7900_0001], &["*(uint16_t*)a1 = a2;"]),
        // ASM: str w1, [x0]
        (&[0xb900_0001], &["*(uint32_t*)a1 = a2;"]),
        // ASM: str x1, [x0]
        (&[0xf900_0001], &["*(uint64_t*)a1 = a2;"]),
    ]);
}

/// A pre-index moves the base before the access, a post-index after it.
#[test]
fn an_index_form_moves_the_base_on_its_side_of_the_access() {
    states(&[
        (
            &[
                0xf800_8c40, // ASM: str x0, [x2, #0x8]!
                0xf900_0441, // ASM: str x1, [x2, #0x8]
            ],
            &[
                "*(uint64_t*)(a3 + 8) = a1;",
                "*(uint64_t*)(a3 + 0x10) = a2;",
            ],
        ),
        (
            &[
                0xf800_8440, // ASM: str x0, [x2], #0x8
                0xf900_0441, // ASM: str x1, [x2, #0x8]
            ],
            &["uint64_t *a3)\n", "*(uint64_t*)a3 = a1;", "a3[2] = a2;"],
        ),
        (
            &[
                0xf840_8c48, // ASM: ldr x8, [x2, #0x8]!
                0xf940_0449, // ASM: ldr x9, [x2, #0x8]
                0x8b09_0100, // ASM: add x0, x8, x9
            ],
            &["return *(uint64_t*)(a3 + 8) + *(uint64_t*)(a3 + 0x10);"],
        ),
        (
            &[
                0xf840_8448, // ASM: ldr x8, [x2], #0x8
                0xf940_0449, // ASM: ldr x9, [x2, #0x8]
                0x8b09_0100, // ASM: add x0, x8, x9
            ],
            &["uint64_t *a3)\n", "return *(uint64_t*)a3 + a3[2];"],
        ),
    ]);
}

/// A pair reads or writes its second register one element above the first.
///
/// A signed load through the unsigned pointer the header declares is no
/// element of it, so its offset stays in bytes.
#[test]
fn a_pair_is_two_accesses_side_by_side() {
    states(&[
        (
            &[
                0xa940_2408, // ASM: ldp x8, x9, [x0]
                0x8b09_0100, // ASM: add x0, x8, x9
            ],
            &["(uint64_t *a1)\n", "return *(uint64_t*)a1 + a1[1];"],
        ),
        (
            &[
                0x6940_2408, // ASM: ldpsw x8, x9, [x0]
                0x8b09_0100, // ASM: add x0, x8, x9
            ],
            &[
                "(uint32_t *a1)\n",
                "*(int32_t*)a1",
                "*(int32_t*)((uintptr_t)a1 + 4)",
            ],
        ),
        (
            &[0xa900_0801], // ASM: stp x1, x2, [x0]
            &["(uint64_t *a1, ", "*(uint64_t*)a1 = a2;", "a1[1] = a3;"],
        ),
        (
            &[0x2900_0801], // ASM: stp w1, w2, [x0]
            &["(uint32_t *a1, ", "*(uint32_t*)a1 = a2;", "a1[1] = a3;"],
        ),
    ]);
}

/// A pair that writes its base back moves it by the whole pair.
///
/// Three offsets of one base are a layout, so each access names its field.
#[test]
fn a_pair_index_form_moves_the_base_past_both() {
    states(&[
        (
            &[
                0xa981_0440, // ASM: stp x0, x1, [x2, #0x10]!
                0xf900_0840, // ASM: str x0, [x2, #0x10]
            ],
            &[
                "// layout a3: 0x10 u64, 0x18 u64, 0x20 u64\n",
                "a3->field_0x10 = a1;",
                "a3->field_0x18 = a2;",
                "a3->field_0x20 = a1;",
            ],
        ),
        (
            &[
                0xa881_0440, // ASM: stp x0, x1, [x2], #0x10
                0xf900_0040, // ASM: str x0, [x2]
            ],
            &[
                "// layout a3: 0x0 u64, 0x8 u64, 0x10 u64\n",
                "a3->field_0x0 = a1;",
                "a3->field_0x8 = a2;",
                "a3->field_0x10 = a1;",
            ],
        ),
        (
            &[
                0xa8c1_2448, // ASM: ldp x8, x9, [x2], #0x10
                0xf940_004a, // ASM: ldr x10, [x2]
                0x8b09_0100, // ASM: add x0, x8, x9
                0x8b0a_0000, // ASM: add x0, x0, x10
            ],
            &[
                "// layout a3: 0x0 u64, 0x8 u64, 0x10 u64\n",
                "return a3->field_0x0 + a3->field_0x8 + a3->field_0x10;",
            ],
        ),
    ]);
}

/// A bitfield move prints the shift and the mask it states.
///
/// Where the sign is only in the parameter's type, the header is part of
/// what the text states.
#[test]
fn a_bitfield_move_states_its_field() {
    states(&[
        // ASM: ubfx x0, x0, #3, #6
        (&[0xd343_2000], &["return (a1 >> 3) & 0x3f;"]),
        // ASM: ubfiz x0, x0, #3, #6
        (&[0xd37d_1400], &["return (a1 & 0x3f) << 3;"]),
        // ASM: lsl x0, x0, #3
        (&[0xd37d_f000], &["return a1 << 3;"]),
        // ASM: lsr x0, x0, #3
        (&[0xd343_fc00], &["(uint64_t a1)\n", "return a1 >> 3;"]),
        // ASM: asr x0, x0, #3
        (&[0x9343_fc00], &["(int64_t a1)\n", "return a1 >> 3;"]),
        // ASM: sbfx x0, x0, #3, #8
        (&[0x9343_2800], &["(int8_t)(a1 >> 3);"]),
        // ASM: sbfx x0, x0, #3, #6
        (&[0x9343_2000], &["(a1 >> 3) << 58) >> 58)"]),
        // ASM: sbfiz x0, x0, #3, #6
        (&[0x937d_1400], &["a1 << 58) >> 58)", " << 3;"]),
        // ASM: sxtb x0, w0
        (&[0x9340_1c00], &["(int8_t a1)\n", "return a1;"]),
        // ASM: sxth x0, w0
        (&[0x9340_3c00], &["(int16_t a1)\n", "return a1;"]),
        // ASM: sxtw x0, w0
        (&[0x9340_7c00], &["(int32_t a1)\n", "return a1;"]),
    ]);
}

/// An insert keeps the bits around its field, and an extract joins two
/// registers, a rotate when they are one.
#[test]
fn an_insert_and_an_extract_state_both_registers() {
    states(&[
        (
            &[0xb37c_1420], // ASM: bfi x0, x1, #4, #6
            &["return (a1 & ~0x3f0) | ((a2 & 0x3f) << 4);"],
        ),
        (
            &[0xb343_2020], // ASM: bfxil x0, x1, #3, #6
            &["return (a1 & ~0x3f) | ((a2 >> 3) & 0x3f);"],
        ),
        (
            &[0x93c1_2000], // ASM: extr x0, x0, x1, #0x8
            &["return (a2 >> 8) | (a1 << 0x38);"],
        ),
        // ASM: ror x0, x0, #0x8
        (&[0x93c0_2000], &["return rotr64(a1, 8);"]),
    ]);
}

/// The `w` forms clear the upper half of what they write.
#[test]
fn a_word_bitfield_move_agrees_with_the_machine() {
    for word in [
        0x5303_2000, // ASM: ubfx w0, w0, #3, #6
        0x1303_2000, // ASM: sbfx w0, w0, #3, #6
        0x331c_1420, // ASM: bfi w0, w1, #4, #6
        0x1381_2000, // ASM: extr w0, w0, w1, #0x8
    ] {
        agrees(&[word, RET]);
    }
}

/// `cmp x0, x1`.
const CMP: u32 = 0xeb01_001f;

/// A select prints the condition its flags state for each code.
///
/// A signed and an unsigned order print the same condition, so the
/// header's types are what tells them apart.
#[test]
fn a_select_states_its_condition() {
    for (word, ty, condition) in [
        (0x9a83_0040, "uint64_t", "a1 == a2"), // ASM: csel x0, x2, x3, eq
        (0x9a83_1040, "uint64_t", "a1 != a2"), // ASM: csel x0, x2, x3, ne
        (0x9a83_2040, "uint64_t", "a1 >= a2"), // ASM: csel x0, x2, x3, hs
        (0x9a83_3040, "uint64_t", "a1 < a2"),  // ASM: csel x0, x2, x3, lo
        (0x9a83_4040, "uint64_t", "(int64_t)(a1 - a2) < 0"), // ASM: csel x0, x2, x3, mi
        (0x9a83_5040, "uint64_t", "(int64_t)(a1 - a2) >= 0"), // ASM: csel x0, x2, x3, pl
        (0x9a83_8040, "uint64_t", "a1 > a2"),  // ASM: csel x0, x2, x3, hi
        (0x9a83_9040, "uint64_t", "a1 <= a2"), // ASM: csel x0, x2, x3, ls
        (0x9a83_a040, "int64_t", "a1 >= a2"),  // ASM: csel x0, x2, x3, ge
        (0x9a83_b040, "int64_t", "a1 < a2"),   // ASM: csel x0, x2, x3, lt
        (0x9a83_c040, "int64_t", "a1 > a2"),   // ASM: csel x0, x2, x3, gt
        (0x9a83_d040, "int64_t", "a1 <= a2"),  // ASM: csel x0, x2, x3, le
    ] {
        states(&[(
            &[CMP, word],
            &[
                format!("({ty} a1, {ty} a2, uint64_t a3, uint64_t a4)\n").as_str(),
                format!("return ({condition} ? a3 : a4);").as_str(),
            ],
        )]);
    }
    for word in [
        0x9a83_6040, // ASM: csel x0, x2, x3, vs
        0x9a83_7040, // ASM: csel x0, x2, x3, vc
    ] {
        agrees(&[CMP, word, RET]);
    }
}

/// The other selects change their second register, and a select of one and
/// zero is the condition alone.
#[test]
fn a_select_states_what_it_does_to_its_second_register() {
    states(&[
        (
            &[CMP, 0x9a83_0440], // ASM: csinc x0, x2, x3, eq
            &["return (a1 == a2 ? a3 : a4 + 1);"],
        ),
        (
            &[CMP, 0xda83_0040], // ASM: csinv x0, x2, x3, eq
            &["return (a1 == a2 ? a3 : ~a4);"],
        ),
        (
            &[CMP, 0xda83_0440], // ASM: csneg x0, x2, x3, eq
            &["return (a1 == a2 ? a3 : -a4);"],
        ),
        (
            &[CMP, 0x9a82_0440], // ASM: cinc x0, x2, ne
            &["return (a1 == a2 ? a3 : a3 + 1);"],
        ),
        (
            &[CMP, 0x9a9f_1040], // ASM: csel x0, x2, xzr, ne
            &["return (a1 != a2 ? a3 : 0);"],
        ),
        // ASM: cset x0, eq
        (&[CMP, 0x9a9f_17e0], &["return a1 == a2;"]),
        // ASM: cset x0, hi
        (&[CMP, 0x9a9f_97e0], &["return a1 > a2;"]),
        (
            &[
                0xf27e_001f, // ASM: tst x0, #0x4
                0x9a82_1020, // ASM: csel x0, x1, x2, ne
            ],
            &["return ((a1 & 4) != 0 ? a2 : a3);"],
        ),
    ]);
}

/// A loop closed or left on a register or bit test is a loop in the text,
/// and each of its blocks agrees with the machine.
#[test]
fn a_loop_on_a_register_or_bit_test_is_structured() {
    let left_on_zero = [
        0xaa1f_03e8, // ASM: mov x8, xzr
        0x9240_0800, // ASM: and x0, x0, #0x7
        0xb400_0080, // ASM: cbz x0, 0x401018
        0x8b00_0108, // ASM: add x8, x8, x0
        0xd100_0400, // ASM: sub x0, x0, #0x1
        0x17ff_fffd, // ASM: b 0x401008
        0xaa08_03e0, // ASM: mov x0, x8
    ];
    let until_the_low_bit = [
        0xaa1f_03e8, // ASM: mov x8, xzr
        0xb241_0000, // ASM: orr x0, x0, #0x8000000000000000
        0x9100_0508, // ASM: add x8, x8, #0x1
        0xd341_fc00, // ASM: lsr x0, x0, #1
        0x3607_ffc0, // ASM: tbz w0, #0x0, 0x401008
        0xaa08_03e0, // ASM: mov x0, x8
    ];
    let while_the_sign_bit = [
        0xaa1f_03e8, // ASM: mov x8, xzr
        0x9100_0508, // ASM: add x8, x8, #0x1
        0x531f_7800, // ASM: lsl w0, w0, #1
        0x37ff_ffc0, // ASM: tbnz w0, #0x1f, 0x401004
        0xaa08_03e0, // ASM: mov x0, x8
    ];
    states(&[
        (
            &left_on_zero,
            &[
                "(uint64_t a1)\n",
                "uint64_t var1, var2;\n",
                concat!(
                    "var1 = a1 & 7;\n",
                    "var2 = 0;\n",
                    "while (var1 != 0) {\n",
                    "  var2 += var1;\n",
                    "  var1 -= 1;\n",
                    "}\n",
                    "return var2;\n",
                ),
            ],
        ),
        (
            &until_the_low_bit,
            &[
                "(uint64_t a1)\n",
                "uint64_t var1, var2;\n",
                concat!(
                    "var1 = a1 | 0x8000000000000000;\n",
                    "var2 = 0;\n",
                    "do {\n",
                    "  var1 >>= 1;\n",
                    "  var2 += 1;\n",
                    "} while ((var1 & 1) == 0);\n",
                    "return var2;\n",
                ),
            ],
        ),
        (
            &while_the_sign_bit,
            &[
                "(uint32_t a1)\n",
                "uint64_t var2;\n",
                "uint32_t var1;\n",
                concat!(
                    "var1 = a1;\n",
                    "var2 = 0;\n",
                    "do {\n",
                    "  var1 <<= 1;\n",
                    "  var2 += 1;\n",
                    "} while ((int32_t)var1 < 0);\n",
                    "return var2;\n",
                ),
            ],
        ),
    ]);
}

/// A table of halfwords counts words from its first case, and a table of
/// signed words counts bytes from itself.
#[test]
fn a_halfword_and_a_word_table_are_switches() {
    let cases = [
        0x5280_0140, // ASM: mov w0, #0xa
        RET,
        0x5280_0280, // ASM: mov w0, #0x14
        RET,
        0x5280_03c0, // ASM: mov w0, #0x1e
        RET,
        0x5280_0500, // ASM: mov w0, #0x28
        RET,
        0x2a1f_03e0, // ASM: mov w0, wzr
        RET,
    ];
    let halfwords = [
        0xf100_0c1f, // ASM: cmp x0, #0x3
        0x5400_01c8, // ASM: b.hi 0x40103c
        0xb000_0009, // ASM: adrp x9, 0x402000
        0x7860_792a, // ASM: ldrh w10, [x9, x0, lsl #1]
        0x1000_006b, // ASM: adr x11, 0x40101c
        0x8b0a_096b, // ASM: add x11, x11, x10, lsl #2
        0xd61f_0160, // ASM: br x11
    ];
    let words = [
        0xf100_0c1f, // ASM: cmp x0, #0x3
        0x5400_01a8, // ASM: b.hi 0x401038
        0xb000_0009, // ASM: adrp x9, 0x402000
        0xb8a0_792a, // ASM: ldrsw x10, [x9, x0, lsl #2]
        0x8b0a_0129, // ASM: add x9, x9, x10
        0xd61f_0120, // ASM: br x9
    ];
    let by_halfword = [0u16, 2, 4, 6].map(u16::to_le_bytes).concat();
    let by_word = [-0xfe8i32, -0xfe0, -0xfd8, -0xfd0]
        .map(i32::to_le_bytes)
        .concat();
    let arms: String = [(0, 10), (1, 20), (2, 30), (3, 40)]
        .map(|(case, value)| format!("case {case}: {{\n  return {value};\n}}\n"))
        .concat();
    let switch = format!("switch (a1) {{\n{arms}default: {{\n  return 0;\n}}\n}}\n");
    for (dispatch, table) in [(&halfwords[..], by_halfword), (&words[..], by_word)] {
        let code: Vec<u8> = [dispatch, &cases]
            .concat()
            .iter()
            .flat_map(|w| w.to_le_bytes())
            .collect();
        let p = raw::image(Arch::Arm64, &code, &table);
        let a = Analysis::compute(&p);
        let text = decompile(&p, &a, &Overlay::default(), 0x40_1000).unwrap_or_default();
        assert!(text.contains(&switch), "no {switch} in {text}");
        image_agrees(&p, &a, &text);
        crate::replays_clean(&p, &a, &[0x40_1000]);
    }
}

/// A two-bit index into four absolute pointers, with no comparison.
const FIELD_DISPATCH: [u32; 14] = [
    0xd503_201f, // ASM: nop
    0xd341_0800, // ASM: ubfx x0, x0, #1, #2
    0xb000_0009, // ASM: adrp x9, 0x402000
    0x9100_0129, // ASM: add x9, x9, #0
    0xf860_793b, // ASM: ldr x27, [x9, x0, lsl #3]
    0xd61f_0360, // ASM: br x27
    0x5280_00a0, // ASM: mov w0, #5
    RET,
    0x5280_01a0, // ASM: mov w0, #13
    RET,
    0x5280_00e0, // ASM: mov w0, #7
    RET,
    0x5280_0220, // ASM: mov w0, #17
    RET,
];

/// The destinations of [`FIELD_DISPATCH`] in table order.
const FIELD_TARGETS: [u64; 4] = [0x40_1018, 0x40_1020, 0x40_1028, 0x40_1030];

/// Places a dispatch and its full pointer table one page apart.
///
/// # Arguments
///
/// * `words` - The instructions starting at the entry.
/// * `targets` - The four addresses indexed by the field.
fn field_image(words: [u32; 14], targets: [u64; 4]) -> Program {
    let code = words.map(u32::to_le_bytes).concat();
    let data = targets.map(u64::to_le_bytes).concat();
    raw::image(Arch::Arm64, &code, &data)
}

/// Unsigned fields extracted into either register width bound a switch.
#[test]
fn an_unsigned_field_bounds_an_absolute_table() {
    let mut shared = FIELD_TARGETS;
    shared[2] = shared[0];
    for (extraction, targets) in [
        (FIELD_DISPATCH[1], FIELD_TARGETS),
        (0x5301_0800, shared), // ASM: ubfx w0, w0, #1, #2
    ] {
        let mut words = FIELD_DISPATCH;
        words[1] = extraction;
        let p = field_image(words, targets);
        let a = Analysis::compute(&p);
        assert_eq!(a.jump_tables[&0x40_1014], targets);
        let text = decompile(&p, &a, &Overlay::default(), 0x40_1000).unwrap_or_default();
        assert!(
            text.contains("switch (") && !text.contains("goto *"),
            "{text}"
        );
        image_agrees(&p, &a, &text);
    }
}

/// A stale or unsuitable field and a table with a hole leave the jump indirect.
#[test]
fn an_unsigned_field_requires_a_proven_index_and_complete_table() {
    for (slot, word) in [
        (0, 0xb400_0041), // ASM: cbz x1, 0x401008
        (1, 0x9341_0800), // ASM: sbfx x0, x0, #1, #2
        (1, 0xd37f_0400), // ASM: ubfiz x0, x0, #1, #2
        (1, 0xd341_0802), // ASM: ubfx x2, x0, #1, #2
        (1, 0xd341_3400), // ASM: ubfx x0, x0, #1, #13
        (3, 0x1100_0400), // ASM: add w0, w0, #1
        (4, 0xf860_693b), // ASM: ldr x27, [x9, x0]
    ] {
        let mut words = FIELD_DISPATCH;
        words[slot] = word;
        let a = Analysis::compute(&field_image(words, FIELD_TARGETS));
        assert!(!a.jump_tables.contains_key(&0x40_1014), "{word:#x}");
    }
    for bad in [0, 0x40_1021, 0x40_1040, 0x40_1008] {
        let mut targets = FIELD_TARGETS;
        targets[1] = bad;
        let a = Analysis::compute(&field_image(FIELD_DISPATCH, targets));
        assert!(!a.jump_tables.contains_key(&0x40_1014), "{bad:#x}");
    }
}

/// Checks that no speculative cases or edges survive in the dispatching function.
///
/// # Arguments
///
/// * `p` - A variant of [`FIELD_DISPATCH`] that cannot prove a switch.
fn no_field_cases(p: &Program) {
    let a = Analysis::compute(p);
    assert!(!a.jump_tables.contains_key(&0x40_1014));
    let f = a.function(0x40_1000).expect("dispatch");
    assert_eq!(f.instr_count, 6);
    assert_eq!(f.blocks.len(), 1);
    assert!(f.blocks[0].successors.is_empty());
}

/// One pointer to a known function rules out a local field-indexed switch.
#[test]
fn an_unsigned_field_cannot_turn_a_callback_into_a_case() {
    let mut p = field_image(FIELD_DISPATCH, FIELD_TARGETS);
    p.symbols.push(local("callback", FIELD_TARGETS[2]));
    no_field_cases(&p);
    for opening in [
        0xd503_245f, // ASM: bti c
        0xa9bf_7bfd, // ASM: stp x29, x30, [sp, #-16]!
    ] {
        let mut words = FIELD_DISPATCH;
        words[6] = opening;
        no_field_cases(&field_image(words, FIELD_TARGETS));
    }
}

/// A case that returns to the extraction may have changed an earlier table base.
#[test]
fn an_unsigned_field_cannot_reuse_a_stale_table_address() {
    let mut words = FIELD_DISPATCH;
    words.swap(1, 2);
    words[6] = 0x9100_8129; // ASM: add x9, x9, #32
    words[7] = 0x17ff_fffb; // ASM: b 0x401008
    no_field_cases(&field_image(words, FIELD_TARGETS));
}

/// A case that bypasses the extraction invalidates the entire speculative walk.
#[test]
fn an_unsigned_field_must_still_bound_the_load_after_walking_cases() {
    let mut words = FIELD_DISPATCH;
    words[6] = 0x5280_0080; // ASM: mov w0, #4
    words[7] = 0x17ff_fffd; // ASM: b 0x401010
    no_field_cases(&field_image(words, FIELD_TARGETS));
}

/// A move between the register files keeps the bits, so the text converts
/// nothing.
#[test]
fn a_move_between_register_files_converts_nothing() {
    let cases: [(&[u32], &str); 4] = [
        (
            &[
                0x9e67_0001, // ASM: fmov d1, x0
                0x9e66_0020, // ASM: fmov x0, d1
            ],
            "return a1;",
        ),
        (
            &[
                0x1e27_0001, // ASM: fmov s1, w0
                0x1e26_0020, // ASM: fmov w0, s1
            ],
            "return ",
        ),
        (
            &[
                0x9e66_0008, // ASM: fmov x8, d0
                0xf900_0008, // ASM: str x8, [x0]
            ],
            "*(uint64_t*)a1 = *(uint64_t*)&a2;",
        ),
        (
            &[
                0x9e67_0020, // ASM: fmov d0, x1
                0xfd00_0000, // ASM: str d0, [x0]
            ],
            "*(uint64_t*)a1 = a2;",
        ),
    ];
    for (body, line) in cases {
        states(&[(body, &[line])]);
        let (_, _, text) = decompiled_words(&[body, &[RET]].concat());
        for conversion in ["(double)", "(float)", "(int64_t)", "(int32_t)"] {
            assert!(!text.contains(conversion), "{text}");
        }
    }
}

/// Eight integer parameters are the registers `x0` to `x7`, in order.
#[test]
fn eight_parameters_are_the_eight_registers() {
    states(&[(
        &[
            0x8b01_0000, // ASM: add x0, x0, x1
            0x8b02_0000, // ASM: add x0, x0, x2
            0x8b03_0000, // ASM: add x0, x0, x3
            0x8b04_0000, // ASM: add x0, x0, x4
            0x8b05_0000, // ASM: add x0, x0, x5
            0x8b06_0000, // ASM: add x0, x0, x6
            0x8b07_0000, // ASM: add x0, x0, x7
        ],
        &[
            "uint64_t a7, uint64_t a8)\n",
            "return a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8;",
        ],
    )]);
}
