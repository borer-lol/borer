//! Idioms the decompiler reads as the helpers they compute: `abs`,
//! rotates, saturating subtraction, midpoints, alignment, `min` and `max`,
//! each defined at the top of the text that calls it.

#![expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]

use borer_engine::analysis::decompile::decompile;
use borer_engine::analysis::decompile::verify::{Fact, verify, verify_tsv};
use borer_engine::analysis::protos::Proto;
use borer_engine::analysis::render::run_tsv;
use borer_engine::analysis::utypes::{build_enum, build_struct, parse_type};
use borer_engine::analysis::{Analysis, Overlay};
use borer_engine::program::Arch;

use crate::a32::thumb::agreed_in;
use crate::a32_image::Code;
use crate::decompiled::{decompiled, program64, runs_agree};
use crate::program32;
use crate::rv_image::{AT, assemble, image};

/// Decompiles `code` as a 64-bit function, requires its text to hold
/// `want`, and requires the verifier to check it clean from eight seeds,
/// every register it compares readable.
///
/// # Arguments
///
/// * `code` - The function's bytes.
/// * `want` - A line the text must hold.
///
/// # Panics
///
/// When the text lacks `want` or a seed finds a mismatch.
fn reads_as(code: &[u8], want: &str) {
    let p = program64(code);
    let text = decompiled(&p, 0x1_4000_1000);
    assert!(text.contains(want), "{text}");
    let a = Analysis::compute(&p);
    for seed in 1..=8 {
        let v = verify(&p, &a, &[0x1_4000_1000], seed);
        assert!(v.mismatches.is_empty(), "seed {seed}: {}", verify_tsv(&v));
        assert_eq!(v.checked, 1, "seed {seed}: {}", verify_tsv(&v));
        let regs = v.facts.get(&Fact::Register).copied().unwrap_or_default();
        assert_eq!(regs.unreadable, 0, "seed {seed}: {}", verify_tsv(&v));
    }
}

/// `cqo` then `xor`/`sub`, and `cqo` then `add`/`xor`, are `llabs`.
///
/// C's `abs` takes an `int` and would cut the value to 32 bits. A 32-bit
/// `cdq` of the same shape stays arithmetic: that sign splat is 31 bits,
/// not the sign of a 64-bit value.
#[test]
fn a_sign_splat_subtracted_back_is_abs() {
    let cases: &[&[u8]] = &[
        &[
            0x48, 0x89, 0xc8, 0x48, 0x99, 0x48, 0x31, 0xd0, 0x48, 0x29, 0xd0, 0xc3,
        ],
        &[
            0x48, 0x89, 0xc8, 0x48, 0x99, 0x48, 0x01, 0xd0, 0x48, 0x31, 0xd0, 0xc3,
        ],
    ];
    for code in cases {
        reads_as(code, "return llabs(a1);");
    }
    let text = decompiled(
        &program64(&[0x89, 0xc8, 0x99, 0x31, 0xd0, 0x29, 0xd0, 0xc3]),
        0x1_4000_1000,
    );
    assert!(!text.contains("abs("), "{text}");
    assert!(text.contains('^'), "{text}");
}

/// `shld` of a register with itself is a rotate. Two registers stay the
/// shifts, and so does an arithmetic shift written as `sar`.
#[test]
fn a_complementary_shift_of_one_value_is_a_rotate() {
    let cases: &[(&[u8], &str)] = &[
        (
            &[0x48, 0x89, 0xc8, 0x48, 0x0f, 0xa4, 0xc0, 0x08, 0xc3],
            "return rotl64(a1, 8);",
        ),
        (
            &[0x48, 0x89, 0xc8, 0x48, 0x0f, 0xac, 0xc0, 0x08, 0xc3],
            "return rotr64(a1, 8);",
        ),
        (
            &[0x89, 0xc8, 0x0f, 0xa4, 0xc0, 0x08, 0xc3],
            "return rotl32(a1, 8);",
        ),
    ];
    for (code, want) in cases {
        reads_as(code, want);
    }
    let text = decompiled(
        &program64(&[0x48, 0x89, 0xc8, 0x48, 0x0f, 0xa4, 0xd0, 0x08, 0xc3]),
        0x1_4000_1000,
    );
    assert!(
        text.contains("<<") && text.contains(">>") && text.contains(" | "),
        "{text}"
    );
    assert!(!text.contains("rotl") && !text.contains("rotr"), "{text}");
}

/// Two 64-bit shifts joined in 32 bits are no rotate: the right one moves
/// bits 32 and up of the value into the result.
#[test]
fn wide_shifts_joined_in_32_bits_are_no_rotate() {
    let code = [
        0x48, 0x89, 0xc8, // ASM: mov rax,rcx
        0x48, 0xc1, 0xe0, 0x05, // ASM: shl rax,5
        0x48, 0xc1, 0xe9, 0x1b, // ASM: shr rcx,27
        0x09, 0xc8, 0xc3, // ASM: or eax,ecx; ret
    ];
    let text = runs_agree(&program64(&code), 0x1_4000_1000);
    assert!(!text.contains("rotl") && !text.contains("rotr"), "{text}");
}

/// Two 32-bit shifts joined in 32 bits are a rotate, though the register the
/// value came in is 64 bits wide.
#[test]
fn shifts_of_the_low_half_of_a_register_are_a_rotate() {
    let code = [
        0x89, 0xc8, // ASM: mov eax,ecx
        0xc1, 0xe0, 0x05, // ASM: shl eax,5
        0xc1, 0xe9, 0x1b, // ASM: shr ecx,27
        0x09, 0xc8, 0xc3, // ASM: or eax,ecx; ret
    ];
    let text = runs_agree(&program64(&code), 0x1_4000_1000);
    assert!(text.contains("rotl32(a1, 5)"), "{text}");
}

/// The 32-bit shifts of a 32-bit machine joined by its or are a rotate.
#[test]
fn shifts_of_a_32_bit_machine_are_a_rotate() {
    let on_rv32 = [
        (0x0055_1793, 4), // ASM: slli a5, a0, 5
        (0x01b5_5513, 4), // ASM: srli a0, a0, 27
        (0x00f5_6533, 4), // ASM: or a0, a0, a5
        (0x0000_8067, 4), // ASM: ret
    ];
    let on_a32 = [
        0xe1a0_1280, // ASM: lsl r1, r0, #5
        0xe181_0da0, // ASM: orr r0, r1, r0, lsr #27
        0xe12f_ff1e, // ASM: bx lr
    ];
    for text in [
        decompiled(&image(&assemble(&on_rv32), Arch::RiscV32), AT),
        agreed_in(Code::Arm(&on_a32)),
    ] {
        assert!(text.contains("rotl32(a1, 5)"), "{text}");
    }
}

/// `shld` of one register by `cl` is a rotate.
///
/// The count is masked to the
/// width, which a rotate already reduces, so the mask is not printed. Two
/// registers, and a 16-bit `shld`, stay the shifts. There is no 8-bit
/// `shld`: the same opcode without a `66` prefix is a 32-bit rotate.
#[test]
fn a_variable_count_of_one_register_is_a_rotate() {
    let cases: &[(&[u8], &str)] = &[
        (
            &[0x48, 0x89, 0xd0, 0x48, 0x0f, 0xa5, 0xc0, 0xc3],
            "return rotl64(a2, a1);",
        ),
        (
            &[0x48, 0x89, 0xd0, 0x48, 0x0f, 0xad, 0xc0, 0xc3],
            "return rotr64(a2, a1);",
        ),
        (
            &[0x89, 0xd0, 0x0f, 0xa5, 0xc0, 0xc3],
            "return rotl32(a2, a1);",
        ),
    ];
    for (code, want) in cases {
        reads_as(code, want);
    }
    for code in [
        &[0x48, 0x89, 0xc8, 0x48, 0x0f, 0xa5, 0xd0, 0xc3][..],
        &[0x66, 0x89, 0xc8, 0x66, 0x0f, 0xa5, 0xc0, 0xc3],
    ] {
        let text = decompiled(&program64(code), 0x1_4000_1000);
        assert!(!text.contains("rotl") && !text.contains("rotr"), "{text}");
    }
}

/// A rotate whose second count the code computes as `31 - n` is one too.
#[test]
fn a_rotate_by_a_count_and_its_difference_is_a_rotate() {
    let code = [
        0x41, 0x89, 0xc8, // ASM: mov r8d,ecx
        0x89, 0xc8, // ASM: mov eax,ecx
        0xd1, 0xe8, // ASM: shr eax,1
        0x89, 0xd1, // ASM: mov ecx,edx
        0x41, 0xd3, 0xe0, // ASM: shl r8d,cl
        0x83, 0xe2, 0x1f, // ASM: and edx,31
        0xb9, 0x1f, 0x00, 0x00, 0x00, // ASM: mov ecx,31
        0x29, 0xd1, // ASM: sub ecx,edx
        0xd3, 0xe8, // ASM: shr eax,cl
        0x44, 0x09, 0xc0, 0xc3, // ASM: or eax,r8d; ret
    ];
    let text = runs_agree(&program64(&code), 0x1_4000_1000);
    assert!(text.contains("rotl32(a1, a2)"), "{text}");
}

/// The carry of a 32-bit `shr` is a bit of the low half of its register.
#[test]
fn the_carry_of_a_shift_of_a_wide_register_is_its_bit() {
    let code = [
        0x48, 0x89, 0xc8, // ASM: mov rax,rcx
        0xc1, 0xe8, 0x05, // ASM: shr eax,5
        0x0f, 0x92, 0xc0, // ASM: setb al
        0x0f, 0xb6, 0xc0, 0xc3, // ASM: movzx eax,al; ret
    ];
    runs_agree(&program64(&code), 0x1_4000_1000);
}

/// A 32-bit operand shifted right brings none of its register's upper half
/// down into the result.
///
/// `mov rax, rcx` leaves all of `rcx` in `rax`, and `edx` is the low half of
/// a whole parameter. `shld` shifts its source right, `shrd` and `rcr` their
/// destination. A destination in memory takes the low half of `rax`, and
/// `sets` reads the top bit of the result.
#[test]
fn a_double_shift_reads_only_the_width_of_its_operands() {
    let cases: &[&[u8]] = &[
        &[0x0f, 0xa4, 0xd0, 0x05],       // ASM: shld eax, edx, 5
        &[0x0f, 0xac, 0xd0, 0x05],       // ASM: shrd eax, edx, 5
        &[0x0f, 0xa5, 0xd0],             // ASM: shld eax, edx, cl
        &[0x0f, 0xad, 0xd0],             // ASM: shrd eax, edx, cl
        &[0x66, 0x0f, 0xa4, 0xd0, 0x05], // ASM: shld ax, dx, 5
        &[0x66, 0x0f, 0xac, 0xd0, 0x05], // ASM: shrd ax, dx, 5
        &[0x39, 0xd1, 0xd1, 0xd8],       // ASM: cmp ecx, edx; rcr eax, 1
        &[0x0f, 0xa4, 0x02, 0x09],       // ASM: shld [rdx], eax, 9
        &[
            0x0f, 0xa4, 0xd0, 0x09, // ASM: shld eax, edx, 9
            0x0f, 0x98, 0xc0, // ASM: sets al
            0x0f, 0xb6, 0xc0, // ASM: movzx eax, al
        ],
    ];
    for &shift in cases {
        let whole = &[0x48, 0x89, 0xc8][..]; // ASM: mov rax, rcx
        let p = program64(&[whole, shift, &[0xc3][..]].concat());
        runs_agree(&p, 0x1_4000_1000);
    }
}

/// A double shift shows no mask where its operands are 32-bit values, and a
/// 64-bit one, or one of a single register, reads as it does without one.
#[test]
fn a_double_shift_of_values_of_its_width_shows_no_mask() {
    let load = [
        0x8b, 0x01, // ASM: mov eax, [rcx]
        0x8b, 0x12, // ASM: mov edx, [rdx]
    ];
    let whole = [0x48, 0x89, 0xc8]; // ASM: mov rax, rcx
    let cases: &[(&[u8], &[u8], &str)] = &[
        (&load, &[0x0f, 0xa4, 0xd0, 0x05], " | "), // ASM: shld eax, edx, 5
        (&load, &[0x0f, 0xac, 0xd0, 0x05], " | "), // ASM: shrd eax, edx, 5
        (
            &whole,
            &[0x48, 0x0f, 0xa4, 0xd0, 0x05], // ASM: shld rax, rdx, 5
            "(a1 << 5) | (a2 >> 0x3b)",
        ),
        (
            &whole,
            &[0x48, 0x0f, 0xac, 0xd0, 0x05], // ASM: shrd rax, rdx, 5
            "(a1 >> 5) | (a2 << 0x3b)",
        ),
        (&whole, &[0x0f, 0xa4, 0xc0, 0x05], "rotl32(a1, 5)"), // ASM: shld eax, eax, 5
        (&whole, &[0x0f, 0xac, 0xc0, 0x05], "rotr32(a1, 5)"), // ASM: shrd eax, eax, 5
    ];
    for &(before, shift, want) in cases {
        let p = program64(&[before, shift, &[0xc3][..]].concat());
        let text = runs_agree(&p, 0x1_4000_1000);
        assert!(text.contains(want), "{want}: {text}");
        assert!(!text.contains("0xffffffff"), "{text}");
    }
}

/// A double shift of two registers by `cl` is written where it is read, not
/// to a variable first.
#[test]
fn a_double_shift_by_a_variable_count_is_one_expression() {
    let cases = [
        [0x89, 0xc8, 0x0f, 0xa5, 0xd0, 0xc3], // ASM: mov eax,ecx; shld eax,edx,cl; ret
        [0x89, 0xc8, 0x0f, 0xad, 0xd0, 0xc3], // ASM: mov eax,ecx; shrd eax,edx,cl; ret
    ];
    for code in &cases {
        let text = runs_agree(&program64(code), 0x1_4000_1000);
        assert!(text.contains("~a1 & 0x1f"), "{text}");
        assert!(!text.contains(" = "), "{text}");
    }
}

/// In 32-bit code a double shift shows no mask: neither in the 64-bit shifts
/// it is half of, nor after a shift whose overflow C drops itself. None is
/// written to a variable first.
#[test]
fn a_double_shift_in_32_bit_code_shows_no_mask() {
    let load = [
        0x8b, 0x44, 0x24, 0x04, // ASM: mov eax, [esp+4]
        0x8b, 0x54, 0x24, 0x08, // ASM: mov edx, [esp+8]
        0x8b, 0x4c, 0x24, 0x0c, // ASM: mov ecx, [esp+12]
    ];
    let cases: &[&[u8]] = &[
        &[
            0x0f, 0xa5, 0xc2, // ASM: shld edx, eax, cl
            0xd3, 0xe0, // ASM: shl eax, cl
        ],
        &[
            0x0f, 0xad, 0xd0, // ASM: shrd eax, edx, cl
            0xd3, 0xea, // ASM: shr edx, cl
        ],
        &[
            0xc1, 0xe0, 0x08, // ASM: shl eax, 8
            0x0f, 0xac, 0xd0, 0x10, // ASM: shrd eax, edx, 16
        ],
    ];
    for &shifts in cases {
        let p = program32(&[&load[..], shifts, &[0xc3][..]].concat());
        let text = runs_agree(&p, 0x40_1000);
        assert!(!text.contains("0xffffffff"), "{text}");
        assert!(!text.contains(" = "), "{text}");
    }
}

/// The low half of a product of two 32-bit loads shows no mask under a right
/// shift, of one register or of the product's two halves (the tick count of
/// Windows), and is written where it is read.
#[test]
fn a_shifted_product_of_32_bit_loads_shows_no_mask() {
    let halves = [0x0f, 0xac, 0xd0, 0x18]; // ASM: shrd eax, edx, 24
    let low = [0xc1, 0xe8, 0x18]; // ASM: shr eax, 24
    let whole = [
        0x8b, 0x01, // ASM: mov eax, [rcx]
        0xf7, 0x22, // ASM: mul dword [rdx]
    ];
    let word = [
        0x8b, 0x44, 0x24, 0x04, // ASM: mov eax, [esp+4]
        0x8b, 0x4c, 0x24, 0x08, // ASM: mov ecx, [esp+8]
        0x8b, 0x00, // ASM: mov eax, [eax]
        0xf7, 0x21, // ASM: mul dword [ecx]
    ];
    let cases: &[(&[u8], &str)] = &[(&halves, ") >> 0x18) | ((mulhi32(*"), (&low, ") >> 24;")];
    for &(shift, want) in cases {
        let wide = program64(&[&whole[..], shift, &[0xc3][..]].concat());
        let narrow = program32(&[&word[..], shift, &[0xc3][..]].concat());
        for (p, entry) in [(wide, 0x1_4000_1000), (narrow, 0x40_1000)] {
            let text = runs_agree(&p, entry);
            let line = text.lines().find(|l| l.contains(want));
            let line = line.unwrap_or_else(|| panic!("{want}: {text}"));
            assert!(line.trim_start().starts_with("return "), "{text}");
            assert!(!line.contains("0xffffffff"), "{text}");
        }
    }
}

/// A 32-bit value C does not compute in `unsigned int`, or one read past its
/// 32 bits, is still the machine's.
#[test]
fn a_32_bit_value_c_computes_in_another_type_keeps_its_bits() {
    let cases: &[(&[u8], &str)] = &[
        (
            &[
                0x8b, 0x01, // ASM: mov eax, [rcx]
                0x0f, 0xaf, 0xc2, // ASM: imul eax, edx
                0xc1, 0xe8, 0x03, // ASM: shr eax, 3
            ][..],
            "(*(uint32_t*)a1 * a2)",
        ),
        (
            &[
                0x0f, 0xb7, 0x01, // ASM: movzx eax, word [rcx]
                0x0f, 0xb7, 0x12, // ASM: movzx edx, word [rdx]
                0x0f, 0xaf, 0xc2, // ASM: imul eax, edx
                0xc1, 0xe8, 0x03, // ASM: shr eax, 3
            ][..],
            "(uint32_t)*(uint16_t*)a1 * *(uint16_t*)a2) >> 3;",
        ),
        (
            &[
                0x0f, 0xbf, 0x01, // ASM: movsx eax, word [rcx]
                0x0f, 0xbf, 0x12, // ASM: movsx edx, word [rdx]
                0x0f, 0xaf, 0xc2, // ASM: imul eax, edx
                0xc1, 0xe8, 0x03, // ASM: shr eax, 3
            ][..],
            "return ((*(int16_t*)a1 * *(int16_t*)a2) & 0xffffffff) >> 3;",
        ),
        (
            &[
                0x8b, 0x01, // ASM: mov eax, [rcx]
                0x8b, 0x12, // ASM: mov edx, [rdx]
                0x48, 0xc1, 0xe2, 0x20, // ASM: shl rdx, 32
                0x48, 0x09, 0xd0, // ASM: or rax, rdx
                0xc1, 0xe8, 0x03, // ASM: shr eax, 3
            ][..],
            "return *(uint32_t*)a1 >> 3;",
        ),
        (
            &[
                0x8b, 0x01, // ASM: mov eax, [rcx]
                0x0f, 0xaf, 0x02, // ASM: imul eax, [rdx]
                0x48, 0x8d, 0x04, 0x00, // ASM: lea rax, [rax+rax]
            ][..],
            "*(uint32_t*)a1 * *(uint32_t*)a2",
        ),
    ];
    for &(code, want) in cases {
        let text = runs_agree(&program64(&[code, &[0xc3][..]].concat()), 0x1_4000_1000);
        assert!(text.contains(want), "{want}: {text}");
        assert_eq!(
            text.matches("_t*)a1").count(),
            1,
            "one load is read once: {text}"
        );
    }
}

/// A parameter of an unknown type may be signed or have 64 bits, so a masked
/// value of one keeps the mask.
///
/// A field only its structure types may be an `int` too, but it is cast to the
/// `uint32_t` it is loaded as, and a value of it alone needs no mask.
///
/// `kind` 0 less 1 shifts to 0x7fffffff. An `off64_t` has 64 bits in 32-bit
/// code too, where 0xffffffff and 1 add to 0.
#[test]
fn a_value_that_may_be_signed_keeps_the_mask_over_it() {
    let cases: &[(&[u8], &str, &str, &str, &str)] = &[
        (
            &[
                0x8b, 0x44, 0x24, 0x04, // ASM: mov eax, [esp+4]
                0x8b, 0x40, 0x04, // ASM: mov eax, [eax+4]
                0x48, 0xd1, 0xe8, 0xc3, // ASM: dec eax; shr eax, 1; ret
            ],
            "hex:0000000000000000",
            "0x7fffffff",
            "uint32_t f(Item *item)",
            "return ((uint32_t)item->kind - 1) >> 1;",
        ),
        (
            &[
                0x8b, 0x44, 0x24, 0x08, // ASM: mov eax, [esp+8]
                0x8b, 0x40, 0x04, // ASM: mov eax, [eax+4]
                0x03, 0x44, 0x24, 0x04, // ASM: add eax, [esp+4]
                0xd1, 0xe8, 0xc3, // ASM: shr eax, 1; ret
            ],
            "0xffffffff,hex:0000000000000000",
            "0x7fffffff",
            "uint32_t f(ssize_t base, Item *item)",
            "(((uint32_t)item->kind + base) & 0xffffffff) >> 1",
        ),
        (
            &[
                0x8b, 0x44, 0x24, 0x04, // ASM: mov eax, [esp+4]
                0x8b, 0x00, // ASM: mov eax, [eax]
                0x03, 0x44, 0x24, 0x08, // ASM: add eax, [esp+8]
                0xd1, 0xe8, 0xc3, // ASM: shr eax, 1; ret
            ],
            "hex:ffffffff,1",
            "0",
            "uint32_t f(uint32_t *words, off64_t extra)",
            "words + extra) & 0xffffffff) >> 1",
        ),
    ];
    let mut o = Overlay::default();
    let kinds = [(0, "None".to_owned()), (7, "Last".to_owned())];
    let kinds = build_enum("Kind", 4, &kinds).unwrap();
    o.types.insert("Kind".to_owned(), kinds);
    let kind = (4, "kind".to_owned(), parse_type("Kind").unwrap());
    let item = build_struct("Item", None, &[kind], &o.types, 4).unwrap();
    o.types.insert("Item".to_owned(), item);
    for &(code, input, returned, proto, want) in cases {
        let p = program32(code);
        let a = Analysis::compute(&p);
        let run = run_tsv(&p, &a, &Overlay::default(), &format!("0x401000/{input}"));
        let run = run.expect("runs");
        assert!(run.contains(&format!("\t{returned}\treturned\t")), "{run}");
        assert!(run.contains("\tagrees\n"), "{run}");
        let proto = Proto::parse(proto).expect("a prototype");
        o.prototypes.insert(0x40_1000, proto);
        let text = decompile(&p, &a, &o, 0x40_1000).unwrap_or_default();
        assert!(text.contains(want), "{text}");
    }
}

/// `cmovb` of zero over an unsigned subtract clamps at zero. A 32-bit
/// subtract, a signed `cmovl`, and a select of the other operand do not.
#[test]
fn an_unsigned_subtract_that_clamps_is_sub_sat() {
    let cases: &[(&[u8], &str)] = &[
        (
            &[
                0x4d, 0x31, 0xc0, 0x48, 0x89, 0xc8, 0x48, 0x29, 0xd0, 0x49, 0x0f, 0x42, 0xc0, 0xc3,
            ],
            "return sub_sat(a1, a2);",
        ),
        (
            &[
                0x4d, 0x31, 0xc0, 0x48, 0x89, 0xc8, 0x48, 0x29, 0xd0, 0x4c, 0x0f, 0x43, 0xc0, 0x4c,
                0x89, 0xc0, 0xc3,
            ],
            "return sub_sat(a1, a2);",
        ),
    ];
    for (code, want) in cases {
        reads_as(code, want);
    }
    for code in [
        &[
            0x45, 0x31, 0xc0, 0x89, 0xc8, 0x29, 0xd0, 0x41, 0x0f, 0x42, 0xc0, 0xc3,
        ][..],
        &[
            0x4d, 0x31, 0xc0, 0x48, 0x89, 0xc8, 0x48, 0x29, 0xd0, 0x49, 0x0f, 0x4c, 0xc0, 0xc3,
        ],
        &[
            0x4d, 0x31, 0xc0, 0x48, 0x89, 0xc8, 0x48, 0x29, 0xd0, 0x48, 0x0f, 0x42, 0xc2, 0xc3,
        ],
    ] {
        let text = decompiled(&program64(code), 0x1_4000_1000);
        assert!(!text.contains("sub_sat"), "{text}");
        assert!(text.contains('?'), "{text}");
    }
}

/// `(x & y) + ((x ^ y) >> 1)` is the unsigned average, including when the
/// sum would wrap. A 32-bit copy of the same instructions is not the
/// average of the zero-extended values.
#[test]
fn an_unsigned_average_is_midpoint() {
    let code: &[u8] = &[
        0x48, 0x89, 0xc8, 0x48, 0x21, 0xd0, 0x49, 0x89, 0xc8, 0x49, 0x31, 0xd0, 0x49, 0xd1, 0xe8,
        0x4c, 0x01, 0xc0, 0xc3,
    ];
    reads_as(code, "return midpoint(a1, a2);");
    let text = decompiled(
        &program64(&[
            0x89, 0xc8, 0x21, 0xd0, 0x41, 0x89, 0xc8, 0x41, 0x31, 0xd0, 0x41, 0xd1, 0xe8, 0x44,
            0x01, 0xc0, 0xc3,
        ]),
        0x1_4000_1000,
    );
    assert!(!text.contains("midpoint"), "{text}");
    assert!(text.contains(">>"), "{text}");
}

/// `(x + 15) & ~15` rounds up to 16. A bare mask, and the same add in 32
/// bits, do not: the 32-bit mask clears the top half of the register.
#[test]
fn an_added_power_of_two_mask_is_align_up() {
    let code: &[u8] = &[
        0x48, 0x89, 0xc8, 0x48, 0x83, 0xc0, 0x0f, 0x48, 0x83, 0xe0, 0xf0, 0xc3,
    ];
    reads_as(code, "return align_up(a1, 0x10);");
    for code in [
        &[0x48, 0x89, 0xc8, 0x48, 0x83, 0xe0, 0xf0, 0xc3][..],
        &[0x89, 0xc8, 0x83, 0xc0, 0x0f, 0x83, 0xe0, 0xf0, 0xc3],
    ] {
        let text = decompiled(&program64(code), 0x1_4000_1000);
        assert!(!text.contains("align_up"), "{text}");
        assert!(text.contains('&'), "{text}");
    }
}

/// `neg` then `cmovs` of the original register is `abs`.
///
/// `cmovns` is
/// `-abs`. A 32-bit `neg` and a select of a different register stay the
/// ternary: a negative 32-bit lane is not negative as a 64-bit value.
#[test]
fn a_full_width_negation_select_is_abs() {
    let cases: &[(&[u8], &str)] = &[
        (
            &[
                0x48, 0x89, 0xc8, 0x48, 0xf7, 0xd8, 0x48, 0x0f, 0x48, 0xc1, 0xc3,
            ],
            "return llabs(a1);",
        ),
        (
            &[
                0x48, 0x89, 0xc8, 0x48, 0xf7, 0xd8, 0x48, 0x0f, 0x49, 0xc1, 0xc3,
            ],
            "return -llabs(a1);",
        ),
    ];
    for (code, want) in cases {
        reads_as(code, want);
    }
    for code in [
        &[0x89, 0xc8, 0xf7, 0xd8, 0x0f, 0x48, 0xc1, 0xc3][..],
        &[
            0x48, 0x89, 0xc8, 0x48, 0xf7, 0xd8, 0x48, 0x0f, 0x48, 0xc2, 0xc3,
        ],
    ] {
        let text = decompiled(&program64(code), 0x1_4000_1000);
        assert!(text.contains('?'), "{text}");
        assert!(!text.contains("abs("), "{text}");
    }
}

/// A helper call comes with its C definition at the top of the text, once.
///
/// The text then compiles as printed: `umin` is a `static inline` function
/// of the machine word, and `min` first drops the `min` macro a C library
/// may define.
///
/// # Panics
///
/// When a definition is missing, doubled, or below the code that calls it.
#[test]
fn a_helper_call_comes_with_its_definition() {
    let cases: &[(&[u8], &str, &str)] = &[
        (
            &[
                0x48, 0x89, 0xc8, 0x48, 0x39, 0xd1, 0x48, 0x0f, 0x47, 0xc2, 0xc3,
            ],
            "static inline uint64_t umin(uint64_t a, uint64_t b) { return a <= b ? a : b; }",
            "return umin(a1, a2);",
        ),
        (
            &[
                0x48, 0x89, 0xc8, 0x48, 0x39, 0xd1, 0x48, 0x0f, 0x4f, 0xc2, 0xc3,
            ],
            "static inline uint64_t min(int64_t a, int64_t b) { return a <= b ? a : b; }",
            "return min(a1, a2);",
        ),
    ];
    for (code, def, call) in cases {
        let text = decompiled(&program64(code), 0x1_4000_1000);
        assert_eq!(text.matches(def).count(), 1, "{text}");
        let (at_def, at_call) = (text.find(def), text.find(call));
        assert!(at_def.is_some() && at_def < at_call, "{text}");
    }
    let text = decompiled(&program64(cases[1].0), 0x1_4000_1000);
    assert!(
        text.contains("#undef min\nstatic inline uint64_t min("),
        "{text}"
    );
}

/// A full-width compare that keeps one of its own operands is `min` or
/// `max`.
///
/// A 32-bit compare, a third register, and an equality test stay
/// the ternary: a narrower signed minimum is not the minimum of the
/// zero-extended values.
#[test]
fn a_full_width_compare_select_is_min_or_max() {
    let cases: &[(&[u8], &str)] = &[
        (
            &[
                0x48, 0x89, 0xc8, 0x48, 0x39, 0xd1, 0x48, 0x0f, 0x47, 0xc2, 0xc3,
            ],
            "return umin(a1, a2);",
        ),
        (
            &[
                0x48, 0x89, 0xc8, 0x48, 0x39, 0xd1, 0x48, 0x0f, 0x4f, 0xc2, 0xc3,
            ],
            "return min(a1, a2);",
        ),
    ];
    for (code, want) in cases {
        reads_as(code, want);
    }
    for code in [
        &[0x89, 0xc8, 0x39, 0xd1, 0x0f, 0x47, 0xc2, 0xc3][..],
        &[
            0x48, 0x89, 0xc8, 0x48, 0x39, 0xd1, 0x49, 0x0f, 0x47, 0xc0, 0xc3,
        ],
        &[
            0x48, 0x89, 0xc8, 0x48, 0x39, 0xd1, 0x48, 0x0f, 0x45, 0xc2, 0xc3,
        ],
    ] {
        let text = decompiled(&program64(code), 0x1_4000_1000);
        assert!(text.contains('?'), "{text}");
        assert!(!text.contains("min(") && !text.contains("max("), "{text}");
    }
}

/// A word compare that keeps one of its own operands is `max` on a 32-bit
/// target too, where the helper computes at the 32-bit word.
///
/// The helper takes signed words and returns the unsigned word, so a
/// logical shift of it shifts as `shr` does and an unsigned compare of it
/// compares as `ja` does, uncast, and a
/// 16-bit compare stays the ternary.
#[test]
fn a_word_compare_select_on_a_32_bit_target_is_max() {
    let text = decompiled(
        &crate::raw::image(
            Arch::X86,
            &[
                0x8b, 0x44, 0x24, 0x04, // ASM: mov eax,[esp+4]
                0x8b, 0x4c, 0x24, 0x08, // ASM: mov ecx,[esp+8]
                0x39, 0xc8, // ASM: cmp eax,ecx
                0x0f, 0x4c, 0xc1, // ASM: cmovl eax,ecx
                0xc3, // ASM: ret
            ],
            &[],
        ),
        0x401000,
    );
    assert!(text.contains("return max(a1, a2);"), "{text}");
    assert!(
        text.contains("static inline uint32_t max(int32_t a, int32_t b)"),
        "{text}"
    );
    let text = decompiled(
        &crate::raw::image(
            Arch::X86,
            &[
                0x8b, 0x44, 0x24, 0x04, // ASM: mov eax,[esp+4]
                0x8b, 0x4c, 0x24, 0x08, // ASM: mov ecx,[esp+8]
                0x39, 0xc8, // ASM: cmp eax,ecx
                0x0f, 0x4c, 0xc1, // ASM: cmovl eax,ecx
                0xd1, 0xe8, // ASM: shr eax,1
                0xc3, // ASM: ret
            ],
            &[],
        ),
        0x401000,
    );
    assert!(text.contains("max(a1, a2) >> 1"), "{text}");
    let text = decompiled(
        &crate::raw::image(
            Arch::X86,
            &[
                0x8b, 0x44, 0x24, 0x04, // ASM: mov eax,[esp+4]
                0x8b, 0x4c, 0x24, 0x08, // ASM: mov ecx,[esp+8]
                0x39, 0xc8, // ASM: cmp eax,ecx
                0x0f, 0x4c, 0xc1, // ASM: cmovl eax,ecx
                0x83, 0xf8, 0x01, // ASM: cmp eax,1
                0x77, 0x03, // ASM: ja +3
                0x31, 0xc0, // ASM: xor eax,eax
                0xc3, // ASM: ret
                0xb0, 0x01, // ASM: mov al,1
                0xc3, // ASM: ret
            ],
            &[],
        ),
        0x401000,
    );
    assert!(text.contains("max(a1, a2) > 1"), "{text}");
    let text = decompiled(
        &crate::raw::image(
            Arch::X86,
            &[
                0x8b, 0x44, 0x24, 0x04, // ASM: mov eax,[esp+4]
                0x8b, 0x4c, 0x24, 0x08, // ASM: mov ecx,[esp+8]
                0x66, 0x39, 0xc8, // ASM: cmp ax,cx
                0x0f, 0x4c, 0xc1, // ASM: cmovl eax,ecx
                0xc3, // ASM: ret
            ],
            &[],
        ),
        0x401000,
    );
    assert!(text.contains('?') && !text.contains("max("), "{text}");
}

/// A value tested against itself and kept over zero is `max(x, 0)`.
///
/// `test` under a signed code compares it with zero: the trip count a
/// closed-form loop computes. The 64-bit one folds in the lift.
#[test]
fn a_tested_value_kept_over_zero_is_max_with_zero() {
    let text = decompiled(
        &crate::raw::image(
            Arch::X86,
            &[
                0x8b, 0x44, 0x24, 0x04, // ASM: mov eax,[esp+4]
                0x31, 0xd2, // ASM: xor edx,edx
                0x85, 0xc0, // ASM: test eax,eax
                0x0f, 0x4f, 0xd0, // ASM: cmovg edx,eax
                0x89, 0xd0, // ASM: mov eax,edx
                0xc3, // ASM: ret
            ],
            &[],
        ),
        0x401000,
    );
    assert!(text.contains("return max(a1, 0);"), "{text}");
    reads_as(
        &[
            0x31, 0xc0, // ASM: xor eax,eax
            0x48, 0x85, 0xc9, // ASM: test rcx,rcx
            0x48, 0x0f, 0x4f, 0xc1, // ASM: cmovg rax,rcx
            0xc3, // ASM: ret
        ],
        "return max(a1, 0);",
    );
}

/// An alignment `push rax` undone by `pop rax` returns what callers read.
///
/// When every caller drops the result the function returns nothing, not
/// the bytes it stored in that slot. A caller that reads the result keeps
/// the value the function built in the slot.
#[test]
fn an_alignment_push_of_rax_returns_what_its_callers_read() {
    let mut code = vec![
        0xe8, 0x1b, 0x00, 0x00, 0x00, // ASM: call 0x401020
        0x31, 0xc0, // ASM: xor eax,eax
        0xc3, // ASM: ret
    ];
    code.resize(0x20, 0xcc);
    code.extend_from_slice(&[
        0x50, // ASM: push rax
        0xc7, 0x04, 0x24, 0x68, 0x65, 0x6c, 0x6c, // ASM: mov dword [rsp],'lleh'
        0x48, 0x89, 0xe1, // ASM: mov rcx,rsp
        0xe8, 0x10, 0x00, 0x00, 0x00, // ASM: call 0x401040
        0x58, // ASM: pop rax
        0xc3, // ASM: ret
    ]);
    code.resize(0x40, 0xcc);
    code.extend_from_slice(&[0x31, 0xc0, 0xc3]); // ASM: xor eax,eax; ret
    let mut p = crate::raw::image(Arch::X86_64, &code, &[]);
    p.format = borer_engine::program::BinaryFormat::Pe;
    let text = decompiled(&p, 0x401_020);
    assert!(text.contains("// signature: void "), "{text}");
    assert!(!text.contains("return *("), "{text}");
    let mut code = vec![
        0xe8, 0x1b, 0x00, 0x00, 0x00, // ASM: call 0x401020
        0x83, 0xc0, 0x01, // ASM: add eax,1
        0xc3, // ASM: ret
    ];
    code.resize(0x20, 0xcc);
    code.extend_from_slice(&[
        0x50, // ASM: push rax
        0x48, 0xc7, 0x04, 0x24, 0x07, 0x00, 0x00, 0x00, // ASM: mov qword [rsp],7
        0x58, // ASM: pop rax
        0xc3, // ASM: ret
    ]);
    let text = decompiled(&crate::raw::image(Arch::X86_64, &code, &[]), 0x401_020);
    assert!(text.contains("return 7;"), "{text}");
}

/// A conditional move whose condition is proven constant by bit demand
/// folds to the arm that runs.
///
/// `(x * x + x) & 1` is always 0, so `cmovne` on `test` of it never moves
/// and `cmove` always moves.
#[test]
fn a_proven_constant_select_folds_to_the_arm_that_runs() {
    let code: &[u8] = &[
        0x48, 0x89, 0xc8, // ASM: mov rax,rcx
        0x48, 0x0f, 0xaf, 0xc1, // ASM: imul rax,rcx
        0x48, 0x01, 0xc8, // ASM: add rax,rcx
        0xa8, 0x01, // ASM: test al,1
        0x48, 0x89, 0xd0, // ASM: mov rax,rdx
        0x49, 0x0f, 0x45, 0xc0, // ASM: cmovne rax,r8
        0xc3, // ASM: ret
    ];
    reads_as(code, "return a2;");
}

/// A value masked by its own complemented sign, `x & ~(x >> 31)`, is the
/// value clamped at zero.
///
/// `bic w9, w9, w9, asr #31` and `sar; not; and` are how a compiler
/// spells a loop's trip count `n > 0 ? n : 0`. The text says that as a
/// ternary on the sign, 32-bit or 64-bit (`max` at the machine word), with
/// the complement as `not` or as `xor` with all ones, and runs as the
/// machine does. A shift of another
/// register, a shift short of the sign, or an `xor` that leaves a bit stays
/// the bitwise text.
#[test]
fn a_value_masked_by_its_complemented_sign_is_clamped_at_zero() {
    for complement in [&[0xf7, 0xd0][..], &[0x83, 0xf0, 0xff][..]] {
        let code: Vec<u8> = [
            &[0x89, 0xc8, 0xc1, 0xf8, 0x1f][..],
            complement,
            &[0x21, 0xc8, 0xc3],
        ]
        .concat();
        reads_as(&code, "(int32_t)a1 >= 0 ? a1 : 0");
        let text = runs_agree(&program64(&code), 0x1_4000_1000);
        assert!(!text.contains(">>"), "{text}");
    }
    let wide = [
        0x48, 0x89, 0xc8, // ASM: mov rax,rcx
        0x48, 0xc1, 0xf8, 0x3f, // ASM: sar rax,0x3f
        0x48, 0xf7, 0xd0, // ASM: not rax
        0x48, 0x21, 0xc8, // ASM: and rax,rcx
        0xc3, // ASM: ret
    ];
    reads_as(&wide, "return max(a1, 0);");
    runs_agree(&program64(&wide), 0x1_4000_1000);
    for code in [
        &[0x89, 0xd0, 0xc1, 0xf8, 0x1f, 0xf7, 0xd0, 0x21, 0xc8, 0xc3][..],
        &[0x89, 0xc8, 0xc1, 0xf8, 0x1e, 0xf7, 0xd0, 0x21, 0xc8, 0xc3][..],
        &[
            0x89, 0xc8, 0xc1, 0xf8, 0x1f, 0x35, 0xff, 0xff, 0xff, 0x7f, 0x21, 0xc8, 0xc3,
        ][..],
    ] {
        let text = decompiled(&program64(code), 0x1_4000_1000);
        assert!(text.contains(">>") && !text.contains('?'), "{text}");
    }
}

/// An `int` a test proved positive compares unsigned at `-O2`, which the
/// text spells signed: `if (n <= 0) return 0; if (n < 4) ...` prints no
/// `(uint32_t)n`, and the text still runs as the binary does.
#[test]
fn a_compare_after_a_positive_test_reads_signed() {
    let code = [
        0x85, 0xc9, // ASM: test ecx,ecx
        0x7e, 0x1c, // ASM: jle 0x20
        0x83, 0xf9, 0x04, // ASM: cmp ecx,4
        0x72, 0x11, // ASM: jb 0x1a
        0x83, 0xf9, 0x07, // ASM: cmp ecx,7
        0x72, 0x06, // ASM: jb 0x14
        0xb8, 3, 0, 0, 0,    // ASM: mov eax,3
        0xc3, // ASM: ret
        0xb8, 2, 0, 0, 0,    // ASM: mov eax,2
        0xc3, // ASM: ret
        0xb8, 1, 0, 0, 0,    // ASM: mov eax,1
        0xc3, // ASM: ret
        0x31, 0xc0, // ASM: xor eax,eax
        0xc3, // ASM: ret
    ];
    let text = runs_agree(&program64(&code), 0x1_4000_1000);
    assert!(text.contains("if (a1 < 4) {"), "{text}");
    assert!(text.contains("if (a1 < 7) {"), "{text}");
    assert!(!text.contains("(uint32_t)"), "{text}");
}

/// A 64-bit value every ordered compare reads signed is an `int64_t`.
///
/// `cmp qword [rsp+8], 0; jle` printed `(int64_t)a1 <= 0` under a
/// `uint64_t a1`; the declaration takes the sign, the compare drops the
/// cast, and the text still runs as the binary does.
#[test]
fn a_word_compared_signed_is_declared_signed() {
    let code = [
        0x48, 0x89, 0x4c, 0x24, 0x08, // ASM: mov [rsp+8], rcx
        0x48, 0x83, 0x7c, 0x24, 0x08, 0x00, // ASM: cmp qword [rsp+8], 0
        0x7e, 0x06, // ASM: jle 0x140001013
        0x48, 0x8b, 0x44, 0x24, 0x08, // ASM: mov rax, [rsp+8]
        0xc3, // ASM: ret
        0x31, 0xc0, // ASM: xor eax, eax
        0xc3, // ASM: ret
    ];
    let text = runs_agree(&program64(&code), 0x1_4000_1000);
    assert!(text.contains("(int64_t a1)"), "{text}");
    assert!(!text.contains("(int64_t)"), "{text}");
}

/// A blend of two doubles under a scalar compare mask is a ternary, and
/// the lift of it agrees with the emulator.
///
/// `cmpltsd` makes the mask, then `(m & a) | (~m & b)` picks `a` where
/// `b < a` holds: `b < a ? a : b`, not the vector expression of the
/// bitwise operations.
#[test]
fn a_compare_mask_blend_agrees_with_the_emulator() {
    let code = [
        0x66, 0x0f, 0x28, 0xd1, // ASM: movapd xmm2,xmm1
        0xf2, 0x0f, 0xc2, 0xd0, 0x01, // ASM: cmpltsd xmm2,xmm0
        0x66, 0x0f, 0x28, 0xda, // ASM: movapd xmm3,xmm2
        0x66, 0x0f, 0x55, 0xd9, // ASM: andnpd xmm3,xmm1
        0x66, 0x0f, 0x54, 0xd0, // ASM: andpd xmm2,xmm0
        0x66, 0x0f, 0x56, 0xd3, // ASM: orpd xmm2,xmm3
        0x66, 0x0f, 0x28, 0xc2, // ASM: movapd xmm0,xmm2
        0xc3, // ASM: ret
    ];
    let p = program64(&code);
    let text = runs_agree(&p, 0x1_4000_1000);
    assert!(text.contains(" ? a1 : a2"), "{text}");
    assert!(!text.contains("x2"), "{text}");
    crate::decompiled::replays_clean(&p, &Analysis::compute(&p), &[0x1_4000_1000]);
}

/// A blend over an integer parameter's bits stays the bitwise vector
/// expression, and its lift agrees with the emulator.
///
/// `movq xmm1, rdx` keeps the second parameter's bits in a vector
/// register; a ternary would read `a2` as the integer it is declared, not
/// as the double its bits are.
#[test]
fn a_compare_mask_blend_of_integer_bits_agrees_with_the_emulator() {
    let code = [
        0x66, 0x48, 0x0f, 0x6e, 0xca, // ASM: movq xmm1,rdx
        0x66, 0x0f, 0x28, 0xd1, // ASM: movapd xmm2,xmm1
        0xf2, 0x0f, 0xc2, 0xd0, 0x01, // ASM: cmpltsd xmm2,xmm0
        0x66, 0x0f, 0x28, 0xda, // ASM: movapd xmm3,xmm2
        0x66, 0x0f, 0x55, 0xd9, // ASM: andnpd xmm3,xmm1
        0x66, 0x0f, 0x54, 0xd0, // ASM: andpd xmm2,xmm0
        0x66, 0x0f, 0x56, 0xd3, // ASM: orpd xmm2,xmm3
        0x66, 0x0f, 0x28, 0xc2, // ASM: movapd xmm0,xmm2
        0xc3, // ASM: ret
    ];
    let p = program64(&code);
    let text = decompiled(&p, 0x1_4000_1000);
    assert!(!text.contains(" ? "), "{text}");
    crate::decompiled::replays_clean(&p, &Analysis::compute(&p), &[0x1_4000_1000]);
}
