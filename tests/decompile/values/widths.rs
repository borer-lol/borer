//! The width C computes an operation in against the machine's: a value the
//! text reads in 64 bits is computed in 64, and one read in 32 takes no cast.

use super::*;
use borer_engine::analysis::render::run_tsv;
use borer_engine::program::Arch;

/// A global of 32 bits is read as the `uint32_t` it is declared, so a sum
/// that may carry past it is computed in 64 bits.
#[test]
fn a_sum_of_a_dword_global_is_computed_in_64_bits() {
    let code = [
        0x8b, 0x05, 0xfa, 0x1f, 0x00, 0x00, // ASM: mov eax,[0x140003000]
        0x48, 0x83, 0xc0, 0x05, 0xc3, // ASM: add rax,5; ret
    ];
    let p = program64_with_globals(&code, false, &[]);
    let text = decompiled(&p, 0x1_4000_1000);
    assert!(
        text.contains("return (uint64_t)g32_140003000 + 5;"),
        "{text}"
    );
}

/// A 32-bit rotation is a `uint32_t`, so the 64-bit product of two is
/// computed in 64 bits.
#[test]
fn a_product_of_dword_rotations_is_computed_in_64_bits() {
    let code = [
        0x89, 0xc8, 0xc1, 0xc8, 0x1f, // ASM: mov eax,ecx; ror eax,31
        0x48, 0x0f, 0xaf, 0xc0, 0xc3, // ASM: imul rax,rax; ret
    ];
    let text = runs_agree(&program64(&code), 0x1_4000_1000);
    assert!(
        text.contains("return (uint64_t)rotr32(a1, 31) * (rotr32(a1, 31));"),
        "{text}"
    );
}

/// A shift whose count may pass 32 is computed in 64 bits though only its
/// low half is read: `1 << 32` leaves zero there, and an `int` holds no
/// such shift.
#[test]
fn a_shift_past_its_low_half_is_computed_in_64_bits() {
    let code = [
        0xb8, 0x01, 0x00, 0x00, 0x00, // ASM: mov eax,1
        0x89, 0xd1, 0x48, 0xd3, 0xe0, // ASM: mov ecx,edx; shl rax,cl
        0x85, 0xc0, 0x0f, 0x94, 0xc0, // ASM: test eax,eax; sete al
        0x0f, 0xb6, 0xc0, 0xc3, // ASM: movzx eax,al; ret
    ];
    let text = runs_agree(&program64(&code), 0x1_4000_1000);
    assert!(text.contains("(uint64_t)1 << "), "{text}");
}

/// A divisor below zero is a large one in the unsigned type C divides in,
/// so the remainder may be as long as the dividend, and its low half is cut
/// out for a 32-bit compare.
#[test]
fn a_remainder_by_a_negative_int_is_cut_to_the_width_compared() {
    let code = [
        0x48, 0x89, 0xc8, // ASM: mov rax,rcx
        0x0f, 0xb6, 0x0a, // ASM: movzx ecx,byte [rdx]
        0x48, 0x83, 0xe9, 0x05, // ASM: sub rcx,5
        0x31, 0xd2, 0x48, 0xf7, 0xf1, // ASM: xor edx,edx; div rcx
        0x83, 0xfa, 0x64, // ASM: cmp edx,100
        0x0f, 0x92, 0xc0, 0x0f, 0xb6, 0xc0, 0xc3, // ASM: setb al; movzx eax,al; ret
    ];
    let text = runs_agree(&program64(&code), 0x1_4000_1000);
    assert!(text.contains("(uint32_t)("), "{text}");
}

/// An `unsigned int` beside an `int` below zero would take the `int` into 32
/// bits, so it is cast to 64 whatever the operator.
#[test]
fn a_dword_beside_a_negative_int_is_widened_for_every_operator() {
    let cases: [(&[u8], &str); 6] = [
        (
            &[
                0x8b, 0x01, 0xc1, 0xe8, 0x03, // ASM: mov eax,[rcx]; shr eax,3
                0x48, 0x83, 0xe8, 0x05, // ASM: sub rax,5
                0x48, 0x09, 0xd0, 0xc3, // ASM: or rax,rdx; ret
            ],
            "(uint64_t)(*(uint32_t*)a1 >> 3) - 5",
        ),
        (
            &[
                0x8b, 0x01, // ASM: mov eax,[rcx]
                0x49, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff, // ASM: mov r8,-1
                0x85, 0xd2, // ASM: test edx,edx
                0x49, 0x0f, 0x45, 0xc0, 0xc3, // ASM: cmovne rax,r8; ret
            ],
            "(uint64_t)*(uint32_t*)a1",
        ),
        (
            &[
                0x8b, 0x01, 0xc1, 0xe8, 0x03, // ASM: mov eax,[rcx]; shr eax,3
                0x0f, 0xb6, 0x0a, // ASM: movzx ecx,byte [rdx]
                0x48, 0x83, 0xe9, 0x05, // ASM: sub rcx,5
                0x48, 0x09, 0xc8, 0xc3, // ASM: or rax,rcx; ret
            ],
            "(uint64_t)(",
        ),
        (
            &[
                0x8b, 0x01, 0x0f, 0xb6, 0x0a, // ASM: mov eax,[rcx]; movzx ecx,byte [rdx]
                0x48, 0x83, 0xe9, 0x05, // ASM: sub rcx,5
                0x48, 0x39, 0xc8, // ASM: cmp rax,rcx
                0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0xc3, // ASM: sete al; movzx eax,al; ret
            ],
            "(uint64_t)*(uint32_t*)a1",
        ),
        (
            &[
                0x8b, 0x01, 0xc1, 0xe8, 0x03, // ASM: mov eax,[rcx]; shr eax,3
                0x89, 0xd1, 0x48, 0xd3, 0xe8, 0xc3, // ASM: mov ecx,edx; shr rax,cl; ret
            ],
            "(uint64_t)(*(uint32_t*)a1 >> 3) >>",
        ),
        (
            &[0x48, 0x63, 0x01, 0x48, 0xf7, 0xd8, 0xc3], // ASM: movsxd rax,[rcx]; neg rax; ret
            "-(uint64_t)*(int32_t*)a1",
        ),
    ];
    for (code, expected) in cases {
        let text = runs_agree(&program64(code), 0x1_4000_1000);
        assert!(text.contains(expected), "{expected}\n{text}");
    }
}

/// A constant and a word load are an `int` in C, which a 64-bit shift by a
/// count of 32 or more leaves: the machine returns 0 there.
#[test]
fn an_int_shifted_by_a_64_bit_count_is_widened() {
    let cases: [(&[u8], &str); 2] = [
        (
            &[
                0xb8, 0x34, 0x12, 0x00, 0x00, // ASM: mov eax,0x1234
                0x48, 0xd3, 0xe8, 0xc3, // ASM: shr rax,cl; ret
            ],
            "(uint64_t)0x1234 >>",
        ),
        (
            &[
                0x0f, 0xb7, 0x01, // ASM: movzx eax,word [rcx]
                0x8b, 0xca, 0x48, 0xd3, 0xe8, 0xc3, // ASM: mov ecx,edx; shr rax,cl; ret
            ],
            "(uint64_t)*(uint16_t*)a1 >>",
        ),
    ];
    for (code, expected) in cases {
        let text = runs_agree(&program64(code), 0x1_4000_1000);
        assert!(text.contains(expected), "{expected}\n{text}");
    }
}

/// A stack argument a dword store wrote is read in its low half alone, so
/// the sum in it takes no cast.
#[test]
fn a_dword_stored_as_a_stack_argument_takes_no_cast() {
    let code = [
        0x48, 0x83, 0xec, 0x28, // ASM: sub rsp,0x28
        0x8b, 0x01, 0x83, 0xc0, 0x05, // ASM: mov eax,[rcx]; add eax,5
        0x89, 0x44, 0x24, 0x20, // ASM: mov [rsp+0x20],eax
        0xe8, 0x0e, 0x00, 0x00, 0x00, // ASM: call 0x140001020
        0x48, 0x83, 0xc4, 0x28, 0xc3, // ASM: add rsp,0x28; ret
        0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, // ASM: int3 padding
        0x8b, 0x44, 0x24, 0x28, 0xc3, // ASM: mov eax,[rsp+0x28]; ret
    ];
    let text = decompiled(&program64(&code), 0x1_4000_1000);
    assert!(text.contains("*(uint32_t*)a1 + 5)"), "{text}");
    assert!(!text.contains("(uint64_t)"), "{text}");
}

/// What a 32-bit write adds to a variable is read in 32 bits, as the whole
/// value of one is.
#[test]
fn a_compound_dword_write_takes_no_cast() {
    let code = [
        0x31, 0xc0, // ASM: xor eax,eax
        0x44, 0x6b, 0x01, 0x03, // ASM: imul r8d,[rcx],3
        0x44, 0x01, 0xc0, // ASM: add eax,r8d
        0x48, 0x83, 0xc1, 0x04, // ASM: add rcx,4
        0xff, 0xca, 0x75, 0xf1, 0xc3, // ASM: dec edx; jne 0x140001002; ret
    ];
    let text = decompiled(&program64(&code), 0x1_4000_1000);
    assert!(text.contains(" += ") && text.contains(" * 3;"), "{text}");
    assert!(!text.contains("(uint64_t)"), "{text}");
}

/// A sign-extended value under `~0xff`, an `int` below zero, stays signed,
/// so an unsigned order of it takes a cast.
#[test]
fn a_signed_value_under_a_cleared_byte_is_ordered_unsigned() {
    let code = [
        0x48, 0x0f, 0xbe, 0xc1, // ASM: movsx rax,cl
        0x8a, 0x02, // ASM: mov al,[rdx]
        0x48, 0x83, 0xf8, 0x05, // ASM: cmp rax,5
        0x0f, 0x92, 0xc0, 0x0f, 0xb6, 0xc0, 0xc3, // ASM: setb al; movzx eax,al; ret
    ];
    runs_agree(&program64(&code), 0x1_4000_1000);
}

/// The quotient of two sign-extended dwords prints as an `int`, so a shift
/// into the upper half casts it to 64 bits.
#[test]
fn a_signed_dword_quotient_is_shifted_in_64_bits() {
    let code = [
        0x89, 0xc8, 0x99, 0x41, 0xf7, 0xf8, // ASM: mov eax,ecx; cdq; idiv r8d
        0x48, 0xc1, 0xe0, 0x20, 0xc3, // ASM: shl rax,32; ret
    ];
    let text = runs_agree(&program64(&code), 0x1_4000_1000);
    assert!(text.contains("(uint64_t)("), "{text}");
}

/// A global the text does not declare is a machine word to its reader, so
/// the width read stays in a cast; one it declares needs none.
#[test]
fn an_undeclared_global_keeps_the_cast_to_its_width() {
    let code = [
        0x83, 0x3d, 0xf9, 0x1f, 0x00, 0x00, 0x09, // ASM: cmp dword [0x140003000],9
        0x0f, 0x92, 0xc0, 0x0f, 0xb6, 0xc0, 0xc3, // ASM: setb al; movzx eax,al; ret
    ];
    for (name, expected) in [
        ("ns::count", "return (uint32_t)ns::count < 9;"),
        ("count", "return count < 9;"),
    ] {
        let p = program64_with_globals(&code, false, &[(name, 0x1_4000_3000)]);
        let text = decompiled(&p, 0x1_4000_1000);
        assert!(text.contains(expected), "{text}");
    }
}

/// An operand computed in 32 bits takes no cast in a 32-bit operation.
#[test]
fn an_operand_computed_in_32_bits_takes_no_cast_where_none_is_needed() {
    for code in [
        &[
            0x89, 0xc8, 0xc1, 0xc0, 0x0d, // ASM: mov eax,ecx; rol eax,13
            0x6b, 0xc0, 0x05, // ASM: imul eax,eax,5
            0x05, 0x64, 0x6b, 0x54, 0xe6, 0xc3, // ASM: add eax,0xe6546b64; ret
        ][..],
        &[
            0x89, 0xc8, 0xf7, 0xd0, // ASM: mov eax,ecx; not eax
            0x0f, 0xaf, 0xc0, 0xc3, // ASM: imul eax,eax; ret
        ],
        &[
            0x89, 0xc8, 0xc1, 0xe8, 0x08, // ASM: mov eax,ecx; shr eax,8
            0x25, 0xff, 0x00, 0x00, 0x00, // ASM: and eax,0xff
            0x83, 0xe8, 0x01, 0xc3, // ASM: sub eax,1; ret
        ],
    ] {
        let text = runs_agree(&program64(code), 0x1_4000_1000);
        assert!(!text.contains("(uint64_t)"), "{text}");
    }
}

/// A complemented dword parameter keeps its mask in a longer sum: the pass
/// that declares it `uint32_t` does not read how wide the rest of the sum is.
#[test]
fn a_complemented_dword_keeps_its_mask_in_a_64_bit_sum() {
    let code = [
        0x89, 0xc8, 0xf7, 0xd0, // ASM: mov eax,ecx; not eax
        0x48, 0x01, 0xd0, 0xc3, // ASM: add rax,rdx; ret
    ];
    let text = runs_agree(&program64(&code), 0x1_4000_1000);
    assert!(
        text.contains("return (~(uint64_t)a1 & 0xffffffff) + a2;"),
        "{text}"
    );
}

/// An arm64 `w` operation on a rotation takes no cast either.
#[test]
fn an_arm64_hash_step_in_32_bits_takes_no_cast() {
    let text = overlaps::lifted_words(
        Arch::Arm64,
        &[
            0x1380_4c08, // ASM: ror w8,w0,#19
            0x0b08_0908, // ASM: add w8,w8,w8,lsl #2
            0x528d_6c89, // ASM: mov w9,#0x6b64
            0x72bc_ca89, // ASM: movk w9,#0xe654,lsl #16
            0x0b09_0100, // ASM: add w0,w8,w9
            0xd65f_03c0, // ASM: ret
        ],
    );
    assert!(text.contains("return "), "{text}");
    assert!(!text.contains("(uint64_t)"), "{text}");
}

/// The zero flag of a byte shift is the byte's, whose bits past it are gone:
/// `0x80 << 2` is zero there.
#[test]
fn a_shifted_byte_is_tested_for_zero_at_its_own_width() {
    let code = [
        0x8b, 0x4c, 0x24, 0x04, // ASM: mov ecx,[esp+4]
        0x8b, 0x54, 0x24, 0x08, // ASM: mov edx,[esp+8]
        0x8b, 0x44, 0x24, 0x0c, // ASM: mov eax,[esp+12]
        0x51, 0x50, // ASM: push ecx; push eax
        0xe8, 0x0a, 0x00, 0x00, 0x00, // ASM: call 0x40101d
        0x83, 0xc4, 0x08, // ASM: add esp,8
        0xc0, 0xe0, 0x02, 0x0f, 0x97, 0xc0, 0xc3, // ASM: shl al,2; seta al; ret
        0x8b, 0x44, 0x24, 0x04, // ASM: mov eax,[esp+4]
        0x2b, 0x44, 0x24, 0x08, 0xc3, // ASM: sub eax,[esp+8]; ret
    ];
    let text = runs_agree(&program32(&code), 0x40_1000);
    assert!(text.contains("(uint8_t)(var1 << 2) != 0"), "{text}");
    let code = [
        0x89, 0xc8, 0xc0, 0xe0, 0x02, // ASM: mov eax,ecx; shl al,2
        0x0f, 0x97, 0xc0, // ASM: seta al
        0x0f, 0xb6, 0xc0, 0xc3, // ASM: movzx eax,al; ret
    ];
    let text = runs_agree(&program64(&code), 0x1_4000_1000);
    assert!(text.contains(" << 2) != 0"), "{text}");
}

/// A byte or a word is below a negative constant to an unsigned compare of
/// 32-bit code, where two `int`s would compare signed.
#[test]
fn a_narrow_load_against_a_negative_constant_compares_unsigned_in_32_bits() {
    for (load, expected) in [
        (0xb6, "(uint32_t)*(uint8_t*)a1 < -5"),
        (0xb7, "(uint32_t)*(uint16_t*)a1 < -5"),
    ] {
        let code = [
            0x8b, 0x44, 0x24, 0x04, // ASM: mov eax,[esp+4]
            0x0f, load, 0x00, // ASM: movzx eax,byte or word [eax]
            0x83, 0xf8, 0xfb, // ASM: cmp eax,-5
            0x0f, 0x92, 0xc0, // ASM: setb al
            0x0f, 0xb6, 0xc0, 0xc3, // ASM: movzx eax,al; ret
        ];
        let text = runs_agree(&program32(&code), 0x40_1000);
        assert!(text.contains(expected), "{text}");
    }
}

/// 32-bit code computes in `unsigned int` what may overflow an `int`, a
/// returned value and the operand of a `>>` included, and nothing else.
#[test]
fn an_int_that_may_overflow_is_unsigned_in_32_bits() {
    let cases: [(&[u8], bool); 4] = [
        (&[0x0f, 0xb7, 0x01, 0xc1, 0xe0, 0x10], true), // ASM: movzx eax,word [ecx]; shl eax,16
        (
            &[
                0x0f, 0xb7, 0x01, // ASM: movzx eax,word [ecx]
                0x0f, 0xb7, 0x51, 0x02, // ASM: movzx edx,word [ecx+2]
                0x0f, 0xaf, 0xc2, 0xc1, 0xe8, 0x04, // ASM: imul eax,edx; shr eax,4
            ],
            true,
        ),
        (&[0x0f, 0xb6, 0x01, 0xc1, 0xe0, 0x02], false), // ASM: movzx eax,byte [ecx]; shl eax,2
        (&[0x0f, 0xb7, 0x01, 0x83, 0xc0, 0x05], false), // ASM: movzx eax,word [ecx]; add eax,5
    ];
    for (body, cast) in cases {
        let mut code = vec![0x8b, 0x4c, 0x24, 0x04]; // ASM: mov ecx,[esp+4]
        code.extend_from_slice(body);
        code.push(0xc3); // ASM: ret
        let text = runs_agree(&program32(&code), 0x40_1000);
        assert_eq!(text.contains("(uint32_t)*(uint16_t*)"), cast, "{text}");
        assert!(cast || !text.contains("(uint32_t)"), "{text}");
    }
}

/// Compares of 32-bit code cast the side C reads wider than the machine: a
/// shifted sign and a wrapped sum, never the 32-bit word beside them.
#[test]
fn a_32_bit_compare_casts_the_wider_side() {
    for (code, expected) in [
        (
            &[
                0x8b, 0x44, 0x24, 0x04, 0x99, // ASM: mov eax,[esp+4]; cdq
                0x39, 0x54, 0x24, 0x08, // ASM: cmp [esp+8],edx
                0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0xc3, // ASM: sete al; movzx eax,al; ret
            ][..],
            "(uint32_t)(a1 >> 31)",
        ),
        (
            &[
                0x8b, 0x44, 0x24, 0x04, 0x99, // ASM: mov eax,[esp+4]; cdq
                0x3b, 0x54, 0x24, 0x08, // ASM: cmp edx,[esp+8]
                0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0xc3, // ASM: sete al; movzx eax,al; ret
            ][..],
            "(uint32_t)(a1 >> 31)",
        ),
        (
            &[
                0x8b, 0x44, 0x24, 0x04, // ASM: mov eax,[esp+4]
                0x2d, 0x00, 0xae, 0x00, 0x10, // ASM: sub eax,0x1000ae00
                0x39, 0x44, 0x24, 0x08, // ASM: cmp [esp+8],eax
                0x0f, 0x92, 0xc0, 0x0f, 0xb6, 0xc0, 0xc3, // ASM: setb al; movzx eax,al; ret
            ][..],
            "(uint32_t)(a1 + 0xffffffffefff5200)",
        ),
    ] {
        let text = runs_agree(&program32(code), 0x40_1000);
        assert!(text.contains(expected), "{text}");
        assert_eq!(text.matches("(uint32_t)").count(), 1, "{text}");
    }
}

/// A sign-extended byte equals a small constant at 32 bits exactly where it
/// does at 64, so the text casts neither.
#[test]
fn a_signed_byte_against_a_small_constant_takes_no_cast() {
    let code = [
        0x0f, 0xbe, 0x44, 0x24, 0x04, // ASM: movsx eax,byte [esp+4]
        0x83, 0xf8, 0x30, // ASM: cmp eax,48
        0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0xc3, // ASM: sete al; movzx eax,al; ret
    ];
    let text = runs_agree(&program32(&code), 0x40_1000);
    assert!(text.contains("(int8_t)(uint8_t)a1 == 48"), "{text}");
    assert!(!text.contains("(uint32_t)"), "{text}");
}

/// A 32-bit sum of a sign-extended byte is tested for zero without the carry
/// C keeps in 64 bits.
#[test]
fn a_32_bit_sum_of_a_signed_byte_is_tested_for_zero_at_32_bits() {
    let code = [
        0x0f, 0xbe, 0x44, 0x24, 0x04, // ASM: movsx eax,byte [esp+4]
        0x03, 0x44, 0x24, 0x08, // ASM: add eax,[esp+8]
        0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0xc3, // ASM: sete al; movzx eax,al; ret
    ];
    let text = runs_agree(&program32(&code), 0x40_1000);
    assert!(text.contains("(uint32_t)("), "{text}");
}

/// The zeros of a zero-extended byte are counted in 32 bits on a 32-bit
/// machine, where the helper C picks for a `uint8_t` counts 8.
#[test]
fn a_byte_argument_counts_its_zeros_in_32_bits() {
    let code = [
        0x0f, 0xb6, 0x4c, 0x24, 0x04, // ASM: movzx ecx,byte [esp+4]
        0xf3, 0x0f, 0xbc, 0xc1, 0xc3, // ASM: tzcnt eax,ecx; ret
    ];
    let text = runs_agree(&program32(&code), 0x40_1000);
    assert!(text.contains("tzcnt((uint32_t)a1)"), "{text}");
}

/// So are those of a loaded byte or dword the machine extended: a zero one has
/// as many as the register.
///
/// A `bsr` leaves its result undefined for zero, so the count made of one is
/// run on a loaded 1 alone.
#[test]
fn a_loaded_value_counts_its_zeros_at_the_width_of_the_register() {
    let in_32 = [
        0x8b, 0x4c, 0x24, 0x04, // ASM: mov ecx,[esp+4]
        0x0f, 0xb6, 0x01, // ASM: movzx eax,byte [ecx]
        0xf3, 0x0f, 0xbc, 0xc0, 0xc3, // ASM: tzcnt eax,eax; ret
    ];
    let text = runs_agree(&program32(&in_32), 0x40_1000);
    assert!(text.contains("tzcnt((uint32_t)*(uint8_t*)"), "{text}");
    let in_64 = [
        0x8b, 0x01, // ASM: mov eax,[rcx]
        0xf3, 0x48, 0x0f, 0xbc, 0xc0, 0xc3, // ASM: tzcnt rax,rax; ret
    ];
    let text = runs_agree(&program64(&in_64), 0x1_4000_1000);
    assert!(text.contains("tzcnt((uint64_t)*(uint32_t*)"), "{text}");
    let on_arm64 = [
        0x3940_0000, // ASM: ldrb w0,[x0]
        0xdac0_1000, // ASM: clz x0,x0
        0xd65f_03c0, // ASM: ret
    ];
    let text = overlaps::lifted_words(Arch::Arm64, &on_arm64);
    assert!(text.contains("lzcnt((uint64_t)*(uint8_t*)"), "{text}");
    let scan_in_64 = [
        0x8b, 0x01, // ASM: mov eax,[rcx]
        0x48, 0x0f, 0xbd, 0xc0, // ASM: bsr rax,rax
        0x48, 0x83, 0xf0, 0x3f, 0xc3, // ASM: xor rax,63; ret
    ];
    let scan_in_32 = [
        0x8b, 0x4c, 0x24, 0x04, // ASM: mov ecx,[esp+4]
        0x0f, 0xb6, 0x01, // ASM: movzx eax,byte [ecx]
        0x0f, 0xbd, 0xc0, 0x83, 0xf0, 0x1f, 0xc3, // ASM: bsr eax,eax; xor eax,31; ret
    ];
    for (p, entry, count, of_one) in [
        (
            program64(&scan_in_64),
            0x1_4000_1000,
            "lzcnt((uint64_t)*(uint32_t*)",
            "0x3f",
        ),
        (
            program32(&scan_in_32),
            0x40_1000,
            "lzcnt((uint32_t)*(uint8_t*)",
            "0x1f",
        ),
    ] {
        let text = decompiled(&p, entry);
        assert!(text.contains(count), "{text}");
        let (a, o) = (Analysis::compute(&p), Overlay::default());
        let out = run_tsv(&p, &a, &o, &format!("{entry:#x}/hex:01000000")).expect("runs");
        assert!(out.contains(&format!("\t{of_one}\treturned\t")), "{out}");
        assert!(out.contains("\tagrees\n"), "{out}");
    }
}
