//! The width C computes an operation in against the machine's: a value the
//! text reads in 64 bits is computed in 64, and one read in 32 takes no cast.

use super::*;
use crate::a32::thumb::agreed_in;
use crate::a32_image::Code;
use crate::decompiled::runs_agree_under;
use borer_engine::analysis::protos::{Proto, Var, VarKey};
use borer_engine::analysis::render::run_tsv;
use borer_engine::analysis::utypes::{build_enum, build_struct, parse_type};
use borer_engine::program::{Arch, BinaryFormat, Program, Section};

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

/// A shift in an address is computed in 64 bits where its count may pass the
/// type C gives its left operand, which holds no such shift.
#[test]
fn a_shift_past_an_int_in_an_address_is_computed_in_64_bits() {
    let cases: [(&[u8], &str); 2] = [
        (
            &[
                0xb8, 0x01, 0x00, 0x00, 0x00, // ASM: mov eax,1
                0x49, 0x89, 0xc8, 0x89, 0xd1, // ASM: mov r8,rcx; mov ecx,edx
                0x48, 0xd3, 0xe0, // ASM: shl rax,cl
                0x41, 0x0f, 0xb6, 0x04, 0x00, 0xc3, // ASM: movzx eax,byte [r8+rax]; ret
            ],
            "(uint64_t)1 << ",
        ),
        (
            &[
                0x0f, 0xb7, 0x02, 0x49, 0x89, 0xc9, // ASM: movzx eax,word [rdx]; mov r9,rcx
                0x44, 0x89, 0xc1, 0x48, 0xd3, 0xe0, // ASM: mov ecx,r8d; shl rax,cl
                0x41, 0x8b, 0x04, 0x01, 0xc3, // ASM: mov eax,[r9+rax]; ret
            ],
            "(uint64_t)*(uint16_t*)a2 << ",
        ),
    ];
    for (code, expected) in cases {
        let text = runs_agree(&program64(code), 0x1_4000_1000);
        assert!(text.contains(expected), "{expected}\n{text}");
    }
}

/// A shift in an address whose count stays below 32 takes no cast.
#[test]
fn a_short_shift_in_an_address_takes_no_cast() {
    let code = [
        0xb8, 0x01, 0x00, 0x00, 0x00, // ASM: mov eax,1
        0x49, 0x89, 0xc8, 0x89, 0xd1, // ASM: mov r8,rcx; mov ecx,edx
        0x83, 0xe1, 0x07, 0x48, 0xd3, 0xe0, // ASM: and ecx,7; shl rax,cl
        0x41, 0x0f, 0xb6, 0x04, 0x00, 0xc3, // ASM: movzx eax,byte [r8+rax]; ret
    ];
    let text = runs_agree(&program64(&code), 0x1_4000_1000);
    assert!(text.contains("1 << ("), "{text}");
    assert!(!text.contains("(uint64_t)1"), "{text}");
}

/// A product or a shift in an address is computed in 64 bits where its result
/// may pass the type C gives its operands.
///
/// `*(uint32_t*)a2 * 8` wraps at 32 bits, and `1 << 31` is no `int`.
#[test]
fn a_term_of_an_address_past_its_type_is_computed_in_64_bits() {
    let cases: [(&[u8], &str); 4] = [
        (
            &[
                0x8b, 0x02, // ASM: mov eax,[rdx]
                0x0f, 0xb6, 0x04, 0xc1, 0xc3, // ASM: movzx eax,byte [rcx+rax*8]; ret
            ],
            "(uint64_t)*(uint32_t*)a2 * ",
        ),
        (
            &[
                0x8b, 0x02, 0x48, 0x6b, 0xc0, 0x18, // ASM: mov eax,[rdx]; imul rax,rax,0x18
                0x0f, 0xb6, 0x04, 0x01, 0xc3, // ASM: movzx eax,byte [rcx+rax]; ret
            ],
            "(uint64_t)*(uint32_t*)a2 * ",
        ),
        (
            &[
                0x0f, 0xb7, 0x02, // ASM: movzx eax,word [rdx]
                0x48, 0xc1, 0xe0, 0x10, // ASM: shl rax,0x10
                0x0f, 0xb6, 0x04, 0x01, 0xc3, // ASM: movzx eax,byte [rcx+rax]; ret
            ],
            "(uint64_t)*(uint16_t*)a2 ",
        ),
        (
            &[
                0xb8, 0x01, 0x00, 0x00, 0x00, // ASM: mov eax,1
                0x49, 0x89, 0xc8, 0x89, 0xd1, // ASM: mov r8,rcx; mov ecx,edx
                0x83, 0xe1, 0x1f, 0x48, 0xd3, 0xe0, // ASM: and ecx,0x1f; shl rax,cl
                0x41, 0x0f, 0xb6, 0x04, 0x00, 0xc3, // ASM: movzx eax,byte [r8+rax]; ret
            ],
            "(uint64_t)1 << (",
        ),
    ];
    for (code, expected) in cases {
        let text = runs_agree(&program64(code), 0x1_4000_1000);
        assert!(text.contains(expected), "{expected}\n{text}");
    }
}

/// A term of an address that cannot pass its type takes no cast: a scaled byte
/// or word, one a mask or a shift leaves few bits, one extended with its sign,
/// and an index.
#[test]
fn a_term_of_an_address_its_type_holds_takes_no_cast() {
    let cases: [&[u8]; 7] = [
        &[
            0x0f, 0xb6, 0x02, // ASM: movzx eax,byte [rdx]
            0x0f, 0xb6, 0x04, 0xc1, 0xc3, // ASM: movzx eax,byte [rcx+rax*8]; ret
        ],
        &[
            0x8b, 0x02, // ASM: mov eax,[rdx]
            0x25, 0xff, 0xff, 0xff, 0x1f, // ASM: and eax,0x1fffffff
            0x0f, 0xb6, 0x04, 0xc1, 0xc3, // ASM: movzx eax,byte [rcx+rax*8]; ret
        ],
        &[
            0x0f, 0xb7, 0x02, // ASM: movzx eax,word [rdx]
            0x0f, 0xb6, 0x04, 0xc1, 0xc3, // ASM: movzx eax,byte [rcx+rax*8]; ret
        ],
        &[
            0x8b, 0x02, 0x83, 0xe0, 0x0f, // ASM: mov eax,[rdx]; and eax,0xf
            0x0f, 0xb6, 0x04, 0xc1, 0xc3, // ASM: movzx eax,byte [rcx+rax*8]; ret
        ],
        &[
            0x8b, 0x02, 0xc1, 0xe8, 0x1d, // ASM: mov eax,[rdx]; shr eax,0x1d
            0x0f, 0xb6, 0x04, 0xc1, 0xc3, // ASM: movzx eax,byte [rcx+rax*8]; ret
        ],
        &[
            0x48, 0x63, 0x02, // ASM: movsxd rax,[rdx]
            0x0f, 0xb6, 0x04, 0xc1, 0xc3, // ASM: movzx eax,byte [rcx+rax*8]; ret
        ],
        &[
            0x8b, 0x02, 0x8b, 0x04, 0x81, 0xc3, // ASM: mov eax,[rdx]; mov eax,[rcx+rax*4]; ret
        ],
    ];
    for code in cases {
        let text = runs_agree(&program64(code), 0x1_4000_1000);
        assert!(!text.contains("(uint64_t)"), "{text}");
    }
}

/// On a 32-bit machine a word shifted into bit 31 of an address is shifted as an
/// `unsigned int`: C leaves the shift of an `int` there undefined.
#[test]
fn a_shift_into_the_sign_of_a_32_bit_address_is_unsigned() {
    let code = [
        0x8b, 0x44, 0x24, 0x04, 0x0f, 0xb7,
        0x00, // ASM: mov eax,[esp+4]; movzx eax,word [eax]
        0xc1, 0xe0, 0x10, // ASM: shl eax,0x10
        0x8b, 0x4c, 0x24, 0x08, // ASM: mov ecx,[esp+8]
        0x0f, 0xb6, 0x04, 0x01, 0xc3, // ASM: movzx eax,byte [ecx+eax]; ret
    ];
    let text = decompiled(&program32(&code), 0x40_1000);
    let shifted =
        ["<< 16", "<< 0x10", "* 0x10000"].map(|by| format!("(uint32_t)*(uint16_t*)a1 {by}"));
    assert!(shifted.iter().any(|s| text.contains(s)), "{text}");
}

/// An address whose sum starts with narrow terms is added in 64 bits: a load
/// and a constant, two loads, and a load with a sign.
///
/// `*(uint32_t*)a2 + 1` wraps at 32 bits.
#[test]
fn a_sum_of_narrow_terms_as_an_address_is_computed_in_64_bits() {
    let cases: [(&[u8], &str); 4] = [
        (
            &[
                0x8b, 0x02, // ASM: mov eax,[rdx]
                0x0f, 0xb6, 0x40, 0x01, 0xc3, // ASM: movzx eax,byte [rax+1]; ret
            ],
            "(uint64_t)*(uint32_t*)a2 + 1)",
        ),
        (
            &[
                0x8b, 0x02, // ASM: mov eax,[rdx]
                0x0f, 0xb6, 0x40, 0xff, 0xc3, // ASM: movzx eax,byte [rax-1]; ret
            ],
            "(uint64_t)*(uint32_t*)a2 - 1)",
        ),
        (
            &[
                0x8b, 0x01, 0x8b, 0x12, // ASM: mov eax,[rcx]; mov edx,[rdx]
                0x0f, 0xb6, 0x04, 0x10, 0xc3, // ASM: movzx eax,byte [rax+rdx]; ret
            ],
            "(uint64_t)*(uint32_t*)a1 + *(uint32_t*)a2)",
        ),
        (
            &[
                0x48, 0x63, 0x02, // ASM: movsxd rax,[rdx]
                0x0f, 0xb6, 0x40, 0x01, 0xc3, // ASM: movzx eax,byte [rax+1]; ret
            ],
            "(int64_t)*(int32_t*)a2 + 1)",
        ),
    ];
    for (code, expected) in cases {
        let text = decompiled(&program64(code), 0x1_4000_1000);
        assert!(text.contains(expected), "{expected}\n{text}");
    }
}

/// Two loads added before the 64-bit name in an address do not wrap, however
/// the terms are grouped.
#[test]
fn a_sum_of_loads_before_a_name_in_an_address_agrees_with_the_machine() {
    let code = [
        0x8b, 0x02, 0x45, 0x8b, 0x00, // ASM: mov eax,[rdx]; mov r8d,[r8]
        0x4d, 0x8d, 0x04, 0x08, // ASM: lea r8,[r8+rcx]
        0x42, 0x0f, 0xb6, 0x04, 0x00, 0xc3, // ASM: movzx eax,byte [rax+r8]; ret
    ];
    let text = runs_agree(&program64(&code), 0x1_4000_1000);
    assert!(text.contains("(uint64_t)*(uint32_t*)a2 + "), "{text}");
}

/// The name of an address is a pointer however low the address lies, so a load
/// indexes a table of a position-independent file without a cast.
#[test]
fn a_load_beside_the_name_of_a_low_address_takes_no_cast() {
    let mut bytes = vec![0xff; 0x2000];
    let code = [
        0x48, 0x63, 0x07, // ASM: movsxd rax,[rdi]
        0x48, 0x8d, 0x0d, 0x36, 0x30, 0x00, 0x00, // ASM: lea rcx,[rip+0x3036]
        0x0f, 0xb6, 0x04, 0x08, 0xc3, // ASM: movzx eax,byte [rax+rcx]; ret
    ];
    bytes[..code.len()].copy_from_slice(&code);
    let sections = vec![
        Section::mapped(".text", 0x1000, 0, 0x1000, false, true),
        Section::mapped(".data", 0x4000, 0x1000, 0x1000, true, false),
    ];
    let mut p = Program::raw(bytes, Arch::X86_64, 0, Some(0x1000), sections);
    p.format = BinaryFormat::Elf;
    let text = decompiled(&p, 0x1000);
    assert!(
        text.contains("*(int32_t*)a1 + (uintptr_t)&g64_4040"),
        "{text}"
    );
    assert!(!text.contains("(int64_t)"), "{text}");
}

/// A Windows constant's name is the 32-bit number it stands for, which leaves
/// the sum before it to wrap.
#[test]
fn a_load_beside_a_status_code_in_an_address_is_widened() {
    let code = [
        0x8b, 0x02, // ASM: mov eax,[rdx]
        0xb9, 0x05, 0x00, 0x00, 0xc0, // ASM: mov ecx,0xc0000005
        0x0f, 0xb6, 0x04, 0x08, 0xc3, // ASM: movzx eax,byte [rax+rcx]; ret
    ];
    let text = decompiled(&program64(&code), 0x1_4000_1000);
    assert!(text.contains("(uint64_t)*(uint32_t*)a2 + "), "{text}");
}

/// An address in the top 2 GB, as a kernel image has them, prints as a number
/// subtracted, so the load before it is widened though the address has a name.
#[test]
fn a_load_beside_an_address_in_the_top_2_gb_is_widened() {
    let base = 0xffff_ffff_8000_0000;
    let mut bytes = vec![0xff; 0x2000];
    let code = [
        0x8b, 0x07, // ASM: mov eax,[rdi]
        0x0f, 0xb6, 0x80, 0x00, 0x00, 0x00, 0x81, // ASM: movzx eax,byte [rax-0x7f000000]
        0xc3, // ASM: ret
    ];
    bytes[..code.len()].copy_from_slice(&code);
    let sections = vec![
        Section::mapped(".text", base + 0x1000, 0, 0x1000, false, true),
        Section::mapped(".data", base + 0x0100_0000, 0x1000, 0x1000, true, false),
    ];
    let mut p = Program::raw(bytes, Arch::X86_64, base, Some(base + 0x1000), sections);
    p.format = BinaryFormat::Elf;
    let text = decompiled(&p, base + 0x1000);
    assert!(
        text.contains("(uint64_t)*(uint32_t*)a1 - 2130706432"),
        "{text}"
    );
}

/// A sum in an address takes no cast after a 64-bit name, nor where its terms
/// are too narrow to pass an `int`.
#[test]
fn a_sum_in_an_address_that_cannot_wrap_takes_no_cast() {
    let cases: [&[u8]; 3] = [
        &[
            0x8b, 0x02, 0x45, 0x8b, 0x00, // ASM: mov eax,[rdx]; mov r8d,[r8]
            0x48, 0x8d, 0x04, 0x01, // ASM: lea rax,[rcx+rax]
            0x42, 0x0f, 0xb6, 0x04, 0x00, 0xc3, // ASM: movzx eax,byte [rax+r8]; ret
        ],
        &[
            0x48, 0x63, 0x02, // ASM: movsxd rax,[rdx]
            0x0f, 0xb6, 0x44, 0x01, 0x01, 0xc3, // ASM: movzx eax,byte [rcx+rax+1]; ret
        ],
        &[
            0x0f, 0xb6, 0x02, // ASM: movzx eax,byte [rdx]
            0x0f, 0xb6, 0x40, 0x01, 0xc3, // ASM: movzx eax,byte [rax+1]; ret
        ],
    ];
    for code in cases {
        let text = decompiled(&program64(code), 0x1_4000_1000);
        assert!(!text.contains("int64_t)*"), "{text}");
    }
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

/// A complemented dword parameter keeps its mask in a longer sum, and takes no
/// cast, since the other operand has 64 bits.
#[test]
fn a_complemented_dword_keeps_its_mask_in_a_64_bit_sum() {
    let code = [
        0x89, 0xc8, 0xf7, 0xd0, // ASM: mov eax,ecx; not eax
        0x48, 0x01, 0xd0, 0xc3, // ASM: add rax,rdx; ret
    ];
    let text = runs_agree(&program64(&code), 0x1_4000_1000);
    assert!(text.contains("return (~a1 & 0xffffffff) + a2;"), "{text}");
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

/// A quotient of a dword argument beside another one is summed in 64 bits.
#[test]
fn a_dword_quotient_beside_a_dword_is_summed_in_64_bits() {
    let code = [
        0x44, 0x8b, 0xc2, // ASM: mov r8d,edx
        0x8b, 0xc1, 0x33, 0xd2, // ASM: mov eax,ecx; xor edx,edx
        0x41, 0xb9, 0x0a, 0x00, 0x00, 0x00, // ASM: mov r9d,10
        0x41, 0xf7, 0xf1, // ASM: div r9d
        0x49, 0x8d, 0x04, 0x00, 0xc3, // ASM: lea rax,[r8+rax]; ret
    ];
    let text = runs_agree(&program64(&code), 0x1_4000_1000);
    assert!(text.contains("(uint64_t)a2 + a1 / 10"), "{text}");
}

/// A dword sum beside `-1` in a `?:` is 64 bits wide, so the `-1` is all ones
/// there and not in 32 bits alone.
#[test]
fn a_dword_sum_beside_a_negative_arm_is_widened() {
    let code = [
        0x8b, 0x01, 0x89, 0x02, // ASM: mov eax,[rcx]; mov [rdx],eax
        0xff, 0xc0, // ASM: inc eax
        0x48, 0x83, 0xc9, 0xff, // ASM: or rcx,-1
        0x45, 0x85, 0xc0, // ASM: test r8d,r8d
        0x48, 0x0f, 0x44, 0xc1, 0xc3, // ASM: cmove rax,rcx; ret
    ];
    let text = runs_agree(&program64(&code), 0x1_4000_1000);
    assert!(text.contains("(uint64_t)(var1 + 1)"), "{text}");
}

/// A dword sum is no equal of a sign-extended `-1`, which an `unsigned int`
/// compare of the two would call one.
#[test]
fn a_dword_sum_equals_a_signed_dword_in_64_bits() {
    let code = [
        0x8b, 0x01, 0x89, 0x02, // ASM: mov eax,[rcx]; mov [rdx],eax
        0xff, 0xc0, // ASM: inc eax
        0x49, 0x63, 0xc8, // ASM: movsxd rcx,r8d
        0x48, 0x39, 0xc8, // ASM: cmp rax,rcx
        0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0xc3, // ASM: sete al; movzx eax,al; ret
    ];
    let text = runs_agree(&program64(&code), 0x1_4000_1000);
    assert!(text.contains("(var1 + 1) == (int64_t)a3"), "{text}");
}

/// A byte argument is below a negative constant to an unsigned compare, where
/// two `int`s would compare signed.
#[test]
fn a_byte_argument_against_a_negative_constant_compares_unsigned() {
    let code = [
        0x0f, 0xb6, 0xc1, // ASM: movzx eax,cl
        0x48, 0x83, 0xf8, 0xfb, // ASM: cmp rax,-5
        0x0f, 0x92, 0xc0, 0x0f, 0xb6, 0xc0, 0xc3, // ASM: setb al; movzx eax,al; ret
    ];
    let text = runs_agree(&program64(&code), 0x1_4000_1000);
    assert!(text.contains("(uint64_t)a1 < -5"), "{text}");
}

/// The digit test `c - '0' <= 9` of a byte argument wraps at 32 bits, where C
/// takes a difference below zero for a small one.
#[test]
fn a_digit_test_of_a_byte_argument_wraps_at_32_bits() {
    let code = [
        0x0f, 0xb6, 0x44, 0x24, 0x04, // ASM: movzx eax,byte [esp+4]
        0x83, 0xe8, 0x30, // ASM: sub eax,48
        0x83, 0xf8, 0x09, // ASM: cmp eax,9
        0x0f, 0x96, 0xc0, 0x0f, 0xb6, 0xc0, 0xc3, // ASM: setbe al; movzx eax,al; ret
    ];
    runs_agree(&program32(&code), 0x40_1000);
    let text = agreed_in(Code::Arm(&[
        0xe6ef_0070, // ASM: uxtb r0,r0
        0xe240_0030, // ASM: sub r0,r0,#48
        0xe350_0009, // ASM: cmp r0,#9
        0x83a0_0000, // ASM: movhi r0,#0
        0x93a0_0001, // ASM: movls r0,#1
        0xe12f_ff1e, // ASM: bx lr
    ]));
    assert!(text.contains("(uint32_t)a1 - 48 <= 9"), "{text}");
}

/// A dword parameter's sum doubles in 64 bits, as a local's does.
#[test]
fn a_dword_parameter_sum_doubles_in_64_bits() {
    let code = [
        0x8d, 0x41, 0x01, // ASM: lea eax,[rcx+1]
        0x48, 0x01, 0xc0, 0xc3, // ASM: add rax,rax; ret
    ];
    let text = runs_agree(&program64(&code), 0x1_4000_1000);
    assert!(text.contains("(uint64_t)(a1 + 1) * 2"), "{text}");
}

/// A sign-extended dword doubles in 64 bits even where the result takes 32:
/// `a1 * 2` of an `int32_t` is undefined in C from 0x40000000.
#[test]
fn a_sign_extended_dword_doubles_in_64_bits_for_a_dword_result() {
    let code = [
        0x48, 0x63, 0xc1, // ASM: movsxd rax,ecx
        0x8d, 0x04, 0x00, 0xc3, // ASM: lea eax,[rax+rax]; ret
    ];
    let text = runs_agree(&program64(&code), 0x1_4000_1000);
    assert!(text.contains("return (int64_t)a1 * 2;"), "{text}");
}

/// A sign-extended dword beside a narrow parameter or a second one is summed
/// in 64 bits: with both casts gone the sum of two `int` is undefined in C
/// from 0x7fffffff.
#[test]
fn a_sign_extended_dword_beside_a_narrow_operand_keeps_its_cast() {
    for (code, want) in [
        (
            [
                0x48, 0x63, 0xc1, // ASM: movsxd rax,ecx
                0x0f, 0xb6, 0xd2, // ASM: movzx edx,dl
                0x8d, 0x04, 0x10, 0xc3, // ASM: lea eax,[rax+rdx]; ret
            ]
            .as_slice(),
            "return (int64_t)a1 + a2;",
        ),
        (
            &[
                0x48, 0x63, 0xc1, // ASM: movsxd rax,ecx
                0x0f, 0xb7, 0xd2, // ASM: movzx edx,dx
                0x8d, 0x04, 0x10, 0xc3, // ASM: lea eax,[rax+rdx]; ret
            ],
            "return (int64_t)a1 + a2;",
        ),
        (
            &[
                0x48, 0x63, 0xc1, // ASM: movsxd rax,ecx
                0x0f, 0xb6, 0xd2, // ASM: movzx edx,dl
                0x29, 0xd0, 0xc3, // ASM: sub eax,edx; ret
            ],
            "return (int64_t)a1 - a2;",
        ),
        (
            &[
                0x48, 0x63, 0xc1, // ASM: movsxd rax,ecx
                0x48, 0x63, 0xd2, // ASM: movsxd rdx,edx
                0x8d, 0x04, 0x10, 0xc3, // ASM: lea eax,[rax+rdx]; ret
            ],
            "return a1 + (int64_t)a2;",
        ),
        (
            &[
                0x48, 0x63, 0xc1, // ASM: movsxd rax,ecx
                0x0f, 0xb6, 0xd2, // ASM: movzx edx,dl
                0x83, 0xea, 0x05, // ASM: sub edx,5
                0x0f, 0xaf, 0xc2, 0xc3, // ASM: imul eax,edx; ret
            ],
            "return (int64_t)a1 * (a2 - 5);",
        ),
        (
            &[
                0x48, 0x63, 0xc1, // ASM: movsxd rax,ecx
                0x0f, 0xb6, 0xd2, // ASM: movzx edx,dl
                0x45, 0x0f, 0xb6, 0xc0, // ASM: movzx r8d,r8b
                0x44, 0x29, 0xc2, // ASM: sub edx,r8d
                0x01, 0xc2, 0x89, 0xd0, 0xc3, // ASM: add edx,eax; mov eax,edx; ret
            ],
            "return a2 - a3 + (int64_t)a1;",
        ),
        (
            &[
                0x4c, 0x63, 0xca, // ASM: movsxd r9,edx
                0x89, 0xc8, 0x99, // ASM: mov eax,ecx; cdq
                0x41, 0xf7, 0xf8, // ASM: idiv r8d
                0x41, 0x0f, 0xaf, 0xc1, 0xc3, // ASM: imul eax,r9d; ret
            ],
            "return a1 / a3 * (int64_t)a2;",
        ),
    ] {
        let text = runs_agree(&program64(code), 0x1_4000_1000);
        assert!(text.contains(want), "{text}");
    }
}

/// A dword read both zero-extended and sign-extended is an `int32_t`, whose
/// mask C computes in `unsigned int`, so the doubled one is cast to 64 bits.
#[test]
fn a_signed_dword_under_its_mask_doubles_in_64_bits() {
    let code = [
        0x8b, 0xc1, 0x48, 0x01, 0xc0, // ASM: mov eax,ecx; add rax,rax
        0x48, 0x63, 0xc9, // ASM: movsxd rcx,ecx
        0x48, 0x01, 0xc8, 0xc3, // ASM: add rax,rcx; ret
    ];
    let text = runs_agree(&program64(&code), 0x1_4000_1000);
    assert!(text.contains("(int64_t)a1 & 0xffffffff"), "{text}");
}

/// A helper picked by its argument's type counts in 64 bits where the machine
/// did: a zero-extended dword of zero has 64 trailing zeros, and its bytes
/// swap to the top of the word.
#[test]
fn a_helper_chosen_by_type_keeps_its_dword_argument_wide() {
    let cases: [(&[u8], &str); 2] = [
        (
            &[
                0x8b, 0xc1, // ASM: mov eax,ecx
                0xf3, 0x48, 0x0f, 0xbc, 0xc0, 0xc3, // ASM: tzcnt rax,rax; ret
            ],
            "tzcnt((uint64_t)a1)",
        ),
        (
            &[
                0x8b, 0xc1, 0x48, 0x83, 0xc8, 0x0f, // ASM: mov eax,ecx; or rax,15
                0x48, 0x0f, 0xc8, 0xc3, // ASM: bswap rax; ret
            ],
            "bswap((uint64_t)a1",
        ),
    ];
    for (code, expected) in cases {
        let text = runs_agree(&program64(code), 0x1_4000_1000);
        assert!(text.contains(expected), "{expected}\n{text}");
    }
}

/// The complement of a dword counts its zeros in 64 bits as the machine does,
/// where the helper C picks for an `unsigned int` counts 32.
#[test]
fn a_complemented_dword_counts_its_zeros_in_64_bits() {
    for (code, expected) in [
        (
            [0xf7, 0xd1, 0xf3, 0x48, 0x0f, 0xbc, 0xc1, 0xc3], // ASM: not ecx; tzcnt rax,rcx; ret
            "tzcnt((uint64_t)~a1)",
        ),
        (
            [0xf7, 0xd1, 0xf3, 0x48, 0x0f, 0xbd, 0xc1, 0xc3], // ASM: not ecx; lzcnt rax,rcx; ret
            "lzcnt((uint64_t)~a1)",
        ),
    ] {
        let text = runs_agree(&program64(&code), 0x1_4000_1000);
        assert!(text.contains(expected), "{text}");
    }
}

/// A parameter that a signed compare makes an `int32_t` is shifted in 64 bits
/// where the machine shifts seven bits of it there.
#[test]
fn a_masked_read_of_a_signed_dword_is_shifted_in_64_bits() {
    let code = [
        0x89, 0xc8, 0x83, 0xe0, 0x7f, // ASM: mov eax,ecx; and eax,7fh
        0x48, 0xc1, 0xe0, 0x28, // ASM: shl rax,28h
        0x83, 0xf9, 0x05, 0x7c, 0x03, // ASM: cmp ecx,5; jl +3
        0x48, 0xff, 0xc0, 0xc3, // ASM: inc rax; ret
    ];
    let text = runs_agree(&program64(&code), 0x1_4000_1000);
    assert!(text.contains("(uint64_t)a1 & 0x7f"), "{text}");
}

/// So is a dword that masks a loaded one: the `&` before it is an operator and
/// takes no address. Its stack home gives `a1` its declared type.
#[test]
fn a_dword_that_masks_a_load_is_shifted_in_64_bits() {
    let code = [
        0x89, 0x4c, 0x24, 0x08, 0x8b, 0x02, // ASM: mov [rsp+8],ecx; mov eax,[rdx]
        0x23, 0x44, 0x24, 0x08, // ASM: and eax,[rsp+8]
        0x48, 0xc1, 0xe0, 0x28, // ASM: shl rax,28h
        0x83, 0x7c, 0x24, 0x08, 0x05, 0x72, 0x03, // ASM: cmp dword [rsp+8],5; jb +3
        0x48, 0xff, 0xc0, 0xc3, // ASM: inc rax; ret
    ];
    let text = runs_agree(&program64(&code), 0x1_4000_1000);
    assert!(text.contains("uint32_t a1"), "{text}");
    assert!(text.contains("& (uint64_t)a1) << 40"), "{text}");
}

/// So is one of a dword its stack home gives a declared type, signed or not.
#[test]
fn a_masked_read_of_a_homed_dword_is_shifted_in_64_bits() {
    for (jump, ty) in [
        (0x7c, "int32_t a1"),  // ASM: jl +3
        (0x72, "uint32_t a1"), // ASM: jb +3
    ] {
        let code = [
            0x89, 0x4c, 0x24, 0x08, // ASM: mov [rsp+8],ecx
            0x8b, 0x44, 0x24, 0x08, // ASM: mov eax,[rsp+8]
            0x83, 0xe0, 0x7f, // ASM: and eax,7fh
            0x48, 0xc1, 0xe0, 0x28, // ASM: shl rax,28h
            0x83, 0x7c, 0x24, 0x08, 0x05, // ASM: cmp dword [rsp+8],5
            jump, 0x03, // ASM: jl or jb +3
            0x48, 0xff, 0xc0, 0xc3, // ASM: inc rax; ret
        ];
        let text = runs_agree(&program64(&code), 0x1_4000_1000);
        assert!(text.contains(ty), "{text}");
        assert!(text.contains("(uint64_t)a1 & 0x7f"), "{text}");
    }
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

/// A 64-bit scan taken from 31 is no leading-zero count of either width: 1
/// gives 31 where `lzcnt` of the `uint64_t` gives 63.
#[test]
fn a_64_bit_scan_against_31_stays_a_scan() {
    let by_xor: &[u8] = &[
        0x48, 0x0f, 0xbd, 0xc1, // ASM: bsr rax,rcx
        0x83, 0xf0, 0x1f, 0xc3, // ASM: xor eax,31; ret
    ];
    let by_sub: &[u8] = &[
        0x48, 0x0f, 0xbd, 0xc9, // ASM: bsr rcx,rcx
        0xb8, 0x1f, 0x00, 0x00, 0x00, // ASM: mov eax,31
        0x2b, 0xc1, 0xc3, // ASM: sub eax,ecx; ret
    ];
    for code in [by_xor, by_sub] {
        let text = runs_agree(&program64(code), 0x1_4000_1000);
        assert!(text.contains("bsr(a1)"), "{text}");
        assert!(!text.contains("lzcnt"), "{text}");
    }
}

/// A scan taken from the top bit of its own width is the leading-zero count.
///
/// The low bit is set first, since the scan of a zero is undefined.
#[test]
fn a_scan_against_its_own_width_counts_leading_zeros() {
    let whole: &[u8] = &[
        0x48, 0x83, 0xc9, 0x01, // ASM: or rcx,1
        0x48, 0x0f, 0xbd, 0xc1, // ASM: bsr rax,rcx
        0x48, 0x83, 0xf0, 0x3f, 0xc3, // ASM: xor rax,63; ret
    ];
    let whole_from_low: &[u8] = &[
        0x48, 0x83, 0xc9, 0x01, // ASM: or rcx,1
        0x48, 0x0f, 0xbd, 0xc1, // ASM: bsr rax,rcx
        0x83, 0xf0, 0x3f, 0xc3, // ASM: xor eax,63; ret
    ];
    let low: &[u8] = &[
        0x83, 0xc9, 0x01, // ASM: or ecx,1
        0x0f, 0xbd, 0xc1, // ASM: bsr eax,ecx
        0x83, 0xf0, 0x1f, 0xc3, // ASM: xor eax,31; ret
    ];
    let on_x86 = [
        0x8b, 0x4c, 0x24, 0x04, // ASM: mov ecx,[esp+4]
        0x83, 0xc9, 0x01, // ASM: or ecx,1
        0x0f, 0xbd, 0xc1, // ASM: bsr eax,ecx
        0x83, 0xf0, 0x1f, 0xc3, // ASM: xor eax,31; ret
    ];
    for (p, entry) in [
        (program64(whole), 0x1_4000_1000),
        (program64(whole_from_low), 0x1_4000_1000),
        (program64(low), 0x1_4000_1000),
        (program32(&on_x86), 0x40_1000),
    ] {
        let text = runs_agree(&p, entry);
        assert!(text.contains("lzcnt("), "{text}");
        assert!(!text.contains("bsr("), "{text}");
    }
}

/// The difference of two pointers is signed in C, so a dword an unsigned
/// compare takes beside it is cast to 64 bits.
#[test]
fn a_pointer_difference_is_compared_unsigned_with_a_dword() {
    for difference in [
        [0x48, 0x29, 0xca, 0x4c, 0x39, 0xc2], // ASM: sub rdx,rcx; cmp rdx,r8
        [0x48, 0x29, 0xd1, 0x4c, 0x39, 0xc1], // ASM: sub rcx,rdx; cmp rcx,r8
    ] {
        let mut code = vec![
            0x8a, 0x01, 0x88, 0x02, // ASM: mov al,[rcx]; mov [rdx],al
            0x45, 0x8b, 0xc0, // ASM: mov r8d,r8d
        ];
        code.extend(difference);
        code.extend([0x0f, 0x92, 0xc0, 0x0f, 0xb6, 0xc0, 0xc3]); // ASM: setb al; movzx eax,al; ret
        let text = runs_agree(&program64(&code), 0x1_4000_1000);
        assert!(text.contains("(uint64_t)a3"), "{text}");
    }
}

/// Returns the text of a function that takes an `Item` or a `Slot`: `kind`, an
/// enum, and `tag`, a `char`, may be signed, `hits` and `wide` are not.
///
/// # Arguments
///
/// * `p` - The image.
/// * `entry` - The function's entry.
/// * `proto` - Its stated prototype.
fn with_signed_fields(p: &Program, entry: u64, proto: &str) -> String {
    let mut o = Overlay::default();
    let kinds = [(0, "None".to_owned()), (7, "Last".to_owned())];
    let kinds = build_enum("Kind", 4, &kinds).unwrap();
    o.types.insert("Kind".to_owned(), kinds);
    let item = [
        (4, "kind", "Kind"),
        (8, "tag", "char"),
        (0x10, "hits", "u32"),
    ];
    let slot = [(8, "wide", "u64")];
    for (name, fields) in [("Item", &item[..]), ("Slot", &slot[..])] {
        let fields: Vec<_> = fields
            .iter()
            .map(|&(off, name, ty)| (off, name.to_owned(), parse_type(ty).unwrap()))
            .collect();
        let built = build_struct(name, None, &fields, &o.types, 8).unwrap();
        o.types.insert(name.to_owned(), built);
    }
    let proto = Proto::parse(proto).expect("a prototype");
    o.prototypes.insert(entry, proto);
    decompile(p, &Analysis::compute(p), &o, entry).unwrap_or_default()
}

/// A field an unsigned load reads may be signed by its declaration, so the text
/// keeps the load's type where the line shows the sign, and only there.
#[test]
fn a_field_that_may_be_signed_is_read_unsigned_where_its_sign_shows() {
    let proto = "uint64_t f(Item *)";
    let cases: [(&[u8], &str); 4] = [
        (
            &[0x8b, 0x41, 0x04, 0xd1, 0xe8, 0xc3], // ASM: mov eax,[rcx+4]; shr eax,1; ret
            "(uint32_t)a1->kind >> 1",
        ),
        (
            &[0x0f, 0xb6, 0x41, 0x08, 0xd1, 0xe8, 0xc3], // ASM: movzx eax,byte [rcx+8]; shr eax,1; ret
            "(uint8_t)a1->tag",
        ),
        (
            &[0xc7, 0x41, 0x04, 0x05, 0, 0, 0, 0xc3], // ASM: mov dword [rcx+4],5; ret
            "a1->kind = 5;",
        ),
        (
            &[
                0x33, 0xc0, 0x83, 0x79, 0x04, 0x01, // ASM: xor eax,eax; cmp dword [rcx+4],1
                0x0f, 0x94, 0xc0, 0xc3, // ASM: sete al; ret
            ],
            "a1->kind == 1",
        ),
    ];
    for (code, want) in cases {
        let text = with_signed_fields(&program64(code), 0x1_4000_1000, proto);
        assert!(text.contains(want), "{want}: {text}");
    }
    let word = [
        0x8b, 0x44, 0x24, 0x04, // ASM: mov eax,[esp+4]
        0x8b, 0x40, 0x04, 0xd1, 0xe8, 0xc3, // ASM: mov eax,[eax+4]; shr eax,1; ret
    ];
    let p = program32(&word);
    let a = Analysis::compute(&p);
    let run = run_tsv(&p, &a, &Overlay::default(), "0x401000/hex:0000000000000080");
    let run = run.expect("runs");
    assert!(run.contains("\t0x40000000\treturned\t"), "{run}");
    let text = with_signed_fields(&p, 0x40_1000, proto);
    assert!(text.contains("(uint32_t)a1->kind >> 1"), "{text}");
}

/// A field a variable held is tested as the variable was, and one whose type is
/// the variable's needs no cast.
#[test]
fn a_field_moved_into_a_test_is_read_as_its_variable() {
    let mut tested = vec![
        0x48, 0x83, 0xec, 0x38, 0x85, 0xd2, // ASM: sub rsp,0x38; test edx,edx
        0x74, 0x13, 0x8b, 0x41, 0x04, // ASM: je 0x1b; mov eax,[rcx+4]
        0x89, 0x44, 0x24, 0x24, // ASM: mov [rsp+0x24],eax
        0x83, 0xf8, 0x05, 0x76, 0x07, // ASM: cmp eax,5; jbe 0x1b
        0xc7, 0x41, 0x10, 0x01, 0, 0, 0, // ASM: mov dword [rcx+0x10],1
        0x48, 0x8d, 0x4c, 0x24, 0x20, // ASM: lea rcx,[rsp+0x20]
        0xe8, 0x1b, 0, 0, 0, // ASM: call +0x40
        0x48, 0x83, 0xc4, 0x38, 0xc3, // ASM: add rsp,0x38; ret
    ];
    tested.resize(0x40, 0xcc);
    tested.extend([0x8b, 0x01, 0x03, 0x41, 0x04, 0xc3]); // ASM: mov eax,[rcx]; add eax,[rcx+4]; ret
    let mut ordered = tested.clone();
    ordered[18] = 0x7e; // ASM: jle 0x1b
    let mut counted = tested.clone();
    counted[10] = 0x10; // ASM: mov eax,[rcx+0x10]
    let mut equal = tested.clone();
    equal[18] = 0x75; // ASM: jne 0x1b
    let numbered = "uint32_t f(Item *, uint32_t)";
    let named = "uint32_t f(Item *item, uint32_t other)";
    for (proto, code, want) in [
        (
            numbered,
            &tested,
            "if (a2 != 0 && ((uint32_t)a1->kind) > 5) {",
        ),
        (
            numbered,
            &ordered,
            "if (a2 != 0 && ((int32_t)a1->kind) > 5) {",
        ),
        (numbered, &equal, "if (a2 != 0 && a1->kind == 5) {"),
        (numbered, &counted, "if (a2 != 0 && a1->hits > 5) {"),
        (named, &counted, "if (other != 0 && item->hits > 5) {"),
    ] {
        let text = with_signed_fields(&program64(code), 0x1_4000_1000, proto);
        assert!(text.contains(want), "{want}: {text}");
    }
}

/// What takes a field decides whether its sign shows.
///
/// A wider field, whichever pointer comes first, a call and a wider result keep
/// the load's type. A result as narrow does not.
#[test]
fn a_field_that_may_be_signed_is_widened_as_the_load_is() {
    let mut handed_on = vec![
        0x48, 0x83, 0xec, 0x28, // ASM: sub rsp,0x28
        0x0f, 0xb6, 0x49, 0x08, // ASM: movzx ecx,byte [rcx+8]
        0xe8, 0x33, 0, 0, 0, // ASM: call +0x40
        0x48, 0x83, 0xc4, 0x28, 0xc3, // ASM: add rsp,0x28; ret
    ];
    handed_on.resize(0x40, 0xcc);
    handed_on.extend([0x89, 0xc8, 0xc3]); // ASM: mov eax,ecx; ret
    let cases: [(&str, &[u8], &str); 5] = [
        (
            "void f(Item *)",
            &[
                0x0f, 0xb6, 0x41, 0x08, // ASM: movzx eax,byte [rcx+8]
                0x89, 0x41, 0x10, 0xc3, // ASM: mov [rcx+0x10],eax; ret
            ],
            "a1->hits = (uint8_t)a1->tag;",
        ),
        (
            "void f(Item *, Slot *)",
            &[
                0x8b, 0x41, 0x04, // ASM: mov eax,[rcx+4]
                0x48, 0x89, 0x42, 0x08, 0xc3, // ASM: mov [rdx+8],rax; ret
            ],
            "a2->wide = (uint32_t)a1->kind;",
        ),
        (
            "void f(Slot *, Item *)",
            &[
                0x8b, 0x42, 0x04, // ASM: mov eax,[rdx+4]
                0x48, 0x89, 0x41, 0x08, 0xc3, // ASM: mov [rcx+8],rax; ret
            ],
            "a1->wide = (uint32_t)a2->kind;",
        ),
        ("uint64_t f(Item *)", &handed_on, "((uint8_t)a1->tag)"),
        (
            "uint32_t f(Item *)",
            &[0x8b, 0x41, 0x04, 0xc3], // ASM: mov eax,[rcx+4]; ret
            "return a1->kind;",
        ),
    ];
    for (proto, code, want) in cases {
        let text = with_signed_fields(&program64(code), 0x1_4000_1000, proto);
        assert!(text.contains(want), "{want}: {text}");
    }
    let cases: [(&str, &[u8], &str); 2] = [
        (
            "uint32_t f(Item *, int)",
            &[
                0x8b, 0x44, 0x24, 0x04, // ASM: mov eax,[esp+4]
                0x8b, 0x40, 0x04, // ASM: mov eax,[eax+4]
                0x25, 0xff, 0, 0, 0, // ASM: and eax,0xff
                0x0b, 0x44, 0x24, 0x08, // ASM: or eax,[esp+8]
                0xd1, 0xe8, 0xc3, // ASM: shr eax,1; ret
            ],
            "(uint32_t)a1->kind & 0xff",
        ),
        (
            "uint64_t f(Item *)",
            &[
                0x8b, 0x44, 0x24, 0x04, // ASM: mov eax,[esp+4]
                0x8b, 0x40, 0x04, // ASM: mov eax,[eax+4]
                0x33, 0xd2, 0xc3, // ASM: xor edx,edx; ret
            ],
            "return (uint32_t)a1->kind;",
        ),
    ];
    for (proto, code, want) in cases {
        let text = with_signed_fields(&program32(code), 0x40_1000, proto);
        assert!(text.contains(want), "{want}: {text}");
    }
}

/// A parameter stated signed and as wide as the machine word is read unsigned
/// where the machine reads no sign and C would.
///
/// A sum, an equality and the sign the machine does read take no cast.
#[test]
fn a_parameter_stated_signed_is_read_unsigned_where_its_sign_shows() {
    let narrow: fn(&[u8]) -> Program = program32;
    let wide: fn(&[u8]) -> Program = program64;
    let cases: [(fn(&[u8]) -> Program, u64, &str, &[u8], &str); 9] = [
        (
            narrow,
            0x40_1000,
            "uint32_t f(int count, int other)",
            &[
                0x8b, 0x44, 0x24, 0x04, // ASM: mov eax,[esp+4]
                0x33, 0x44, 0x24, 0x08, // ASM: xor eax,[esp+8]
                0xc1, 0xe8, 0x03, 0xc3, // ASM: shr eax,3; ret
            ],
            "((uint32_t)count ^ other) >> 3",
        ),
        (
            narrow,
            0x40_1000,
            "uint32_t f(int count, int other)",
            &[
                0x31, 0xc0, 0x8b, 0x4c, 0x24, 0x04, // ASM: xor eax,eax; mov ecx,[esp+4]
                0x3b, 0x4c, 0x24, 0x08, // ASM: cmp ecx,[esp+8]
                0x0f, 0x92, 0xc0, 0xc3, // ASM: setb al; ret
            ],
            "(uint32_t)count < other",
        ),
        (
            narrow,
            0x40_1000,
            "uint32_t f(NTSTATUS count)",
            &[0x8b, 0x44, 0x24, 0x04, 0xc1, 0xe8, 0x03, 0xc3], // ASM: mov eax,[esp+4]; shr eax,3; ret
            "(uint32_t)count >> 3",
        ),
        (
            wide,
            0x1_4000_1000,
            "uint64_t f(int64_t count)",
            &[0x48, 0x89, 0xc8, 0x48, 0xc1, 0xe8, 0x03, 0xc3], // ASM: mov rax,rcx; shr rax,3; ret
            "(uint64_t)count >> 3",
        ),
        (
            wide,
            0x1_4000_1000,
            "uint64_t f(int64_t count, int64_t other)",
            &[0x31, 0xc0, 0x48, 0x39, 0xd1, 0x0f, 0x92, 0xc0, 0xc3], // ASM: xor eax,eax; cmp rcx,rdx; setb al; ret
            "(uint64_t)count < other",
        ),
        (
            wide,
            0x1_4000_1000,
            "uint64_t f(int64_t count, int64_t other, int64_t divisor)",
            &[0x48, 0x89, 0xc8, 0x31, 0xd2, 0x49, 0xf7, 0xf0, 0xc3], // ASM: mov rax,rcx; xor edx,edx; div r8; ret
            "(uint64_t)count / divisor",
        ),
        (
            wide,
            0x1_4000_1000,
            "uint64_t f(int64_t count)",
            &[0x48, 0x89, 0xc8, 0x48, 0xc1, 0xf8, 0x03, 0xc3], // ASM: mov rax,rcx; sar rax,3; ret
            "(int64_t)count >> 3",
        ),
        (
            wide,
            0x1_4000_1000,
            "uint64_t f(int64_t count)",
            &[0x48, 0x8d, 0x41, 0x01, 0xc3], // ASM: lea rax,[rcx+1]; ret
            "return count + 1;",
        ),
        (
            wide,
            0x1_4000_1000,
            "uint64_t f(int64_t count)",
            &[0x31, 0xc0, 0x48, 0x83, 0xf9, 0x05, 0x0f, 0x94, 0xc0, 0xc3], // ASM: xor eax,eax; cmp rcx,5; sete al; ret
            "return count == 5;",
        ),
    ];
    for (image, entry, proto, code, want) in cases {
        let mut o = Overlay::default();
        let proto = Proto::parse(proto).expect("a prototype");
        o.prototypes.insert(entry, proto);
        let text = runs_agree_under(&image(code), &o, entry);
        assert!(text.contains(want), "{want}: {text}");
    }
}

/// A stack slot stated signed is read unsigned where the machine reads no
/// sign, at every width.
///
/// A callee writes the slot, so the text reads it by its name. A shift in
/// place has the same callee hand the slot back.
#[test]
fn a_slot_stated_signed_is_read_unsigned_where_its_sign_shows() {
    let cases: [(&str, &[u8], &[u8], &str); 5] = [
        (
            "int count",
            &[0x8b, 0x44, 0x24, 0x20, 0xc1, 0xe8, 0x03], // ASM: mov eax,[rsp+0x20]; shr eax,3
            &[0x89, 0x11, 0xc3],                         // ASM: mov [rcx],edx; ret
            "(uint32_t)count >> 3",
        ),
        (
            "int64_t total",
            &[0x48, 0x8b, 0x44, 0x24, 0x20, 0x48, 0xc1, 0xe8, 0x03], // ASM: mov rax,[rsp+0x20]; shr rax,3
            &[0x48, 0x89, 0x11, 0xc3],                               // ASM: mov [rcx],rdx; ret
            "(uint64_t)total >> 3",
        ),
        (
            "char code",
            &[0x0f, 0xb6, 0x44, 0x24, 0x20, 0xc1, 0xe8, 0x03], // ASM: movzx eax,byte [rsp+0x20]; shr eax,3
            &[0x88, 0x11, 0xc3],                               // ASM: mov [rcx],dl; ret
            "(uint8_t)code >> 3",
        ),
        (
            "int count",
            &[
                0xc1, 0x6c, 0x24, 0x20, 0x03, // ASM: shr dword [rsp+0x20],3
                0x48, 0x8d, 0x4c, 0x24, 0x20, // ASM: lea rcx,[rsp+0x20]
                0xe8, 0x23, 0, 0, 0, // ASM: call +0x40
            ],
            &[0x8b, 0x01, 0xc7, 0x01, 0, 0, 0, 0x80, 0xc3], // ASM: mov eax,[rcx]; mov dword [rcx],0x80000000; ret
            "count = (uint32_t)count >> 3;",
        ),
        (
            "int64_t total",
            &[
                0x48, 0xc1, 0x6c, 0x24, 0x20, 0x03, // ASM: shr qword [rsp+0x20],3
                0x48, 0x8d, 0x4c, 0x24, 0x20, // ASM: lea rcx,[rsp+0x20]
                0xe8, 0x22, 0, 0, 0, // ASM: call +0x40
            ],
            &[0x48, 0x8b, 0x01, 0x48, 0xc7, 0x01, 0, 0, 0, 0x80, 0xc3], // ASM: mov rax,[rcx]; mov qword [rcx],-0x80000000; ret
            "total = (uint64_t)total >> 3;",
        ),
    ];
    for (stated, read, callee, want) in cases {
        let mut code = vec![
            0x48, 0x83, 0xec, 0x28, // ASM: sub rsp,0x28
            0x48, 0x8d, 0x4c, 0x24, 0x20, // ASM: lea rcx,[rsp+0x20]
            0xe8, 0x32, 0, 0, 0, // ASM: call +0x40
        ];
        code.extend(read);
        code.extend([0x48, 0x83, 0xc4, 0x28, 0xc3]); // ASM: add rsp,0x28; ret
        code.resize(0x40, 0xcc);
        code.extend(callee);
        let mut o = Overlay::default();
        let var = Var::parse(stated).expect("a declaration");
        let vars = o.vars.entry(0x1_4000_1000).or_default();
        vars.insert(VarKey::Slot(-8), var);
        let text = runs_agree_under(&program64(&code), &o, 0x1_4000_1000);
        assert!(text.contains(want), "{want}: {text}");
    }
}

/// The result of a callee stated to return a signed word is read unsigned
/// where the machine reads no sign, however the statement spells the type.
#[test]
fn a_result_stated_signed_is_read_unsigned_where_its_sign_shows() {
    let mut code = vec![
        0xe8, 0x0b, 0, 0, 0, // ASM: call +0x10
        0xc1, 0xe8, 0x04, 0xc3, // ASM: shr eax,4; ret
    ];
    code.resize(0x10, 0xcc);
    code.extend([0xb8, 0, 0, 0, 0x80, 0xc3]); // ASM: mov eax,0x80000000; ret
    for proto in ["int32_t g(void)", "int g(void)"] {
        let mut o = Overlay::default();
        let stated = Proto::parse(proto).expect("a prototype");
        o.prototypes.insert(0x40_1010, stated);
        let text = runs_agree_under(&program32(&code), &o, 0x40_1000);
        assert!(text.contains("(uint32_t)"), "{proto}: {text}");
    }
}
