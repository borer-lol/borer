//! A global a function reads and writes both as a float and as an integer.
//!
//! The text declares it once, at its first access. An access of the other type
//! goes through its address, since C would convert the number the name holds.

#![expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]

use borer_engine::program::Program;

use crate::decompiled::{decompiled, program64_with_data, runs_agree};

/// Builds a program of a function at `0x140001000` and 16 writable bytes at
/// `0x140002000`, the first eight of them the `double` 1.5.
///
/// # Arguments
///
/// * `code` - The function's code.
fn with_a_global(code: &[u8]) -> Program {
    let mut data = [0; 16];
    data[..8].copy_from_slice(&1.5f64.to_le_bytes());
    let mut p = program64_with_data(code, &data);
    p.sections[1].writable = true;
    p
}

/// Decompiles the function of [`with_a_global`].
///
/// # Arguments
///
/// * `code` - The function's code.
fn text_of(code: &[u8]) -> String {
    decompiled(&with_a_global(code), 0x1_4000_1000)
}

/// The bits of a `double` global and of a `float` one are read through the
/// address, never as the number.
#[test]
fn an_integer_read_of_a_float_global_is_its_bits() {
    let double = text_of(&[
        0xf2, 0x0f, 0x10, 0x05, 0xf8, 0x0f, 0x00, 0x00, // ASM: movsd xmm0,[0x140002000]
        0xf2, 0x0f, 0x58, 0xc0, // ASM: addsd xmm0,xmm0
        0xf2, 0x0f, 0x11, 0x01, // ASM: movsd [rcx],xmm0
        0x48, 0x8b, 0x05, 0xe9, 0x0f, 0x00, 0x00, // ASM: mov rax,[0x140002000]
        0x48, 0x89, 0x41, 0x08, // ASM: mov [rcx+8],rax
        0xc3, // ASM: ret
    ]);
    assert!(double.contains("double g64_140002000;"), "{double}");
    assert!(
        double.contains(" = *(uint64_t*)&g64_140002000;"),
        "{double}"
    );
    let single = text_of(&[
        0xf3, 0x0f, 0x10, 0x05, 0xf8, 0x0f, 0x00, 0x00, // ASM: movss xmm0,[0x140002000]
        0xf3, 0x0f, 0x58, 0xc0, // ASM: addss xmm0,xmm0
        0xf3, 0x0f, 0x11, 0x01, // ASM: movss [rcx],xmm0
        0x8b, 0x05, 0xea, 0x0f, 0x00, 0x00, // ASM: mov eax,[0x140002000]
        0x89, 0x41, 0x04, // ASM: mov [rcx+4],eax
        0xc3, // ASM: ret
    ]);
    assert!(single.contains("float g32_140002000;"), "{single}");
    assert!(
        single.contains(" = *(uint32_t*)&g32_140002000;"),
        "{single}"
    );
}

/// An integer stored to a global the function first reads as a `double` or a
/// `float` is stored as its bits.
#[test]
fn an_integer_stored_to_a_float_global_is_its_bits() {
    let double = text_of(&[
        0xf2, 0x0f, 0x10, 0x05, 0xf8, 0x0f, 0x00, 0x00, // ASM: movsd xmm0,[0x140002000]
        0xf2, 0x0f, 0x58, 0xc0, // ASM: addsd xmm0,xmm0
        0xf2, 0x0f, 0x11, 0x01, // ASM: movsd [rcx],xmm0
        0x48, 0x89, 0x15, 0xe9, 0x0f, 0x00, 0x00, // ASM: mov [0x140002000],rdx
        0xc3, // ASM: ret
    ]);
    assert!(double.contains("double g64_140002000;"), "{double}");
    assert!(
        double.contains("*(uint64_t*)&g64_140002000 = a2;"),
        "{double}"
    );
    let single = text_of(&[
        0xf3, 0x0f, 0x10, 0x05, 0xf8, 0x0f, 0x00, 0x00, // ASM: movss xmm0,[0x140002000]
        0xf3, 0x0f, 0x58, 0xc0, // ASM: addss xmm0,xmm0
        0xf3, 0x0f, 0x11, 0x01, // ASM: movss [rcx],xmm0
        0x89, 0x15, 0xea, 0x0f, 0x00, 0x00, // ASM: mov [0x140002000],edx
        0xc3, // ASM: ret
    ]);
    assert!(single.contains("float g32_140002000;"), "{single}");
    assert!(single.contains("*(uint32_t*)&g32_140002000 = "), "{single}");
}

/// A global first read as an integer stays declared one, and a float read of it
/// takes the `double` its bits are.
#[test]
fn a_float_read_of_an_integer_global_is_the_double_there() {
    let text = text_of(&[
        0x48, 0x8b, 0x05, 0xf9, 0x0f, 0x00, 0x00, // ASM: mov rax,[0x140002000]
        0x48, 0x89, 0x01, // ASM: mov [rcx],rax
        0xf2, 0x0f, 0x10, 0x05, 0xee, 0x0f, 0x00, 0x00, // ASM: movsd xmm0,[0x140002000]
        0xf2, 0x0f, 0x58, 0xc0, // ASM: addsd xmm0,xmm0
        0xf2, 0x0f, 0x11, 0x41, 0x08, // ASM: movsd [rcx+8],xmm0
        0xc3, // ASM: ret
    ]);
    assert!(text.contains("uint64_t g64_140002000;"), "{text}");
    assert!(text.contains("*(double*)&g64_140002000"), "{text}");
}

/// A 32-bit global whose zero extension is read as a `double` is not read eight
/// bytes wide through its address.
#[test]
fn a_narrower_global_read_as_a_double_is_zero_extended() {
    let text = text_of(&[
        0x8b, 0x05, 0xfa, 0x0f, 0x00, 0x00, // ASM: mov eax,[0x140002000]
        0x48, 0x89, 0x44, 0x24, 0x08, // ASM: mov [rsp+8],rax
        0xf2, 0x0f, 0x10, 0x44, 0x24, 0x08, // ASM: movsd xmm0,[rsp+8]
        0xf2, 0x0f, 0x11, 0x01, // ASM: movsd [rcx],xmm0
        0xc3, // ASM: ret
    ]);
    assert!(!text.contains("(double*)&g32_140002000"), "{text}");
    assert!(text.contains(".from = g32_140002000 }).to;"), "{text}");
}

/// Two functions that each use a global at one type name it bare, each under its
/// own declaration.
#[test]
fn a_global_read_at_one_type_keeps_its_name_and_declaration() {
    let double = text_of(&[
        0xf2, 0x0f, 0x10, 0x05, 0xf8, 0x0f, 0x00, 0x00, // ASM: movsd xmm0,[0x140002000]
        0xf2, 0x0f, 0x58, 0xc0, // ASM: addsd xmm0,xmm0
        0xf2, 0x0f, 0x11, 0x05, 0xec, 0x0f, 0x00, 0x00, // ASM: movsd [0x140002000],xmm0
        0xc3, // ASM: ret
    ]);
    assert!(double.contains("double g64_140002000;"), "{double}");
    assert!(!double.contains("&g64_140002000"), "{double}");
    let integer = text_of(&[
        0x48, 0x8b, 0x05, 0xf9, 0x0f, 0x00, 0x00, // ASM: mov rax,[0x140002000]
        0x48, 0x01, 0xc0, // ASM: add rax,rax
        0x48, 0x89, 0x05, 0xef, 0x0f, 0x00, 0x00, // ASM: mov [0x140002000],rax
        0xc3, // ASM: ret
    ]);
    assert!(integer.contains("uint64_t g64_140002000;"), "{integer}");
    assert!(!integer.contains("&g64_140002000"), "{integer}");
}

/// `movq` and `movlps` store the `double` a sum is and `movd` the `float`, to a
/// global and through a pointer: at an integer type C would convert the number.
#[test]
fn an_integer_store_of_a_float_is_the_float() {
    let global = with_a_global(&[
        0xf2, 0x0f, 0x10, 0x05, 0xf8, 0x0f, 0x00, 0x00, // ASM: movsd xmm0,[0x140002000]
        0xf2, 0x0f, 0x58, 0xc0, // ASM: addsd xmm0,xmm0
        0x66, 0x0f, 0xd6, 0x05, 0xec, 0x0f, 0x00, 0x00, // ASM: movq [0x140002000],xmm0
        0xc3, // ASM: ret
    ]);
    let text = runs_agree(&global, 0x1_4000_1000);
    assert!(!text.contains("uint64_t*)&"), "{text}");
    let pointer = with_a_global(&[
        0xf2, 0x0f, 0x10, 0x05, 0xf8, 0x0f, 0x00, 0x00, // ASM: movsd xmm0,[0x140002000]
        0xf2, 0x0f, 0x58, 0xc0, // ASM: addsd xmm0,xmm0
        0x0f, 0x13, 0x01, // ASM: movlps [rcx],xmm0
        0xc3, // ASM: ret
    ]);
    let text = runs_agree(&pointer, 0x1_4000_1000);
    assert!(text.contains("*(double*)a1 = "), "{text}");
    let single = with_a_global(&[
        0xf3, 0x0f, 0x10, 0x05, 0xfc, 0x0f, 0x00, 0x00, // ASM: movss xmm0,[0x140002004]
        0xf3, 0x0f, 0x58, 0xc0, // ASM: addss xmm0,xmm0
        0x66, 0x0f, 0x7e, 0x01, // ASM: movd [rcx],xmm0
        0xc3, // ASM: ret
    ]);
    let text = runs_agree(&single, 0x1_4000_1000);
    assert!(text.contains("*(float*)a1 = "), "{text}");
}

/// A sum of two `double` parameters is a `double` though neither operand is a
/// load, so `movd` stores its low 32 bits and not the sum rounded to a `float`.
///
/// So does one of a square root and of a product with a constant, and one to the
/// stack that `eax` reads back.
#[test]
fn a_dword_of_a_double_is_never_the_rounded_number() {
    const STORE: [u8; 6] = [
        0x66, 0x41, 0x0f, 0x7e, 0x00, // ASM: movd [r8],xmm0
        0xc3, // ASM: ret
    ];
    const SPILL: [u8; 11] = [
        0x66, 0x0f, 0x7e, 0x44, 0x24, 0x08, // ASM: movd [rsp+8],xmm0
        0x8b, 0x44, 0x24, 0x08, // ASM: mov eax,[rsp+8]
        0xc3, // ASM: ret
    ];
    let sum: &[u8] = &[
        0xf2, 0x0f, 0x58, 0xc1, // ASM: addsd xmm0,xmm1
    ];
    let root: &[u8] = &[
        0xf2, 0x0f, 0x51, 0xc0, // ASM: sqrtsd xmm0,xmm0
    ];
    let scaled: &[u8] = &[
        0xf2, 0x0f, 0x59, 0x05, 0xf8, 0x0f, 0x00, 0x00, // ASM: mulsd xmm0,[0x140002000]
    ];
    for work in [sum, root, scaled] {
        for end in [&STORE[..], &SPILL[..]] {
            let program = program64_with_data(&[work, end].concat(), &1.1f64.to_le_bytes());
            let text = runs_agree(&program, 0x1_4000_1000);
            assert!(!text.contains("float"), "{text}");
        }
    }
}

/// A `movq` of a loaded single, of its sum with a `float` parameter and of its
/// square root stores the 32 bits and the zeros above them, not the number as a `double`.
#[test]
fn a_quadword_of_a_single_is_its_bits() {
    let sum = with_a_global(&[
        0xf3, 0x0f, 0x10, 0x01, // ASM: movss xmm0,[rcx]
        0xf3, 0x0f, 0x58, 0xc1, // ASM: addss xmm0,xmm1
        0x66, 0x41, 0x0f, 0xd6, 0x00, // ASM: movq [r8],xmm0
        0xc3, // ASM: ret
    ]);
    let text = runs_agree(&sum, 0x1_4000_1000);
    assert!(text.contains("*(uint64_t*)a3 = "), "{text}");
    assert!(!text.contains("double"), "{text}");
    let root = with_a_global(&[
        0xf3, 0x0f, 0x10, 0x01, // ASM: movss xmm0,[rcx]
        0xf3, 0x0f, 0x51, 0xc0, // ASM: sqrtss xmm0,xmm0
        0x66, 0x0f, 0xd6, 0x02, // ASM: movq [rdx],xmm0
        0xc3, // ASM: ret
    ]);
    let text = runs_agree(&root, 0x1_4000_1000);
    assert!(text.contains("*(uint64_t*)a2 = "), "{text}");
    let load = with_a_global(&[
        0xf3, 0x0f, 0x10, 0x01, // ASM: movss xmm0,[rcx]
        0x66, 0x0f, 0xd6, 0x02, // ASM: movq [rdx],xmm0
        0xc3, // ASM: ret
    ]);
    let text = runs_agree(&load, 0x1_4000_1000);
    assert!(text.contains("*(uint64_t*)a2 = "), "{text}");
    assert!(text.contains("*(uint32_t*)a1"), "{text}");
}

/// `movd eax,xmm0` of a sum of two `double` parameters is the low half of the
/// `double`, not the bits of the sum rounded to a `float`.
#[test]
fn a_double_moved_to_a_dword_register_is_its_low_half() {
    let p = with_a_global(&[
        0xf2, 0x0f, 0x58, 0xc1, // ASM: addsd xmm0,xmm1
        0x66, 0x0f, 0x7e, 0xc0, // ASM: movd eax,xmm0
        0xc3, // ASM: ret
    ]);
    let text = runs_agree(&p, 0x1_4000_1000);
    assert!(text.contains("double from; uint64_t to;"), "{text}");
    assert!(!text.contains("float"), "{text}");
}

/// `movq rax,xmm0` of a loaded single added to a `float` parameter is the 32 bits
/// of the sum, not those of the sum as a `double`.
#[test]
fn a_single_moved_to_a_quadword_register_is_its_bits() {
    let p = with_a_global(&[
        0xf3, 0x0f, 0x10, 0x01, // ASM: movss xmm0,[rcx]
        0xf3, 0x0f, 0x58, 0xc1, // ASM: addss xmm0,xmm1
        0x66, 0x48, 0x0f, 0x7e, 0xc0, // ASM: movq rax,xmm0
        0xc3, // ASM: ret
    ]);
    let text = runs_agree(&p, 0x1_4000_1000);
    assert!(text.contains("float from; uint32_t to;"), "{text}");
    assert!(!text.contains("double"), "{text}");
}
