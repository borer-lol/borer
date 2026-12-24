//! Float compares read after what they compared has changed: a store over
//! one side, or a register written out in between.

use crate::values::overlaps::lifted;
use crate::{program32, program64, runs_agree};

/// Where [`program32`] enters.
const ENTRY: u64 = 0x40_1000;

/// `fnstsw ax; sahf; seta al; movzx eax,al`.
const X87_GREATER: [u8; 9] = [
    0xdf, 0xe0, // ASM: fnstsw ax
    0x9e, // ASM: sahf
    0x0f, 0x97, 0xc0, // ASM: seta al
    0x0f, 0xb6, 0xc0, // ASM: movzx eax,al
];

/// A store over an operand of an SSE compare leaves the compare the value
/// it read, in a `double`: a word of a 32-bit program holds half of it.
#[test]
fn an_sse_compare_keeps_the_double_a_store_overwrites() {
    let narrow = [
        0x8b, 0x44, 0x24, 0x04, // ASM: mov eax,[esp+4]
        0x8b, 0x4c, 0x24, 0x08, // ASM: mov ecx,[esp+8]
        0xf2, 0x0f, 0x10, 0x00, // ASM: movsd xmm0,[eax]
        0x66, 0x0f, 0x2e, 0x01, // ASM: ucomisd xmm0,[ecx]
        0xf2, 0x0f, 0x11, 0x01, // ASM: movsd [ecx],xmm0
        0x0f, 0x97, 0xc0, // ASM: seta al
        0x0f, 0xb6, 0xc0, // ASM: movzx eax,al
        0xc3, // ASM: ret
    ];
    let text = lifted(&program32(&narrow), ENTRY);
    assert!(text.contains("double tmp_1, tmp_2;"), "{text}");
    assert!(!text.contains("uint32_t tmp_"), "{text}");
    let wide = [
        0xf2, 0x0f, 0x10, 0x01, // ASM: movsd xmm0,[rcx]
        0x66, 0x0f, 0x2e, 0x02, // ASM: ucomisd xmm0,[rdx]
        0xf2, 0x0f, 0x11, 0x02, // ASM: movsd [rdx],xmm0
        0x0f, 0x97, 0xc0, // ASM: seta al
        0x0f, 0xb6, 0xc0, // ASM: movzx eax,al
        0xc3, // ASM: ret
    ];
    runs_agree(&program64(&wide), 0x1_4000_1000);
}

/// A store between an x87 compare and the read of its status word leaves
/// the compare the values it read.
#[test]
fn an_x87_compare_keeps_the_double_a_store_overwrites() {
    let loaded = [
        0x8b, 0x44, 0x24, 0x04, // ASM: mov eax,[esp+4]
        0x8b, 0x4c, 0x24, 0x08, // ASM: mov ecx,[esp+8]
        0xdd, 0x00, // ASM: fld qword [eax]
        0xdc, 0x11, // ASM: fcom qword [ecx]
        0xdd, 0x19, // ASM: fstp qword [ecx]
    ];
    let code = [&loaded[..], &X87_GREATER, &[0xc3]].concat(); // ASM: ret
    let text = lifted(&program32(&code), ENTRY);
    assert!(text.contains("double tmp_1, tmp_2;"), "{text}");
    assert!(!text.contains("uint32_t tmp_"), "{text}");
    let loaded = [
        0xdd, 0x01, // ASM: fld qword [rcx]
        0xdc, 0x12, // ASM: fcom qword [rdx]
        0xdd, 0x1a, // ASM: fstp qword [rdx]
    ];
    let code = [&loaded[..], &X87_GREATER, &[0xc3]].concat(); // ASM: ret
    runs_agree(&program64(&code), 0x1_4000_1000);
}

/// A compare whose status word was read before the store needs no copy.
#[test]
fn an_x87_compare_already_read_is_not_kept() {
    let code = [
        0x8b, 0x44, 0x24, 0x04, // ASM: mov eax,[esp+4]
        0x8b, 0x4c, 0x24, 0x08, // ASM: mov ecx,[esp+8]
        0xdd, 0x00, // ASM: fld qword [eax]
        0xdc, 0x11, // ASM: fcom qword [ecx]
        0xdf, 0xe0, // ASM: fnstsw ax
        0xdd, 0x19, // ASM: fstp qword [ecx]
        0x33, 0xc0, // ASM: xor eax,eax
        0xc3, // ASM: ret
    ];
    let text = lifted(&program32(&code), ENTRY);
    assert!(!text.contains("tmp_"), "{text}");
}

/// An x87 compare through a register the text writes out before the status
/// word is read keeps what it read through the old one.
#[test]
fn an_x87_compare_keeps_what_a_written_out_register_pointed_at() {
    let powers = [
        0x0f, 0xaf, 0xc9, // ASM: imul ecx,ecx
        0x0f, 0xaf, 0xc9, // ASM: imul ecx,ecx
        0x0f, 0xaf, 0xc9, // ASM: imul ecx,ecx
        0x0f, 0xaf, 0xc9, // ASM: imul ecx,ecx
    ];
    let compared = [
        0x8b, 0x44, 0x24, 0x04, // ASM: mov eax,[esp+4]
        0xdd, 0x00, // ASM: fld qword [eax]
        0xdc, 0x19, // ASM: fcomp qword [ecx]
    ];
    let summed = [
        0x03, 0xc1, // ASM: add eax,ecx
        0xc3, // ASM: ret
    ];
    let code = [&powers[..], &compared, &powers, &X87_GREATER, &summed].concat();
    let text = lifted(&program32(&code), ENTRY);
    let kept = text.find("= *(double*)ecx;").expect(&text);
    let rewritten = text.rfind("ecx = ecx * ecx").expect(&text);
    assert!(kept < rewritten, "{text}");
    assert!(text.contains("isgreater(*(double*)a2, tmp_1)"), "{text}");
}
