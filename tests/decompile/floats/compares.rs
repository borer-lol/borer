//! Float compares read after what they compared has changed: a store over
//! one side, or a register written out in between.

use crate::values::overlaps::lifted;
use crate::{program32, program64, runs_agree};

/// Where [`program32`] enters.
const ENTRY: u64 = 0x40_1000;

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
