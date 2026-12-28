//! Signed divisions by a constant a compiler writes as shifts: read back
//! only where the shift that adds the sign has the division's width.

#![expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]

use borer_engine::program::{Arch, Program};

use crate::a32::thumb::agreed_in;
use crate::a32_image::Code;
use crate::decompiled::{decompiled, program64, runs_agree};
use crate::program32;
use crate::rv_image::{AT, assemble, image};

/// An arm64 image of `words`, entered at its start.
///
/// # Arguments
///
/// * `words` - The routine.
fn arm64(words: &[u32]) -> Program {
    let code: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
    crate::raw::image(Arch::Arm64, &code, &[])
}

/// A 64-bit shift by 31 is no 32-bit sign, so what it rounds is no division.
///
/// `x >> 31` of a 64-bit `x` keeps its upper half, which the 32-bit sum
/// reads: at `x = 0x100000000` the first returns 1, where `(int32_t)x / 2`
/// is 0.
#[test]
fn a_64_bit_shift_by_31_rounds_no_division() {
    let halved = [
        0x48, 0x89, 0xc8, // ASM: mov rax,rcx
        0x48, 0xc1, 0xe8, 0x1f, // ASM: shr rax,31
        0x01, 0xc8, // ASM: add eax,ecx
        0xd1, 0xf8, // ASM: sar eax,1
        0xc3, // ASM: ret
    ];
    let quartered = [
        0x48, 0x89, 0xc8, // ASM: mov rax,rcx
        0x48, 0xc1, 0xf8, 0x1f, // ASM: sar rax,31
        0x83, 0xe0, 0x03, // ASM: and eax,3
        0x01, 0xc8, // ASM: add eax,ecx
        0xc1, 0xf8, 0x02, // ASM: sar eax,2
        0xc3, // ASM: ret
    ];
    let fifth = [
        0xb8, 0x67, 0x66, 0x66, 0x66, // ASM: mov eax,0x66666667
        0xf7, 0xe9, // ASM: imul ecx
        0xd1, 0xfa, // ASM: sar edx,1
        0x48, 0x89, 0xc8, // ASM: mov rax,rcx
        0x48, 0xc1, 0xe8, 0x1f, // ASM: shr rax,31
        0x01, 0xd0, // ASM: add eax,edx
        0xc3, // ASM: ret
    ];
    for code in [&halved[..], &quartered[..], &fifth[..]] {
        let text = runs_agree(&program64(code), 0x1_4000_1000);
        assert!(!text.contains(" / "), "{text}");
    }
    let on_arm64 = arm64(&[
        0xd35f_fc08, // ASM: lsr x8, x0, #31
        0x0b00_0108, // ASM: add w8, w8, w0
        0x1301_7d00, // ASM: asr w0, w8, #1
        0xd65f_03c0, // ASM: ret
    ]);
    let on_rv64 = [
        (0x01f5_5793, 4), // ASM: srli a5, a0, 31
        (0x00f5_053b, 4), // ASM: addw a0, a0, a5
        (0x4015_551b, 4), // ASM: sraiw a0, a0, 1
        (0x0000_8067, 4), // ASM: ret
    ];
    for text in [
        decompiled(&on_arm64, 0x40_1000),
        decompiled(&image(&assemble(&on_rv64), Arch::RiscV64), AT),
    ] {
        assert!(text.contains(">> 31") && !text.contains(" / "), "{text}");
    }
}

/// A 32-bit shift by 31 is the sign, on a 64-bit register's low half and on
/// a 32-bit register alike, and what it rounds is the division.
#[test]
fn a_32_bit_shift_by_31_rounds_a_division() {
    let halved = [
        0x89, 0xc8, // ASM: mov eax,ecx
        0xc1, 0xe8, 0x1f, // ASM: shr eax,31
        0x01, 0xc8, // ASM: add eax,ecx
        0xd1, 0xf8, // ASM: sar eax,1
        0xc3, // ASM: ret
    ];
    let quartered = [
        0x89, 0xc8, // ASM: mov eax,ecx
        0x99, // ASM: cdq
        0x83, 0xe2, 0x03, // ASM: and edx,3
        0x01, 0xd0, // ASM: add eax,edx
        0xc1, 0xf8, 0x02, // ASM: sar eax,2
        0xc3, // ASM: ret
    ];
    let fifth = [
        0xb8, 0x67, 0x66, 0x66, 0x66, // ASM: mov eax,0x66666667
        0xf7, 0xe9, // ASM: imul ecx
        0xd1, 0xfa, // ASM: sar edx,1
        0x89, 0xc8, // ASM: mov eax,ecx
        0xc1, 0xe8, 0x1f, // ASM: shr eax,31
        0x01, 0xd0, // ASM: add eax,edx
        0xc3, // ASM: ret
    ];
    let load = [
        0x8b, 0x4c, 0x24, 0x04, // ASM: mov ecx,[esp+4]
    ];
    for (code, want) in [
        (&halved[..], "a1 / 2;"),
        (&quartered[..], "a1 / 4;"),
        (&fifth[..], "a1 / 5;"),
    ] {
        let on_x86 = program32(&[&load[..], code].concat());
        for text in [
            runs_agree(&program64(code), 0x1_4000_1000),
            runs_agree(&on_x86, 0x40_1000),
        ] {
            assert!(text.contains(want), "{want}: {text}");
        }
    }
    let on_arm64 = arm64(&[
        0x0b40_7c08, // ASM: add w8, w0, w0, lsr #31
        0x1301_7d00, // ASM: asr w0, w8, #1
        0xd65f_03c0, // ASM: ret
    ]);
    let on_a32 = [
        0xe080_0fa0, // ASM: add r0, r0, r0, lsr #31
        0xe1a0_00c0, // ASM: asr r0, r0, #1
        0xe12f_ff1e, // ASM: bx lr
    ];
    let on_rv32 = [
        (0x01f5_5793, 4), // ASM: srli a5, a0, 31
        (0x00f5_0533, 4), // ASM: add a0, a0, a5
        (0x4015_5513, 4), // ASM: srai a0, a0, 1
        (0x0000_8067, 4), // ASM: ret
    ];
    for text in [
        decompiled(&on_arm64, 0x40_1000),
        agreed_in(Code::Arm(&on_a32)),
        decompiled(&image(&assemble(&on_rv32), Arch::RiscV32), AT),
    ] {
        assert!(text.contains("a1 / 2;"), "{text}");
    }
}
