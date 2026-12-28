//! Vectors stored, loaded and copied through memory at another width.

use crate::*;

/// A 128-bit load stored narrower is the load of the bytes stored, through a slot
/// or not, and so is one a `movq` copies to a general register.
///
/// C then shifts no bits the store dropped, and converts no integer where the
/// machine copies a double.
#[test]
fn a_wide_load_copied_narrow_is_the_bytes_copied() {
    const LOADED: [u8; 8] = [
        0x48, 0x83, 0xec, 0x38, // ASM: sub rsp,38h
        0xf3, 0x0f, 0x6f, 0x01, // ASM: movdqu xmm0,[rcx]
    ];
    const LEFT: [u8; 5] = [0x48, 0x83, 0xc4, 0x38, 0xc3]; // ASM: add rsp,38h; ret
    const COPIED: [u8; 12] = [
        0xf2, 0x0f, 0x11, 0x44, 0x24, 0x28, // ASM: movsd [rsp+28h],xmm0
        0xf2, 0x0f, 0x10, 0x44, 0x24, 0x28, // ASM: movsd xmm0,[rsp+28h]
    ];
    let shifted = [
        0x66, 0x0f, 0xd6, 0x44, 0x24, 0x28, // ASM: movq [rsp+28h],xmm0
        0xf3, 0x0f, 0x7e, 0x4c, 0x24, 0x28, // ASM: movq xmm1,[rsp+28h]
        0x66, 0x48, 0x0f, 0x7e, 0xc8, // ASM: movq rax,xmm1
        0x48, 0xc1, 0xe8, 0x20, // ASM: shr rax,20h
        0x48, 0x89, 0x02, // ASM: mov [rdx],rax
    ];
    let widened = [
        0x66, 0x0f, 0xd6, 0x44, 0x24, 0x28, // ASM: movq [rsp+28h],xmm0
        0xf3, 0x0f, 0x7e, 0x4c, 0x24, 0x28, // ASM: movq xmm1,[rsp+28h]
        0x0f, 0x11, 0x0a, // ASM: movups [rdx],xmm1
    ];
    let moved = [
        0x66, 0x48, 0x0f, 0x7e, 0xc0, // ASM: movq rax,xmm0
        0x48, 0xc1, 0xe8, 0x20, // ASM: shr rax,20h
        0x48, 0x89, 0x02, // ASM: mov [rdx],rax
    ];
    let direct = [0xf2, 0x0f, 0x11, 0x02]; // ASM: movsd [rdx],xmm0
    let call = [0xe8, 0x27, 0x00, 0x00, 0x00]; // ASM: call 0x140001040
    let handed = [&COPIED[..], &call].concat();
    let whole = [&COPIED[..], &[0x0f, 0x11, 0x02]].concat(); // ASM: movups [rdx],xmm0
    let field = [
        "*(uint64_t*)a2 = a1->field_0x0 >> 32;",
        "// layout a1: 0x0 u64",
    ];
    let cases: [(&[u8], &[&str]); 7] = [
        (&shifted, &field),
        (&moved, &["*(uint64_t*)a2 = *(uint64_t*)a1 >> 32;"]),
        (&widened, &["*(uint128_t*)a2 = *(uint64_t*)a1;"]),
        (&direct, &["*(double*)a2 = *(double*)a1;"]),
        (&COPIED, &["return *(double*)a1;"]),
        (&handed, &["sub_140001040(*(double*)a1)"]),
        (&whole, &["*(uint128_t*)a2 = *(uint64_t*)a1;"]),
    ];
    for (body, expected) in cases {
        let mut code = [&LOADED[..], body, &LEFT].concat();
        code.resize(0x40, 0xcc); // ASM: int3
        code.extend([0xf2, 0x0f, 0x58, 0xc0, 0xc3]); // ASM: addsd xmm0,xmm0; ret
        let p = program64(&code);
        let text = decompiled(&p, 0x1_4000_1000);
        for part in expected {
            assert!(text.contains(part), "{part}: {text}");
        }
        replays_clean(&p, &Analysis::compute(&p), &[0x1_4000_1000]);
    }
}

/// A double stored over sixteen bytes is stored as its bits, which are the low
/// eight of them.
///
/// `movsd xmm0,[rcx]; movups [rdx],xmm0` once printed `*(uint128_t*)a2 =
/// *(double*)a1`, which converts the number: 1.5 was stored as 1.
#[test]
fn a_double_stored_over_sixteen_bytes_is_its_bits() {
    let square = [0xf2, 0x0f, 0x59, 0xc0]; // ASM: mulsd xmm0,xmm0
    let cases: [(&[u8], &str); 2] = [
        (&[], "*(uint128_t*)a2 = *(uint64_t*)a1;"),
        (&square, ".from = *(double*)a1 * *(double*)a1 }).to;"),
    ];
    for (work, expected) in cases {
        let code = [
            &[0xf2, 0x0f, 0x10, 0x01][..], // ASM: movsd xmm0,[rcx]
            work,
            &[0x0f, 0x11, 0x02, 0xc3], // ASM: movups [rdx],xmm0; ret
        ]
        .concat();
        let p = program64(&code);
        let text = decompiled(&p, 0x1_4000_1000);
        assert!(text.contains(expected), "missing `{expected}`\n{text}");
        replays_clean(&p, &Analysis::compute(&p), &[0x1_4000_1000]);
    }
}

/// A double kept in a sixteen byte local is compared as the number, the variable
/// that holds it.
///
/// `comisd` right after the store reads the value the local was just given. The
/// text named the local alone, which is an integer in C.
#[test]
fn a_double_kept_in_a_sixteen_byte_local_is_compared_as_a_double() {
    let mut code = vec![
        0x48, 0x83, 0xec, 0x38, // ASM: sub rsp,0x38
        0x0f, 0x57, 0xc0, // ASM: xorps xmm0,xmm0
        0x0f, 0x11, 0x44, 0x24, 0x20, // ASM: movups [rsp+0x20],xmm0
        0x4d, 0x85, 0xc0, // ASM: test r8,r8
        0x74, 0x16, // ASM: je 0x140001027
        0xf2, 0x0f, 0x10, 0x01, // ASM: movsd xmm0,[rcx]
        0xf2, 0x0f, 0x58, 0xc0, // ASM: addsd xmm0,xmm0
        0x0f, 0x11, 0x44, 0x24, 0x20, // ASM: movups [rsp+0x20],xmm0
        0x66, 0x0f, 0x2f, 0x02, // ASM: comisd xmm0,[rdx]
        0x76, 0x03, // ASM: jbe 0x140001027
        0x48, 0x89, 0x0a, // ASM: mov [rdx],rcx
        0x48, 0x8d, 0x4c, 0x24, 0x20, // ASM: lea rcx,[rsp+0x20]
        0xe8, 0x0f, 0x00, 0x00, 0x00, // ASM: call 0x140001040
        0x48, 0x83, 0xc4, 0x38, // ASM: add rsp,0x38
        0xc3, // ASM: ret
    ];
    code.resize(0x40, 0xcc);
    code.extend([
        0x48, 0x8b, 0x01, // ASM: mov rax,[rcx]
        0xc3, // ASM: ret
    ]);
    let text = decompiled(&program64(&code), 0x1_4000_1000);
    for part in ["double var1;", "if (var1 > *(double*)a2) {"] {
        assert!(text.contains(part), "missing `{part}`\n{text}");
    }
}

/// A double stored over a sixteen byte local is stored as its bits too.
///
/// `movups [rsp+0x20],xmm0` before a call that takes the local's address once
/// printed `= *(double*)a1`, and 1.5 was stored as 1.
#[test]
fn a_double_stored_over_a_sixteen_byte_local_is_its_bits() {
    let mut code = vec![
        0x48, 0x83, 0xec, 0x38, // ASM: sub rsp,0x38
        0xf2, 0x0f, 0x10, 0x01, // ASM: movsd xmm0,[rcx]
        0x0f, 0x11, 0x44, 0x24, 0x20, // ASM: movups [rsp+0x20],xmm0
        0x48, 0x8d, 0x4c, 0x24, 0x20, // ASM: lea rcx,[rsp+0x20]
        0xe8, 0x29, 0x00, 0x00, 0x00, // ASM: call 0x140001040
        0x48, 0x83, 0xc4, 0x38, // ASM: add rsp,0x38
        0xc3, // ASM: ret
    ];
    code.resize(0x40, 0xcc);
    code.extend([
        0x48, 0x8b, 0x01, // ASM: mov rax,[rcx]
        0xc3, // ASM: ret
    ]);
    let p = program64(&code);
    let text = decompiled(&p, 0x1_4000_1000);
    for part in ["uint128_t local_", " = *(uint64_t*)a1;"] {
        assert!(text.contains(part), "missing `{part}`\n{text}");
    }
    replays_clean(&p, &Analysis::compute(&p), &[0x1_4000_1000]);
}

/// Scalar arithmetic on what a 128-bit load left reads the lane it names out of
/// the load, which alone is an integer in C.
///
/// The load is spelled as one of the vector, whose type is declared for any
/// address, as `movups` takes one.
#[test]
fn scalar_arithmetic_on_a_128_bit_load_reads_its_lane() {
    let cases: [(u8, [&str; 2]); 2] = [
        (
            0xf2,
            [
                "typedef double f64x2 __attribute__((vector_size(16), aligned(1)));",
                "*(double*)a2 = (*(f64x2*)a1)[0] * *(double*)a3;",
            ],
        ),
        (
            0xf3,
            [
                "typedef float f32x4 __attribute__((vector_size(16), aligned(1)));",
                "*(float*)a2 = (*(f32x4*)a1)[0] * *(float*)a3;",
            ],
        ),
    ];
    for (scalar, expected) in cases {
        let p = program64(&[
            0x0f, 0x10, 0x01, // ASM: movups xmm0,[rcx]
            scalar, 0x41, 0x0f, 0x59, 0x00, // ASM: mulsd / mulss xmm0,[r8]
            scalar, 0x0f, 0x11, 0x02, // ASM: movsd / movss [rdx],xmm0
            0xc3, // ASM: ret
        ]);
        let text = decompiled(&p, 0x1_4000_1000);
        for part in expected {
            assert!(text.contains(part), "missing `{part}`\n{text}");
        }
        replays_clean(&p, &Analysis::compute(&p), &[0x1_4000_1000]);
    }
}
