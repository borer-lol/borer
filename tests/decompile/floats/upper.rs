//! Scalar work in a vector register: who reads the bits above its lane.

use crate::*;
use borer_engine::program::{Arch, BinaryFormat};

/// A `movq` of a vector the text only names is its low quadword, spelled where
/// the register is stored whole and left out where a quadword is stored.
#[test]
fn a_movq_of_a_named_vector_is_its_low_quadword() {
    let ending = |store: &[u8]| {
        let code = [
            &[0x0f, 0x51, 0x0a][..],   // ASM: sqrtps xmm1,[rdx]
            &[0xf3, 0x0f, 0x7e, 0xc9], // ASM: movq xmm1,xmm1
            store,
            &[0xc3], // ASM: ret
        ];
        decompiled(&program64(&code.concat()), 0x1_4000_1000)
    };
    let whole = ending(&[0x0f, 0x29, 0x09]); // ASM: movaps [rcx],xmm1
    let cut = "*(uint128_t*)a1 = (uint64_t)sqrtps(*(uint128_t*)a2);";
    assert!(whole.contains(cut), "{whole}");
    let low = ending(&[0x66, 0x0f, 0xd6, 0x09]); // ASM: movq [rcx],xmm1
    assert!(!low.contains("(uint64_t)sqrtps("), "{low}");
    // ASM: addsd xmm1,xmm2; movaps [rcx],xmm1
    let sum = ending(&[0xf2, 0x0f, 0x58, 0xca, 0x0f, 0x29, 0x09]);
    assert!(sum.contains(")[0] + a3"), "{sum}");
    assert!(!sum.contains("(uint64_t)sqrtps("), "{sum}");
    let code = [
        0x66, 0x0f, 0x58, 0x0a, // ASM: addpd xmm1,[rdx]
        0xf3, 0x0f, 0x7e, 0xc9, // ASM: movq xmm1,xmm1
        0xf2, 0x0f, 0x58, 0xca, // ASM: addsd xmm1,xmm2
        0xf2, 0x0f, 0x11, 0x09, // ASM: movsd [rcx],xmm1
        0xc3, // ASM: ret
    ];
    let spelled = decompiled(&program64(&code), 0x1_4000_1000);
    assert!(spelled.contains(")[0] + a3"), "{spelled}");
    assert!(!spelled.contains("(uint64_t)("), "{spelled}");
}

/// A shuffle by an immediate reads the upper lane it moves down, and a blend
/// only the source its immediate names.
///
/// `v[0] += x` is a `vaddsd` and a `vblendpd` that takes the upper lane from
/// the vector, so the sum is a double.
#[test]
fn an_immediate_says_which_upper_lane_is_read() {
    let moved = [
        0x66, 0x0f, 0x51, 0x0a, // ASM: sqrtpd xmm1,[rdx]
        0xf2, 0x0f, 0x58, 0xca, // ASM: addsd xmm1,xmm2
        0xc4, 0xe3, 0x79, 0x05, 0xd9, 0x01, // ASM: vpermilpd xmm3,xmm1,1
        0xc5, 0xfb, 0x11, 0x19, // ASM: vmovsd [rcx],xmm3
        0xc3, // ASM: ret
    ];
    let text = decompiled(&program64(&moved), 0x1_4000_1000);
    assert!(text.contains("movsd(sqrtpd("), "{text}");
    let element = [
        0xc5, 0xf9, 0x10, 0x01, // ASM: vmovupd xmm0,[rcx]
        0xc5, 0xfb, 0x58, 0xca, // ASM: vaddsd xmm1,xmm0,xmm2
        0xc4, 0xe3, 0x71, 0x0d, 0xc0, 0x02, // ASM: vblendpd xmm0,xmm1,xmm0,2
        0xc5, 0xf9, 0x11, 0x01, // ASM: vmovupd [rcx],xmm0
        0xc3, // ASM: ret
    ];
    let text = decompiled(&program64(&element), 0x1_4000_1000);
    assert!(!text.contains("movsd("), "{text}");
}

/// An `insertps` reads the upper half of its second source only where its
/// immediate takes a lane from there.
#[test]
fn a_single_put_in_a_vector_is_read_as_its_lane() {
    for (select, whole) in [(0x10, false), (0x90, true)] {
        let code = [
            0x0f, 0x51, 0x0a, // ASM: sqrtps xmm1,[rdx]
            0xf3, 0x0f, 0x58, 0xca, // ASM: addss xmm1,xmm2
            0x66, 0x0f, 0x3a, 0x21, 0xc1, select, // ASM: insertps xmm0,xmm1,select
            0x0f, 0x11, 0x01, // ASM: movups [rcx],xmm0
            0xc3, // ASM: ret
        ];
        let text = decompiled(&program64(&code), 0x1_4000_1000);
        assert_eq!(text.contains("movss("), whole, "{select:#x}\n{text}");
    }
}

/// The last `addsd` of a vector's sum is its lane alone, though the loop's
/// `addpd` reads the register whole, and so is a scalar that goes through a
/// vector instruction to its store.
#[test]
fn the_last_sum_of_a_reduction_is_a_double() {
    let text = decompiled(
        &program64(&[
            0x66, 0x0f, 0x28, 0x0a, // ASM: movapd xmm1,[rdx]
            0x66, 0x0f, 0x58, 0x4a, 0x10, // ASM: addpd xmm1,[rdx+0x10]
            0x66, 0x0f, 0x28, 0xd9, // ASM: movapd xmm3,xmm1
            0x66, 0x0f, 0x15, 0xdb, // ASM: unpckhpd xmm3,xmm3
            0xf2, 0x0f, 0x58, 0xcb, // ASM: addsd xmm1,xmm3
            0xf2, 0x0f, 0x11, 0x09, // ASM: movsd [rcx],xmm1
            0xc3, // ASM: ret
        ]),
        0x1_4000_1000,
    );
    assert!(text.contains("*(double*)a1 = "), "{text}");
    assert!(!text.contains("movsd("), "{text}");
    let through: [&[u8]; 2] = [
        &[
            0x66, 0x0f, 0x6e, 0xca, // ASM: movd xmm1,edx
            0xf3, 0x0f, 0xe6, 0xc9, // ASM: cvtdq2pd xmm1,xmm1
            0xf2, 0x0f, 0x59, 0xca, // ASM: mulsd xmm1,xmm2
            0x66, 0x0f, 0x5a, 0xc9, // ASM: cvtpd2ps xmm1,xmm1
            0xf3, 0x0f, 0x11, 0x09, // ASM: movss [rcx],xmm1
            0xc3, // ASM: ret
        ],
        &[
            0xc5, 0xf1, 0x58, 0x0a, // ASM: vaddpd xmm1,xmm1,[rdx]
            0xc5, 0xf1, 0x15, 0xd9, // ASM: vunpckhpd xmm3,xmm1,xmm1
            0xc5, 0xf3, 0x58, 0xcb, // ASM: vaddsd xmm1,xmm1,xmm3
            0xc4, 0xe2, 0x7d, 0x19, 0xc9, // ASM: vbroadcastsd ymm1,xmm1
            0xc5, 0xfd, 0x11, 0x09, // ASM: vmovupd [rcx],ymm1
            0xc3, // ASM: ret
        ],
    ];
    for code in through {
        let text = decompiled(&program64(code), 0x1_4000_1000);
        assert!(text.contains("double"), "{text}");
        for part in ["movsd(", "uint128_t var"] {
            assert!(!text.contains(part), "`{part}`\n{text}");
        }
    }
}

/// Scalar arithmetic on a register two paths load whole and a later block
/// stores whole declares it whole.
#[test]
fn a_sum_in_a_register_stored_by_a_later_block_is_declared_whole() {
    let p = program64(&[
        0x4d, 0x85, 0xc9, // ASM: test r9,r9
        0x74, 0x06, // ASM: je 0x14000100b
        0x0f, 0x28, 0x4a, 0x10, // ASM: movaps xmm1,[rdx+0x10]
        0xeb, 0x07, // ASM: jmp 0x140001012
        0x0f, 0x28, 0x0a, // ASM: movaps xmm1,[rdx]
        0xf2, 0x0f, 0x58, 0xca, // ASM: addsd xmm1,xmm2
        0x0f, 0x29, 0x09, // ASM: movaps [rcx],xmm1
        0xc3, // ASM: ret
    ]);
    let text = decompiled(&p, 0x1_4000_1000);
    for part in ["uint128_t var1", "var1 = movsd(", "*(uint128_t*)a1 = var1;"] {
        assert!(text.contains(part), "missing `{part}`\n{text}");
    }
    assert!(!text.contains("double var"), "{text}");
    replays_clean(&p, &Analysis::compute(&p), &[0x1_4000_1000]);
}

/// A call hands over the sum in the low lane, not the move of it into the
/// vector whose upper half another argument reads.
///
/// `movaps xmm2,xmm1; unpckhpd xmm2,xmm2` reads above the lane `addsd` wrote,
/// so `xmm1` was handed over as `movsd(v, sum)`, 128 bits, to a callee that
/// takes a `double`.
///
/// # Panics
///
/// When the first float handed over is the move.
#[test]
fn a_sum_is_handed_over_without_the_vector_it_is_in() {
    let mut code = vec![
        0x48, 0x83, 0xec, 0x28, // ASM: sub rsp,0x28
        0x0f, 0x28, 0x0a, // ASM: movaps xmm1,[rdx]
        0xf2, 0x0f, 0x58, 0xca, // ASM: addsd xmm1,xmm2
        0x0f, 0x28, 0xd1, // ASM: movaps xmm2,xmm1
        0x66, 0x0f, 0x15, 0xd2, // ASM: unpckhpd xmm2,xmm2
        0xe8, 0x69, 0x00, 0x00, 0x00, // ASM: call 0x140001080
        0x48, 0x83, 0xc4, 0x28, // ASM: add rsp,0x28
        0xc3, // ASM: ret
    ];
    code.resize(0x80, 0xcc);
    code.extend([
        0xf2, 0x0f, 0x59, 0xca, // ASM: mulsd xmm1,xmm2
        0xf2, 0x0f, 0x11, 0x09, // ASM: movsd [rcx],xmm1
        0xc3, // ASM: ret
    ]);
    let text = decompiled(&program64(&code), 0x1_4000_1000);
    assert!(text.contains("sub_140001080(a1, "), "{text}");
    assert!(text.contains(")[0] + a3, "), "{text}");
    assert!(!text.contains("(a1, movsd("), "{text}");
}

/// A call hands over the scalar just moved into a vector, not the vector the
/// text has not written out yet.
///
/// `vmovsd xmm0,xmm3,xmm0` keeps the upper half of `xmm3`, and the callee takes
/// a `double`: it was handed `vmovsd(vsqrtps(..), a3)`, 128 bits.
///
/// # Panics
///
/// When the call names the merge.
#[test]
fn a_scalar_moved_into_a_vector_is_handed_alone() {
    let mut code = vec![
        0x48, 0x83, 0xec, 0x08, // ASM: sub rsp,8
        0xc5, 0xf8, 0x51, 0x1e, // ASM: vsqrtps xmm3,[rsi]
        0xc5, 0xe3, 0x10, 0xc0, // ASM: vmovsd xmm0,xmm3,xmm0
        0xe8, 0x6f, 0x00, 0x00, 0x00, // ASM: call 0x401080
        0x48, 0x83, 0xc4, 0x08, // ASM: add rsp,8
        0xc3, // ASM: ret
    ];
    code.resize(0x80, 0xcc);
    code.extend([
        0xf2, 0x0f, 0x59, 0xc0, // ASM: mulsd xmm0,xmm0
        0xf2, 0x0f, 0x11, 0x07, // ASM: movsd [rdi],xmm0
        0xc3, // ASM: ret
    ]);
    let mut p = raw::image(Arch::X86_64, &code, &[]);
    p.format = BinaryFormat::Elf;
    let text = decompiled(&p, 0x40_1000);
    assert!(text.contains("(a1, a3)"), "{text}");
    assert!(!text.contains("vmovsd("), "{text}");
}

/// A scalar move that takes the lane and the bits above it from one register
/// is a copy of that register.
#[test]
fn a_scalar_move_of_one_register_twice_is_a_copy() {
    let text = decompiled(
        &program64(&[
            0xc5, 0xf8, 0x51, 0x1a, // ASM: vsqrtps xmm3,[rdx]
            0xc5, 0xe3, 0x10, 0xcb, // ASM: vmovsd xmm1,xmm3,xmm3
            0x0f, 0x29, 0x09, // ASM: movaps [rcx],xmm1
            0xc3, // ASM: ret
        ]),
        0x1_4000_1000,
    );
    assert!(text.contains("*(uint128_t*)a1 = vsqrtps("), "{text}");
    assert!(!text.contains("vmovsd("), "{text}");
}

/// A store of all of a System V parameter's register names the register for both
/// halves, for the caller may have passed a vector in it.
///
/// A `movq` clears the bits above the parameter, and the text stores zeros there.
/// The store shows no width, so the header guesses a `float`. The `movq` reads 64
/// bits, which a `float` does not have.
#[test]
fn a_system_v_parameter_stored_whole_keeps_the_bits_above_it() {
    let store = [0x0f, 0x29, 0x07, 0xc3]; // ASM: movaps [rdi],xmm0; ret
    let cut = [0xf3, 0x0f, 0x7e, 0xc0]; // ASM: movq xmm0,xmm0
    for (code, header, line) in [
        (
            store.to_vec(),
            "(void *a1, float a2)",
            "*(uint128_t*)a1 = movss(a2, a2);",
        ),
        (
            [cut, store].concat(),
            "(void *a1, double a2)",
            "*(uint128_t*)a1 = *(uint64_t*)&a2;",
        ),
    ] {
        let mut p = program64(&code);
        p.format = BinaryFormat::Elf;
        let text = decompiled(&p, 0x1_4000_1000);
        for part in [header, line] {
            assert!(text.contains(part), "missing `{part}`\n{text}");
        }
    }
}

/// Arithmetic tells a parameter's width where a `movq` copies it first: the `movq`
/// moves 64 bits whatever the lane holds, and the `addss` works on singles.
#[test]
fn a_parameter_a_movq_copies_and_a_single_sum_reads_is_a_float() {
    let mut p = program64(&[
        0xf3, 0x0f, 0x7e, 0xd0, // ASM: movq xmm2,xmm0
        0xf3, 0x0f, 0x58, 0xd1, // ASM: addss xmm2,xmm1
        0xf3, 0x0f, 0x11, 0x17, // ASM: movss [rdi],xmm2
        0xc3, // ASM: ret
    ]);
    p.format = BinaryFormat::Elf;
    let text = runs_agree(&p, 0x1_4000_1000);
    assert!(text.contains("float a2, float a3)"), "{text}");
    assert!(!text.contains("double"), "{text}");
}

/// Where two paths leave a register the merge or the first parameter alone, the
/// variables that hold either are declared whole, not `double`.
///
/// The bits above the first parameter are stored on both paths, and nothing says
/// they are zero.
#[test]
fn a_merged_system_v_parameter_stored_by_a_later_block_is_declared_whole() {
    let mut p = program64(&[
        0x48, 0x85, 0xf6, // ASM: test rsi,rsi
        0x74, 0x06, // ASM: je 0x14000100b
        0xc5, 0xfb, 0x10, 0xd1, // ASM: vmovsd xmm2,xmm0,xmm1
        0xeb, 0x04, // ASM: jmp 0x14000100f
        0xc5, 0xf8, 0x28, 0xd0, // ASM: vmovaps xmm2,xmm0
        0xc5, 0xf8, 0x29, 0x17, // ASM: vmovaps [rdi],xmm2
        0xc3, // ASM: ret
    ]);
    p.format = BinaryFormat::Elf;
    let text = decompiled(&p, 0x1_4000_1000);
    for part in [
        "uint128_t var1, var2;",
        "var1 = movsd(a3, a3);",
        "*(uint128_t*)a1 = var1;",
        "var2 = vmovsd(a3, a4);",
        "*(uint128_t*)a1 = var2;",
    ] {
        assert!(text.contains(part), "missing `{part}`\n{text}");
    }
    assert!(!text.contains("double var"), "{text}");
    assert!(!text.contains("*(uint64_t*)&a3"), "{text}");
    assert!(!text.contains("var1 = a3;"), "{text}");
}

/// A `movd` of a register a `movss` wrote takes the lane written, and names
/// neither the move nor what the register held, which nothing set.
#[test]
fn a_movd_takes_the_lane_a_movss_wrote() {
    let text = runs_agree(
        &program64(&[
            0xf3, 0x0f, 0x58, 0xc0, // ASM: addss xmm0,xmm0
            0xf3, 0x0f, 0x10, 0xc8, // ASM: movss xmm1,xmm0
            0x66, 0x0f, 0x7e, 0xc8, // ASM: movd eax,xmm1
            0xc3, // ASM: ret
        ]),
        0x1_4000_1000,
    );
    assert!(!text.contains("movss("), "{text}");
    assert!(!text.contains("xmm1"), "{text}");
}
