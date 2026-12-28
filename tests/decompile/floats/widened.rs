//! A single in a register the text declares `double`: its number survives the
//! widening, its bits do not.

use borer_engine::analysis::Analysis;

use crate::decompiled::{program64, replays_clean, runs_agree};

/// A function at `0x140001000` with `cvtsi2sd xmm0,rcx; ret` at
/// `0x140001060` and `cvtsi2ss xmm0,ecx; ret` at `0x140001070` to call.
///
/// # Arguments
///
/// * `body` - The function's code, at most 0x60 bytes.
///
/// # Returns
///
/// Its text, once a run of it and the replay agree with the machine.
fn checked(body: &[u8]) -> String {
    let mut code = body.to_vec();
    code.resize(0x60, 0xcc);
    code.extend([0xf2, 0x48, 0x0f, 0x2a, 0xc1, 0xc3]); // ASM: cvtsi2sd xmm0,rcx; ret
    code.resize(0x70, 0xcc);
    code.extend([0xf3, 0x0f, 0x2a, 0xc1, 0xc3]); // ASM: cvtsi2ss xmm0,ecx; ret
    let p = program64(&code);
    replays_clean(&p, &Analysis::compute(&p), &[0x1_4000_1000]);
    runs_agree(&p, 0x1_4000_1000)
}

/// The bits of a `float` result are read back out of the `double` that a call
/// before it had the register declared as.
///
/// `*(uint32_t*)&xmm0` would be the low half of the widened number, 0 for 1.0f.
/// A `movd` reads the bits, or a store to the stack and an integer load.
#[test]
fn the_bits_of_a_float_result_in_a_double_are_the_singles() {
    let tails: [&[u8]; 2] = [
        &[0x66, 0x0f, 0x7e, 0xc0], // ASM: movd eax,xmm0
        &[
            0xf3, 0x0f, 0x11, 0x44, 0x24, 0x10, // ASM: movss [rsp+0x10],xmm0
            0x8b, 0x44, 0x24, 0x10, // ASM: mov eax,[rsp+0x10]
        ],
    ];
    for tail in tails {
        let mut code = vec![
            0x53, // ASM: push rbx
            0x48, 0x83, 0xec, 0x20, // ASM: sub rsp,0x20
            0x48, 0x89, 0xd3, // ASM: mov rbx,rdx
            0xe8, 0x53, 0x00, 0x00, 0x00, // ASM: call 0x140001060
            0xf2, 0x0f, 0x11, 0x03, // ASM: movsd [rbx],xmm0
            0x8b, 0x4b, 0x08, // ASM: mov ecx,[rbx+8]
            0xe8, 0x57, 0x00, 0x00, 0x00, // ASM: call 0x140001070
        ];
        code.extend(tail);
        code.extend([
            0x48, 0x83, 0xc4, 0x20, // ASM: add rsp,0x20
            0x5b, // ASM: pop rbx
            0xc3, // ASM: ret
        ]);
        let text = checked(&code);
        assert!(
            text.contains("((union { float from; uint32_t to; }){ .from = (float)"),
            "{text}"
        );
        assert!(!text.contains("*(uint32_t*)&"), "{text}");
    }
}

/// A copy of a single into a register declared `double` still says it holds
/// one, in the blocks after it too.
///
/// `xmm1` holds the double the function starts with, then the `float` result.
#[test]
fn a_single_copied_into_a_double_is_read_back_as_one() {
    let text = checked(&[
        0x53, // ASM: push rbx
        0x48, 0x83, 0xec, 0x20, // ASM: sub rsp,0x20
        0x48, 0x89, 0xd3, // ASM: mov rbx,rdx
        0xf2, 0x0f, 0x10, 0x0a, // ASM: movsd xmm1,[rdx]
        0xf2, 0x0f, 0x58, 0xc9, // ASM: addsd xmm1,xmm1
        0xf2, 0x0f, 0x11, 0x0a, // ASM: movsd [rdx],xmm1
        0xe8, 0x57, 0x00, 0x00, 0x00, // ASM: call 0x140001070
        0x0f, 0x28, 0xc8, // ASM: movaps xmm1,xmm0
        0x83, 0x7b, 0x08, 0x00, // ASM: cmp dword [rbx+8],0
        0x74, 0x07, // ASM: je 0x140001029
        0xc7, 0x43, 0x08, 0x01, 0x00, 0x00, 0x00, // ASM: mov dword [rbx+8],1
        0x66, 0x0f, 0x7e, 0xc8, // ASM: movd eax,xmm1
        0x48, 0x83, 0xc4, 0x20, // ASM: add rsp,0x20
        0x5b, // ASM: pop rbx
        0xc3, // ASM: ret
    ]);
    assert!(
        text.contains("((union { float from; uint32_t to; }){ .from = (float)"),
        "{text}"
    );
}

/// A single loaded from the stack is its 32 bits under zeros where all 64 are
/// read, not the number as a `double`.
#[test]
fn a_reloaded_single_is_moved_whole_as_its_bits() {
    let reads: [&[u8]; 2] = [
        &[0xf2, 0x0f, 0x11, 0x0a],       // ASM: movsd [rdx],xmm1
        &[0x66, 0x48, 0x0f, 0x7e, 0xc8], // ASM: movq rax,xmm1
    ];
    for read in reads {
        let mut code = vec![
            0xf3, 0x0f, 0x11, 0x44, 0x24, 0x08, // ASM: movss [rsp+8],xmm0
            0xf3, 0x0f, 0x10, 0x4c, 0x24, 0x08, // ASM: movss xmm1,[rsp+8]
        ];
        code.extend(read);
        code.push(0xc3); // ASM: ret
        let text = checked(&code);
        assert!(text.contains("*(uint32_t*)&a1;"), "{text}");
        for part in ["*(double*)", "*(uint64_t*)&a1"] {
            assert!(!text.contains(part), "still has `{part}`\n{text}");
        }
    }
}

/// The low half of a real `double` stays the low half: nothing converts it.
#[test]
fn the_low_half_of_a_double_is_not_converted() {
    let text = checked(&[
        0xf2, 0x0f, 0x10, 0x01, // ASM: movsd xmm0,[rcx]
        0x85, 0xd2, // ASM: test edx,edx
        0x74, 0x02, // ASM: je 0x14000100a
        0x89, 0x11, // ASM: mov [rcx],edx
        0x66, 0x0f, 0x7e, 0xc0, // ASM: movd eax,xmm0
        0xc3, // ASM: ret
    ]);
    assert!(!text.contains("(float)"), "{text}");
}
