//! A single in a register the text declares `double`: its number survives the
//! widening, its bits do not.

use borer_engine::analysis::protos::Proto;
use borer_engine::analysis::{Analysis, Overlay};
use borer_engine::program::Program;

use crate::decompiled::{
    decompiled, program64, program64_with_data, replays_clean, runs_agree, runs_agree_under,
};

/// A function at `0x140001000` with `cvtsi2sd xmm0,rcx; ret` at
/// `0x140001060` and `cvtsi2ss xmm0,ecx; ret` at `0x140001070` to call, and
/// the sign bits of four singles at `0x140002000`.
///
/// # Arguments
///
/// * `body` - The function's code, at most 0x60 bytes.
///
fn image(body: &[u8]) -> Program {
    let mut code = body.to_vec();
    code.resize(0x60, 0xcc);
    code.extend([0xf2, 0x48, 0x0f, 0x2a, 0xc1, 0xc3]); // ASM: cvtsi2sd xmm0,rcx; ret
    code.resize(0x70, 0xcc);
    code.extend([0xf3, 0x0f, 0x2a, 0xc1, 0xc3]); // ASM: cvtsi2ss xmm0,ecx; ret
    program64_with_data(&code, &[0, 0, 0, 0x80].repeat(4))
}

/// Decompiles the function `body` is in its [`image`].
///
/// # Arguments
///
/// * `body` - The function's code, at most 0x60 bytes.
///
/// # Returns
///
/// Its text, once a run of it and the replay agree with the machine.
fn checked(body: &[u8]) -> String {
    let p = image(body);
    replays_clean(&p, &Analysis::compute(&p), &[0x1_4000_1000]);
    runs_agree(&p, 0x1_4000_1000)
}

/// The bits of a `float` result are read back out of the `double` that a call
/// before it had the register declared as.
///
/// `*(uint32_t*)&xmm0` would be the low half of the widened number, 0 for 1.0f.
/// A `movd` reads the bits, or a store to the stack and an integer load, or a
/// `movd` to memory and a load.
#[test]
fn the_bits_of_a_float_result_in_a_double_are_the_singles() {
    let tails: [&[u8]; 3] = [
        &[0x66, 0x0f, 0x7e, 0xc0], // ASM: movd eax,xmm0
        &[
            0xf3, 0x0f, 0x11, 0x44, 0x24, 0x10, // ASM: movss [rsp+0x10],xmm0
            0x8b, 0x44, 0x24, 0x10, // ASM: mov eax,[rsp+0x10]
        ],
        &[
            0x66, 0x0f, 0x7e, 0x03, // ASM: movd [rbx],xmm0
            0x8b, 0x03, // ASM: mov eax,[rbx]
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
    let reads: [&[u8]; 4] = [
        &[0xf2, 0x0f, 0x11, 0x0a],       // ASM: movsd [rdx],xmm1
        &[0x66, 0x0f, 0xd6, 0x0a],       // ASM: movq [rdx],xmm1
        &[0x0f, 0x13, 0x0a],             // ASM: movlps [rdx],xmm1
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

/// A parameter spilled and reloaded as a single is one where it is declared
/// `float`, and the low half of a number where it is declared `double`.
#[test]
fn a_reloaded_parameter_is_a_single_only_where_it_is_declared_one() {
    let p = program64(&[
        0xf3, 0x0f, 0x11, 0x44, 0x24, 0x08, // ASM: movss [rsp+8],xmm0
        0xf3, 0x0f, 0x11, 0x4c, 0x24, 0x10, // ASM: movss [rsp+0x10],xmm1
        0xf2, 0x41, 0x0f, 0x10, 0x10, // ASM: movsd xmm2,[r8]
        0xf2, 0x0f, 0x58, 0xd2, // ASM: addsd xmm2,xmm2
        0xf2, 0x41, 0x0f, 0x11, 0x10, // ASM: movsd [r8],xmm2
        0xf3, 0x0f, 0x10, 0x54, 0x24, 0x08, // ASM: movss xmm2,[rsp+8]
        0x45, 0x85, 0xc9, // ASM: test r9d,r9d
        0x74, 0x06, // ASM: je 0x14000102b
        0xf3, 0x0f, 0x10, 0x54, 0x24, 0x10, // ASM: movss xmm2,[rsp+0x10]
        0x66, 0x0f, 0x7e, 0xd0, // ASM: movd eax,xmm2
        0xc3, // ASM: ret
    ]);
    for (scalar, halved) in [("float", false), ("double", true)] {
        let stated = format!("uint32_t pick({scalar} a, {scalar} b, double *c, uint32_t d)");
        let mut o = Overlay::default();
        let proto = Proto::parse(&stated).expect("the prototype parses");
        o.prototypes.insert(0x1_4000_1000, proto);
        let text = runs_agree_under(&p, &o, 0x1_4000_1000);
        let half = text.contains("*(uint64_t*)&a & 0xffffffff");
        assert_eq!(half, halved, "{text}");
    }
}

/// The mask a `cmpss` leaves is integer bits, not a single to convert back.
#[test]
fn a_compare_mask_in_a_double_is_not_converted() {
    let p = program64(&[
        0xf2, 0x0f, 0x10, 0x09, // ASM: movsd xmm1,[rcx]
        0xf2, 0x0f, 0x58, 0xc9, // ASM: addsd xmm1,xmm1
        0xf2, 0x0f, 0x11, 0x09, // ASM: movsd [rcx],xmm1
        0xf3, 0x0f, 0x10, 0x49, 0x08, // ASM: movss xmm1,[rcx+8]
        0xf3, 0x0f, 0xc2, 0x49, 0x0c, 0x01, // ASM: cmpltss xmm1,[rcx+0xc]
        0x85, 0xd2, // ASM: test edx,edx
        0x74, 0x02, // ASM: je 0x14000101d
        0x89, 0x11, // ASM: mov [rcx],edx
        0x66, 0x0f, 0x7e, 0xc8, // ASM: movd eax,xmm1
        0xc3, // ASM: ret
    ]);
    let text = decompiled(&p, 0x1_4000_1000);
    assert!(!text.contains("(float)"), "{text}");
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

/// Returns a body that calls with `rdx` kept in `rbx` over the 0x20 bytes a
/// callee may use, and gives both back.
///
/// # Arguments
///
/// * `body` - What runs between, from offset 8.
fn framed(body: &[u8]) -> Vec<u8> {
    let mut code = vec![
        0x53, // ASM: push rbx
        0x48, 0x83, 0xec, 0x20, // ASM: sub rsp,0x20
        0x48, 0x89, 0xd3, // ASM: mov rbx,rdx
    ];
    code.extend(body);
    code.extend([
        0x48, 0x83, 0xc4, 0x20, // ASM: add rsp,0x20
        0x5b, // ASM: pop rbx
        0xc3, // ASM: ret
    ]);
    code
}

/// A `double` result in a register that held a `float` result first is not
/// rounded.
///
/// `float xmm0` had C round the integer the second call converts to 24 bits.
#[test]
fn a_double_result_after_a_single_one_is_not_rounded() {
    let text = checked(&framed(&[
        0xe8, 0x63, 0x00, 0x00, 0x00, // ASM: call 0x140001070
        0xf3, 0x0f, 0x11, 0x03, // ASM: movss [rbx],xmm0
        0x48, 0x8b, 0x4b, 0x08, // ASM: mov rcx,[rbx+8]
        0xe8, 0x46, 0x00, 0x00, 0x00, // ASM: call 0x140001060
        0x83, 0x3b, 0x00, // ASM: cmp dword [rbx],0
        0x74, 0x06, // ASM: je 0x140001025
        0xc7, 0x03, 0x01, 0x00, 0x00, 0x00, // ASM: mov dword [rbx],1
        0xf2, 0x0f, 0x11, 0x43, 0x08, // ASM: movsd [rbx+8],xmm0
    ]));
    assert!(text.contains("double var1, var2;"), "{text}");
}

/// A `double` loaded into a register that held a single first is not rounded.
#[test]
fn a_double_loaded_over_a_single_is_not_rounded() {
    let text = checked(&[
        0xf3, 0x0f, 0x10, 0x49, 0x10, // ASM: movss xmm1,[rcx+0x10]
        0xf3, 0x0f, 0x58, 0xc9, // ASM: addss xmm1,xmm1
        0xf3, 0x0f, 0x11, 0x49, 0x10, // ASM: movss [rcx+0x10],xmm1
        0xf2, 0x0f, 0x10, 0x09, // ASM: movsd xmm1,[rcx]
        0x85, 0xd2, // ASM: test edx,edx
        0x74, 0x02, // ASM: je 0x140001018
        0x89, 0x11, // ASM: mov [rcx],edx
        0xf2, 0x0f, 0x11, 0x49, 0x08, // ASM: movsd [rcx+8],xmm1
        0xc3, // ASM: ret
    ]);
    assert!(text.contains("double var1;"), "{text}");
}

/// A whole copy of a `double` into a register that held a single first is not
/// rounded: `movaps` says no type, the value it copies does.
#[test]
fn a_double_copied_over_a_single_is_not_rounded() {
    let text = checked(&framed(&[
        0xf3, 0x0f, 0x10, 0x0a, // ASM: movss xmm1,[rdx]
        0xf3, 0x0f, 0x58, 0xc9, // ASM: addss xmm1,xmm1
        0xf3, 0x0f, 0x11, 0x0a, // ASM: movss [rdx],xmm1
        0xe8, 0x47, 0x00, 0x00, 0x00, // ASM: call 0x140001060
        0x0f, 0x28, 0xc8, // ASM: movaps xmm1,xmm0
        0x83, 0x3b, 0x00, // ASM: cmp dword [rbx],0
        0x74, 0x03, // ASM: je 0x140001024
        0x0f, 0x57, 0xc0, // ASM: xorps xmm0,xmm0
        0xf2, 0x0f, 0x11, 0x4b, 0x08, // ASM: movsd [rbx+8],xmm1
        0xf2, 0x0f, 0x11, 0x43, 0x10, // ASM: movsd [rbx+0x10],xmm0
    ]));
    assert!(!text.contains("float var"), "{text}");
}

/// A copy of a `double` that is zero on one path is one all the same.
#[test]
fn a_double_or_zero_copied_over_a_single_is_not_rounded() {
    let text = checked(&framed(&[
        0xf3, 0x0f, 0x10, 0x0a, // ASM: movss xmm1,[rdx]
        0xf3, 0x0f, 0x58, 0xc9, // ASM: addss xmm1,xmm1
        0xf3, 0x0f, 0x11, 0x0a, // ASM: movss [rdx],xmm1
        0x0f, 0x57, 0xc0, // ASM: xorps xmm0,xmm0
        0x83, 0x7b, 0x08, 0x00, // ASM: cmp dword [rbx+8],0
        0x74, 0x09, // ASM: je 0x140001026
        0x48, 0x8b, 0x4b, 0x18, // ASM: mov rcx,[rbx+0x18]
        0xe8, 0x3a, 0x00, 0x00, 0x00, // ASM: call 0x140001060
        0x0f, 0x28, 0xc8, // ASM: movaps xmm1,xmm0
        0x83, 0x3b, 0x00, // ASM: cmp dword [rbx],0
        0x74, 0x03, // ASM: je 0x140001031
        0x0f, 0x57, 0xc0, // ASM: xorps xmm0,xmm0
        0xf2, 0x0f, 0x11, 0x4b, 0x08, // ASM: movsd [rbx+8],xmm1
        0xf2, 0x0f, 0x11, 0x43, 0x10, // ASM: movsd [rbx+0x10],xmm0
    ]));
    assert!(!text.contains("float var"), "{text}");
}

/// Each product with a single in a register declared `double` is rounded to a
/// single, as the machine rounds it.
///
/// `x * xmm0 * xmm0` over a `double` kept the bits the first product drops.
#[test]
fn a_product_with_a_single_in_a_double_is_rounded_each_time() {
    let text = checked(&framed(&[
        0xe8, 0x53, 0x00, 0x00, 0x00, // ASM: call 0x140001060
        0xf2, 0x0f, 0x11, 0x43, 0x08, // ASM: movsd [rbx+8],xmm0
        0x8b, 0x0b, // ASM: mov ecx,[rbx]
        0xe8, 0x57, 0x00, 0x00, 0x00, // ASM: call 0x140001070
        0xf3, 0x0f, 0x10, 0x0b, // ASM: movss xmm1,[rbx]
        0xf3, 0x0f, 0x59, 0xc8, // ASM: mulss xmm1,xmm0
        0xf3, 0x0f, 0x59, 0xc8, // ASM: mulss xmm1,xmm0
        0xf3, 0x0f, 0x11, 0x0b, // ASM: movss [rbx],xmm1
    ]));
    assert!(text.contains("* (float)var2 * (float)var2"), "{text}");
}

/// A sign mask over a single in a register declared `double` negates it.
///
/// The mask's bits were once applied to the `double`, whose sign is elsewhere.
#[test]
fn a_single_in_a_double_is_negated_as_a_float() {
    let text = checked(&framed(&[
        0xe8, 0x53, 0x00, 0x00, 0x00, // ASM: call 0x140001060
        0xf2, 0x0f, 0x11, 0x43, 0x08, // ASM: movsd [rbx+8],xmm0
        0x8b, 0x0b, // ASM: mov ecx,[rbx]
        0xe8, 0x57, 0x00, 0x00, 0x00, // ASM: call 0x140001070
        0x0f, 0x57, 0x05, 0xe0, 0x0f, 0x00, 0x00, // ASM: xorps xmm0,[0x140002000]
        0xf3, 0x0f, 0x11, 0x03, // ASM: movss [rbx],xmm0
    ]));
    assert!(text.contains("-(float)var2"), "{text}");
}

/// A register only singles are written to stays a `float`, and nothing in it
/// is converted.
#[test]
fn a_register_of_singles_stays_a_float() {
    let text = checked(&[
        0xf3, 0x0f, 0x10, 0x09, // ASM: movss xmm1,[rcx]
        0xf3, 0x0f, 0x58, 0xc9, // ASM: addss xmm1,xmm1
        0x85, 0xd2, // ASM: test edx,edx
        0x74, 0x02, // ASM: je 0x14000100e
        0x89, 0x11, // ASM: mov [rcx],edx
        0xf3, 0x0f, 0x11, 0x49, 0x04, // ASM: movss [rcx+4],xmm1
        0xc3, // ASM: ret
    ]);
    assert!(text.contains("float var1;"), "{text}");
    assert!(!text.contains("(float)"), "{text}");
}

/// A copy of a single keeps its bits after the register it was copied from
/// takes another value: the copy's own note tells, not the variable's.
///
/// The text names `xmm0` for the copy until `xmm0` is written out. The copy is
/// a whole or a scalar move, or a reload of the stack.
#[test]
fn a_copy_of_a_single_outlives_the_register_it_names() {
    let copies: [&[u8]; 3] = [
        &[0x0f, 0x28, 0xc8],       // ASM: movaps xmm1,xmm0
        &[0xf3, 0x0f, 0x10, 0xc8], // ASM: movss xmm1,xmm0
        &[
            0xf3, 0x0f, 0x11, 0x44, 0x24, 0x10, // ASM: movss [rsp+0x10],xmm0
            0xf3, 0x0f, 0x10, 0x4c, 0x24, 0x10, // ASM: movss xmm1,[rsp+0x10]
        ],
    ];
    let ends: [&[u8]; 2] = [
        &[],
        &[0xf3, 0x0f, 0x10, 0x4b, 0x04], // ASM: movss xmm1,[rbx+4]
    ];
    for copy in copies {
        for end in ends {
            let mut body = vec![
                0x8b, 0x0b, // ASM: mov ecx,[rbx]
                0xe8, 0x61, 0x00, 0x00, 0x00, // ASM: call 0x140001070
            ];
            body.extend(copy);
            body.extend([
                0xf2, 0x0f, 0x10, 0x43, 0x08, // ASM: movsd xmm0,[rbx+8]
                0x66, 0x0f, 0x7e, 0xc8, // ASM: movd eax,xmm1
                0xf2, 0x0f, 0x11, 0x43, 0x10, // ASM: movsd [rbx+0x10],xmm0
            ]);
            body.extend(end);
            let text = checked(&framed(&body));
            assert!(text.contains(".from = (float)"), "{text}");
            assert!(!text.contains("*(uint32_t*)&"), "{text}");
        }
    }
}

/// A single spilled to the stack is read back as its bits after its register
/// takes another value.
#[test]
fn a_spilled_single_outlives_its_register() {
    let text = checked(&framed(&[
        0x8b, 0x0b, // ASM: mov ecx,[rbx]
        0xe8, 0x61, 0x00, 0x00, 0x00, // ASM: call 0x140001070
        0xf3, 0x0f, 0x11, 0x44, 0x24, 0x10, // ASM: movss [rsp+0x10],xmm0
        0xf2, 0x0f, 0x10, 0x43, 0x08, // ASM: movsd xmm0,[rbx+8]
        0x8b, 0x44, 0x24, 0x10, // ASM: mov eax,[rsp+0x10]
        0xf2, 0x0f, 0x11, 0x43, 0x10, // ASM: movsd [rbx+0x10],xmm0
    ]));
    assert!(text.contains(".from = (float)"), "{text}");
    assert!(!text.contains("*(uint32_t*)&"), "{text}");
}

/// A product with a copy of a single is one of singles after the register it
/// was copied from takes a double.
#[test]
fn a_product_with_a_copy_of_a_single_is_one_of_singles() {
    let text = checked(&framed(&[
        0x8b, 0x0b, // ASM: mov ecx,[rbx]
        0xe8, 0x61, 0x00, 0x00, 0x00, // ASM: call 0x140001070
        0x0f, 0x28, 0xc8, // ASM: movaps xmm1,xmm0
        0xf2, 0x0f, 0x10, 0x43, 0x08, // ASM: movsd xmm0,[rbx+8]
        0xf3, 0x0f, 0x59, 0xc9, // ASM: mulss xmm1,xmm1
        0xf2, 0x0f, 0x11, 0x43, 0x10, // ASM: movsd [rbx+0x10],xmm0
        0xf3, 0x0f, 0x11, 0x4b, 0x04, // ASM: movss [rbx+4],xmm1
    ]));
    assert!(text.contains("(float)var1 * (float)var1"), "{text}");
}

/// A `float` parameter copied whole into a register declared `double` is a
/// single there, as one loaded on the other path is.
#[test]
fn a_float_parameter_copied_into_a_double_is_a_single() {
    let text = checked(&[
        0xf3, 0x0f, 0x10, 0x0a, // ASM: movss xmm1,[rdx]
        0xf3, 0x0f, 0x58, 0xc8, // ASM: addss xmm1,xmm0
        0xf3, 0x0f, 0x11, 0x0a, // ASM: movss [rdx],xmm1
        0xf2, 0x0f, 0x10, 0x4a, 0x08, // ASM: movsd xmm1,[rdx+8]
        0xf2, 0x0f, 0x11, 0x4a, 0x10, // ASM: movsd [rdx+0x10],xmm1
        0x0f, 0x28, 0xc8, // ASM: movaps xmm1,xmm0
        0x83, 0x7a, 0x18, 0x00, // ASM: cmp dword [rdx+0x18],0
        0x74, 0x05, // ASM: je 0x140001024
        0xf3, 0x0f, 0x10, 0x4a, 0x1c, // ASM: movss xmm1,[rdx+0x1c]
        0x66, 0x0f, 0x7e, 0xc8, // ASM: movd eax,xmm1
        0xc3, // ASM: ret
    ]);
    assert!(text.contains(".from = (float)"), "{text}");
}

/// A packed operation reads a single in a `double` as the single, in the
/// lowest of four lanes.
///
/// The run of the text leaves vectors out, so the text is what is checked.
#[test]
fn a_packed_operation_reads_a_single_in_a_double_as_one() {
    let p = image(&framed(&[
        0x8b, 0x0b, // ASM: mov ecx,[rbx]
        0xe8, 0x61, 0x00, 0x00, 0x00, // ASM: call 0x140001070
        0x0f, 0x14, 0xc0, // ASM: unpcklps xmm0,xmm0
        0x0f, 0x5a, 0xc0, // ASM: cvtps2pd xmm0,xmm0
        0xf2, 0x0f, 0x58, 0x43, 0x08, // ASM: addsd xmm0,[rbx+8]
        0xf2, 0x0f, 0x11, 0x43, 0x10, // ASM: movsd [rbx+0x10],xmm0
    ]));
    let text = decompiled(&p, 0x1_4000_1000);
    assert!(text.contains("(f32x4)(f32x4){(float)var1}"), "{text}");
    assert!(!text.contains("(f32x4)var1"), "{text}");
}

/// A `movd` after a call to an unknown function says that its result is a
/// single, in a register another result has declared `double`.
#[test]
fn a_result_whose_bits_are_moved_is_a_single() {
    let p = program64(&framed(&[
        0xff, 0x13, // ASM: call [rbx]
        0xf2, 0x0f, 0x58, 0xc0, // ASM: addsd xmm0,xmm0
        0xf2, 0x0f, 0x11, 0x43, 0x10, // ASM: movsd [rbx+0x10],xmm0
        0xff, 0x53, 0x08, // ASM: call [rbx+8]
        0x66, 0x0f, 0x7e, 0xc0, // ASM: movd eax,xmm0
    ]));
    let text = decompiled(&p, 0x1_4000_1000);
    assert!(text.contains(".from = (float)"), "{text}");
}

/// A `float` instruction after a call that does not read the result is no
/// proof that the result is a single: the low half of `xmm0` stays that.
#[test]
fn a_single_operation_beside_a_result_does_not_type_it() {
    let p = program64(&framed(&[
        0xf2, 0x0f, 0x10, 0x43, 0x18, // ASM: movsd xmm0,[rbx+0x18]
        0xf2, 0x0f, 0x58, 0xc0, // ASM: addsd xmm0,xmm0
        0xf2, 0x0f, 0x11, 0x43, 0x10, // ASM: movsd [rbx+0x10],xmm0
        0xff, 0x13, // ASM: call [rbx]
        0xf3, 0x0f, 0x51, 0xce, // ASM: sqrtss xmm1,xmm6
        0xf3, 0x0f, 0x11, 0x4b, 0x20, // ASM: movss [rbx+0x20],xmm1
        0x66, 0x0f, 0x7e, 0x43, 0x24, // ASM: movd [rbx+0x24],xmm0
    ]));
    let text = decompiled(&p, 0x1_4000_1000);
    assert!(!text.contains("(float)var1"), "{text}");
}

/// A sign mask at the head of a loop negates the double the loop brings
/// around, though the first lift of it sees only the zero before the loop.
///
/// That lift left integer bits, and `uint64_t xmm0` had C round each sum to an
/// integer.
#[test]
fn a_mask_before_the_double_a_loop_brings_negates_it() {
    let loops = [
        0x0f, 0x57, 0xc0, // ASM: xorps xmm0,xmm0
        0x66, 0x0f, 0x57, 0x05, 0xf5, 0x0f, 0x00, 0x00, // ASM: xorpd xmm0,[0x140002000]
        0xf2, 0x0f, 0x58, 0x01, // ASM: addsd xmm0,[rcx]
        0x48, 0x83, 0xc1, 0x08, // ASM: add rcx,8
        0xff, 0xca, // ASM: dec edx
        0x75, 0xec, // ASM: jne 0x140001003
        0xc3, // ASM: ret
    ];
    let mut after_a_single = vec![
        0xf3, 0x0f, 0x10, 0x01, // ASM: movss xmm0,[rcx]
        0xf3, 0x0f, 0x58, 0xc0, // ASM: addss xmm0,xmm0
        0xf3, 0x0f, 0x11, 0x01, // ASM: movss [rcx],xmm0
        0xf2, 0x0f, 0x10, 0x41, 0x08, // ASM: movsd xmm0,[rcx+8]
        0xf2, 0x0f, 0x11, 0x41, 0x10, // ASM: movsd [rcx+0x10],xmm0
    ];
    let disp = after_a_single.len() + 7;
    after_a_single.extend(loops);
    after_a_single[disp] -= 22;
    for mut code in [loops.to_vec(), after_a_single] {
        code.resize(0x60, 0xcc);
        let p = program64_with_data(&code, &[0, 0, 0, 0, 0, 0, 0, 0x80].repeat(2));
        let text = decompiled(&p, 0x1_4000_1000);
        assert!(text.contains("*(double*)"), "{text}");
        assert!(!text.contains("0x8000000000000000"), "{text}");
    }
}

/// A scalar move that keeps the bits above its lane takes the single out of
/// the `double` that holds it.
///
/// The replay reads the register's 32 bits for either spelling, so the text is
/// what is checked.
#[test]
fn a_single_moved_under_kept_bits_is_read_as_one() {
    let p = image(&framed(&[
        0x8b, 0x0b, // ASM: mov ecx,[rbx]
        0xe8, 0x61, 0x00, 0x00, 0x00, // ASM: call 0x140001070
        0x0f, 0x28, 0x4b, 0x20, // ASM: movaps xmm1,[rbx+0x20]
        0xf3, 0x0f, 0x10, 0xc8, // ASM: movss xmm1,xmm0
        0x0f, 0x29, 0x4b, 0x20, // ASM: movaps [rbx+0x20],xmm1
        0xf2, 0x0f, 0x10, 0x43, 0x08, // ASM: movsd xmm0,[rbx+8]
        0xf2, 0x0f, 0x11, 0x43, 0x10, // ASM: movsd [rbx+0x10],xmm0
    ]));
    let text = decompiled(&p, 0x1_4000_1000);
    assert!(text.contains("(float)var1"), "{text}");
}

/// A single moved after a call that does not read the result is no reason to
/// declare the result `float`: a store of all 64 bits would round it.
#[test]
fn a_single_moved_beside_a_result_does_not_round_it() {
    let p = program64(&framed(&[
        0xff, 0x13, // ASM: call [rbx]
        0xf3, 0x0f, 0x10, 0x4b, 0x20, // ASM: movss xmm1,[rbx+0x20]
        0xf3, 0x0f, 0x11, 0x4b, 0x24, // ASM: movss [rbx+0x24],xmm1
        0xf2, 0x0f, 0x11, 0x43, 0x10, // ASM: movsd [rbx+0x10],xmm0
    ]));
    let text = decompiled(&p, 0x1_4000_1000);
    assert!(text.contains("double var1;"), "{text}");
}

/// A whole store of a register that holds a `float` stores its bits.
///
/// `uint128_t local = xmm0` had C convert the number, and the reload of the
/// low 32 bits read an integer.
#[test]
fn a_whole_spill_of_a_float_stores_its_bits() {
    let p = image(&framed(&[
        0x8b, 0x0b, // ASM: mov ecx,[rbx]
        0xe8, 0x61, 0x00, 0x00, 0x00, // ASM: call 0x140001070
        0x0f, 0x29, 0x44, 0x24, 0x10, // ASM: movaps [rsp+0x10],xmm0
        0xf3, 0x0f, 0x10, 0x4c, 0x24, 0x10, // ASM: movss xmm1,[rsp+0x10]
        0xf3, 0x0f, 0x11, 0x4b, 0x04, // ASM: movss [rbx+4],xmm1
    ]));
    let text = decompiled(&p, 0x1_4000_1000);
    let bits = ["*(uint32_t*)&", "uint32_t to;"];
    assert!(bits.iter().any(|b| text.contains(b)), "{text}");
}

/// A single in a `double` stored wider than it is, to memory whole or to the
/// stack by `movsd`, is stored as its bits.
///
/// The bits above it are not known, so the text is what is checked.
#[test]
fn a_single_in_a_double_is_stored_wider_as_its_bits() {
    let stores: [&[u8]; 2] = [
        &[
            0x0f, 0x29, 0x43, 0x20, // ASM: movaps [rbx+0x20],xmm0
            0xf2, 0x0f, 0x10, 0x43, 0x08, // ASM: movsd xmm0,[rbx+8]
        ],
        &[
            0xf2, 0x0f, 0x11, 0x44, 0x24, 0x10, // ASM: movsd [rsp+0x10],xmm0
            0xf2, 0x0f, 0x10, 0x43, 0x08, // ASM: movsd xmm0,[rbx+8]
            0x8b, 0x44, 0x24, 0x10, // ASM: mov eax,[rsp+0x10]
        ],
    ];
    for store in stores {
        let mut body = vec![
            0x8b, 0x0b, // ASM: mov ecx,[rbx]
            0xe8, 0x61, 0x00, 0x00, 0x00, // ASM: call 0x140001070
        ];
        body.extend(store);
        body.extend([0xf2, 0x0f, 0x11, 0x43, 0x10]); // ASM: movsd [rbx+0x10],xmm0
        let text = decompiled(&image(&framed(&body)), 0x1_4000_1000);
        assert!(text.contains(".from = (float)"), "{text}");
    }
}
