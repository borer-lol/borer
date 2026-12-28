//! Frame addresses handed to a call: the stores the callee may read are
//! written before it.

use borer_engine::analysis::Analysis;
use borer_engine::program::Arch;

use crate::decompiled::{program64, replays_clean};
use crate::raw;
use crate::values::overlaps::{lifted, lifted_words, ordered};

/// An argument register that holds a frame address each path chose hands it
/// to the callee, though the block that calls gives it no value.
#[test]
fn a_store_is_written_out_before_a_call_given_the_address_a_path_chose() {
    let p = program64(&[
        0x48, 0x83, 0xec, 0x78, // ASM: sub rsp,0x78
        0x48, 0x8d, 0x4c, 0x24, 0x60, // ASM: lea rcx,[rsp+0x60]
        0x48, 0x85, 0xd2, // ASM: test rdx,rdx
        0x74, 0x05, // ASM: je 0x140001013
        0x48, 0x8d, 0x4c, 0x24, 0x68, // ASM: lea rcx,[rsp+0x68]
        0x4c, 0x89, 0x44, 0x24, 0x68, // ASM: mov [rsp+0x68],r8
        0xe8, 0x05, 0x00, 0x00, 0x00, // ASM: call 0x140001022
        0x48, 0x83, 0xc4, 0x78, // ASM: add rsp,0x78
        0xc3, // ASM: ret
        0x48, 0x8b, 0x01, // ASM: mov rax,[rcx]
        0xc3, // ASM: ret
    ]);
    let text = lifted(&p, 0x1_4000_1000);
    ordered(&text, "local_8 = a3;", "sub_140001022(");
    replays_clean(&p, &Analysis::compute(&p), &[0x1_4000_1000]);
    let code = [
        0x83, 0xec, 0x20, // ASM: sub esp,0x20
        0x8d, 0x4c, 0x24, 0x10, // ASM: lea ecx,[esp+0x10]
        0x83, 0x7c, 0x24, 0x24, 0x00, // ASM: cmp dword [esp+0x24],0
        0x74, 0x04, // ASM: je 0x401012
        0x8d, 0x4c, 0x24, 0x14, // ASM: lea ecx,[esp+0x14]
        0x8b, 0x44, 0x24, 0x28, // ASM: mov eax,[esp+0x28]
        0x89, 0x44, 0x24, 0x14, // ASM: mov [esp+0x14],eax
        0xe8, 0x04, 0x00, 0x00, 0x00, // ASM: call 0x401023
        0x83, 0xc4, 0x20, // ASM: add esp,0x20
        0xc3, // ASM: ret
        0x8b, 0x01, // ASM: mov eax,[ecx]
        0xc3, // ASM: ret
    ];
    let text = lifted(&raw::image(Arch::X86, &code, &[]), 0x40_1000);
    ordered(&text, "local_8 = a2;", "sub_401023(");
}

/// A call given an address a loop moved may read what the loop passed over:
/// from its start up when the loop steps up, anywhere when it steps down.
#[test]
fn a_store_is_written_out_before_a_call_given_the_address_a_loop_moved() {
    let up = program64(&[
        0x48, 0x83, 0xec, 0x78, // ASM: sub rsp,0x78
        0x48, 0x8d, 0x44, 0x24, 0x60, // ASM: lea rax,[rsp+0x60]
        0x48, 0x89, 0x08, // ASM: mov [rax],rcx
        0x48, 0x83, 0xc0, 0x08, // ASM: add rax,8
        0x48, 0xff, 0xc9, // ASM: dec rcx
        0x75, 0xf4, // ASM: jne 0x140001009
        0x48, 0x89, 0x54, 0x24, 0x70, // ASM: mov [rsp+0x70],rdx
        0x4c, 0x89, 0x44, 0x24, 0x40, // ASM: mov [rsp+0x40],r8
        0x48, 0x89, 0xc1, // ASM: mov rcx,rax
        0xe8, 0x05, 0x00, 0x00, 0x00, // ASM: call 0x14000102c
        0x48, 0x83, 0xc4, 0x78, // ASM: add rsp,0x78
        0xc3, // ASM: ret
        0x48, 0x8b, 0x01, // ASM: mov rax,[rcx]
        0xc3, // ASM: ret
    ]);
    let text = lifted(&up, 0x1_4000_1000);
    ordered(&text, "local_0 = a2;", "sub_14000102c(");
    assert!(text.contains("&local_10 escapes"), "{text}");
    assert!(!text.contains("local_30 = "), "{text}");
    let down = program64(&[
        0x48, 0x83, 0xec, 0x78, // ASM: sub rsp,0x78
        0x48, 0x8d, 0x44, 0x24, 0x70, // ASM: lea rax,[rsp+0x70]
        0x48, 0x83, 0xe8, 0x08, // ASM: sub rax,8
        0x48, 0x89, 0x08, // ASM: mov [rax],rcx
        0x48, 0xff, 0xc9, // ASM: dec rcx
        0x75, 0xf4, // ASM: jne 0x140001009
        0x48, 0x89, 0x54, 0x24, 0x60, // ASM: mov [rsp+0x60],rdx
        0x48, 0x89, 0xc1, // ASM: mov rcx,rax
        0xe8, 0x05, 0x00, 0x00, 0x00, // ASM: call 0x140001027
        0x48, 0x83, 0xc4, 0x78, // ASM: add rsp,0x78
        0xc3, // ASM: ret
        0x48, 0x8b, 0x01, // ASM: mov rax,[rcx]
        0xc3, // ASM: ret
    ]);
    let text = lifted(&down, 0x1_4000_1000);
    ordered(&text, "local_10 = a2;", "sub_140001027(");
    for p in [up, down] {
        replays_clean(&p, &Analysis::compute(&p), &[0x1_4000_1000]);
    }
}

/// So may a call given a written out address with an unbounded index, which
/// may be negative.
#[test]
fn a_store_is_written_out_before_a_call_given_an_address_with_no_floor() {
    let p = program64(&[
        0x48, 0x83, 0xec, 0x78, // ASM: sub rsp,0x78
        0x48, 0x8d, 0x44, 0xd4, 0x60, // ASM: lea rax,[rsp+rdx*8+0x60]
        0x48, 0x85, 0xc9, // ASM: test rcx,rcx
        0x74, 0x05, // ASM: je 0x140001013
        0x48, 0x8d, 0x44, 0x24, 0x68, // ASM: lea rax,[rsp+0x68]
        0x4c, 0x89, 0x44, 0x24, 0x50, // ASM: mov [rsp+0x50],r8
        0x48, 0x89, 0xc1, // ASM: mov rcx,rax
        0xe8, 0x05, 0x00, 0x00, 0x00, // ASM: call 0x140001025
        0x48, 0x83, 0xc4, 0x78, // ASM: add rsp,0x78
        0xc3, // ASM: ret
        0x48, 0x8b, 0x01, // ASM: mov rax,[rcx]
        0xc3, // ASM: ret
    ]);
    let text = lifted(&p, 0x1_4000_1000);
    ordered(&text, "local_20 = a3;", "sub_140001025(");
    replays_clean(&p, &Analysis::compute(&p), &[0x1_4000_1000]);
}

/// So may a call given a frame address an unbounded index was taken off.
#[test]
fn a_store_is_written_out_before_a_call_given_an_address_less_an_index() {
    let p = program64(&[
        0x48, 0x83, 0xec, 0x78, // ASM: sub rsp,0x78
        0x48, 0x8d, 0x4c, 0x24, 0x70, // ASM: lea rcx,[rsp+0x70]
        0x4c, 0x89, 0x44, 0x24, 0x60, // ASM: mov [rsp+0x60],r8
        0x48, 0xc1, 0xe2, 0x03, // ASM: shl rdx,3
        0x48, 0x29, 0xd1, // ASM: sub rcx,rdx
        0xe8, 0x05, 0x00, 0x00, 0x00, // ASM: call 0x14000101f
        0x48, 0x83, 0xc4, 0x78, // ASM: add rsp,0x78
        0xc3, // ASM: ret
        0x48, 0x8b, 0x01, // ASM: mov rax,[rcx]
        0xc3, // ASM: ret
    ]);
    let text = lifted(&p, 0x1_4000_1000);
    ordered(&text, "local_10 = a3;", "sub_14000101f(");
    replays_clean(&p, &Analysis::compute(&p), &[0x1_4000_1000]);
}

/// A store through a frame address hands the address to nobody, so no call
/// may read the frame on its account and no note says one may.
#[test]
fn a_store_through_a_frame_address_leaks_nothing() {
    let p = program64(&[
        0x48, 0x83, 0xec, 0x28, // ASM: sub rsp,0x28
        0x48, 0x8d, 0x04, 0x24, // ASM: lea rax,[rsp]
        0x48, 0x89, 0x08, // ASM: mov [rax],rcx
        0x48, 0x83, 0xc0, 0x08, // ASM: add rax,8
        0x48, 0xff, 0xc9, // ASM: dec rcx
        0x75, 0xf4, // ASM: jne 0x140001008
        0x48, 0x8b, 0x04, 0x24, // ASM: mov rax,[rsp]
        0x48, 0x83, 0xc4, 0x28, // ASM: add rsp,0x28
        0xc3, // ASM: ret
    ]);
    let arm = [
        0xe24d_d010, // ASM: sub sp, sp, #0x10
        0xe202_2001, // ASM: and r2, r2, #1
        0xe08d_3102, // ASM: add r3, sp, r2, lsl #2
        0xe350_0000, // ASM: cmp r0, #0
        0x1583_1000, // ASM: strne r1, [r3]
        0xe59d_0000, // ASM: ldr r0, [sp]
        0xe28d_d010, // ASM: add sp, sp, #0x10
        0xe12f_ff1e, // ASM: bx lr
    ];
    let arm64 = [
        0xd100_43ff, // ASM: sub sp, sp, #0x10
        0x9240_0042, // ASM: and x2, x2, #1
        0x8b22_6fe3, // ASM: add x3, sp, x2, lsl #3
        0xc8a1_7c60, // ASM: cas x1, x0, [x3]
        0xf940_03e0, // ASM: ldr x0, [sp]
        0x9100_43ff, // ASM: add sp, sp, #0x10
        0xd65f_03c0, // ASM: ret
    ];
    for (text, store) in [
        (lifted(&p, 0x1_4000_1000), "*(uint"),
        (lifted_words(Arch::Arm, &arm), "[a3 & 1] = a2;"),
        (lifted_words(Arch::Arm64, &arm64), "[a3 & 1] = a1;"),
    ] {
        ordered(&text, store, "return ");
        assert!(!text.contains("escapes"), "{text}");
    }
}

/// Returns the lifted text of a 32-bit function that hands a callee, twice, a
/// local's address or the one at `[esp+other]`, and returns its first
/// parameter as read between the calls.
///
/// # Arguments
///
/// * `other` - The displacement: `0x1c` is the first parameter's own, `0x0c`
///   another local's.
fn between_calls_given(other: u8) -> String {
    let code = [
        0x56, // ASM: push esi
        0x53, // ASM: push ebx
        0x83, 0xec, 0x10, // ASM: sub esp,0x10
        0x8d, 0x74, 0x24, 0x08, // ASM: lea esi,[esp+8]
        0x83, 0x7c, 0x24, 0x20, 0x00, // ASM: cmp dword [esp+0x20],0
        0x74, 0x04, // ASM: je 0x401014
        0x8d, 0x74, 0x24, other, // ASM: lea esi,[esp+other]
        0x56,  // ASM: push esi
        0xe8, 0x18, 0x00, 0x00, 0x00, // ASM: call 0x401032
        0x83, 0xc4, 0x04, // ASM: add esp,4
        0x8b, 0x5c, 0x24, 0x1c, // ASM: mov ebx,[esp+0x1c]
        0x56, // ASM: push esi
        0xe8, 0x0b, 0x00, 0x00, 0x00, // ASM: call 0x401032
        0x83, 0xc4, 0x04, // ASM: add esp,4
        0x89, 0xd8, // ASM: mov eax,ebx
        0x83, 0xc4, 0x10, // ASM: add esp,0x10
        0x5b, // ASM: pop ebx
        0x5e, // ASM: pop esi
        0xc3, // ASM: ret
        0x8b, 0x44, 0x24, 0x04, // ASM: mov eax,[esp+4]
        0xff, 0x00, // ASM: inc dword [eax]
        0xc3, // ASM: ret
    ];
    lifted(&raw::image(Arch::X86, &code, &[]), 0x40_1000)
}

/// An address that is a local's on one path and a parameter's on the other
/// lets the callee change the parameter too, and two locals' let it not.
#[test]
fn an_address_of_a_local_or_a_parameter_reaches_both() {
    let text = between_calls_given(0x1c);
    ordered(&text, "ebx = a1;", "sub_401032(");
    assert!(text.contains("return ebx;"), "{text}");
    let text = between_calls_given(0x0c);
    assert!(text.contains("return a1;"), "{text}");
    assert!(!text.contains("ebx = "), "{text}");
}
