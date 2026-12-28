//! Accesses through a frame address a stack slot holds: the slots they may
//! touch are written out before them, and no other.

use borer_engine::analysis::render::run_tsv;
use borer_engine::analysis::{Analysis, Overlay};
use borer_engine::program::{Arch, Program};

use super::overlaps::{lifted, lifted_words, ordered};
use crate::a32::thumb::agreed_in;
use crate::a32_image::Code;
use crate::decompiled::{program64, replays_clean, runs_agree};
use crate::raw;

/// Returns an x64 function that stores one at `[rsp+at]`, two through a
/// pointer kept at `[rsp+0x28]`, which each path gives another frame address,
/// and returns the first slot.
///
/// # Arguments
///
/// * `at` - The slot's displacement: `0x20` is one the pointer may name,
///   `0x08` one below both.
fn past_a_store_through_a_slot(at: u8) -> Vec<u8> {
    vec![
        0x48, 0x83, 0xec, 0x38, // ASM: sub rsp,0x38
        0x48, 0xc7, 0x44, 0x24, at, 0x01, 0x00, 0x00, 0x00, // ASM: mov qword [rsp+at],1
        0x48, 0x8d, 0x44, 0x24, 0x20, // ASM: lea rax,[rsp+0x20]
        0x48, 0x89, 0x44, 0x24, 0x28, // ASM: mov [rsp+0x28],rax
        0x48, 0x85, 0xc9, // ASM: test rcx,rcx
        0x74, 0x0a, // ASM: je 0x140001026
        0x48, 0x8d, 0x44, 0x24, 0x10, // ASM: lea rax,[rsp+0x10]
        0x48, 0x89, 0x44, 0x24, 0x28, // ASM: mov [rsp+0x28],rax
        0x48, 0x8b, 0x44, 0x24, 0x28, // ASM: mov rax,[rsp+0x28]
        0x48, 0xc7, 0x00, 0x02, 0x00, 0x00, 0x00, // ASM: mov qword [rax],2
        0x48, 0x8b, 0x44, 0x24, at, // ASM: mov rax,[rsp+at]
        0x48, 0x83, 0xc4, 0x38, // ASM: add rsp,0x38
        0xc3, // ASM: ret
    ]
}

/// A slot the pointer may name is written before the store and read after it.
#[test]
fn a_store_through_a_pointer_a_slot_holds_is_seen_by_a_later_read() {
    let p = program64(&past_a_store_through_a_slot(0x20));
    let text = lifted(&p, 0x1_4000_1000);
    ordered(&text, "local_10 = 1;", " = 2;");
    assert!(text.contains("return local_10;"), "{text}");
    runs_agree(&p, 0x1_4000_1000);
}

/// A slot below both addresses is out of the pointer's reach, so its value
/// needs no line.
#[test]
fn a_slot_below_the_pointer_a_slot_holds_is_not_written_for_it() {
    let p = program64(&past_a_store_through_a_slot(0x08));
    let text = lifted(&p, 0x1_4000_1000);
    assert!(text.contains("return 1;"), "{text}");
    assert!(!text.contains("local_28"), "{text}");
    runs_agree(&p, 0x1_4000_1000);
}

/// So it is in 32-bit code.
#[test]
fn a_32_bit_store_through_a_pointer_a_slot_holds_is_seen() {
    let code = [
        0x83, 0xec, 0x20, // ASM: sub esp,0x20
        0xc7, 0x44, 0x24, 0x10, 0x01, 0x00, 0x00, 0x00, // ASM: mov dword [esp+0x10],1
        0x8d, 0x44, 0x24, 0x10, // ASM: lea eax,[esp+0x10]
        0x89, 0x44, 0x24, 0x14, // ASM: mov [esp+0x14],eax
        0x83, 0x7c, 0x24, 0x24, 0x00, // ASM: cmp dword [esp+0x24],0
        0x74, 0x08, // ASM: je 0x401022
        0x8d, 0x44, 0x24, 0x08, // ASM: lea eax,[esp+8]
        0x89, 0x44, 0x24, 0x14, // ASM: mov [esp+0x14],eax
        0x8b, 0x44, 0x24, 0x14, // ASM: mov eax,[esp+0x14]
        0xc7, 0x00, 0x02, 0x00, 0x00, 0x00, // ASM: mov dword [eax],2
        0x8b, 0x44, 0x24, 0x10, // ASM: mov eax,[esp+0x10]
        0x83, 0xc4, 0x20, // ASM: add esp,0x20
        0xc3, // ASM: ret
    ];
    let text = lifted(&raw::image(Arch::X86, &code, &[]), 0x40_1000);
    ordered(&text, "local_c = 1;", " = 2;");
    assert!(text.contains("return local_c;"), "{text}");
}

/// A load through the pointer reads the stores made since it was set.
#[test]
fn a_store_is_written_out_before_a_load_through_a_pointer_a_slot_holds() {
    let p = program64(&[
        0x48, 0x83, 0xec, 0x38, // ASM: sub rsp,0x38
        0x48, 0x8d, 0x44, 0x24, 0x20, // ASM: lea rax,[rsp+0x20]
        0x48, 0x89, 0x44, 0x24, 0x28, // ASM: mov [rsp+0x28],rax
        0x48, 0x85, 0xc9, // ASM: test rcx,rcx
        0x74, 0x0a, // ASM: je 0x14000101d
        0x48, 0x8d, 0x44, 0x24, 0x10, // ASM: lea rax,[rsp+0x10]
        0x48, 0x89, 0x44, 0x24, 0x28, // ASM: mov [rsp+0x28],rax
        0x4c, 0x89, 0x44, 0x24, 0x10, // ASM: mov [rsp+0x10],r8
        0x48, 0x89, 0x54, 0x24, 0x20, // ASM: mov [rsp+0x20],rdx
        0x48, 0x8b, 0x44, 0x24, 0x28, // ASM: mov rax,[rsp+0x28]
        0x48, 0x8b, 0x00, // ASM: mov rax,[rax]
        0x48, 0x83, 0xc4, 0x38, // ASM: add rsp,0x38
        0xc3, // ASM: ret
    ]);
    let text = lifted(&p, 0x1_4000_1000);
    ordered(&text, "local_20 = a3;", "return ");
    ordered(&text, "local_10 = a2;", "return ");
    replays_clean(&p, &Analysis::compute(&p), &[0x1_4000_1000]);
    runs_agree(&p, 0x1_4000_1000);
}

/// A slot that holds a pointer a loop steps holds it still after a store
/// through it, so the second turn's store is seen as the first is.
#[test]
fn a_pointer_a_slot_holds_outlives_the_store_through_it() {
    let p = program64(&[
        0x48, 0x83, 0xec, 0x38, // ASM: sub rsp,0x38
        0x48, 0x8d, 0x44, 0x24, 0x10, // ASM: lea rax,[rsp+0x10]
        0x48, 0x89, 0x44, 0x24, 0x28, // ASM: mov [rsp+0x28],rax
        0x48, 0xc7, 0x44, 0x24, 0x18, 0x01, 0x00, 0x00, 0x00, // ASM: mov qword [rsp+0x18],1
        0xba, 0x02, 0x00, 0x00, 0x00, // ASM: mov edx,2
        0x48, 0x8b, 0x44, 0x24, 0x28, // ASM: mov rax,[rsp+0x28]
        0x48, 0x89, 0x08, // ASM: mov [rax],rcx
        0x48, 0x83, 0x44, 0x24, 0x28, 0x08, // ASM: add qword [rsp+0x28],8
        0x48, 0xff, 0xca, // ASM: dec rdx
        0x75, 0xed, // ASM: jne 0x14000101c
        0x48, 0x8b, 0x44, 0x24, 0x18, // ASM: mov rax,[rsp+0x18]
        0x48, 0x83, 0xc4, 0x38, // ASM: add rsp,0x38
        0xc3, // ASM: ret
    ]);
    let text = lifted(&p, 0x1_4000_1000);
    assert!(text.contains("return local_18;"), "{text}");
    runs_agree(&p, 0x1_4000_1000);
}

/// A pointer the caller passed names no slot, so keeping it in one costs the
/// pending store beside it no line.
#[test]
fn a_store_through_a_parameter_a_slot_holds_writes_no_slot() {
    let p = program64(&[
        0x48, 0x83, 0xec, 0x38, // ASM: sub rsp,0x38
        0x48, 0xc7, 0x44, 0x24, 0x20, 0x01, 0x00, 0x00, 0x00, // ASM: mov qword [rsp+0x20],1
        0x48, 0x89, 0x4c, 0x24, 0x28, // ASM: mov [rsp+0x28],rcx
        0x4d, 0x85, 0xc0, // ASM: test r8,r8
        0x74, 0x05, // ASM: je 0x14000101c
        0x48, 0x89, 0x54, 0x24, 0x28, // ASM: mov [rsp+0x28],rdx
        0x48, 0x8b, 0x44, 0x24, 0x28, // ASM: mov rax,[rsp+0x28]
        0x48, 0xc7, 0x00, 0x02, 0x00, 0x00, 0x00, // ASM: mov qword [rax],2
        0x48, 0x8b, 0x44, 0x24, 0x20, // ASM: mov rax,[rsp+0x20]
        0x48, 0x83, 0xc4, 0x38, // ASM: add rsp,0x38
        0xc3, // ASM: ret
    ]);
    let text = lifted(&p, 0x1_4000_1000);
    assert!(text.contains("return 1;"), "{text}");
    assert!(!text.contains("local_10"), "{text}");
}

/// Returns an x64 function that keeps a local's address in a slot, runs `fill`
/// and stores through another address less that slot.
///
/// The store lands on the local at `[rsp+0x38]`, which is the result, once the
/// slot at `[rsp+0x28]` holds eight.
///
/// # Arguments
///
/// * `fill` - May leave eight in the slot.
/// * `callee` - The code past the function, 0x24 bytes past `fill`.
fn past_a_fill_of_a_pointer(fill: &[u8], callee: &[u8]) -> Vec<u8> {
    let start = [
        0x48, 0x83, 0xec, 0x48, // ASM: sub rsp,0x48
        0x48, 0x8d, 0x44, 0x24, 0x30, // ASM: lea rax,[rsp+0x30]
        0x48, 0x89, 0x44, 0x24, 0x28, // ASM: mov [rsp+0x28],rax
    ];
    let end = [
        0x48, 0xc7, 0x44, 0x24, 0x38, 0x01, 0x00, 0x00, 0x00, // ASM: mov qword [rsp+0x38],1
        0x48, 0x8d, 0x44, 0x24, 0x40, // ASM: lea rax,[rsp+0x40]
        0x48, 0x2b, 0x44, 0x24, 0x28, // ASM: sub rax,[rsp+0x28]
        0x48, 0xc7, 0x00, 0x02, 0x00, 0x00, 0x00, // ASM: mov qword [rax],2
        0x48, 0x8b, 0x44, 0x24, 0x38, // ASM: mov rax,[rsp+0x38]
        0x48, 0x83, 0xc4, 0x48, // ASM: add rsp,0x48
        0xc3, // ASM: ret
    ];
    [&start[..], fill, &end, callee].concat()
}

/// Checks that the text prints the store of one before the one through the
/// pointer, returns the local, and does on one input what the machine does.
///
/// # Arguments
///
/// * `p` - The program.
/// * `input` - The arguments, as [`run_tsv`] reads them.
///
/// # Panics
///
/// When it does not.
fn returns_the_local_on(p: &Program, input: &str) {
    let text = lifted(p, 0x1_4000_1000);
    ordered(&text, "local_8 = 1;", " = 2;");
    assert!(text.contains("return local_8;"), "{text}");
    agrees_on(p, input);
}

/// Checks that the text does on one input what the machine does.
///
/// # Arguments
///
/// * `p` - The program.
/// * `input` - The arguments, as [`run_tsv`] reads them.
///
/// # Panics
///
/// When it does not.
#[expect(clippy::expect_used, reason = "a run that does not start is a failure")]
fn agrees_on(p: &Program, input: &str) {
    let spec = format!("0x140001000/{input}");
    let runs = run_tsv(p, &Analysis::compute(p), &Overlay::default(), &spec).expect("runs");
    let row = runs.lines().find(|l| !l.starts_with('#'));
    let verdict = row.and_then(|l| l.split('\t').next_back());
    assert_eq!(verdict, Some("agrees"), "{runs}");
}

/// A pointer that is a local's address on one path and read from a slot on
/// another may be what a copy left in the slot, chosen without a branch or
/// with one.
#[test]
fn a_pointer_one_path_reads_from_a_slot_may_land_anywhere() {
    let start = [
        0x48, 0x83, 0xec, 0x48, // ASM: sub rsp,0x48
        0x48, 0x8d, 0x44, 0x24, 0x30, // ASM: lea rax,[rsp+0x30]
        0x48, 0x89, 0x44, 0x24, 0x28, // ASM: mov [rsp+0x28],rax
        0x48, 0x8d, 0x44, 0x24, 0x10, // ASM: lea rax,[rsp+0x10]
        0x48, 0x89, 0x02, // ASM: mov [rdx],rax
        0x48, 0x8d, 0x7c, 0x24, 0x28, // ASM: lea rdi,[rsp+0x28]
        0x48, 0x89, 0xd6, // ASM: mov rsi,rdx
        0x4c, 0x89, 0xc1, // ASM: mov rcx,r8
        0xf3, 0xa4, // ASM: rep movsb
        0x48, 0xc7, 0x44, 0x24, 0x10, 0x01, 0x00, 0x00, 0x00, // ASM: mov qword [rsp+0x10],1
        0x48, 0x8d, 0x44, 0x24, 0x30, // ASM: lea rax,[rsp+0x30]
        0x4d, 0x85, 0xc9, // ASM: test r9,r9
    ];
    let chosen = [0x48, 0x0f, 0x45, 0x44, 0x24, 0x28]; // ASM: cmovne rax,[rsp+0x28]
    let branched = [
        0x74, 0x05, // ASM: je 0x14000103b
        0x48, 0x8b, 0x44, 0x24, 0x28, // ASM: mov rax,[rsp+0x28]
    ];
    let end = [
        0x48, 0xc7, 0x00, 0x02, 0x00, 0x00, 0x00, // ASM: mov qword [rax],2
        0x48, 0xc7, 0x02, 0x00, 0x00, 0x00, 0x00, // ASM: mov qword [rdx],0
        0x48, 0x8b, 0x44, 0x24, 0x10, // ASM: mov rax,[rsp+0x10]
        0x48, 0x83, 0xc4, 0x48, // ASM: add rsp,0x48
        0xc3, // ASM: ret
    ];
    for read in [&chosen[..], &branched] {
        let p = program64(&[&start[..], read, &end].concat());
        let text = lifted(&p, 0x1_4000_1000);
        ordered(&text, "local_30 = 1;", " = 2;");
        assert!(text.contains("return local_30;"), "{text}");
        agrees_on(&p, "0,out:8,8,1");
    }
}

/// A pointer that starts one or two words below the parameters, or at the save
/// below an x64 return address, is stepped into them, so a store there is
/// written out before the loop that reads it.
#[test]
fn a_pointer_stepped_from_below_the_parameters_reaches_them() {
    let p = program64(&[
        0x53, // ASM: push rbx
        0x48, 0x89, 0x4c, 0x24, 0x10, // ASM: mov [rsp+0x10],rcx
        0x48, 0x89, 0x54, 0x24, 0x18, // ASM: mov [rsp+0x18],rdx
        0x49, 0x89, 0xe2, // ASM: mov r10,rsp
        0x41, 0xb8, 0x02, 0x00, 0x00, 0x00, // ASM: mov r8d,2
        0x31, 0xc0, // ASM: xor eax,eax
        0x49, 0x03, 0x42, 0x10, // ASM: add rax,[r10+0x10]
        0x49, 0x83, 0xc2, 0x08, // ASM: add r10,8
        0x41, 0xff, 0xc8, // ASM: dec r8d
        0x75, 0xf3, // ASM: jne 0x140001016
        0x5b, // ASM: pop rbx
        0xc3, // ASM: ret
    ]);
    let text = lifted(&p, 0x1_4000_1000);
    assert!(text.contains("home_0 = a1;"), "{text}");
    assert!(text.contains("home_8 = a2;"), "{text}");
    runs_agree(&p, 0x1_4000_1000);
    let text = agreed_in(Code::Arm(&[
        0xe52d_4004, // ASM: str r4,[sp,#-4]!
        0xe3a0_c005, // ASM: mov r12,#5
        0xe58d_c004, // ASM: str r12,[sp,#4]
        0xe1a0_300d, // ASM: mov r3,sp
        0xe3a0_2002, // ASM: mov r2,#2
        0xe3a0_0000, // ASM: mov r0,#0
        0xe5b3_1004, // ASM: ldr r1,[r3,#4]!
        0xe080_0001, // ASM: add r0,r0,r1
        0xe252_2001, // ASM: subs r2,r2,#1
        0x1aff_fffb, // ASM: bne 0x401018
        0xe49d_4004, // ASM: ldr r4,[sp],#4
        0xe12f_ff1e, // ASM: bx lr
    ]));
    assert!(text.contains(" = 5;"), "{text}");
    let text = agreed_in(Code::Arm(&[
        0xe92d_0030, // ASM: push {r4,r5}
        0xe3a0_c005, // ASM: mov r12,#5
        0xe58d_c008, // ASM: str r12,[sp,#8]
        0xe1a0_300d, // ASM: mov r3,sp
        0xe3a0_2002, // ASM: mov r2,#2
        0xe3a0_0000, // ASM: mov r0,#0
        0xe1e3_40d8, // ASM: ldrd r4,r5,[r3,#8]!
        0xe080_0004, // ASM: add r0,r0,r4
        0xe252_2001, // ASM: subs r2,r2,#1
        0x1aff_fffb, // ASM: bne 0x401018
        0xe8bd_0030, // ASM: pop {r4,r5}
        0xe12f_ff1e, // ASM: bx lr
    ]));
    assert!(text.contains(" = 5;"), "{text}");
}

/// A store on one path, or one whose index reaches the slot, may leave a number
/// there as a call does, copied through a float register as well.
#[test]
fn a_store_that_may_reach_a_pointer_may_leave_a_number() {
    let on_one_path = [
        0x48, 0x85, 0xc9, // ASM: test rcx,rcx
        0x74, 0x05, // ASM: je 0x140001018
        0x48, 0x89, 0x54, 0x24, 0x28, // ASM: mov [rsp+0x28],rdx
    ];
    let indexed = [0x48, 0x89, 0x54, 0xcc, 0x20]; // ASM: mov [rsp+rcx*8+0x20],rdx
    let float = [
        0xf2, 0x0f, 0x10, 0x02, // ASM: movsd xmm0,[rdx]
        0xf2, 0x0f, 0x11, 0x44, 0xcc, 0x20, // ASM: movsd [rsp+rcx*8+0x20],xmm0
    ];
    let cases: [(&[u8], &str); 3] = [
        (&on_one_path, "1,8"),
        (&indexed, "1,8"),
        (&float, "1,hex:0800000000000000"),
    ];
    for (fill, input) in cases {
        returns_the_local_on(&program64(&past_a_fill_of_a_pointer(fill, &[])), input);
    }
}

/// The distance to a pointer a slot holds, added to a loaded pointer, is an
/// address too.
#[test]
fn a_length_from_a_slot_added_to_a_loaded_pointer_reaches_the_frame() {
    let p = program64(&[
        0x48, 0x83, 0xec, 0x48, // ASM: sub rsp,0x48
        0x48, 0x8d, 0x44, 0x24, 0x30, // ASM: lea rax,[rsp+0x30]
        0x48, 0x89, 0x44, 0x24, 0x28, // ASM: mov [rsp+0x28],rax
        0x48, 0x89, 0x02, // ASM: mov [rdx],rax
        0x48, 0x85, 0xc9, // ASM: test rcx,rcx
        0x74, 0x0a, // ASM: je 0x140001020
        0x48, 0x8d, 0x44, 0x24, 0x20, // ASM: lea rax,[rsp+0x20]
        0x48, 0x89, 0x44, 0x24, 0x28, // ASM: mov [rsp+0x28],rax
        0x48, 0x8b, 0x0a, // ASM: mov rcx,[rdx]
        0x48, 0xc7, 0x44, 0x24, 0x38, 0x01, 0x00, 0x00, 0x00, // ASM: mov qword [rsp+0x38],1
        0x48, 0x8d, 0x44, 0x24, 0x38, // ASM: lea rax,[rsp+0x38]
        0x48, 0x2b, 0x44, 0x24, 0x28, // ASM: sub rax,[rsp+0x28]
        0x48, 0xc7, 0x04, 0x01, 0x02, 0x00, 0x00, 0x00, // ASM: mov qword [rcx+rax],2
        0x48, 0x8b, 0x44, 0x24, 0x38, // ASM: mov rax,[rsp+0x38]
        0x48, 0xc7, 0x02, 0x00, 0x00, 0x00, 0x00, // ASM: mov qword [rdx],0
        0x48, 0x83, 0xc4, 0x48, // ASM: add rsp,0x48
        0xc3, // ASM: ret
    ]);
    returns_the_local_on(&p, "0,out:8");
}

/// A wider store or a copy over the slot leaves no address there: what is
/// taken off another address is a distance, and the store through the
/// difference may touch any slot.
#[test]
fn a_wider_store_over_a_pointer_leaves_a_number() {
    let vector = [
        0x0f, 0x10, 0x02, // ASM: movups xmm0,[rdx]
        0x0f, 0x11, 0x44, 0x24, 0x20, // ASM: movups [rsp+0x20],xmm0
    ];
    let copy = [
        0x48, 0x8d, 0x7c, 0x24, 0x20, // ASM: lea rdi,[rsp+0x20]
        0x48, 0x89, 0xd6, // ASM: mov rsi,rdx
        0xb9, 0x02, 0x00, 0x00, 0x00, // ASM: mov ecx,2
        0xf3, 0x48, 0xa5, // ASM: rep movsq
    ];
    let copy_of_any_length = [
        0x48, 0x8d, 0x7c, 0x24, 0x20, // ASM: lea rdi,[rsp+0x20]
        0x48, 0x89, 0xd6, // ASM: mov rsi,rdx
        0x4c, 0x89, 0xc1, // ASM: mov rcx,r8
        0xf3, 0xa4, // ASM: rep movsb
    ];
    let atomic = [0xf0, 0x48, 0x01, 0x54, 0xcc, 0x20]; // ASM: lock add [rsp+rcx*8+0x20],rdx
    for fill in [&vector[..], &copy, &copy_of_any_length, &atomic] {
        let text = lifted(
            &program64(&past_a_fill_of_a_pointer(fill, &[])),
            0x1_4000_1000,
        );
        ordered(&text, "local_8 = 1;", " = 2;");
        assert!(text.contains("return local_8;"), "{text}");
    }
}

/// Run on a copy that reaches the slot, the text returns what the machine does.
#[test]
fn a_copy_of_any_length_over_a_pointer_may_leave_a_number() {
    let fill = [
        0x48, 0xc7, 0x42, 0x08, 0x08, 0x00, 0x00, 0x00, // ASM: mov qword [rdx+8],8
        0x48, 0x8d, 0x7c, 0x24, 0x20, // ASM: lea rdi,[rsp+0x20]
        0x48, 0x89, 0xd6, // ASM: mov rsi,rdx
        0x4c, 0x89, 0xc1, // ASM: mov rcx,r8
        0x83, 0xe1, 0x10, // ASM: and ecx,0x10
        0xf3, 0xa4, // ASM: rep movsb
    ];
    let p = program64(&past_a_fill_of_a_pointer(&fill, &[]));
    let text = lifted(&p, 0x1_4000_1000);
    ordered(&text, "local_8 = 1;", " = 2;");
    runs_agree(&p, 0x1_4000_1000);
}

/// The distance to a pointer that stepped down is a length, however far it
/// went: used as an index it reaches no slot, so none is written for it.
#[test]
fn a_distance_to_a_pointer_that_steps_down_is_a_length() {
    let p = program64(&[
        0x48, 0x83, 0xec, 0x48, // ASM: sub rsp,0x48
        0xb9, 0x02, 0x00, 0x00, 0x00, // ASM: mov ecx,2
        0x48, 0x8d, 0x44, 0x24, 0x40, // ASM: lea rax,[rsp+0x40]
        0x48, 0x83, 0xe8, 0x08, // ASM: sub rax,8
        0x48, 0xff, 0xc9, // ASM: dec rcx
        0x75, 0xf7, // ASM: jne 0x14000100e
        0x48, 0x89, 0x54, 0x24, 0x38, // ASM: mov [rsp+0x38],rdx
        0x4c, 0x8d, 0x4c, 0x24, 0x40, // ASM: lea r9,[rsp+0x40]
        0x49, 0x29, 0xc1, // ASM: sub r9,rax
        0x4b, 0xc7, 0x04, 0x08, 0x05, 0x00, 0x00, 0x00, // ASM: mov qword [r8+r9],5
        0x48, 0x8b, 0x44, 0x24, 0x38, // ASM: mov rax,[rsp+0x38]
        0x48, 0x83, 0xc4, 0x48, // ASM: add rsp,0x48
        0xc3, // ASM: ret
    ]);
    let text = lifted(&p, 0x1_4000_1000);
    assert!(text.contains("return a2;"), "{text}");
    assert!(!text.contains("local_8"), "{text}");
    runs_agree(&p, 0x1_4000_1000);
}

/// So may a callee that fills the slot.
#[test]
fn a_callee_may_leave_a_number_over_a_pointer() {
    let fill = [
        0x48, 0x8d, 0x4c, 0x24, 0x28, // ASM: lea rcx,[rsp+0x28]
        0xe8, 0x24, 0x00, 0x00, 0x00, // ASM: call 0x14000103c
    ];
    let callee = [
        0x48, 0xc7, 0x01, 0x08, 0x00, 0x00, 0x00, // ASM: mov qword [rcx],8
        0xc3, // ASM: ret
    ];
    let p = program64(&past_a_fill_of_a_pointer(&fill, &callee));
    let text = lifted(&p, 0x1_4000_1000);
    ordered(&text, "local_8 = 1;", " = 2;");
    assert!(text.contains("return local_8;"), "{text}");
    runs_agree(&p, 0x1_4000_1000);
}

/// A callee handed the address of the slot may leave another address there,
/// one below the first as well.
#[test]
fn a_callee_may_move_a_pointer_a_slot_holds() {
    let p = program64(&[
        0x48, 0x83, 0xec, 0x48, // ASM: sub rsp,0x48
        0x48, 0x8d, 0x44, 0x24, 0x30, // ASM: lea rax,[rsp+0x30]
        0x48, 0x89, 0x44, 0x24, 0x28, // ASM: mov [rsp+0x28],rax
        0x48, 0x8d, 0x4c, 0x24, 0x28, // ASM: lea rcx,[rsp+0x28]
        0x48, 0x8d, 0x54, 0x24, 0x20, // ASM: lea rdx,[rsp+0x20]
        0xe8, 0x1f, 0x00, 0x00, 0x00, // ASM: call 0x14000103c
        0x48, 0xc7, 0x44, 0x24, 0x20, 0x01, 0x00, 0x00, 0x00, // ASM: mov qword [rsp+0x20],1
        0x48, 0x8b, 0x44, 0x24, 0x28, // ASM: mov rax,[rsp+0x28]
        0x48, 0xc7, 0x00, 0x02, 0x00, 0x00, 0x00, // ASM: mov qword [rax],2
        0x48, 0x8b, 0x44, 0x24, 0x20, // ASM: mov rax,[rsp+0x20]
        0x48, 0x83, 0xc4, 0x48, // ASM: add rsp,0x48
        0xc3, // ASM: ret
        0x48, 0x89, 0x11, // ASM: mov [rcx],rdx
        0xc3, // ASM: ret
    ]);
    let text = lifted(&p, 0x1_4000_1000);
    ordered(&text, "local_20 = 1;", " = 2;");
    assert!(text.contains("return local_20;"), "{text}");
    runs_agree(&p, 0x1_4000_1000);
}

/// So may an arm64 one.
#[test]
fn an_arm64_callee_may_move_a_pointer_a_slot_holds() {
    let text = lifted_words(
        Arch::Arm64,
        &[
            0xd101_03ff, // ASM: sub sp,sp,#0x40
            0xf900_0bfe, // ASM: str x30,[sp,#0x10]
            0x9100_c3e8, // ASM: add x8,sp,#0x30
            0xf900_17e8, // ASM: str x8,[sp,#0x28]
            0x9100_a3e0, // ASM: add x0,sp,#0x28
            0x9100_83e1, // ASM: add x1,sp,#0x20
            0x9400_000a, // ASM: bl 0x401040
            0xd280_0029, // ASM: mov x9,#1
            0xf900_13e9, // ASM: str x9,[sp,#0x20]
            0xf940_17e8, // ASM: ldr x8,[sp,#0x28]
            0xd280_0049, // ASM: mov x9,#2
            0xf900_0109, // ASM: str x9,[x8]
            0xf940_13e0, // ASM: ldr x0,[sp,#0x20]
            0xf940_0bfe, // ASM: ldr x30,[sp,#0x10]
            0x9101_03ff, // ASM: add sp,sp,#0x40
            0xd65f_03c0, // ASM: ret
            0xf900_0001, // ASM: str x1,[x0]
            0xd65f_03c0, // ASM: ret
        ],
    );
    ordered(&text, "local_20 = 1;", " = 2;");
    assert!(text.contains("return local_20;"), "{text}");
}

/// So may a store through a pointer read back from memory, once the slot's own
/// address was stored there.
#[test]
fn a_store_through_a_loaded_pointer_may_move_a_pointer_a_slot_holds() {
    let p = program64(&[
        0x48, 0x83, 0xec, 0x48, // ASM: sub rsp,0x48
        0x48, 0x8d, 0x44, 0x24, 0x30, // ASM: lea rax,[rsp+0x30]
        0x48, 0x89, 0x44, 0x24, 0x28, // ASM: mov [rsp+0x28],rax
        0x48, 0x8d, 0x44, 0x24, 0x28, // ASM: lea rax,[rsp+0x28]
        0x48, 0x89, 0x01, // ASM: mov [rcx],rax
        0x48, 0x8d, 0x54, 0x24, 0x20, // ASM: lea rdx,[rsp+0x20]
        0x48, 0x8b, 0x01, // ASM: mov rax,[rcx]
        0x48, 0x89, 0x10, // ASM: mov [rax],rdx
        0x48, 0xc7, 0x44, 0x24, 0x20, 0x01, 0x00, 0x00, 0x00, // ASM: mov qword [rsp+0x20],1
        0x48, 0x8b, 0x44, 0x24, 0x28, // ASM: mov rax,[rsp+0x28]
        0x48, 0xc7, 0x00, 0x02, 0x00, 0x00, 0x00, // ASM: mov qword [rax],2
        0x48, 0x8b, 0x44, 0x24, 0x20, // ASM: mov rax,[rsp+0x20]
        0x48, 0x83, 0xc4, 0x48, // ASM: add rsp,0x48
        0xc3, // ASM: ret
    ]);
    let text = lifted(&p, 0x1_4000_1000);
    ordered(&text, "local_20 = 1;", " = 2;");
    assert!(text.contains("return local_20;"), "{text}");
    runs_agree(&p, 0x1_4000_1000);
}

/// Returns an x64 function that keeps one local's address in two slots and
/// stores another's through a pointer that names either slot.
///
/// The other local, at `[rsp+0x10]`, is the result, which a store through the
/// first slot may change.
///
/// # Arguments
///
/// * `reload` - Run between, with the address in `rdx`, which it keeps.
fn past_a_store_of_a_pointer(reload: &[u8]) -> Vec<u8> {
    let start = [
        0x48, 0x83, 0xec, 0x48, // ASM: sub rsp,0x48
        0x48, 0x8d, 0x44, 0x24, 0x20, // ASM: lea rax,[rsp+0x20]
        0x48, 0x89, 0x44, 0x24, 0x28, // ASM: mov [rsp+0x28],rax
        0x48, 0x89, 0x44, 0x24, 0x30, // ASM: mov [rsp+0x30],rax
        0x48, 0x8d, 0x44, 0x24, 0x28, // ASM: lea rax,[rsp+0x28]
        0x48, 0x85, 0xc9, // ASM: test rcx,rcx
        0x74, 0x05, // ASM: je 0x140001022
        0x48, 0x8d, 0x44, 0x24, 0x30, // ASM: lea rax,[rsp+0x30]
        0x48, 0x8d, 0x54, 0x24, 0x10, // ASM: lea rdx,[rsp+0x10]
    ];
    let end = [
        0x48, 0x89, 0x10, // ASM: mov [rax],rdx
        0x48, 0xc7, 0x44, 0x24, 0x10, 0x01, 0x00, 0x00, 0x00, // ASM: mov qword [rsp+0x10],1
        0x48, 0x8b, 0x44, 0x24, 0x28, // ASM: mov rax,[rsp+0x28]
        0x48, 0xc7, 0x00, 0x02, 0x00, 0x00, 0x00, // ASM: mov qword [rax],2
        0x48, 0x8b, 0x44, 0x24, 0x10, // ASM: mov rax,[rsp+0x10]
        0x48, 0x83, 0xc4, 0x48, // ASM: add rsp,0x48
        0xc3, // ASM: ret
    ];
    [&start[..], reload, &end].concat()
}

/// A store of an address through a pointer that may name the slot adds that
/// address to what the slot may hold, one loaded back from memory as well.
#[test]
fn a_store_through_a_pointer_may_move_a_pointer_a_slot_holds() {
    let loaded = [
        0x49, 0x89, 0x10, // ASM: mov [r8],rdx
        0x49, 0x8b, 0x10, // ASM: mov rdx,[r8]
    ];
    for reload in [&[][..], &loaded] {
        let p = program64(&past_a_store_of_a_pointer(reload));
        let text = lifted(&p, 0x1_4000_1000);
        ordered(&text, "local_30 = 1;", " = 2;");
        assert!(text.contains("return local_30;"), "{text}");
        runs_agree(&p, 0x1_4000_1000);
    }
}

/// A store through an address that is a local's on one path and the parameter's
/// home slot on the other writes the parameter out first.
#[test]
fn a_store_through_a_local_or_a_home_slot_is_seen_by_the_parameter() {
    let p = program64(&[
        0x48, 0x89, 0x4c, 0x24, 0x08, // ASM: mov [rsp+8],rcx
        0x48, 0x83, 0xec, 0x38, // ASM: sub rsp,0x38
        0x48, 0x8d, 0x44, 0x24, 0x20, // ASM: lea rax,[rsp+0x20]
        0x48, 0x89, 0x44, 0x24, 0x28, // ASM: mov [rsp+0x28],rax
        0x48, 0x85, 0xd2, // ASM: test rdx,rdx
        0x74, 0x0a, // ASM: je 0x140001022
        0x48, 0x8d, 0x44, 0x24, 0x40, // ASM: lea rax,[rsp+0x40]
        0x48, 0x89, 0x44, 0x24, 0x28, // ASM: mov [rsp+0x28],rax
        0x48, 0x8b, 0x44, 0x24, 0x28, // ASM: mov rax,[rsp+0x28]
        0x48, 0xc7, 0x00, 0x02, 0x00, 0x00, 0x00, // ASM: mov qword [rax],2
        0x48, 0x8b, 0x44, 0x24, 0x40, // ASM: mov rax,[rsp+0x40]
        0x48, 0x83, 0xc4, 0x38, // ASM: add rsp,0x38
        0xc3, // ASM: ret
    ]);
    let text = lifted(&p, 0x1_4000_1000);
    ordered(&text, "home_0 = a1;", " = 2;");
    assert!(text.contains("return home_0;"), "{text}");
    runs_agree(&p, 0x1_4000_1000);
}

/// A pointer a loop steps down in its slot lets the callee it is handed to
/// read what lies below its start.
#[test]
fn a_callee_reads_below_a_pointer_a_loop_steps_down_in_a_slot() {
    let p = program64(&[
        0x48, 0x83, 0xec, 0x48, // ASM: sub rsp,0x48
        0x48, 0x8d, 0x44, 0x24, 0x30, // ASM: lea rax,[rsp+0x30]
        0x48, 0x89, 0x44, 0x24, 0x38, // ASM: mov [rsp+0x38],rax
        0xba, 0x02, 0x00, 0x00, 0x00, // ASM: mov edx,2
        0x48, 0x83, 0x6c, 0x24, 0x38, 0x08, // ASM: sub qword [rsp+0x38],8
        0x48, 0xff, 0xca, // ASM: dec rdx
        0x75, 0xf5, // ASM: jne 0x140001013
        0x4c, 0x89, 0x44, 0x24, 0x20, // ASM: mov [rsp+0x20],r8
        0x48, 0x8b, 0x4c, 0x24, 0x38, // ASM: mov rcx,[rsp+0x38]
        0xe8, 0x05, 0x00, 0x00, 0x00, // ASM: call 0x140001032
        0x48, 0x83, 0xc4, 0x48, // ASM: add rsp,0x48
        0xc3, // ASM: ret
        0x48, 0x8b, 0x01, // ASM: mov rax,[rcx]
        0xc3, // ASM: ret
    ]);
    let text = lifted(&p, 0x1_4000_1000);
    ordered(&text, "local_20 = a3;", "sub_140001032(");
    runs_agree(&p, 0x1_4000_1000);
}
