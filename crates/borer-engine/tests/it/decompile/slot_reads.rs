//! Slots read before a call: a value the callee may change is saved before
//! it, and any other reads as its slot where it is used.

use borer_engine::analysis::Analysis;

use super::overlaps::{lifted, ordered};
use crate::decompiled::{program64, replays_clean};

/// A callee handed what a slot holds knows nothing of the slot, so a value
/// read from it needs no line of its own.
#[test]
fn a_slot_passed_by_value_escapes_nowhere() {
    let p = program64(&[
        0x53, // ASM: push rbx
        0x48, 0x83, 0xec, 0x40, // ASM: sub rsp,0x40
        0x48, 0x8b, 0x5c, 0x24, 0x28, // ASM: mov rbx,[rsp+0x28]
        0x48, 0x89, 0xd9, // ASM: mov rcx,rbx
        0xe8, 0x09, 0x00, 0x00, 0x00, // ASM: call 0x14000101b
        0x48, 0x89, 0xd8, // ASM: mov rax,rbx
        0x48, 0x83, 0xc4, 0x40, // ASM: add rsp,0x40
        0x5b, // ASM: pop rbx
        0xc3, // ASM: ret
        0x48, 0x89, 0x09, // ASM: mov [rcx],rcx
        0xc3, // ASM: ret
    ]);
    let text = lifted(&p, 0x1_4000_1000);
    assert!(text.contains("sub_14000101b(local_18);"), "{text}");
    assert!(text.contains("return local_18;"), "{text}");
    assert!(!text.contains("escapes"), "{text}");
}

/// An address stored in a slot comes back from it where a choice loads one
/// of its arms, so a store through the choice may land on any slot.
#[test]
fn a_store_through_an_address_a_choice_loaded_reaches_every_slot() {
    let p = program64(&[
        0x48, 0x83, 0xec, 0x48, // ASM: sub rsp,0x48
        0x48, 0x8d, 0x44, 0x24, 0x20, // ASM: lea rax,[rsp+0x20]
        0x48, 0x89, 0x44, 0x24, 0x38, // ASM: mov [rsp+0x38],rax
        0xe8, 0x28, 0x00, 0x00, 0x00, // ASM: call 0x14000103b
        0x48, 0x85, 0xc0, // ASM: test rax,rax
        0x48, 0x8d, 0x54, 0x24, 0x30, // ASM: lea rdx,[rsp+0x30]
        0x48, 0x0f, 0x44, 0x54, 0x24, 0x38, // ASM: cmove rdx,[rsp+0x38]
        0x48, 0xc7, 0x44, 0x24, 0x20, 0x05, 0x00, 0x00, 0x00, // ASM: mov qword [rsp+0x20],5
        0x48, 0xc7, 0x02, 0x07, 0x00, 0x00, 0x00, // ASM: mov qword [rdx],7
        0x48, 0x8b, 0x44, 0x24, 0x20, // ASM: mov rax,[rsp+0x20]
        0x48, 0x83, 0xc4, 0x48, // ASM: add rsp,0x48
        0xc3, // ASM: ret
        0x48, 0x8b, 0x01, // ASM: mov rax,[rcx]
        0xc3, // ASM: ret
    ]);
    let text = lifted(&p, 0x1_4000_1000);
    ordered(&text, "local_20 = 5;", "= 7;");
    assert!(text.contains("return local_20;"), "{text}");
    replays_clean(&p, &Analysis::compute(&p), &[0x1_4000_1000]);
}
