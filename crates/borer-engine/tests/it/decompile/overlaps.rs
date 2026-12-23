//! Reads and stores of the frame that share bytes without sharing an
//! offset: each value is read in the order the machine reads it.

use borer_engine::analysis::decompile::decompile_raw;
use borer_engine::analysis::{Analysis, Overlay};
use borer_engine::program::{Arch, Program};

use crate::decompiled::{program64, runs_agree};
use crate::raw;

/// Returns the text of a program's entry before the cleanup, whose lines
/// stand in the order the lifter wrote them.
///
/// # Arguments
///
/// * `p` - The program.
/// * `entry` - The function's address.
fn lifted(p: &Program, entry: u64) -> String {
    decompile_raw(p, &Analysis::compute(p), &Overlay::default(), entry).unwrap_or_default()
}

/// Asserts that a text holds `first`, and holds `then` after it.
///
/// # Arguments
///
/// * `text` - The text.
/// * `first` - What comes first.
/// * `then` - What follows it.
///
/// # Panics
///
/// When either is missing or they stand the other way round.
fn ordered(text: &str, first: &str, then: &str) {
    let after = text.split_once(first).map(|(_, rest)| rest);
    assert!(
        after.is_some_and(|rest| rest.contains(then)),
        "{first} before {then}\n{text}"
    );
}

/// The high dword of a slot read before a qword store to the slot is the
/// old one.
#[test]
fn a_high_half_read_before_a_store_of_the_whole_agrees_with_the_emulator() {
    let code = [
        0x48, 0x83, 0xec, 0x18, // ASM: sub rsp,0x18
        0x48, 0x89, 0x4c, 0x24, 0x08, // ASM: mov [rsp+8],rcx
        0x85, 0xd2, // ASM: test edx,edx
        0x74, 0x05, // ASM: je 0x140001012
        0x48, 0x89, 0x54, 0x24, 0x08, // ASM: mov [rsp+8],rdx
        0x8b, 0x44, 0x24, 0x0c, // ASM: mov eax,[rsp+0xc]
        0x4c, 0x89, 0x44, 0x24, 0x08, // ASM: mov [rsp+8],r8
        0x8b, 0x4c, 0x24, 0x08, // ASM: mov ecx,[rsp+8]
        0x31, 0xc8, // ASM: xor eax,ecx
        0x48, 0x83, 0xc4, 0x18, // ASM: add rsp,0x18
        0xc3, // ASM: ret
    ];
    runs_agree(&program64(&code), 0x1_4000_1000);
}

/// A store of the slot's own high dword over the slot leaves what is read
/// back the dword as it was.
#[test]
fn a_stored_value_under_its_own_store_agrees_with_the_emulator() {
    let code = [
        0x48, 0x83, 0xec, 0x18, // ASM: sub rsp,0x18
        0x48, 0x89, 0x4c, 0x24, 0x08, // ASM: mov [rsp+8],rcx
        0x85, 0xd2, // ASM: test edx,edx
        0x74, 0x05, // ASM: je 0x140001012
        0x48, 0x89, 0x54, 0x24, 0x08, // ASM: mov [rsp+8],rdx
        0x8b, 0x44, 0x24, 0x0c, // ASM: mov eax,[rsp+0xc]
        0x48, 0x89, 0x44, 0x24, 0x08, // ASM: mov [rsp+8],rax
        0x48, 0x8b, 0x4c, 0x24, 0x08, // ASM: mov rcx,[rsp+8]
        0x44, 0x8b, 0x44, 0x24, 0x08, // ASM: mov r8d,[rsp+8]
        0x4a, 0x8d, 0x04, 0x01, // ASM: lea rax,[rcx+r8]
        0x48, 0x83, 0xc4, 0x18, // ASM: add rsp,0x18
        0xc3, // ASM: ret
    ];
    runs_agree(&program64(&code), 0x1_4000_1000);
}

/// An arm64 pair store covers the high half of its second register's slot.
#[test]
fn a_slot_is_read_before_the_arm64_pair_store_that_covers_it() {
    let words: [u32; 11] = [
        0xd100_c3ff, // ASM: sub sp, sp, #0x30
        0xf900_0fe1, // ASM: str x1, [sp, #0x18]
        0xb400_0042, // ASM: cbz x2, 0x401010
        0xf900_0fe2, // ASM: str x2, [sp, #0x18]
        0xf940_0fe3, // ASM: ldr x3, [sp, #0x18]
        0xad40_0400, // ASM: ldp q0, q1, [x0]
        0xad00_07e0, // ASM: stp q0, q1, [sp]
        0xf940_0be4, // ASM: ldr x4, [sp, #0x10]
        0xca04_0060, // ASM: eor x0, x3, x4
        0x9100_c3ff, // ASM: add sp, sp, #0x30
        0xd65f_03c0, // ASM: ret
    ];
    let code: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
    let text = lifted(&raw::image(Arch::Arm64, &code, &[]), 0x40_1000);
    ordered(&text, "= local_18;", "local_20 = ");
}
