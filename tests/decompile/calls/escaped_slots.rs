//! Stores through a pointer that may be a local's address handed out before:
//! what the text reads of the local stays on the right side of them.

use crate::decompiled::{program64, runs_agree};
use crate::values::overlaps::{lifted, ordered};

/// The entry of the x64 functions here.
const ENTRY: u64 = 0x1_4000_1000;

/// `mov [rdx],rax`: the local's address leaves.
const HAND_OUT: [u8; 3] = [0x48, 0x89, 0x02]; // ASM: mov [rdx],rax

/// `nop`: it does not.
const KEEP: [u8; 3] = [0x0f, 0x1f, 0x00]; // ASM: nop dword [rax]

/// A store through what `[rdx]` holds.
const STORE_THROUGH_LOADED: [u8; 10] = [
    0x4c, 0x8b, 0x12, // ASM: mov r10,[rdx]
    0x49, 0xc7, 0x02, 0x05, 0x00, 0x00, 0x00, // ASM: mov qword [r10],5
];

/// A store through a parameter.
const STORE_THROUGH_PARAMETER: [u8; 7] = [0x48, 0xc7, 0x02, 0x05, 0x00, 0x00, 0x00]; // ASM: mov qword [rdx],5

/// A store to the thread's block.
const STORE_TO_SEGMENT: [u8; 13] = [
    0x65, 0x48, 0xc7, 0x04, 0x25, 0x28, 0x00, 0x00, 0x00, 0x05, 0x00, 0x00, 0x00,
]; // ASM: mov qword gs:[0x28],5

/// Returns an x64 function that stores its first parameter to a local at
/// `[rsp+8]`, runs `body` and clears what its second one points at.
///
/// # Arguments
///
/// * `leave` - Run with the local's address in `rax`.
/// * `body` - The parts of the code after it, which leave the result in
///   `rax`.
fn with_a_local(leave: [u8; 3], body: &[&[u8]]) -> Vec<u8> {
    let start = [
        0x48, 0x83, 0xec, 0x18, // ASM: sub rsp,0x18
        0x48, 0x89, 0x4c, 0x24, 0x08, // ASM: mov [rsp+8],rcx
        0x48, 0x8d, 0x44, 0x24, 0x08, // ASM: lea rax,[rsp+8]
    ];
    let end = [
        0x48, 0xc7, 0x02, 0x00, 0x00, 0x00, 0x00, // ASM: mov qword [rdx],0
        0x48, 0x83, 0xc4, 0x18, // ASM: add rsp,0x18
        0xc3, // ASM: ret
    ];
    [&start[..], &leave, &body.concat(), &end].concat()
}

/// Returns such a function that reads the local, which one path gave another
/// parameter, runs `store` and returns what it read.
///
/// # Arguments
///
/// * `leave` - Run with the local's address in `rax`.
/// * `store` - Run between the read and the return.
fn read_before(leave: [u8; 3], store: &[u8]) -> Vec<u8> {
    let read = [
        0x4d, 0x85, 0xc0, // ASM: test r8,r8
        0x74, 0x05, // ASM: je 0x14000101b
        0x4c, 0x89, 0x44, 0x24, 0x08, // ASM: mov [rsp+8],r8
        0x4c, 0x8b, 0x4c, 0x24, 0x08, // ASM: mov r9,[rsp+8]
    ];
    let result = [0x4c, 0x89, 0xc8]; // ASM: mov rax,r9
    with_a_local(leave, &[&read, store, &result])
}

/// The value read is kept before a store that may change the local.
#[test]
fn a_read_of_an_escaped_local_is_kept_before_a_store_through_a_loaded_pointer() {
    let p = program64(&read_before(HAND_OUT, &STORE_THROUGH_LOADED));
    let text = lifted(&p, ENTRY);
    ordered(&text, "r9 = local_8;", " = 5;");
    assert!(text.contains("return r9;"), "{text}");
    runs_agree(&p, ENTRY);
}

/// So it is before an atomic there.
#[test]
fn a_read_of_an_escaped_local_is_kept_before_an_atomic_through_a_loaded_pointer() {
    let atomic = [
        0x4c, 0x8b, 0x12, // ASM: mov r10,[rdx]
        0xf0, 0x49, 0x83, 0x02, 0x05, // ASM: lock add qword [r10],5
    ];
    let text = lifted(&program64(&read_before(HAND_OUT, &atomic)), ENTRY);
    assert!(text.contains("r9 = local_8;"), "{text}");
    assert!(text.contains("return r9;"), "{text}");
}

/// A store through a parameter or a thread's segment reaches no local, and no
/// store reaches one whose address never left: the read needs no line.
#[test]
fn a_read_of_a_local_a_store_cannot_reach_is_not_kept() {
    let cases: [([u8; 3], &[u8]); 3] = [
        (HAND_OUT, &STORE_THROUGH_PARAMETER),
        (HAND_OUT, &STORE_TO_SEGMENT),
        (KEEP, &STORE_THROUGH_LOADED),
    ];
    for (leave, store) in cases {
        let text = lifted(&program64(&read_before(leave, store)), ENTRY);
        assert!(text.contains("return local_8;"), "{text}");
        assert!(!text.contains("r9 = "), "{text}");
    }
}
