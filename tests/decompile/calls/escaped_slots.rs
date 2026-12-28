//! Stores through a pointer that may be a local's address handed out before:
//! what the text reads of the local stays on the right side of them.

use borer_engine::analysis::Analysis;
use borer_engine::program::Arch;

use crate::decompiled::{program64, program64_with_data, replays_clean, runs_agree};
use crate::raw;
use crate::values::overlaps::{lifted, lifted_words, ordered};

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

/// `mov rax,[rsp+8]`: the local is the result.
const RETURN_LOCAL: [u8; 5] = [0x48, 0x8b, 0x44, 0x24, 0x08]; // ASM: mov rax,[rsp+8]

/// A local's own store comes before one that may change it, and what is read
/// later is the local.
#[test]
fn a_store_to_an_escaped_local_is_written_before_one_through_a_loaded_pointer() {
    let code = with_a_local(HAND_OUT, &[&STORE_THROUGH_LOADED, &RETURN_LOCAL]);
    let p = program64(&code);
    let text = lifted(&p, ENTRY);
    ordered(&text, "local_8 = a1;", " = 5;");
    assert!(text.contains("return local_8;"), "{text}");
    runs_agree(&p, ENTRY);
    let arm64 = [
        0xd100_83ff, // ASM: sub sp,sp,#0x20
        0xf900_07e0, // ASM: str x0,[sp,#8]
        0x9100_23e8, // ASM: add x8,sp,#8
        0xf900_0028, // ASM: str x8,[x1]
        0xf940_0029, // ASM: ldr x9,[x1]
        0xd280_00aa, // ASM: mov x10,#5
        0xf900_012a, // ASM: str x10,[x9]
        0xf940_07e0, // ASM: ldr x0,[sp,#8]
        0x9100_83ff, // ASM: add sp,sp,#0x20
        0xd65f_03c0, // ASM: ret
    ];
    let text = lifted_words(Arch::Arm64, &arm64);
    ordered(&text, "local_18 = a1;", " = 5;");
    assert!(text.contains("return local_18;"), "{text}");
}

/// A store that cannot reach the local leaves what it holds known, and so does
/// any for a local below the one whose address left.
#[test]
fn a_store_to_a_local_another_cannot_reach_is_not_written_for_it() {
    let cases: [([u8; 3], &[u8]); 3] = [
        (HAND_OUT, &STORE_THROUGH_PARAMETER),
        (HAND_OUT, &STORE_TO_SEGMENT),
        (KEEP, &STORE_THROUGH_LOADED),
    ];
    for (leave, store) in cases {
        let code = with_a_local(leave, &[store, &RETURN_LOCAL]);
        let text = lifted(&program64(&code), ENTRY);
        assert!(text.contains("return a1;"), "{text}");
    }
    let spill = [0x4c, 0x89, 0x04, 0x24]; // ASM: mov [rsp],r8
    let reload = [0x48, 0x8b, 0x04, 0x24]; // ASM: mov rax,[rsp]
    let below = with_a_local(HAND_OUT, &[&spill, &STORE_THROUGH_LOADED, &reload]);
    let text = lifted(&program64(&below), ENTRY);
    assert!(text.contains("return a3;"), "{text}");
    assert!(!text.contains("local_10 = "), "{text}");
}

/// A parameter whose address left is written and read like a local.
#[test]
fn a_store_to_an_escaped_parameter_is_written_before_one_through_a_loaded_pointer() {
    let code = [
        0x48, 0x89, 0x4c, 0x24, 0x08, // ASM: mov [rsp+8],rcx
        0x48, 0x8d, 0x44, 0x24, 0x08, // ASM: lea rax,[rsp+8]
        0x48, 0x89, 0x02, // ASM: mov [rdx],rax
        0x4c, 0x8b, 0x12, // ASM: mov r10,[rdx]
        0x49, 0xc7, 0x02, 0x05, 0x00, 0x00, 0x00, // ASM: mov qword [r10],5
        0x48, 0x8b, 0x44, 0x24, 0x08, // ASM: mov rax,[rsp+8]
        0x48, 0xc7, 0x02, 0x00, 0x00, 0x00, 0x00, // ASM: mov qword [rdx],0
        0xc3, // ASM: ret
    ];
    let p = program64(&code);
    let text = lifted(&p, ENTRY);
    ordered(&text, "home_0 = a1;", " = 5;");
    assert!(!text.contains("return a1;"), "{text}");
    runs_agree(&p, ENTRY);
}

/// A load through what `[rdx]` holds.
const LOAD_THROUGH_LOADED: [u8; 6] = [
    0x4c, 0x8b, 0x12, // ASM: mov r10,[rdx]
    0x49, 0x8b, 0x02, // ASM: mov rax,[r10]
];

/// A load through an address handed out reads the store before it, and one that
/// cannot reach the local needs no line.
#[test]
fn a_store_to_an_escaped_local_is_written_before_a_load_through_a_loaded_pointer() {
    let p = program64(&with_a_local(HAND_OUT, &[&LOAD_THROUGH_LOADED]));
    let text = lifted(&p, ENTRY);
    ordered(&text, "local_8 = a1;", " = 0;");
    runs_agree(&p, ENTRY);
    let apart = with_a_local(KEEP, &[&LOAD_THROUGH_LOADED, &RETURN_LOCAL]);
    let text = lifted(&program64(&apart), ENTRY);
    assert!(text.contains("return a1;"), "{text}");
}

/// What an earlier load through the address read is kept before a later store
/// to the local is written, an operand of the instruction that loads again
/// among it.
#[test]
fn an_earlier_load_through_a_loaded_pointer_is_kept_before_a_later_store() {
    let twice = [
        0x4c, 0x8b, 0x12, // ASM: mov r10,[rdx]
        0x49, 0x8b, 0x02, // ASM: mov rax,[r10]
        0x4c, 0x89, 0x44, 0x24, 0x08, // ASM: mov [rsp+8],r8
        0x49, 0x2b, 0x02, // ASM: sub rax,[r10]
    ];
    runs_agree(&program64(&with_a_local(HAND_OUT, &[&twice])), ENTRY);
    let copied = [
        0x4c, 0x8b, 0x12, // ASM: mov r10,[rdx]
        0x4d, 0x8b, 0x1a, // ASM: mov r11,[r10]
        0x4c, 0x89, 0x44, 0x24, 0x08, // ASM: mov [rsp+8],r8
        0x4d, 0x89, 0x1a, // ASM: mov [r10],r11
    ];
    runs_agree(
        &program64(&with_a_local(HAND_OUT, &[&copied, &RETURN_LOCAL])),
        ENTRY,
    );
}

/// `mov rax,[r10]`, then `sub rax,r9`: what the local holds less what an
/// earlier load read.
const LESS_EARLIER: [u8; 6] = [
    0x49, 0x8b, 0x02, // ASM: mov rax,[r10]
    0x4c, 0x29, 0xc8, // ASM: sub rax,r9
];

/// A load an escaped local was given is written after the loads before it, and
/// one of two such locals through a temporary.
#[test]
fn a_load_stored_to_an_escaped_local_comes_after_an_older_one() {
    let loads = [
        0x4c, 0x89, 0x44, 0x24, 0x10, // ASM: mov [rsp+0x10],r8
        0x4c, 0x8b, 0x12, // ASM: mov r10,[rdx]
        0x4d, 0x8b, 0x0a, // ASM: mov r9,[r10]
        0x4d, 0x8b, 0x5a, 0x08, // ASM: mov r11,[r10+8]
        0x4c, 0x89, 0x5c, 0x24, 0x08, // ASM: mov [rsp+8],r11
    ];
    let swapped = [
        0x4c, 0x89, 0x4c, 0x24, 0x10, // ASM: mov [rsp+0x10],r9
        0x49, 0x8b, 0x02, // ASM: mov rax,[r10]
        0x49, 0x2b, 0x42, 0x08, // ASM: sub rax,[r10+8]
    ];
    let both = with_a_local(HAND_OUT, &[&loads, &swapped]);
    runs_agree(&program64(&both), ENTRY);
    let code: Vec<u8> = [
        0xd100_83ff_u32, // ASM: sub sp,sp,#0x20
        0xf900_07e0,     // ASM: str x0,[sp,#8]
        0xf900_0be2,     // ASM: str x2,[sp,#0x10]
        0x9100_23e8,     // ASM: add x8,sp,#8
        0xf900_0028,     // ASM: str x8,[x1]
        0xf940_0029,     // ASM: ldr x9,[x1]
        0xf940_012a,     // ASM: ldr x10,[x9]
        0xf940_052b,     // ASM: ldr x11,[x9,#8]
        0xf900_07eb,     // ASM: str x11,[sp,#8]
        0xf940_012c,     // ASM: ldr x12,[x9]
        0xcb0a_0180,     // ASM: sub x0,x12,x10
        0x9100_83ff,     // ASM: add sp,sp,#0x20
        0xd65f_03c0,     // ASM: ret
    ]
    .iter()
    .flat_map(|w| w.to_le_bytes())
    .collect();
    let p = raw::image(Arch::Arm64, &code, &[]);
    ordered(&lifted(&p, 0x40_1000), "x10 = ", "local_18 = ");
    replays_clean(&p, &Analysis::compute(&p), &[0x40_1000]);
}

/// A load in a register whose old value the local was given comes before that
/// store, and the register changes after it.
#[test]
fn a_load_over_a_value_an_escaped_local_was_given_is_copied_first() {
    let body = [
        0x49, 0x89, 0xc9, // ASM: mov r9,rcx
        0x4d, 0x85, 0xc0, // ASM: test r8,r8
        0x74, 0x03, // ASM: je 0x14000101c
        0x4d, 0x89, 0xc1, // ASM: mov r9,r8
        0x4d, 0x89, 0xcb, // ASM: mov r11,r9
        0x4c, 0x8b, 0x12, // ASM: mov r10,[rdx]
        0x4d, 0x8b, 0x0a, // ASM: mov r9,[r10]
        0x4c, 0x89, 0x5c, 0x24, 0x08, // ASM: mov [rsp+8],r11
    ];
    let code = with_a_local(HAND_OUT, &[&body, &LESS_EARLIER]);
    runs_agree(&program64(&code), ENTRY);
}

/// Two loads of which the later one's address is in the register the earlier
/// one replaces are both read before the local is stored.
#[test]
fn a_load_of_an_address_another_load_replaces_reads_the_old_one() {
    let body = [
        0x4c, 0x89, 0x44, 0x24, 0x10, // ASM: mov [rsp+0x10],r8
        0x4c, 0x8b, 0x0a, // ASM: mov r9,[rdx]
        0x48, 0xc7, 0x42, 0x08, 0x00, 0x00, 0x00, 0x00, // ASM: mov qword [rdx+8],0
        0x4d, 0x8b, 0x59, 0x08, // ASM: mov r11,[r9+8]
        0x4d, 0x8b, 0x09, // ASM: mov r9,[r9]
        0x4c, 0x89, 0x5c, 0x24, 0x08, // ASM: mov [rsp+8],r11
        0x48, 0x8b, 0x02, // ASM: mov rax,[rdx]
        0x48, 0x8b, 0x00, // ASM: mov rax,[rax]
        0x4c, 0x29, 0xc8, // ASM: sub rax,r9
    ];
    runs_agree(&program64(&with_a_local(HAND_OUT, &[&body])), ENTRY);
}

/// So is one whose register the address of the instruction that loads next was
/// made of.
#[test]
fn a_load_over_the_base_of_a_later_address_is_copied_first() {
    let code: Vec<u8> = [
        0xd100_83ff_u32, // ASM: sub sp,sp,#0x20
        0xf900_07e0,     // ASM: str x0,[sp,#8]
        0xf900_0be2,     // ASM: str x2,[sp,#0x10]
        0x9100_23e8,     // ASM: add x8,sp,#8
        0xf900_0028,     // ASM: str x8,[x1]
        0xf940_002a,     // ASM: ldr x10,[x1]
        0xf900_043f,     // ASM: str xzr,[x1,#8]
        0xf940_0029,     // ASM: ldr x9,[x1]
        0x9100_214c,     // ASM: add x12,x10,#8
        0xf940_052b,     // ASM: ldr x11,[x9,#8]
        0xf940_014a,     // ASM: ldr x10,[x10]
        0xf900_07eb,     // ASM: str x11,[sp,#8]
        0xd280_000b,     // ASM: mov x11,#0
        0xf940_018d,     // ASM: ldr x13,[x12]
        0x8b0d_0140,     // ASM: add x0,x10,x13
        0x9100_83ff,     // ASM: add sp,sp,#0x20
        0xd65f_03c0,     // ASM: ret
    ]
    .iter()
    .flat_map(|w| w.to_le_bytes())
    .collect();
    let p = raw::image(Arch::Arm64, &code, &[]);
    replays_clean(&p, &Analysis::compute(&p), &[0x40_1000]);
}

/// A comparison of what the local held is made before the local is stored.
#[test]
fn a_comparison_through_a_loaded_pointer_is_made_before_a_later_store() {
    let body = [
        0x4c, 0x8b, 0x12, // ASM: mov r10,[rdx]
        0x49, 0x39, 0x0a, // ASM: cmp [r10],rcx
        0x4c, 0x89, 0x44, 0x24, 0x08, // ASM: mov [rsp+8],r8
        0x4d, 0x8b, 0x1a, // ASM: mov r11,[r10]
        0xb8, 0x00, 0x00, 0x00, 0x00, // ASM: mov eax,0
        0x0f, 0x94, 0xc0, // ASM: sete al
    ];
    runs_agree(&program64(&with_a_local(HAND_OUT, &[&body])), ENTRY);
}

/// An instruction the text has no words for writes there as well.
#[test]
fn a_store_to_an_escaped_local_is_written_before_an_unmodeled_one() {
    let store = [
        0x4c, 0x8b, 0x12, // ASM: mov r10,[rdx]
        0x62, 0xd1, 0xfe, 0x28, 0x7f, 0x02, // ASM: vmovdqu64 [r10],ymm0
    ];
    let code = with_a_local(HAND_OUT, &[&store, &RETURN_LOCAL]);
    let text = lifted(&program64(&code), ENTRY);
    assert!(text.contains("local_8 = a1;"), "{text}");
    assert!(text.contains("return local_8;"), "{text}");
}

/// Returns an x64 function that stores its first parameter to a local, keeps
/// the local's address in another one and returns the first after `store`.
///
/// # Arguments
///
/// * `store` - Run between the two.
fn with_a_kept_address(store: &[&[u8]]) -> Vec<u8> {
    let start = [
        0x48, 0x83, 0xec, 0x38, // ASM: sub rsp,0x38
        0x48, 0x89, 0x4c, 0x24, 0x28, // ASM: mov [rsp+0x28],rcx
        0x48, 0x8d, 0x44, 0x24, 0x28, // ASM: lea rax,[rsp+0x28]
        0x48, 0x89, 0x44, 0x24, 0x30, // ASM: mov [rsp+0x30],rax
    ];
    let end = [
        0x48, 0x8b, 0x44, 0x24, 0x28, // ASM: mov rax,[rsp+0x28]
        0x48, 0x83, 0xc4, 0x38, // ASM: add rsp,0x38
        0xc3, // ASM: ret
    ];
    [&start[..], &store.concat(), &end].concat()
}

/// An address kept in a slot alone is none that memory outside the frame
/// holds, until the slot is handed out itself.
#[test]
fn an_address_kept_in_a_slot_is_none_loaded_from_elsewhere() {
    let kept = program64(&with_a_kept_address(&[&STORE_THROUGH_LOADED]));
    let text = lifted(&kept, ENTRY);
    assert!(text.contains("return a1;"), "{text}");
    assert!(!text.contains("local_8 = "), "{text}");
    let hand_out = [
        0x4c, 0x8d, 0x5c, 0x24, 0x30, // ASM: lea r11,[rsp+0x30]
        0x4c, 0x89, 0x1a, // ASM: mov [rdx],r11
        0x4c, 0x8b, 0x12, // ASM: mov r10,[rdx]
        0x4d, 0x8b, 0x12, // ASM: mov r10,[r10]
        0x49, 0xc7, 0x02, 0x05, 0x00, 0x00, 0x00, // ASM: mov qword [r10],5
        0x48, 0xc7, 0x02, 0x00, 0x00, 0x00, 0x00, // ASM: mov qword [rdx],0
    ];
    let p = program64(&with_a_kept_address(&[&hand_out]));
    let text = lifted(&p, ENTRY);
    ordered(&text, "local_8 = a1;", " = 5;");
    assert!(text.contains("return local_8;"), "{text}");
    runs_agree(&p, ENTRY);
}

/// Returns a 32-bit function that keeps its second parameter in a local, hands
/// the local's address out through the first, runs `between`, stores five
/// through the first and returns the local.
///
/// # Arguments
///
/// * `between` - Run with the local's address in `eax`.
fn with_a_stack_parameter(between: &[u8]) -> Vec<u8> {
    let start = [
        0x83, 0xec, 0x08, // ASM: sub esp,8
        0x8b, 0x44, 0x24, 0x10, // ASM: mov eax,[esp+0x10]
        0x89, 0x44, 0x24, 0x04, // ASM: mov [esp+4],eax
        0x8d, 0x44, 0x24, 0x04, // ASM: lea eax,[esp+4]
        0x8b, 0x4c, 0x24, 0x0c, // ASM: mov ecx,[esp+0xc]
        0x89, 0x01, // ASM: mov [ecx],eax
    ];
    let end = [
        0x8b, 0x4c, 0x24, 0x0c, // ASM: mov ecx,[esp+0xc]
        0xc7, 0x01, 0x05, 0x00, 0x00, 0x00, // ASM: mov dword [ecx],5
        0x8b, 0x44, 0x24, 0x04, // ASM: mov eax,[esp+4]
        0x83, 0xc4, 0x08, // ASM: add esp,8
        0xc3, // ASM: ret
    ];
    [&start[..], between, &end].concat()
}

/// A parameter passed on the stack is no local's address, until the function
/// writes one there.
#[test]
fn a_stack_parameter_reaches_no_local_until_it_is_written() {
    let p = raw::image(Arch::X86, &with_a_stack_parameter(&[]), &[]);
    let text = lifted(&p, 0x40_1000);
    assert!(text.contains("return a2;"), "{text}");
    assert!(!text.contains("local_0 = "), "{text}");
    runs_agree(&p, 0x40_1000);
    let on_one_path = [
        0x83, 0x7c, 0x24, 0x14, 0x00, // ASM: cmp dword [esp+0x14],0
        0x74, 0x04, // ASM: je 0x401020
        0x89, 0x44, 0x24, 0x0c, // ASM: mov [esp+0xc],eax
    ];
    let p = raw::image(Arch::X86, &with_a_stack_parameter(&on_one_path), &[]);
    let text = lifted(&p, 0x40_1000);
    ordered(&text, "local_0 = a2;", " = 5;");
    assert!(text.contains("return local_0;"), "{text}");
}

/// A write through a computed address may leave a local's address in a
/// parameter, and a number written there is none.
#[test]
fn a_computed_write_may_give_a_stack_parameter_a_local() {
    let give = |store: &[u8]| {
        let start = [
            0xc7, 0x01, 0x00, 0x00, 0x00, 0x00, // ASM: mov dword [ecx],0
            0x8b, 0x54, 0x24, 0x14, // ASM: mov edx,[esp+0x14]
        ];
        let end = [0x89, 0x54, 0x24, 0x04]; // ASM: mov [esp+4],edx
        let between = [&start[..], store, &end].concat();
        raw::image(Arch::X86, &with_a_stack_parameter(&between), &[])
    };
    let p = give(&[0x89, 0x44, 0x94, 0x0c]); // ASM: mov [esp+edx*4+0xc],eax
    let text = lifted(&p, 0x40_1000);
    assert!(text.contains("return local_0;"), "{text}");
    runs_agree(&p, 0x40_1000);
    let number = [0xc7, 0x44, 0x94, 0x0c, 0x07, 0x00, 0x00, 0x00]; // ASM: mov dword [esp+edx*4+0xc],7
    let text = lifted(&give(&number), 0x40_1000);
    assert!(!text.contains("return local_0;"), "{text}");
}

/// An atomic hands out the address it stores as a plain store does.
#[test]
fn an_atomic_that_stores_a_frame_address_hands_it_out() {
    let exchange = [
        0x49, 0x89, 0xc3, // ASM: mov r11,rax
        0x48, 0x8b, 0x02, // ASM: mov rax,[rdx]
        0xf0, 0x4c, 0x0f, 0xb1, 0x1a, // ASM: lock cmpxchg [rdx],r11
    ];
    let add = [0xf0, 0x48, 0x01, 0x02]; // ASM: lock add [rdx],rax
    let exchange_add = [0xf0, 0x48, 0x0f, 0xc1, 0x02]; // ASM: lock xadd [rdx],rax
    for atomic in [&exchange[..], &add, &exchange_add] {
        let code = with_a_local(KEEP, &[atomic, &STORE_THROUGH_LOADED, &RETURN_LOCAL]);
        let text = lifted(&program64(&code), ENTRY);
        ordered(&text, "local_8 = a1;", " = 5;");
        assert!(text.contains("return local_8;"), "{text}");
    }
}

/// A string compare reads its pointer from what the local held before the
/// local's own store is written out, though no later instruction reads the
/// register.
#[test]
fn a_string_compare_keeps_the_pointer_it_read_through_a_handed_out_address() {
    let code = [
        0x56, // ASM: push rsi
        0x57, // ASM: push rdi
        0x48, 0x83, 0xec, 0x48, // ASM: sub rsp,0x48
        0x48, 0x8d, 0x44, 0x24, 0x30, // ASM: lea rax,[rsp+0x30]
        0x48, 0x89, 0x44, 0x24, 0x38, // ASM: mov [rsp+0x38],rax
        0x48, 0x8b, 0x01, // ASM: mov rax,[rcx]
        0x48, 0x8b, 0x30, // ASM: mov rsi,[rax]
        0x48, 0x89, 0x54, 0x24, 0x30, // ASM: mov [rsp+0x30],rdx
        0x48, 0x8d, 0x3d, 0xde, 0x0f, 0x00, 0x00, // ASM: lea rdi,[0x140002000]
        0xb9, 0x06, 0x00, 0x00, 0x00, // ASM: mov ecx,6
        0xf3, 0xa6, // ASM: repe cmpsb
        0x0f, 0x94, 0xc0, // ASM: sete al
        0x0f, 0xb6, 0xc0, // ASM: movzx eax,al
        0x48, 0x83, 0xc4, 0x48, // ASM: add rsp,0x48
        0x5f, // ASM: pop rdi
        0x5e, // ASM: pop rsi
        0xc3, // ASM: ret
    ];
    let text = lifted(&program64_with_data(&code, b"hello\0"), ENTRY);
    ordered(&text, "rsi = ", "local_20 = a2;");
    ordered(&text, "local_20 = a2;", "strcmp(rsi, \"hello\")");
}
