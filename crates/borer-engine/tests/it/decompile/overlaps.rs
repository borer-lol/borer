//! Reads and stores of the frame that share bytes without sharing an
//! offset: each value is read in the order the machine reads it.

use borer_engine::analysis::decompile::{decompile, decompile_raw};
use borer_engine::analysis::{Analysis, Overlay};
use borer_engine::program::{Arch, Program};

use super::program32;
use super::thumb::agreed_in;
use crate::a32_emulate::Code;
use crate::decompiled::{program64, replays_clean, runs_agree};
use crate::raw;

/// `vmovups ymm0,[rcx]; vmovups [rsp+0x30],ymm0`.
const COPY_32: [u8; 10] = [
    0xc5, 0xfc, 0x10, 0x01, // ASM: vmovups ymm0,[rcx]
    0xc5, 0xfc, 0x11, 0x44, 0x24, 0x30, // ASM: vmovups [rsp+0x30],ymm0
];

/// `vmovups zmm0,[rcx]; vmovups [rsp+0x30],zmm0`.
const COPY_64: [u8; 17] = [
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x01, // ASM: vmovups zmm0,[rcx]
    0x62, 0xf1, 0x7c, 0x48, 0x11, 0x84, 0x24, 0x30, 0x00, 0x00,
    0x00, // ASM: vmovups [rsp+0x30],zmm0
];

/// `vmovdqu64 [rsp+0x30],ymm0`, which the lifter does not model.
const UNMODELED_32: [u8; 11] = [
    0x62, 0xf1, 0xfe, 0x28, 0x7f, 0x84, 0x24, 0x30, 0x00, 0x00, 0x00,
]; // ASM: vmovdqu64 [rsp+0x30],ymm0

/// Returns the text of a program's entry before the cleanup, whose lines
/// stand in the order the lifter wrote them.
///
/// # Arguments
///
/// * `p` - The program.
/// * `entry` - The function's address.
pub(super) fn lifted(p: &Program, entry: u64) -> String {
    decompile_raw(p, &Analysis::compute(p), &Overlay::default(), entry).unwrap_or_default()
}

/// Returns the text of an x64 function as a reader gets it.
///
/// # Arguments
///
/// * `code` - The function's code.
fn finished(code: &[u8]) -> String {
    let p = program64(code);
    let a = Analysis::compute(&p);
    decompile(&p, &a, &Overlay::default(), 0x1_4000_1000).unwrap_or_default()
}

/// Returns the lifted text of a function of 32-bit instructions.
///
/// # Arguments
///
/// * `arch` - The instruction set.
/// * `words` - The instructions.
pub(super) fn lifted_words(arch: Arch, words: &[u32]) -> String {
    let code: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
    lifted(&raw::image(arch, &code, &[]), 0x40_1000)
}

/// Returns the lifted text of a function that reads the qword at `[rsp+at]`,
/// runs `store`, and returns the qword xored with the one at `[rsp+0x30]`.
///
/// The two paths into the read store different arguments there, so the
/// value read is the slot's own.
///
/// # Arguments
///
/// * `at` - The displacement read.
/// * `store` - The code between the read and the return.
fn read_then(at: u8, store: &[u8]) -> String {
    let mut code = vec![
        0x48, 0x83, 0xec, 0x78, // ASM: sub rsp,0x78
        0x48, 0x89, 0x54, 0x24, at, // ASM: mov [rsp+at],rdx
        0x4d, 0x85, 0xc0, // ASM: test r8,r8
        0x74, 0x05, // ASM: je 0x140001013
        0x4c, 0x89, 0x44, 0x24, at, // ASM: mov [rsp+at],r8
        0x48, 0x8b, 0x44, 0x24, at, // ASM: mov rax,[rsp+at]
    ];
    code.extend_from_slice(store);
    code.extend_from_slice(&[
        0x48, 0x8b, 0x4c, 0x24, 0x30, // ASM: mov rcx,[rsp+0x30]
        0x48, 0x31, 0xc8, // ASM: xor rax,rcx
        0x48, 0x83, 0xc4, 0x78, // ASM: add rsp,0x78
        0xc3, // ASM: ret
    ]);
    lifted(&program64(&code), 0x1_4000_1000)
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
pub(super) fn ordered(text: &str, first: &str, then: &str) {
    let after = text.split_once(first).map(|(_, rest)| rest);
    assert!(
        after.is_some_and(|rest| rest.contains(then)),
        "{first} before {then}\n{text}"
    );
}

/// Asserts that a text holds each of `lines` whole, in their order.
///
/// # Arguments
///
/// * `text` - The text.
/// * `lines` - The lines, without their indent.
///
/// # Panics
///
/// When one is missing or stands before the one it follows.
pub(super) fn holds_lines(text: &str, lines: &[&str]) {
    let mut rest = text.lines().map(str::trim);
    for line in lines {
        assert!(rest.any(|l| l == *line), "{line} in its place\n{text}");
    }
}

/// Checks that `text` assigns what a slot holds to some variable before a
/// store over its bytes.
///
/// # Arguments
///
/// * `text` - The lifted text.
/// * `store` - The store, as the text spells it.
/// * `slot` - The slot, as the text spells it.
///
/// # Returns
///
/// The text after the store.
///
/// # Panics
///
/// When the store is missing or the slot is not read before it.
fn read_before<'t>(text: &'t str, store: &str, slot: &str) -> &'t str {
    let reads = |line: &str| {
        line.split_once(" = ")
            .is_some_and(|(_, v)| v.contains(slot))
    };
    let after = text
        .split_once(store)
        .and_then(|(before, after)| before.lines().any(reads).then_some(after));
    assert!(after.is_some(), "{slot} read before {store}\n{text}");
    after.unwrap_or_default()
}

/// Checks that `text` reads a slot before a store over its bytes, and
/// names it nowhere after.
///
/// # Arguments
///
/// * `text` - The lifted text.
/// * `store` - The store, as the text spells it.
/// * `slot` - The slot's name.
///
/// # Panics
///
/// When the store is missing, the slot is not read before it or it is named
/// after it.
fn unread_after(text: &str, store: &str, slot: &str) {
    assert!(
        !read_before(text, store, slot).contains(slot),
        "{slot} after {store}\n{text}"
    );
}

/// A slot read before a wide store over it is read before it in the text,
/// wherever in the 32 or 64 bytes it lies.
#[test]
fn a_slot_is_read_before_the_wide_store_that_covers_it() {
    ordered(&read_then(0x48, &COPY_32), "= local_28;", "local_40 = ");
    ordered(&read_then(0x68, &COPY_64), "= local_8;", "local_40 = ");
}

/// A slot read before a store without a model is read before its comment.
#[test]
fn a_slot_is_read_before_the_unmodeled_store_that_covers_it() {
    let text = read_then(0x48, &UNMODELED_32);
    ordered(&text, "= local_28;", "/* asm: vmovdqu64");
}

/// Asserts that the slots right below and right above the 32 bytes at
/// `[rsp+0x30]` that `store` writes are still read where they are used.
///
/// # Arguments
///
/// * `store` - The store's code.
///
/// # Panics
///
/// When either read is written out early.
fn neighbors_stay_pending(store: &[u8]) {
    for (at, slot) in [(0x28, "local_48"), (0x50, "local_20")] {
        let text = read_then(at, store);
        assert!(!text.contains(&format!("= {slot};")), "{text}");
        ordered(&text, &format!("{slot} = a3;"), &format!("return {slot} ^"));
    }
}

/// A read that ends where a 32-byte store starts, or starts where it ends,
/// stays in the expression that uses it.
#[test]
fn a_slot_beside_a_wide_store_keeps_its_read_pending() {
    neighbors_stay_pending(&COPY_32);
}

/// So does one beside a store without a model.
#[test]
fn a_slot_beside_an_unmodeled_store_keeps_its_read_pending() {
    neighbors_stay_pending(&UNMODELED_32);
}

/// Asserts that a constant stored at `[rsp+0x48]` is not what the slot is
/// said to hold once `store` has written 32 bytes at `[rsp+0x30]` over it.
///
/// `local_28` is the variable the constant was stored to, which nothing
/// assigns again, so the bytes written over it are read through the slot
/// stored.
///
/// # Arguments
///
/// * `store` - The store's code.
///
/// # Panics
///
/// When the constant, or the variable that held it, is returned.
fn ends_the_constant_it_covers(store: &[u8]) {
    let mut code = vec![
        0x48, 0x83, 0xec, 0x78, // ASM: sub rsp,0x78
        0x48, 0xc7, 0x44, 0x24, 0x48, 0x05, 0x00, 0x00, 0x00, // ASM: mov qword [rsp+0x48],5
    ];
    code.extend_from_slice(store);
    code.extend_from_slice(&[
        0x48, 0x8b, 0x44, 0x24, 0x48, // ASM: mov rax,[rsp+0x48]
        0x48, 0x83, 0xc4, 0x78, // ASM: add rsp,0x78
        0xc3, // ASM: ret
    ]);
    let text = lifted(&program64(&code), 0x1_4000_1000);
    assert!(!text.contains("return 5;"), "{text}");
    assert!(
        text.contains("return *(uint64_t*)(&local_40 + 0x18);"),
        "{text}"
    );
}

/// A constant in the upper half of what a wide store covers ends there.
#[test]
fn a_wide_store_ends_the_constant_it_covers() {
    ends_the_constant_it_covers(&COPY_32);
}

/// A store without a model ends the constant it covers.
#[test]
fn an_unmodeled_store_ends_the_constant_it_covers() {
    ends_the_constant_it_covers(&UNMODELED_32);
}

/// A store into the upper half of a wide store's bytes is written after it,
/// though a read of its own writes it out first.
#[test]
fn a_store_into_a_wide_store_is_written_after_it() {
    let mut code = vec![0x48, 0x83, 0xec, 0x78]; // ASM: sub rsp,0x78
    code.extend_from_slice(&COPY_32);
    code.extend_from_slice(&[
        0x48, 0x89, 0x54, 0x24, 0x48, // ASM: mov [rsp+0x48],rdx
        0x0f, 0xb6, 0x44, 0x24, 0x48, // ASM: movzx eax,byte [rsp+0x48]
        0x48, 0x83, 0xc4, 0x78, // ASM: add rsp,0x78
        0xc3, // ASM: ret
    ]);
    let text = lifted(&program64(&code), 0x1_4000_1000);
    ordered(&text, "local_40 = ", "local_28 = a2;");
}

/// A 16-byte store over the first half of a 32-byte one leaves its upper
/// half, so both are written.
#[test]
fn a_store_over_half_a_wide_store_keeps_the_other_half() {
    let mut code = vec![0x48, 0x83, 0xec, 0x78]; // ASM: sub rsp,0x78
    code.extend_from_slice(&COPY_32);
    code.extend_from_slice(&[
        0x0f, 0x10, 0x0a, // ASM: movups xmm1,[rdx]
        0x0f, 0x11, 0x4c, 0x24, 0x30, // ASM: movups [rsp+0x30],xmm1
        0x48, 0x8b, 0x44, 0x24, 0x40, // ASM: mov rax,[rsp+0x40]
        0x48, 0x83, 0xc4, 0x78, // ASM: add rsp,0x78
        0xc3, // ASM: ret
    ]);
    let text = lifted(&program64(&code), 0x1_4000_1000);
    assert_eq!(text.matches("local_40 = ").count(), 2, "{text}");
    assert!(
        text.contains("return *(uint64_t*)(&local_40 + 0x10);"),
        "{text}"
    );
}

/// Two paths that each store 32 bytes at `[rsp+0x30]`, a 16-byte store over
/// their first half, and a return of the qword at `[rsp+0x48]`.
const HALF_OVER_TWO_PATHS: [u8; 50] = [
    0x48, 0x83, 0xec, 0x78, // ASM: sub rsp,0x78
    0x4d, 0x85, 0xc0, // ASM: test r8,r8
    0x74, 0x0c, // ASM: je 0x140001015
    0xc5, 0xfc, 0x10, 0x01, // ASM: vmovups ymm0,[rcx]
    0xc5, 0xfc, 0x11, 0x44, 0x24, 0x30, // ASM: vmovups [rsp+0x30],ymm0
    0xeb, 0x0a, // ASM: jmp 0x14000101f
    0xc5, 0xfc, 0x10, 0x02, // ASM: vmovups ymm0,[rdx]
    0xc5, 0xfc, 0x11, 0x44, 0x24, 0x30, // ASM: vmovups [rsp+0x30],ymm0
    0x41, 0x0f, 0x10, 0x09, // ASM: movups xmm1,[r9]
    0x0f, 0x11, 0x4c, 0x24, 0x30, // ASM: movups [rsp+0x30],xmm1
    0x48, 0x8b, 0x44, 0x24, 0x48, // ASM: mov rax,[rsp+0x48]
    0x48, 0x83, 0xc4, 0x78, // ASM: add rsp,0x78
    0xc3, // ASM: ret
];

/// A 16-byte store in a later block over the first half of a 32-byte one
/// leaves its upper half, so the store of each path is written. The text
/// spells the later block once on each path.
#[test]
fn a_store_over_half_a_wide_store_keeps_it_across_blocks() {
    let text = lifted(&program64(&HALF_OVER_TWO_PATHS), 0x1_4000_1000);
    let later = "local_40 = *(uint128_t*)a4;";
    ordered(&text, "local_40 = *(uint128_t*)a1;", later);
    ordered(&text, "local_40 = *(uint128_t*)a2;", later);
    assert_eq!(text.matches("local_40 = ").count(), 4, "{text}");
    assert!(
        text.contains("return *(uint64_t*)(&local_40 + 0x18);"),
        "{text}"
    );
}

/// The text a reader gets keeps the 32-byte store of each path, and reads
/// its upper half through the slot stored.
#[test]
fn the_finished_text_keeps_the_wide_store_of_each_path() {
    let text = finished(&HALF_OVER_TWO_PATHS);
    let code: Vec<&str> = text.lines().filter(|l| !l.starts_with("//")).collect();
    for part in ["a1", "a2", "local_40 = ", "&local_40 + 0x18"] {
        assert!(
            code.iter().any(|line| line.contains(part)),
            "{part}\n{text}"
        );
    }
}

/// The header says how long a slot is that the text reads past its type.
#[test]
fn a_slot_read_past_its_type_is_said_to_be_as_long_as_its_store() {
    let text = finished(&HALF_OVER_TWO_PATHS);
    let note = "\n// local_40 is 32 bytes: its type says the first 16,";
    assert!(text.contains(note), "{text}");
}

/// Returns the finished text of a function that runs `stores` and returns
/// the qword at `[rsp+0x48]`.
///
/// # Arguments
///
/// * `stores` - The code before the read.
fn upper_half_after(stores: &[u8]) -> String {
    let mut code = vec![0x48, 0x83, 0xec, 0x78]; // ASM: sub rsp,0x78
    code.extend_from_slice(stores);
    code.extend_from_slice(&[
        0x48, 0x8b, 0x44, 0x24, 0x48, // ASM: mov rax,[rsp+0x48]
        0x48, 0x83, 0xc4, 0x78, // ASM: add rsp,0x78
        0xc3, // ASM: ret
    ]);
    finished(&code)
}

/// A slot is as long as a store to it that has no model.
#[test]
fn a_slot_read_past_an_unmodeled_store_is_said_to_be_as_long() {
    let text = upper_half_after(&UNMODELED_32);
    let note = "\n// local_40 is 32 bytes: its type says the first 16,";
    assert!(text.contains(note), "{text}");
}

/// A slot an 8-byte store declares is said to hold 8 bytes by its type,
/// whatever longer store follows.
#[test]
fn a_slot_declared_narrower_than_its_store_is_said_to_be_so() {
    let mut stores = vec![0x48, 0x89, 0x54, 0x24, 0x30]; // ASM: mov [rsp+0x30],rdx
    stores.extend_from_slice(&COPY_32);
    let text = upper_half_after(&stores);
    assert!(text.contains("uint64_t local_40;"), "{text}");
    let note = "\n// local_40 is 32 bytes: its type says the first 8,";
    assert!(text.contains(note), "{text}");
}

/// A slot the text declares as an array is as long as the array says.
#[test]
fn a_slot_declared_as_an_array_has_no_note_of_its_length() {
    let mut code = vec![0x48, 0x83, 0xec, 0x78]; // ASM: sub rsp,0x78
    code.extend_from_slice(&COPY_32);
    code.extend_from_slice(&[
        0x0f, 0xb6, 0xd2, // ASM: movzx edx,dl
        0x44, 0x0f, 0xb6, 0x44, 0x14, 0x30, // ASM: movzx r8d,byte [rsp+rdx+0x30]
        0x48, 0x8b, 0x44, 0x24, 0x48, // ASM: mov rax,[rsp+0x48]
        0x4c, 0x01, 0xc0, // ASM: add rax,r8
        0x48, 0x83, 0xc4, 0x78, // ASM: add rsp,0x78
        0xc3, // ASM: ret
    ]);
    let text = finished(&code);
    assert!(text.contains("uint128_t local_40[4];"), "{text}");
    assert!(!text.contains("// local_40 is "), "{text}");
}

/// Returns the finished text of a function that runs `store`, hands a
/// callee the address `[rsp+at]`, and returns what `load` reads.
/// The callee writes 7 to the qword it is handed.
///
/// # Arguments
///
/// * `store` - The code before the call.
/// * `at` - The displacement of the address.
/// * `load` - The load of `rax` after the call.
fn read_after_call(store: &[u8], at: u8, load: &[u8]) -> String {
    let mut code = vec![0x48, 0x81, 0xec, 0x88, 0x00, 0x00, 0x00]; // ASM: sub rsp,0x88
    code.extend_from_slice(store);
    code.extend_from_slice(&[0x48, 0x8d, 0x4c, 0x24, at, 0xe8]); // ASM: lea rcx,[rsp+at]; call 0x140001040
    let rel = u32::try_from(0x40 - code.len() - 4).unwrap_or_default();
    code.extend_from_slice(&rel.to_le_bytes());
    code.extend_from_slice(load);
    code.extend_from_slice(&[
        0x48, 0x81, 0xc4, 0x88, 0x00, 0x00, 0x00, // ASM: add rsp,0x88
        0xc3, // ASM: ret
    ]);
    code.resize(0x40, 0xcc);
    code.extend_from_slice(&[
        0x48, 0xc7, 0x01, 0x07, 0x00, 0x00, 0x00, // ASM: mov qword [rcx],7
        0xc3, // ASM: ret
    ]);
    finished(&code)
}

/// A 16-byte store that starts below an address a callee is handed, and
/// reaches over it, is written before the call, and what the callee wrote
/// is read after it.
#[test]
fn a_vector_store_over_an_escaped_address_is_written_before_the_call() {
    let text = read_after_call(
        &[
            0x0f, 0x57, 0xc0, // ASM: xorps xmm0,xmm0
            0x0f, 0x11, 0x44, 0x24, 0x60, // ASM: movups [rsp+0x60],xmm0
        ],
        0x68,
        &[0x48, 0x8b, 0x44, 0x24, 0x68], // ASM: mov rax,[rsp+0x68]
    );
    ordered(&text, "local_20 = 0;", "(&local_18)");
    ordered(&text, "(&local_18)", "return local_18;");
}

/// So is an 8-byte store whose high dword the callee is handed.
#[test]
fn a_store_over_an_escaped_dword_is_written_before_the_call() {
    let text = read_after_call(
        &[0x48, 0xc7, 0x44, 0x24, 0x60, 0x00, 0x00, 0x00, 0x00], // ASM: mov qword [rsp+0x60],0
        0x64,
        &[0x8b, 0x44, 0x24, 0x64], // ASM: mov eax,[rsp+0x64]
    );
    ordered(&text, "local_20 = 0;", "(&local_1c)");
    ordered(&text, "(&local_1c)", "return local_1c;");
}

/// So is a 32-byte store whose upper half alone holds the address, and the
/// read after the call does not go through the slot stored.
#[test]
fn a_wide_store_over_an_escaped_address_is_written_before_the_call() {
    let load = [0x48, 0x8b, 0x44, 0x24, 0x48]; // ASM: mov rax,[rsp+0x48]
    let text = read_after_call(&COPY_32, 0x48, &load);
    ordered(&text, "local_50 = ", "(&local_38)");
    ordered(&text, "(&local_38)", "return local_38;");
}

/// The bytes a wide store wrote below the address are still read through
/// its slot after the call.
#[test]
fn a_wide_store_keeps_its_bytes_below_an_escaped_address() {
    let load = [0x48, 0x8b, 0x44, 0x24, 0x40]; // ASM: mov rax,[rsp+0x40]
    let text = read_after_call(&COPY_32, 0x48, &load);
    ordered(&text, "local_50 = ", "(&local_38)");
    ordered(
        &text,
        "(&local_38)",
        "return *(uint64_t*)((uintptr_t)&local_50 + 0x10);",
    );
}

/// A store the atomic after it reads is written before it.
#[test]
fn a_store_is_written_before_the_atomic_that_reads_it() {
    let text = lifted(
        &program64(&[
            0x48, 0x83, 0xec, 0x18, // ASM: sub rsp,0x18
            0xc7, 0x44, 0x24, 0x08, 0x05, 0x00, 0x00, 0x00, // ASM: mov dword [rsp+8],5
            0xf0, 0xff, 0x44, 0x24, 0x08, // ASM: lock inc dword [rsp+8]
            0x8b, 0x44, 0x24, 0x08, // ASM: mov eax,[rsp+8]
            0x48, 0x83, 0xc4, 0x18, // ASM: add rsp,0x18
            0xc3, // ASM: ret
        ]),
        0x1_4000_1000,
    );
    ordered(&text, "local_8 = 5;", "atomic_add32(");
}

/// The high dword of a slot read before an atomic on the slot is read
/// before it.
#[test]
fn a_high_half_is_read_before_the_atomic_that_covers_it() {
    let text = lifted(
        &program64(&[
            0x48, 0x83, 0xec, 0x18, // ASM: sub rsp,0x18
            0x48, 0x89, 0x54, 0x24, 0x08, // ASM: mov [rsp+8],rdx
            0x4d, 0x85, 0xc0, // ASM: test r8,r8
            0x74, 0x05, // ASM: je 0x140001013
            0x4c, 0x89, 0x44, 0x24, 0x08, // ASM: mov [rsp+8],r8
            0x8b, 0x44, 0x24, 0x0c, // ASM: mov eax,[rsp+0xc]
            0xf0, 0x48, 0x0f, 0xc1, 0x4c, 0x24, 0x08, // ASM: lock xadd [rsp+8],rcx
            0x48, 0x01, 0xc8, // ASM: add rax,rcx
            0x48, 0x83, 0xc4, 0x18, // ASM: add rsp,0x18
            0xc3, // ASM: ret
        ]),
        0x1_4000_1000,
    );
    ordered(&text, "= local_4;", "= xadd64(");
}

/// A slot an atomic at a computed address may write is written before it,
/// and is not the constant it held.
#[test]
fn an_atomic_at_a_computed_address_ends_the_constant_it_may_overwrite() {
    let text = lifted(
        &program64(&[
            0x48, 0x83, 0xec, 0x18, // ASM: sub rsp,0x18
            0x0f, 0xb6, 0xc9, // ASM: movzx ecx,cl
            0xc7, 0x44, 0x24, 0x10, 0x05, 0x00, 0x00, 0x00, // ASM: mov dword [rsp+0x10],5
            0xf0, 0xff, 0x44, 0x8c, 0x08, // ASM: lock inc dword [rsp+rcx*4+8]
            0x8b, 0x44, 0x24, 0x10, // ASM: mov eax,[rsp+0x10]
            0x48, 0x83, 0xc4, 0x18, // ASM: add rsp,0x18
            0xc3, // ASM: ret
        ]),
        0x1_4000_1000,
    );
    ordered(&text, "local_0 = 5;", "atomic_add32(");
    assert!(!text.contains("return 5;"), "{text}");
}

/// A slot `maskmovdqu` may write through `rdi`, which it does not spell, is
/// not the constant it held.
#[test]
fn a_store_through_an_implied_register_ends_the_constant_it_may_overwrite() {
    let text = lifted(
        &program64(&[
            0x48, 0x83, 0xec, 0x18, // ASM: sub rsp,0x18
            0x48, 0x8d, 0x3c, 0x24, // ASM: lea rdi,[rsp]
            0x48, 0xc7, 0x44, 0x24, 0x08, 0x05, 0x00, 0x00, 0x00, // ASM: mov qword [rsp+8],5
            0x66, 0x0f, 0xf7, 0xc1, // ASM: maskmovdqu xmm0,xmm1
            0x48, 0x8b, 0x44, 0x24, 0x08, // ASM: mov rax,[rsp+8]
            0x48, 0x83, 0xc4, 0x18, // ASM: add rsp,0x18
            0xc3, // ASM: ret
        ]),
        0x1_4000_1000,
    );
    ordered(&text, "local_8 = 5;", "/* asm: maskmovdqu");
    assert!(!text.contains("return 5;"), "{text}");
}

/// `movdir64b` writes the 64 bytes at its register, not those its memory
/// operand reads.
#[test]
fn a_store_beside_a_memory_operand_it_reads_ends_the_constant_it_covers() {
    ends_the_constant_it_covers(&[
        0x48, 0x8d, 0x4c, 0x24, 0x30, // ASM: lea rcx,[rsp+0x30]
        0x66, 0x0f, 0x38, 0xf8, 0x0a, // ASM: movdir64b rcx,[rdx]
    ]);
}

/// A store a load without a model reads is written before the load.
///
/// The slot is stored again after the load, which no longer hides the store
/// the load reads.
#[test]
fn a_store_is_written_before_the_unmodeled_load_that_reads_it() {
    let text = lifted(
        &program64(&[
            0x48, 0x83, 0xec, 0x78, // ASM: sub rsp,0x78
            0x48, 0x89, 0x54, 0x24, 0x30, // ASM: mov [rsp+0x30],rdx
            0x62, 0xf1, 0xfe, 0x28, 0x6f, 0x84, 0x24, 0x30, 0x00, 0x00,
            0x00, // ASM: vmovdqu64 ymm0,[rsp+0x30]
            0x4c, 0x89, 0x44, 0x24, 0x30, // ASM: mov [rsp+0x30],r8
            0x62, 0xf1, 0xfe, 0x28, 0x7f, 0x01, // ASM: vmovdqu64 [rcx],ymm0
            0x48, 0x83, 0xc4, 0x78, // ASM: add rsp,0x78
            0xc3, // ASM: ret
        ]),
        0x1_4000_1000,
    );
    ordered(&text, "local_40 = a2;", "/* asm: vmovdqu64");
}

/// Returns the lifted text of a function that reads the low dword of a slot
/// into `eax` or `ecx`, stores a double over the slot, and runs `use_it`.
///
/// # Arguments
///
/// * `load` - The load of the low dword.
/// * `use_it` - The instructions that read the slot's high dword.
fn low_half_then_store(load: [u8; 4], use_it: &[u8]) -> String {
    let mut code = vec![
        0x48, 0x83, 0xec, 0x18, // ASM: sub rsp,0x18
        0x48, 0x89, 0x54, 0x24, 0x08, // ASM: mov [rsp+8],rdx
        0x4d, 0x85, 0xc0, // ASM: test r8,r8
        0x74, 0x05, // ASM: je 0x140001013
        0x4c, 0x89, 0x44, 0x24, 0x08, // ASM: mov [rsp+8],r8
        0xf2, 0x0f, 0x10, 0x01, // ASM: movsd xmm0,[rcx]
    ];
    code.extend_from_slice(&load);
    code.extend_from_slice(&[
        0xf2, 0x0f, 0x11, 0x44, 0x24, 0x08, // ASM: movsd [rsp+8],xmm0
    ]);
    code.extend_from_slice(use_it);
    code.extend_from_slice(&[
        0x48, 0x83, 0xc4, 0x18, // ASM: add rsp,0x18
        0xc3, // ASM: ret
    ]);
    lifted(&program64(&code), 0x1_4000_1000)
}

/// A register that holds a slot's old low half is read before the memory
/// operand of the same instruction writes the new slot out.
#[test]
fn a_register_operand_is_read_before_the_store_its_memory_operand_writes_out() {
    let text = low_half_then_store(
        [0x8b, 0x44, 0x24, 0x08],  // ASM: mov eax,[rsp+8]
        &[0x33, 0x44, 0x24, 0x0c], // ASM: xor eax,[rsp+0xc]
    );
    unread_after(&text, "local_8 = *(double*)a1;", "local_8");
}

/// A register no later instruction reads is kept for the one that writes
/// the new slot out.
#[test]
fn a_register_read_last_beside_a_memory_operand_keeps_its_value() {
    let text = low_half_then_store(
        [0x8b, 0x4c, 0x24, 0x08], // ASM: mov ecx,[rsp+8]
        &[
            0x3b, 0x4c, 0x24, 0x0c, // ASM: cmp ecx,[rsp+0xc]
            0x0f, 0x94, 0xc0, // ASM: sete al
            0x0f, 0xb6, 0xc0, // ASM: movzx eax,al
        ],
    );
    unread_after(&text, "local_8 = *(double*)a1;", "local_8");
}

/// A register that holds a slot's old value is read as it was beside a
/// memory operand above that slot, whose small index is
/// copied out only when the read writes a store out.
#[test]
fn a_store_below_a_computed_operand_stays_after_the_register_it_would_change() {
    let head = [
        0x48, 0x83, 0xec, 0x28, // ASM: sub rsp,0x28
        0x48, 0x89, 0x0c, 0x24, // ASM: mov [rsp],rcx
        0x4d, 0x89, 0xca, // ASM: mov r10,r9
        0x4d, 0x85, 0xc0, // ASM: test r8,r8
        0x74, 0x03, // ASM: je 0x140001013
        0x4d, 0x89, 0xc2, // ASM: mov r10,r8
        0x48, 0x8b, 0x04, 0x24, // ASM: mov rax,[rsp]
        0x48, 0x89, 0x14, 0x24, // ASM: mov [rsp],rdx
    ];
    let above = [0x4c, 0x89, 0x4c, 0x24, 0x08]; // ASM: mov [rsp+8],r9
    let tail = [
        0x4d, 0x89, 0xd3, // ASM: mov r11,r10
        0x49, 0x83, 0xe3, 0x01, // ASM: and r11,1
        0x4c, 0x8b, 0x11, // ASM: mov r10,[rcx]
        0x4a, 0x03, 0x44, 0xdc, 0x08, // ASM: add rax,[rsp+r11*8+8]
        0x4c, 0x31, 0xd0, // ASM: xor rax,r10
        0x48, 0x83, 0xc4, 0x28, // ASM: add rsp,0x28
        0xc3, // ASM: ret
    ];
    for (stored, line) in [
        (&[][..], "(a1 + ((uint64_t*)&local_18)[r10 & 1])"),
        (&above, "local_18 = a4;"),
    ] {
        let p = program64(&[&head, stored, &tail].concat());
        let text = lifted(&p, 0x1_4000_1000);
        assert!(text.contains(line), "{text}");
        assert!(!text.contains("local_20"), "{text}");
        replays_clean(&p, &Analysis::compute(&p), &[0x1_4000_1000]);
    }
}

/// A register that holds a slot's old value is read before the store over
/// the slot where the operand's index is itself written out, and its name
/// alone does not say the operand stays above the slot.
#[test]
fn a_register_is_read_before_the_store_an_index_written_out_may_reach() {
    let p = program64(&[
        0x48, 0x83, 0xec, 0x28, // ASM: sub rsp,0x28
        0x48, 0x8b, 0x04, 0x24, // ASM: mov rax,[rsp]
        0x48, 0x89, 0x14, 0x24, // ASM: mov [rsp],rdx
        0x4c, 0x8b, 0x5c, 0x24, 0x10, // ASM: mov r11,[rsp+0x10]
        0x49, 0x83, 0xe3, 0x01, // ASM: and r11,1
        0x4c, 0x89, 0x44, 0x24, 0x10, // ASM: mov [rsp+0x10],r8
        0x4a, 0x03, 0x44, 0xdc, 0x08, // ASM: add rax,[rsp+r11*8+8]
        0x48, 0x83, 0xc4, 0x28, // ASM: add rsp,0x28
        0xc3, // ASM: ret
    ]);
    let text = lifted(&p, 0x1_4000_1000);
    holds_lines(&text, &["r11 = local_10 & 1;", "local_10 = a3;"]);
    holds_lines(&text, &["rax = local_20;", "local_20 = a2;"]);
    replays_clean(&p, &Analysis::compute(&p), &[0x1_4000_1000]);
}

/// A register that holds a slot's old low half is kept where the operand
/// reads the high half, past the end of the store over the low one.
#[test]
fn a_low_half_read_beside_the_high_half_agrees_with_the_emulator() {
    let code = [
        0x48, 0x83, 0xec, 0x18, // ASM: sub rsp,0x18
        0x48, 0x89, 0x54, 0x24, 0x08, // ASM: mov [rsp+8],rdx
        0x8b, 0x44, 0x24, 0x08, // ASM: mov eax,[rsp+8]
        0x44, 0x89, 0x44, 0x24, 0x08, // ASM: mov [rsp+8],r8d
        0x33, 0x44, 0x24, 0x0c, // ASM: xor eax,[rsp+0xc]
        0x48, 0x83, 0xc4, 0x18, // ASM: add rsp,0x18
        0xc3, // ASM: ret
    ];
    runs_agree(&program64(&code), 0x1_4000_1000);
}

/// So is one that holds bytes of a 32-byte store where the operand reads
/// others of it.
#[test]
fn a_register_is_read_before_the_store_a_wide_tail_writes_out() {
    let text = lifted(
        &program64(&[
            0x48, 0x83, 0xec, 0x78, // ASM: sub rsp,0x78
            0xc5, 0xfc, 0x10, 0x01, // ASM: vmovups ymm0,[rcx]
            0xc5, 0xfc, 0x11, 0x44, 0x24, 0x30, // ASM: vmovups [rsp+0x30],ymm0
            0x8b, 0x44, 0x24, 0x40, // ASM: mov eax,[rsp+0x40]
            0x48, 0x89, 0x54, 0x24, 0x40, // ASM: mov [rsp+0x40],rdx
            0x33, 0x44, 0x24, 0x48, // ASM: xor eax,[rsp+0x48]
            0x48, 0x83, 0xc4, 0x78, // ASM: add rsp,0x78
            0xc3, // ASM: ret
        ]),
        0x1_4000_1000,
    );
    read_before(&text, "local_30 = a2;", "&local_40");
}

/// So is the index of a bit string, whose word may be any slot.
#[test]
fn a_bit_index_is_read_before_the_store_its_bit_string_writes_out() {
    let text = lifted(
        &program64(&[
            0x48, 0x83, 0xec, 0x28, // ASM: sub rsp,0x28
            0x89, 0x54, 0x24, 0x18, // ASM: mov [rsp+0x18],edx
            0x45, 0x85, 0xc0, // ASM: test r8d,r8d
            0x74, 0x05, // ASM: je 0x140001012
            0x44, 0x89, 0x44, 0x24, 0x18, // ASM: mov [rsp+0x18],r8d
            0x8b, 0x44, 0x24, 0x18, // ASM: mov eax,[rsp+0x18]
            0x44, 0x89, 0x4c, 0x24, 0x18, // ASM: mov [rsp+0x18],r9d
            0x0f, 0xa3, 0x44, 0x24, 0x10, // ASM: bt [rsp+0x10],eax
            0x0f, 0x92, 0xc0, // ASM: setb al
            0x0f, 0xb6, 0xc0, // ASM: movzx eax,al
            0x48, 0x83, 0xc4, 0x28, // ASM: add rsp,0x28
            0xc3, // ASM: ret
        ]),
        0x1_4000_1000,
    );
    unread_after(&text, "local_8 = a4;", "local_8");
}

/// The count of a `rep stosd` is read before a store its fill writes out.
#[test]
fn a_fill_count_is_read_before_the_store_the_fill_writes_out() {
    let text = lifted(
        &program64(&[
            0x48, 0x83, 0xec, 0x78, // ASM: sub rsp,0x78
            0x8b, 0x4c, 0x24, 0x60, // ASM: mov ecx,[rsp+0x60]
            0xc7, 0x44, 0x24, 0x60, 0x00, 0x00, 0x00, 0x00, // ASM: mov dword [rsp+0x60],0
            0x48, 0x8d, 0x7c, 0x24, 0x20, // ASM: lea rdi,[rsp+0x20]
            0x31, 0xc0, // ASM: xor eax,eax
            0xf3, 0xab, // ASM: rep stosd
            0x48, 0x83, 0xc4, 0x78, // ASM: add rsp,0x78
            0xc3, // ASM: ret
        ]),
        0x1_4000_1000,
    );
    unread_after(&text, "local_10 = 0;", "local_10");
    ordered(&text, "local_10 = 0;", "memset(");
}

/// The value a `cmpxchg` stores is read before a register that counts on
/// from the value it loads is written out.
#[test]
fn an_exchanged_value_is_read_before_its_register_moves_on() {
    let text = lifted(
        &program64(&[
            0x8b, 0x01, // ASM: mov eax,[rcx]
            0x41, 0x89, 0xd0, // ASM: mov r8d,edx
            0x8d, 0x50, 0x01, // ASM: lea edx,[rax+1]
            0xf0, 0x44, 0x0f, 0xb1, 0x01, // ASM: lock cmpxchg [rcx],r8d
            0x75, 0xf3, // ASM: jne 0x140001002
            0x89, 0xd0, // ASM: mov eax,edx
            0xc3, // ASM: ret
        ]),
        0x1_4000_1000,
    );
    let split = text.split_once("cmpxchg32(");
    let (before, call) = split.unwrap_or_else(|| panic!("{text}"));
    let stored = call
        .split_once(");")
        .and_then(|(args, _)| args.rsplit([' ', ')']).next())
        .unwrap_or_default();
    let moved = format!("{stored} = ");
    assert!(
        !before
            .lines()
            .any(|line| line.trim_start().starts_with(&moved) && line.contains("+ 1")),
        "{stored} is written before it is stored\n{text}"
    );
    assert!(!stored.is_empty() && before.contains("+ 1"), "{text}");
}

/// Returns the lifted text of a function that stores `edx` at `[rsp+8]`,
/// points `rsi` there and `rdi` at its first argument, and runs `code`.
///
/// # Arguments
///
/// * `code` - The code between the store and the return.
fn stored_then(code: &[u8]) -> String {
    let mut all = vec![
        0x48, 0x83, 0xec, 0x18, // ASM: sub rsp,0x18
        0x89, 0x54, 0x24, 0x08, // ASM: mov [rsp+8],edx
        0x48, 0x8d, 0x74, 0x24, 0x08, // ASM: lea rsi,[rsp+8]
        0x48, 0x89, 0xcf, // ASM: mov rdi,rcx
    ];
    all.extend(code);
    all.extend([
        0x48, 0x83, 0xc4, 0x18, // ASM: add rsp,0x18
        0xc3, // ASM: ret
    ]);
    lifted(&program64(&all), 0x1_4000_1000)
}

/// A store to the frame stands before the string instruction that reads it
/// through a register, modeled or not.
#[test]
fn a_store_is_written_out_before_a_string_instruction_reads_it() {
    let load = stored_then(&[0xad]); // ASM: lodsd
    ordered(&load, "local_8 = a2;", "/* asm: lodsd");
    let compare = stored_then(&[
        0xb9, 0x04, 0x00, 0x00, 0x00, // ASM: mov ecx,4
        0xf3, 0xa6, // ASM: repe cmpsb
        0x0f, 0x94, 0xc0, // ASM: sete al
        0x0f, 0xb6, 0xc0, // ASM: movzx eax,al
    ]);
    ordered(&compare, "local_8 = a2;", "memcmp(");
    let backward = stored_then(&[
        0xb9, 0x04, 0x00, 0x00, 0x00, // ASM: mov ecx,4
        0x48, 0x83, 0xc6, 0x03, // ASM: add rsi,3
        0xfd, // ASM: std
        0xf3, 0xa4, // ASM: rep movsb
        0xfc, // ASM: cld
    ]);
    ordered(&backward, "local_8 = a2;", "memmove(");
    let scan = lifted(
        &program64(&[
            0x48, 0x83, 0xec, 0x18, // ASM: sub rsp,0x18
            0xc7, 0x44, 0x24, 0x08, 0x61, 0x62, 0x63, 0x00, // ASM: mov dword [rsp+8],0x636261
            0x48, 0x8d, 0x7c, 0x24, 0x08, // ASM: lea rdi,[rsp+8]
            0x31, 0xc0, // ASM: xor eax,eax
            0x48, 0x83, 0xc9, 0xff, // ASM: or rcx,-1
            0xf2, 0xae, // ASM: repne scasb
            0x48, 0x89, 0xc8, // ASM: mov rax,rcx
            0x48, 0x83, 0xc4, 0x18, // ASM: add rsp,0x18
            0xc3, // ASM: ret
        ]),
        0x1_4000_1000,
    );
    ordered(&scan, "local_8 = ", "/* asm: repne scasb");
}

/// A store only the upper half of a 32-byte load reads is no dead store.
#[test]
fn a_wide_load_reads_the_store_in_its_upper_half() {
    let text = lifted(
        &program64(&[
            0x48, 0x83, 0xec, 0x78, // ASM: sub rsp,0x78
            0x48, 0x89, 0x54, 0x24, 0x48, // ASM: mov [rsp+0x48],rdx
            0xc5, 0xfc, 0x10, 0x44, 0x24, 0x30, // ASM: vmovups ymm0,[rsp+0x30]
            0xc5, 0xfc, 0x11, 0x01, // ASM: vmovups [rcx],ymm0
            0x48, 0x83, 0xc4, 0x78, // ASM: add rsp,0x78
            0xc3, // ASM: ret
        ]),
        0x1_4000_1000,
    );
    ordered(&text, "local_28 = a2;", "a1 = ");
}

/// A 32-byte load is read before a store into its upper half.
#[test]
fn a_wide_load_is_read_before_a_store_into_its_upper_half() {
    let text = lifted(
        &program64(&[
            0x48, 0x83, 0xec, 0x78, // ASM: sub rsp,0x78
            0xc5, 0xfc, 0x10, 0x44, 0x24, 0x30, // ASM: vmovups ymm0,[rsp+0x30]
            0x48, 0x89, 0x54, 0x24, 0x48, // ASM: mov [rsp+0x48],rdx
            0x8b, 0x44, 0x24, 0x48, // ASM: mov eax,[rsp+0x48]
            0xc5, 0xfc, 0x11, 0x01, // ASM: vmovups [rcx],ymm0
            0x48, 0x83, 0xc4, 0x78, // ASM: add rsp,0x78
            0xc3, // ASM: ret
        ]),
        0x1_4000_1000,
    );
    ordered(&text, "= local_40;", "local_28 = a2;");
}

/// A read through a computed address that starts inside a store's bytes is
/// read before the store.
#[test]
fn a_computed_read_is_read_before_the_store_that_covers_it() {
    let text = lifted(
        &program64(&[
            0x48, 0x83, 0xec, 0x78, // ASM: sub rsp,0x78
            0x0f, 0xb6, 0xc9, // ASM: movzx ecx,cl
            0x0f, 0x10, 0x02, // ASM: movups xmm0,[rdx]
            0x0f, 0xb6, 0x44, 0x0c, 0x38, // ASM: movzx eax,byte [rsp+rcx+0x38]
            0x0f, 0x11, 0x44, 0x24, 0x30, // ASM: movups [rsp+0x30],xmm0
            0x0f, 0xb6, 0x4c, 0x24, 0x30, // ASM: movzx ecx,byte [rsp+0x30]
            0x31, 0xc8, // ASM: xor eax,ecx
            0x48, 0x83, 0xc4, 0x78, // ASM: add rsp,0x78
            0xc3, // ASM: ret
        ]),
        0x1_4000_1000,
    );
    ordered(&text, "&local_38", "local_40 = ");
}

/// A comparison read through a computed address that starts below a store is
/// made before the store, though its branch comes after it.
#[test]
fn a_computed_comparison_is_made_before_the_store_it_may_reach() {
    let text = lifted(
        &program64(&[
            0x48, 0x83, 0xec, 0x78, // ASM: sub rsp,0x78
            0xc5, 0xfc, 0x10, 0x02, // ASM: vmovups ymm0,[rdx]
            0x80, 0x7c, 0x0c, 0x28, 0x00, // ASM: cmp byte [rsp+rcx+0x28],0
            0xc5, 0xfc, 0x11, 0x44, 0x24, 0x30, // ASM: vmovups [rsp+0x30],ymm0
            0x8b, 0x44, 0x24, 0x30, // ASM: mov eax,[rsp+0x30]
            0x75, 0x02, // ASM: jne 0x14000101b
            0x31, 0xc0, // ASM: xor eax,eax
            0x48, 0x83, 0xc4, 0x78, // ASM: add rsp,0x78
            0xc3, // ASM: ret
        ]),
        0x1_4000_1000,
    );
    ordered(&text, "&local_48", "local_40 = ");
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

/// A stored value that reads a slot whose new value stays pending is stored
/// as it is, though the store writes another slot out.
#[test]
fn a_stored_value_that_reads_no_slot_written_out_is_not_copied() {
    let text = lifted(
        &program64(&[
            0x48, 0x83, 0xec, 0x28, // ASM: sub rsp,0x28
            0x89, 0x54, 0x24, 0x08, // ASM: mov [rsp+8],edx
            0x45, 0x85, 0xc0, // ASM: test r8d,r8d
            0x74, 0x05, // ASM: je 0x140001012
            0x44, 0x89, 0x44, 0x24, 0x08, // ASM: mov [rsp+8],r8d
            0x8b, 0x44, 0x24, 0x08, // ASM: mov eax,[rsp+8]
            0x89, 0x4c, 0x24, 0x08, // ASM: mov [rsp+8],ecx
            0x4c, 0x89, 0x4c, 0x24, 0x18, // ASM: mov [rsp+0x18],r9
            0x89, 0x44, 0x24, 0x1c, // ASM: mov [rsp+0x1c],eax
            0x8b, 0x44, 0x24, 0x08, // ASM: mov eax,[rsp+8]
            0x48, 0x03, 0x44, 0x24, 0x18, // ASM: add rax,[rsp+0x18]
            0x48, 0x83, 0xc4, 0x28, // ASM: add rsp,0x28
            0xc3, // ASM: ret
        ]),
        0x1_4000_1000,
    );
    ordered(&text, "local_8 = a4;", "local_4 = local_18;");
}

/// An arm64 pair store covers the high half of its second register's slot.
#[test]
fn a_slot_is_read_before_the_arm64_pair_store_that_covers_it() {
    let words = [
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
    let text = lifted_words(Arch::Arm64, &words);
    ordered(&text, "= local_18;", "local_20 = ");
}

/// Asserts that `store`, which stores `r0` and `r1` at `[sp]`, stores the
/// byte `r1` read from the first word as it was before that word's store.
///
/// # Arguments
///
/// * `store` - The store.
///
/// # Panics
///
/// When the byte is read after the word is stored.
fn stores_an_overwritten_byte(store: u32) {
    let words = [
        0xe24d_d008, // ASM: sub sp, sp, #8
        0xe58d_2000, // ASM: str r2, [sp]
        0xe353_0000, // ASM: cmp r3, #0
        0x0a00_0000, // ASM: beq 0x401014
        0xe58d_3000, // ASM: str r3, [sp]
        0xe5dd_1001, // ASM: ldrb r1, [sp, #1]
        store,
        0xe5dd_3000, // ASM: ldrb r3, [sp]
        0xe59d_0004, // ASM: ldr r0, [sp, #4]
        0xe020_0003, // ASM: eor r0, r0, r3
        0xe28d_d008, // ASM: add sp, sp, #8
        0xe12f_ff1e, // ASM: bx lr
    ];
    let text = lifted_words(Arch::Arm, &words);
    unread_after(&text, "local_8 = a1;", "local_7");
}

/// A register of a double-word store that holds a byte its first word
/// overwrites is stored as it was before.
#[test]
fn an_a32_double_store_reads_its_second_register_before_overwriting_it() {
    stores_an_overwritten_byte(0xe1cd_00f0); // ASM: strd r0, r1, [sp]
}

/// So is a register of a multiple store.
#[test]
fn an_a32_multiple_store_reads_its_second_register_before_overwriting_it() {
    stores_an_overwritten_byte(0xe88d_0003); // ASM: stm sp, {r0, r1}
}

/// So is a register of a floating-point multiple store.
#[test]
fn an_a32_vector_multiple_store_reads_its_second_register_before_overwriting_it() {
    let words = [
        0xe24d_d010, // ASM: sub sp, sp, #0x10
        0xed90_0b00, // ASM: vldr d0, [r0]
        0xed9d_1b01, // ASM: vldr d1, [sp, #4]
        0xec8d_0b04, // ASM: vstmia sp, {d0, d1}
        0xe59d_0000, // ASM: ldr r0, [sp]
        0xe59d_1008, // ASM: ldr r1, [sp, #8]
        0xe020_0001, // ASM: eor r0, r0, r1
        0xe28d_d010, // ASM: add sp, sp, #0x10
        0xe12f_ff1e, // ASM: bx lr
    ];
    let text = lifted_words(Arch::Arm, &words);
    unread_after(&text, "local_10 = ", "local_c");
}

/// Asserts that `store`, which stores `v0` and `v1` at `[sp]`, stores the
/// qword `v1` read from the first block as it was before that block's
/// store.
///
/// # Arguments
///
/// * `store` - The store.
///
/// # Panics
///
/// When the qword is read after the block is stored.
fn stores_an_overwritten_vector(store: u32) {
    let words = [
        0xd100_83ff, // ASM: sub sp, sp, #0x20
        0xf900_07e1, // ASM: str x1, [sp, #8]
        0xb400_0042, // ASM: cbz x2, 0x401010
        0xf900_07e2, // ASM: str x2, [sp, #8]
        0x3dc0_0000, // ASM: ldr q0, [x0]
        0xfd40_07e1, // ASM: ldr d1, [sp, #8]
        store,
        0xf940_03e3, // ASM: ldr x3, [sp]
        0xf940_0be4, // ASM: ldr x4, [sp, #0x10]
        0xca04_0060, // ASM: eor x0, x3, x4
        0x9100_83ff, // ASM: add sp, sp, #0x20
        0xd65f_03c0, // ASM: ret
    ];
    let text = lifted_words(Arch::Arm64, &words);
    unread_after(&text, "local_20 = ", "local_18");
}

/// So is a register of an arm64 structure store.
#[test]
fn an_arm64_structure_store_reads_its_second_register_before_overwriting_it() {
    stores_an_overwritten_vector(0x4c00_a3e0); // ASM: st1 {v0.16b, v1.16b}, [sp]
}

/// So is a register of an interleaved one, whose every block reads both.
#[test]
fn an_arm64_interleaved_store_reads_its_registers_before_overwriting_them() {
    stores_an_overwritten_vector(0x4c00_83e0); // ASM: st2 {v0.16b, v1.16b}, [sp]
}

/// So is the second register of an arm64 exclusive pair store.
#[test]
fn an_arm64_exclusive_pair_store_reads_its_second_register_before_overwriting_it() {
    let words = [
        0xd100_83ff, // ASM: sub sp, sp, #0x20
        0xf900_03e1, // ASM: str x1, [sp]
        0xb400_0042, // ASM: cbz x2, 0x401010
        0xf900_03e2, // ASM: str x2, [sp]
        0xb940_07e4, // ASM: ldr w4, [sp, #4]
        0xc825_13e3, // ASM: stxp w5, x3, x4, [sp]
        0xb940_03e3, // ASM: ldr w3, [sp]
        0xf940_07e4, // ASM: ldr x4, [sp, #8]
        0xca04_0060, // ASM: eor x0, x3, x4
        0x9100_83ff, // ASM: add sp, sp, #0x20
        0xd65f_03c0, // ASM: ret
    ];
    let text = lifted_words(Arch::Arm64, &words);
    unread_after(&text, "local_20 = a4;", "local_1c");
}

/// A slot a store under a condition may write is not the constant it held.
#[test]
fn a_store_under_a_condition_ends_the_constant_it_may_overwrite() {
    let words = [
        0xe24d_d008, // ASM: sub sp, sp, #8
        0xe3a0_2005, // ASM: mov r2, #5
        0xe58d_2004, // ASM: str r2, [sp, #4]
        0xe350_0000, // ASM: cmp r0, #0
        0x158d_1004, // ASM: strne r1, [sp, #4]
        0xe59d_0004, // ASM: ldr r0, [sp, #4]
        0xe28d_d008, // ASM: add sp, sp, #8
        0xe12f_ff1e, // ASM: bx lr
    ];
    let text = lifted_words(Arch::Arm, &words);
    ordered(&text, "local_4 = 5;", "/* asm: strne");
    assert!(text.contains("return local_4;"), "{text}");
}

/// Returns the lifted text of a function that stores 5 at `[sp, #4]` and
/// `[sp, #0x10]`, runs `vst1.32 {d0}, [sp]`, which the lifter does not
/// model, and returns what `load` reads.
///
/// # Arguments
///
/// * `load` - The load of `r0`.
fn after_a_vector_store(load: u32) -> String {
    let words = [
        0xe24d_d028, // ASM: sub sp, sp, #0x28
        0xe3a0_2005, // ASM: mov r2, #5
        0xe58d_2004, // ASM: str r2, [sp, #4]
        0xe58d_2010, // ASM: str r2, [sp, #0x10]
        0xf40d_078f, // ASM: vst1.32 {d0}, [sp]
        load,
        0xe28d_d028, // ASM: add sp, sp, #0x28
        0xe12f_ff1e, // ASM: bx lr
    ];
    lifted_words(Arch::Arm, &words)
}

/// A NEON store ends the constant in the eight bytes it writes.
#[test]
fn a_neon_store_ends_the_constant_it_covers() {
    let text = after_a_vector_store(0xe59d_0004); // ASM: ldr r0, [sp, #4]
    ordered(&text, "local_24 = 5;", "/* asm: ");
    assert!(!text.contains("return 5;"), "{text}");
}

/// It leaves the constant past them.
#[test]
fn a_neon_store_keeps_the_constant_past_it() {
    let text = after_a_vector_store(0xe59d_0010); // ASM: ldr r0, [sp, #0x10]
    assert!(text.contains("return 5;"), "{text}");
}

/// What a callee wrote inside a 32-byte NEON store is read as its own slot
/// after the call, not through the slot stored.
#[test]
fn a_neon_store_over_an_escaped_address_ends_at_the_call() {
    let words = [
        0xe92d_4010, // ASM: push {r4, lr}
        0xe24d_d028, // ASM: sub sp, sp, #0x28
        0xf40d_020f, // ASM: vst1.8 {d0, d1, d2, d3}, [sp]
        0xe28d_0018, // ASM: add r0, sp, #0x18
        0xeb00_0002, // ASM: bl 0x401020
        0xe59d_0018, // ASM: ldr r0, [sp, #0x18]
        0xe28d_d028, // ASM: add sp, sp, #0x28
        0xe8bd_8010, // ASM: pop {r4, pc}
        0xe3a0_1007, // ASM: mov r1, #7
        0xe580_1000, // ASM: str r1, [r0]
        0xe12f_ff1e, // ASM: bx lr
    ];
    let text = lifted_words(Arch::Arm, &words);
    assert!(text.contains("return local_18;"), "{text}");
    assert!(!text.contains("&local_30"), "{text}");
}

/// Nor is one an arm64 compare and swap of a pair may write.
#[test]
fn an_unmodeled_arm64_store_ends_the_constant_it_may_overwrite() {
    let words = [
        0xd100_83ff, // ASM: sub sp, sp, #0x20
        0xd280_00a8, // ASM: mov x8, #5
        0xf900_07e8, // ASM: str x8, [sp, #8]
        0x4820_7fe2, // ASM: casp x0, x1, x2, x3, [sp]
        0xf940_07e0, // ASM: ldr x0, [sp, #8]
        0x9100_83ff, // ASM: add sp, sp, #0x20
        0xd65f_03c0, // ASM: ret
    ];
    let text = lifted_words(Arch::Arm64, &words);
    ordered(&text, "local_18 = 5;", "/* asm: casp");
    assert!(text.contains("return local_18;"), "{text}");
}

/// An A32 word the decoder does not know may read and write any slot: the
/// store pending at one stands before it, and the slot is read again after.
#[test]
fn an_a32_word_with_no_known_address_touches_every_slot() {
    for word in [
        0xe1ad_3f90, // ASM: strexd r3, r0, r1, [sp]
        0xe10d_0091, // ASM: swp r0, r1, [sp]
    ] {
        let words = [
            0xe24d_d008, // ASM: sub sp, sp, #8
            0xe58d_2000, // ASM: str r2, [sp]
            word,
            0xe59d_0000, // ASM: ldr r0, [sp]
            0xe28d_d008, // ASM: add sp, sp, #8
            0xe12f_ff1e, // ASM: bx lr
        ];
        let text = lifted_words(Arch::Arm, &words);
        ordered(&text, "local_8 = a3;", "/* asm: ");
        assert!(text.contains("return local_8;"), "{text}");
    }
}

/// One of a class that accesses no memory touches none: the constant in a
/// slot is still known after it.
#[test]
fn an_a32_word_without_memory_keeps_a_constant() {
    for word in [
        0xee1d_3f70, // ASM: mrc p15, 0, r3, c13, c0, 3
        0xee07_3fba, // ASM: mcr p15, 0, r3, c7, c10, 5
        0xe044_3192, // ASM: umaal r3, r4, r2, r1
        0xe651_3f92, // ASM: uadd8 r3, r1, r2
        0xe681_3fb2, // ASM: sel r3, r1, r2
        0xe703_1211, // ASM: smlad r3, r1, r2, r1
        0xe102_3051, // ASM: qadd r3, r1, r2
    ] {
        let words = [
            0xe24d_d008, // ASM: sub sp, sp, #8
            0xe3a0_c005, // ASM: mov r12, #5
            0xe58d_c000, // ASM: str r12, [sp]
            word,
            0xe59d_0000, // ASM: ldr r0, [sp]
            0xe28d_d008, // ASM: add sp, sp, #8
            0xe12f_ff1e, // ASM: bx lr
        ];
        let text = lifted_words(Arch::Arm, &words);
        ordered(&text, "/* asm: ", "return 5;");
    }
}

/// An arm64 word of the scalable vector extension may touch any slot.
#[test]
fn an_arm64_scalable_word_touches_every_slot() {
    let words = [
        0xd100_83ff, // ASM: sub sp, sp, #0x20
        0xf900_07e1, // ASM: str x1, [sp, #8]
        0xe5e0_e3e0, // ASM: st1d {z0.d}, p0, [sp]
        0xf940_07e0, // ASM: ldr x0, [sp, #8]
        0x9100_83ff, // ASM: add sp, sp, #0x20
        0xd65f_03c0, // ASM: ret
    ];
    let text = lifted_words(Arch::Arm64, &words);
    ordered(&text, "local_18 = a2;", "/* asm: ");
    assert!(text.contains("return local_18;"), "{text}");
}

/// One that computes on registers alone touches none: the constant in a slot
/// is still known after it.
#[test]
fn an_arm64_scalable_word_without_memory_keeps_a_constant() {
    for word in [
        0x25d8_e3e0, // ASM: ptrue p0.d
        0x25e1_1c00, // ASM: whilelo p0.d, x0, x1
        0x04e2_0020, // ASM: add z0.d, z1.d, z2.d
    ] {
        let words = [
            0xd100_83ff, // ASM: sub sp, sp, #0x20
            0xd280_00a8, // ASM: mov x8, #5
            0xf900_07e8, // ASM: str x8, [sp, #8]
            word,
            0xf940_07e0, // ASM: ldr x0, [sp, #8]
            0x9100_83ff, // ASM: add sp, sp, #0x20
            0xd65f_03c0, // ASM: ret
        ];
        let text = lifted_words(Arch::Arm64, &words);
        ordered(&text, "/* asm: ", "return 5;");
    }
}

/// A RISC-V system call may touch any slot: a register that holds a slot's old value is
/// read before it.
#[test]
fn a_slot_is_read_before_the_riscv_system_call_that_may_write_it() {
    let words = [
        0xff01_0113, // ASM: addi sp, sp, -0x10
        0x0081_3583, // ASM: ld a1, 8(sp)
        0x0000_0073, // ASM: ecall
        0x00b5_4533, // ASM: xor a0, a0, a1
        0x0101_0113, // ASM: addi sp, sp, 0x10
        0x0000_8067, // ASM: ret
    ];
    let text = lifted_words(Arch::RiscV64, &words);
    ordered(&text, "= local_8;", "/* asm: ecall");
}

/// The value an arm64 compare and swap expects is read before the stores
/// its own store writes out.
#[test]
fn an_arm64_compare_reads_its_operand_before_a_store_is_written_out() {
    let words = [
        0xd100_83ff, // ASM: sub sp, sp, #0x20
        0xb940_1be1, // ASM: ldr w1, [sp, #0x18]
        0xb900_1be4, // ASM: str w4, [sp, #0x18]
        0x9100_23e9, // ASM: add x9, sp, #8
        0x88a1_7d22, // ASM: cas w1, w2, [x9]
        0x2a01_03e0, // ASM: mov w0, w1
        0x9100_83ff, // ASM: add sp, sp, #0x20
        0xd65f_03c0, // ASM: ret
    ];
    let text = lifted_words(Arch::Arm64, &words);
    unread_after(&text, "local_8 = ", "local_8");
}

/// So is the value an A32 store under a condition stores.
#[test]
fn an_a32_conditional_store_reads_its_value_before_a_store_is_written_out() {
    let words = [
        0xe24d_d010, // ASM: sub sp, sp, #0x10
        0xe59d_1008, // ASM: ldr r1, [sp, #8]
        0xe58d_3008, // ASM: str r3, [sp, #8]
        0xe350_0000, // ASM: cmp r0, #0
        0x178d_1102, // ASM: strne r1, [sp, r2, lsl #2]
        0xe3a0_0000, // ASM: mov r0, #0
        0xe28d_d010, // ASM: add sp, sp, #0x10
        0xe12f_ff1e, // ASM: bx lr
    ];
    let text = lifted_words(Arch::Arm, &words);
    unread_after(&text, "local_8 = ", "local_8");
}

/// Checks that the first line of `text` to hold `user` after `register`
/// takes what `slot` held does not name the register: it reads the value
/// from before.
///
/// # Arguments
///
/// * `text` - The lifted text.
/// * `register` - The register, as the text spells it.
/// * `slot` - The slot it was loaded from.
/// * `user` - What the line that reads the old value holds.
///
/// # Panics
///
/// When the register does not take the slot, or no line after it holds
/// `user`, or that line names the register.
pub(super) fn reads_the_old(text: &str, register: &str, slot: &str, user: &str) {
    let after = text.split_once(&format!("{register} = {slot};"));
    let line = after.and_then(|(_, after)| after.lines().find(|l| l.contains(user)));
    assert!(
        line.is_some_and(|l| !l.contains(register)),
        "{user} without the new {register}\n{text}"
    );
}

/// A fill's count is the register it was copied from as it was, not the slot
/// that register was loaded from since and the fill writes over.
#[test]
fn a_fill_count_is_read_before_the_register_it_names_is_written_out() {
    let text = lifted(
        &program64(&[
            0x53, // ASM: push rbx
            0x48, 0x83, 0xec, 0x70, // ASM: sub rsp,0x70
            0x89, 0xd3, // ASM: mov ebx,edx
            0x45, 0x85, 0xc0, // ASM: test r8d,r8d
            0x74, 0x03, // ASM: je 0x14000100f
            0x44, 0x89, 0xc3, // ASM: mov ebx,r8d
            0x89, 0xd9, // ASM: mov ecx,ebx
            0x8b, 0x5c, 0x24, 0x60, // ASM: mov ebx,[rsp+0x60]
            0x48, 0x8d, 0x7c, 0x24, 0x20, // ASM: lea rdi,[rsp+0x20]
            0x31, 0xc0, // ASM: xor eax,eax
            0xf3, 0xab, // ASM: rep stosd
            0x89, 0xd8, // ASM: mov eax,ebx
            0x48, 0x83, 0xc4, 0x70, // ASM: add rsp,0x70
            0x5b, // ASM: pop rbx
            0xc3, // ASM: ret
        ]),
        0x1_4000_1000,
    );
    reads_the_old(&text, "rbx", "local_10", "memset(");
}

/// So is the value an arm64 compare and swap stores.
#[test]
fn an_arm64_swapped_value_is_read_before_the_register_it_names_is_written_out() {
    let words = [
        0xd100_c3ff, // ASM: sub sp, sp, #0x30
        0x2a03_03e9, // ASM: mov w9, w3
        0x3400_0044, // ASM: cbz w4, 0x401010
        0x2a04_03e9, // ASM: mov w9, w4
        0x2a09_03e2, // ASM: mov w2, w9
        0xb940_23e9, // ASM: ldr w9, [sp, #0x20]
        0x88a1_7fe2, // ASM: cas w1, w2, [sp]
        0x0b09_0020, // ASM: add w0, w1, w9
        0x9100_c3ff, // ASM: add sp, sp, #0x30
        0xd65f_03c0, // ASM: ret
    ];
    let text = lifted_words(Arch::Arm64, &words);
    reads_the_old(&text, "x9", "local_10", "local_30 = ");
}

/// So is the value an A32 store under a condition stores.
#[test]
fn an_a32_conditional_value_is_read_before_the_register_it_names_is_written_out() {
    let words = [
        0xe24d_d010, // ASM: sub sp, sp, #0x10
        0xe1a0_c003, // ASM: mov r12, r3
        0xe352_0000, // ASM: cmp r2, #0
        0x0a00_0000, // ASM: beq 0x401014
        0xe1a0_c002, // ASM: mov r12, r2
        0xe1a0_100c, // ASM: mov r1, r12
        0xe59d_c00c, // ASM: ldr r12, [sp, #0xc]
        0xe350_0000, // ASM: cmp r0, #0
        0x178d_1102, // ASM: strne r1, [sp, r2, lsl #2]
        0xe1a0_000c, // ASM: mov r0, r12
        0xe28d_d010, // ASM: add sp, sp, #0x10
        0xe12f_ff1e, // ASM: bx lr
    ];
    let text = lifted_words(Arch::Arm, &words);
    reads_the_old(&text, "r12", "local_4", " = ");
}

/// The bytes a dword copy leaves over are copied past the dwords: the count
/// that advances the pointers is written out before the first copy changes
/// the memory it was read from.
#[test]
fn a_count_read_from_memory_is_written_out_before_the_copy_it_advances() {
    let text = lifted(
        &program32(&[
            0x56, // ASM: push esi
            0x57, // ASM: push edi
            0x8b, 0x74, 0x24, 0x0c, // ASM: mov esi,[esp+0xc]
            0x8b, 0x7c, 0x24, 0x10, // ASM: mov edi,[esp+0x10]
            0x8b, 0x4e, 0x08, // ASM: mov ecx,[esi+8]
            0x8b, 0xd1, // ASM: mov edx,ecx
            0xc1, 0xe9, 0x02, // ASM: shr ecx,2
            0xf3, 0xa5, // ASM: rep movsd
            0x8b, 0xca, // ASM: mov ecx,edx
            0x83, 0xe1, 0x03, // ASM: and ecx,3
            0xf3, 0xa4, // ASM: rep movsb
            0x5f, // ASM: pop edi
            0x5e, // ASM: pop esi
            0xc3, // ASM: ret
        ]),
        0x40_1000,
    );
    ordered(&text, "ecx = ", "memcpy(");
}

/// Asserts that a pair load reads its first element as the slot `first`,
/// where a store the second element's read writes out changes what the
/// pending value of the first names.
///
/// # Arguments
///
/// * `arch` - The instruction set.
/// * `words` - The function, which returns its two elements xored.
/// * `first` - The first element's slot.
///
/// # Panics
///
/// When the function returns no value of that slot.
fn loads_the_first_of_a_pair(arch: Arch, words: &[u32], first: &str) {
    let text = lifted_words(arch, words);
    let back = text.rsplit_once("return ").map(|(_, value)| value);
    assert!(back.is_some_and(|value| value.contains(first)), "{text}");
}

/// A pair load reads both elements before a store either writes out.
#[test]
fn a_pair_load_reads_its_first_element_as_it_was_stored() {
    let a32 = [
        0xe24d_d008, // ASM: sub sp, sp, #8
        0xe59d_2004, // ASM: ldr r2, [sp, #4]
        0xe58d_2000, // ASM: str r2, [sp]
        0xe5cd_3004, // ASM: strb r3, [sp, #4]
        0xe1cd_00d0, // ASM: ldrd r0, r1, [sp]
        0xe020_0001, // ASM: eor r0, r0, r1
        0xe28d_d008, // ASM: add sp, sp, #8
        0xe12f_ff1e, // ASM: bx lr
    ];
    loads_the_first_of_a_pair(Arch::Arm, &a32, "local_8");
    let a64 = [
        0xd100_43ff, // ASM: sub sp, sp, #0x10
        0xf940_07e2, // ASM: ldr x2, [sp, #8]
        0xf900_03e2, // ASM: str x2, [sp]
        0x3900_23e3, // ASM: strb w3, [sp, #8]
        0xa940_07e0, // ASM: ldp x0, x1, [sp]
        0xca01_0000, // ASM: eor x0, x0, x1
        0x9100_43ff, // ASM: add sp, sp, #0x10
        0xd65f_03c0, // ASM: ret
    ];
    loads_the_first_of_a_pair(Arch::Arm64, &a64, "local_10");
}

/// The high word of a slot read before a dword store to the slot is read
/// before it in 32-bit x86 code.
#[test]
fn a_high_half_is_read_before_the_x86_store_that_covers_it() {
    let text = lifted(
        &program32(&[
            0x83, 0xec, 0x18, // ASM: sub esp,0x18
            0x8b, 0x44, 0x24, 0x1c, // ASM: mov eax,[esp+0x1c]
            0x89, 0x44, 0x24, 0x08, // ASM: mov [esp+8],eax
            0x8b, 0x4c, 0x24, 0x20, // ASM: mov ecx,[esp+0x20]
            0x85, 0xc9, // ASM: test ecx,ecx
            0x74, 0x04, // ASM: je 0x401017
            0x89, 0x4c, 0x24, 0x08, // ASM: mov [esp+8],ecx
            0x0f, 0xb7, 0x44, 0x24, 0x0a, // ASM: movzx eax,word [esp+0xa]
            0x8b, 0x54, 0x24, 0x24, // ASM: mov edx,[esp+0x24]
            0x89, 0x54, 0x24, 0x08, // ASM: mov [esp+8],edx
            0x0f, 0xb7, 0x4c, 0x24, 0x08, // ASM: movzx ecx,word [esp+8]
            0x31, 0xc8, // ASM: xor eax,ecx
            0x83, 0xc4, 0x18, // ASM: add esp,0x18
            0xc3, // ASM: ret
        ]),
        0x40_1000,
    );
    ordered(&text, "= local_a;", "local_c = a3;");
}

/// So it is in A32 code.
#[test]
fn a_high_half_is_read_before_the_a32_store_that_covers_it() {
    let words = [
        0xe24d_d010, // ASM: sub sp, sp, #0x10
        0xe58d_1008, // ASM: str r1, [sp, #8]
        0xe352_0000, // ASM: cmp r2, #0
        0x0a00_0000, // ASM: beq 0x401014
        0xe58d_2008, // ASM: str r2, [sp, #8]
        0xe1dd_00ba, // ASM: ldrh r0, [sp, #0xa]
        0xe58d_3008, // ASM: str r3, [sp, #8]
        0xe1dd_10b8, // ASM: ldrh r1, [sp, #8]
        0xe020_0001, // ASM: eor r0, r0, r1
        0xe28d_d010, // ASM: add sp, sp, #0x10
        0xe12f_ff1e, // ASM: bx lr
    ];
    let text = lifted_words(Arch::Arm, &words);
    ordered(&text, "= local_6;", "local_8 = a4;");
}

/// So is the high dword in RISC-V code.
#[test]
fn a_high_half_is_read_before_the_riscv_store_that_covers_it() {
    let words = [
        0xff01_0113, // ASM: addi sp, sp, -0x10
        0x00b1_3423, // ASM: sd a1, 8(sp)
        0x0006_0463, // ASM: beqz a2, 0x401010
        0x00c1_3423, // ASM: sd a2, 8(sp)
        0x00c1_6503, // ASM: lwu a0, 0xc(sp)
        0x00d1_3423, // ASM: sd a3, 8(sp)
        0x0081_6583, // ASM: lwu a1, 8(sp)
        0x00b5_4533, // ASM: xor a0, a0, a1
        0x0101_0113, // ASM: addi sp, sp, 0x10
        0x0000_8067, // ASM: ret
    ];
    let text = lifted_words(Arch::RiscV64, &words);
    ordered(&text, "= local_4;", "local_8 = a4;");
}

/// A load below its base by an index may read any slot, so a store pending
/// under the base is written out before it.
#[test]
fn a_store_is_written_out_before_a_load_an_index_below_its_base() {
    let words = [
        0xe24d_d010, // ASM: sub sp, sp, #0x10
        0xe58d_1004, // ASM: str r1, [sp, #4]
        0xe202_2001, // ASM: and r2, r2, #1
        0xe28d_3008, // ASM: add r3, sp, #8
        0xe713_0102, // ASM: ldr r0, [r3, -r2, lsl #2]
        0xe28d_d010, // ASM: add sp, sp, #0x10
        0xe12f_ff1e, // ASM: bx lr
    ];
    let text = lifted_words(Arch::Arm, &words);
    holds_lines(&text, &["local_c = a2;"]);
    ordered(&text, "local_c = a2;", "return ");
    agreed_in(Code::Arm(&words));
}

/// The index of such a load is read before the store over the slot it was
/// loaded from.
#[test]
fn an_index_below_a_base_is_read_before_the_store_over_its_slot() {
    let words = [
        0xe24d_d010, // ASM: sub sp, sp, #0x10
        0xe59d_2004, // ASM: ldr r2, [sp, #4]
        0xe58d_1004, // ASM: str r1, [sp, #4]
        0xe202_2001, // ASM: and r2, r2, #1
        0xe28d_3008, // ASM: add r3, sp, #8
        0xe713_0102, // ASM: ldr r0, [r3, -r2, lsl #2]
        0xe28d_d010, // ASM: add sp, sp, #0x10
        0xe12f_ff1e, // ASM: bx lr
    ];
    let text = lifted_words(Arch::Arm, &words);
    holds_lines(&text, &["local_c = a2;"]);
    unread_after(&text, "local_c = a2;", "local_c");
    agreed_in(Code::Arm(&words));
}

/// Returns a function that loads through an indexed frame address in `x3`
/// or `r3` once `access` moved it.
///
/// Its first argument is stored over the slot the index was loaded from
/// between the two.
///
/// # Arguments
///
/// * `arch` - [`Arch::Arm64`], else the ARM32 function.
/// * `access` - The access that writes the base back.
fn through_a_moved_base(arch: Arch, access: u32) -> [u32; 9] {
    if arch == Arch::Arm64 {
        [
            0xd100_83ff, // ASM: sub sp, sp, #0x20
            0xf940_0fe2, // ASM: ldr x2, [sp, #0x18]
            0x9240_0042, // ASM: and x2, x2, #1
            0x8b22_6fe3, // ASM: add x3, sp, x2, lsl #3
            0xf900_0fe0, // ASM: str x0, [sp, #0x18]
            access,
            0xf940_0060, // ASM: ldr x0, [x3]
            0x9100_83ff, // ASM: add sp, sp, #0x20
            0xd65f_03c0, // ASM: ret
        ]
    } else {
        [
            0xe24d_d010, // ASM: sub sp, sp, #0x10
            0xe59d_200c, // ASM: ldr r2, [sp, #0xc]
            0xe202_2001, // ASM: and r2, r2, #1
            0xe08d_3102, // ASM: add r3, sp, r2, lsl #2
            0xe58d_000c, // ASM: str r0, [sp, #0xc]
            access,
            0xe593_0000, // ASM: ldr r0, [r3]
            0xe28d_d010, // ASM: add sp, sp, #0x10
            0xe12f_ff1e, // ASM: bx lr
        ]
    }
}

/// A base written back is the address the access used, not one read again
/// from the slot a store written out by the access overwrote.
#[test]
fn a_base_is_written_back_from_the_register_the_access_read() {
    let accesses = [
        (Arch::Arm64, 0xf840_8461), // ASM: ldr x1, [x3], #8
        (Arch::Arm64, 0xf800_8461), // ASM: str x1, [x3], #8
        (Arch::Arm64, 0xa8c1_1464), // ASM: ldp x4, x5, [x3], #0x10
        (Arch::Arm64, 0xa881_1061), // ASM: stp x1, x4, [x3], #0x10
        (Arch::Arm64, 0x4cdf_7060), // ASM: ld1 {v0.16b}, [x3], #0x10
        (Arch::Arm, 0xe493_1004),   // ASM: ldr r1, [r3], #4
        (Arch::Arm, 0xe483_1004),   // ASM: str r1, [r3], #4
        (Arch::Arm, 0xe0c3_00d8),   // ASM: ldrd r0, r1, [r3], #8
        (Arch::Arm, 0xe8b3_1002),   // ASM: ldm r3!, {r1, r12}
        (Arch::Arm, 0xecb3_0b02),   // ASM: vldmia r3!, {d0}
    ];
    for (arch, access) in accesses {
        let words = through_a_moved_base(arch, access);
        let (slot, register) = match arch {
            Arch::Arm64 => ("local_8", "x3 = "),
            _ => ("local_4", "r3 = "),
        };
        let text = lifted_words(arch, &words);
        let store = format!("{slot} = a1;");
        ordered(&text, register, &store);
        unread_after(&text, &store, slot);
    }
}

/// So does the text of a load that writes its base back on the machine.
#[test]
fn a_base_written_back_agrees_with_the_emulator() {
    for access in [
        0xe493_1004, // ASM: ldr r1, [r3], #4
        0xe483_1004, // ASM: str r1, [r3], #4
    ] {
        agreed_in(Code::Arm(&through_a_moved_base(Arch::Arm, access)));
    }
}

/// A load below its base by a bounded index writes out the stores it can
/// reach and leaves the one under them pending, which nothing reads.
#[test]
fn a_store_under_the_reach_of_a_bounded_index_stays_pending() {
    let words = [
        0xe24d_d010, // ASM: sub sp, sp, #0x10
        0xe58d_1000, // ASM: str r1, [sp]
        0xe58d_0008, // ASM: str r0, [sp, #8]
        0xe202_2001, // ASM: and r2, r2, #1
        0xe28d_300c, // ASM: add r3, sp, #0xc
        0xe713_0102, // ASM: ldr r0, [r3, -r2, lsl #2]
        0xe28d_d010, // ASM: add sp, sp, #0x10
        0xe12f_ff1e, // ASM: bx lr
    ];
    let text = lifted_words(Arch::Arm, &words);
    ordered(&text, "local_8 = a1;", "return ");
    assert!(!text.contains("local_10 = a2;"), "{text}");
    agreed_in(Code::Arm(&words));
}

/// A register that holds a frame address still names the frame once it is
/// written out, so a store pending where it may point goes before the load.
#[test]
fn a_store_is_written_out_before_a_load_through_a_written_frame_address() {
    let code = [
        0x48, 0x83, 0xec, 0x28, // ASM: sub rsp,0x28
        0x83, 0xe1, 0x03, // ASM: and ecx,3
        0x48, 0x8d, 0x04, 0xcc, // ASM: lea rax,[rsp+rcx*8]
        0x48, 0x89, 0x14, 0x24, // ASM: mov [rsp],rdx
        0x48, 0x8b, 0x08, // ASM: mov rcx,[rax]
        0x48, 0x03, 0x08, // ASM: add rcx,[rax]
        0x48, 0x89, 0xc8, // ASM: mov rax,rcx
        0x48, 0x83, 0xc4, 0x28, // ASM: add rsp,0x28
        0xc3, // ASM: ret
    ];
    let p = program64(&code);
    ordered(&lifted(&p, 0x1_4000_1000), "local_20 = a2;", "return ");
    replays_clean(&p, &Analysis::compute(&p), &[0x1_4000_1000]);
    let arm64 = [
        0xd100_43ff, // ASM: sub sp, sp, #0x10
        0xf940_07e2, // ASM: ldr x2, [sp, #8]
        0x9240_0042, // ASM: and x2, x2, #1
        0x8b22_6fe3, // ASM: add x3, sp, x2, lsl #3
        0x3900_27e0, // ASM: strb w0, [sp, #9]
        0xf900_03e1, // ASM: str x1, [sp]
        0xf940_0060, // ASM: ldr x0, [x3]
        0x9100_43ff, // ASM: add sp, sp, #0x10
        0xd65f_03c0, // ASM: ret
    ];
    let arm = [
        0xe24d_d008, // ASM: sub sp, sp, #8
        0xe59d_2004, // ASM: ldr r2, [sp, #4]
        0xe202_2001, // ASM: and r2, r2, #1
        0xe08d_3102, // ASM: add r3, sp, r2, lsl #2
        0xe5cd_0005, // ASM: strb r0, [sp, #5]
        0xe58d_1000, // ASM: str r1, [sp]
        0xe593_0000, // ASM: ldr r0, [r3]
        0xe28d_d008, // ASM: add sp, sp, #8
        0xe12f_ff1e, // ASM: bx lr
    ];
    let riscv = [
        0xff01_0113, // ASM: addi sp, sp, -0x10
        0x0081_3603, // ASM: ld a2, 8(sp)
        0x0016_7613, // ASM: andi a2, a2, 1
        0x0036_1613, // ASM: slli a2, a2, 3
        0x00c1_06b3, // ASM: add a3, sp, a2
        0x00a1_04a3, // ASM: sb a0, 9(sp)
        0x00b1_3023, // ASM: sd a1, 0(sp)
        0x0006_b503, // ASM: ld a0, 0(a3)
        0x0101_0113, // ASM: addi sp, sp, 0x10
        0x0000_8067, // ASM: ret
    ];
    let text = lifted_words(Arch::Arm64, &arm64);
    ordered(&text, "local_10 = a2;", "return ");
    let text = lifted_words(Arch::Arm, &arm);
    ordered(&text, "local_8 = a2;", "return ");
    agreed_in(Code::Arm(&arm));
    let text = lifted_words(Arch::RiscV64, &riscv);
    ordered(&text, "local_10 = a2;", "return ");
}

/// An instruction that loads and stores at one address may write the base
/// out before its store: a slot read earlier is still kept from the store.
#[test]
fn a_slot_is_read_before_an_update_through_a_written_frame_address() {
    let code = [
        0x48, 0x83, 0xec, 0x18, // ASM: sub rsp,0x18
        0x48, 0x8b, 0x44, 0x24, 0x08, // ASM: mov rax,[rsp+8]
        0x83, 0xe0, 0x01, // ASM: and eax,1
        0x48, 0x8d, 0x0c, 0xc4, // ASM: lea rcx,[rsp+rax*8]
        0x4c, 0x8b, 0x0c, 0x24, // ASM: mov r9,[rsp]
        0x48, 0x89, 0x54, 0x24, 0x08, // ASM: mov [rsp+8],rdx
        0x4c, 0x01, 0x01, // ASM: add [rcx],r8
        0x4c, 0x89, 0xc8, // ASM: mov rax,r9
        0x48, 0x83, 0xc4, 0x18, // ASM: add rsp,0x18
        0xc3, // ASM: ret
    ];
    let p = program64(&code);
    unread_after(&lifted(&p, 0x1_4000_1000), "a3;", "local_10");
    replays_clean(&p, &Analysis::compute(&p), &[0x1_4000_1000]);
    let arm64 = [
        0xd100_43ff, // ASM: sub sp, sp, #0x10
        0xf940_07e2, // ASM: ldr x2, [sp, #8]
        0x9240_0042, // ASM: and x2, x2, #1
        0x8b22_6fe3, // ASM: add x3, sp, x2, lsl #3
        0xf940_03e4, // ASM: ldr x4, [sp]
        0xf900_07e0, // ASM: str x0, [sp, #8]
        0xf821_0065, // ASM: ldadd x1, x5, [x3]
        0xaa04_03e0, // ASM: mov x0, x4
        0x9100_43ff, // ASM: add sp, sp, #0x10
        0xd65f_03c0, // ASM: ret
    ];
    let riscv = [
        0xff01_0113, // ASM: addi sp, sp, -0x10
        0x0081_3603, // ASM: ld a2, 8(sp)
        0x0016_7613, // ASM: andi a2, a2, 1
        0x0036_1613, // ASM: slli a2, a2, 3
        0x00c1_06b3, // ASM: add a3, sp, a2
        0x0001_3703, // ASM: ld a4, 0(sp)
        0x00a1_3423, // ASM: sd a0, 8(sp)
        0x00b6_b7af, // ASM: amoadd.d a5, a1, (a3)
        0x0007_0513, // ASM: mv a0, a4
        0x0101_0113, // ASM: addi sp, sp, 0x10
        0x0000_8067, // ASM: ret
    ];
    for (arch, words) in [(Arch::Arm64, &arm64[..]), (Arch::RiscV64, &riscv)] {
        unread_after(&lifted_words(arch, words), "a2;", "local_10");
    }
}

/// So does a register each path gives another frame address: the store goes
/// before a load through it.
#[test]
fn a_store_is_written_out_before_a_load_through_the_address_a_path_chose() {
    let p = program64(&[
        0x48, 0x83, 0xec, 0x28, // ASM: sub rsp,0x28
        0x48, 0x8d, 0x04, 0x24, // ASM: lea rax,[rsp]
        0x48, 0x85, 0xc9, // ASM: test rcx,rcx
        0x74, 0x05, // ASM: je 0x140001012
        0x48, 0x8d, 0x44, 0x24, 0x08, // ASM: lea rax,[rsp+8]
        0x48, 0x89, 0x54, 0x24, 0x08, // ASM: mov [rsp+8],rdx
        0x48, 0x8b, 0x00, // ASM: mov rax,[rax]
        0x48, 0x83, 0xc4, 0x28, // ASM: add rsp,0x28
        0xc3, // ASM: ret
    ]);
    ordered(&lifted(&p, 0x1_4000_1000), "local_18 = a2;", "return ");
    replays_clean(&p, &Analysis::compute(&p), &[0x1_4000_1000]);
}

/// A choice whose other arm is read back from a slot may be the lower frame
/// address stored there, so a load through it may read any slot.
#[test]
fn a_store_is_written_out_before_a_load_through_a_choice_of_a_reloaded_address() {
    let p = program64(&[
        0x48, 0x83, 0xec, 0x58, // ASM: sub rsp,0x58
        0x48, 0x8d, 0x44, 0x24, 0x20, // ASM: lea rax,[rsp+0x20]
        0x48, 0x89, 0x44, 0x24, 0x30, // ASM: mov [rsp+0x30],rax
        0x48, 0x85, 0xc9, // ASM: test rcx,rcx
        0x74, 0x0a, // ASM: je 0x14000101d
        0x48, 0x8d, 0x44, 0x24, 0x28, // ASM: lea rax,[rsp+0x28]
        0x48, 0x89, 0x44, 0x24, 0x30, // ASM: mov [rsp+0x30],rax
        0x48, 0x8d, 0x44, 0x24, 0x40, // ASM: lea rax,[rsp+0x40]
        0x4c, 0x89, 0x44, 0x24, 0x20, // ASM: mov [rsp+0x20],r8
        0x48, 0x85, 0xd2, // ASM: test rdx,rdx
        0x48, 0x0f, 0x45, 0x44, 0x24, 0x30, // ASM: cmovne rax,[rsp+0x30]
        0x48, 0x8b, 0x00, // ASM: mov rax,[rax]
        0x48, 0x83, 0xc4, 0x58, // ASM: add rsp,0x58
        0xc3, // ASM: ret
    ]);
    ordered(&lifted(&p, 0x1_4000_1000), "local_30 = a3;", "return ");
    replays_clean(&p, &Analysis::compute(&p), &[0x1_4000_1000]);
}

/// An address rounded down still names the frame once it is written out, and
/// reaches as far down as the bits cleared take it.
#[test]
fn a_store_is_written_out_before_a_load_through_a_rounded_frame_address() {
    let p = program64(&[
        0x48, 0x83, 0xec, 0x78, // ASM: sub rsp,0x78
        0x48, 0x8d, 0x44, 0x24, 0x68, // ASM: lea rax,[rsp+0x68]
        0x48, 0x83, 0xe0, 0xf0, // ASM: and rax,-0x10
        0x48, 0x85, 0xc9, // ASM: test rcx,rcx
        0x74, 0x05, // ASM: je 0x140001017
        0x48, 0x8d, 0x44, 0x24, 0x68, // ASM: lea rax,[rsp+0x68]
        0x48, 0x89, 0x54, 0x24, 0x60, // ASM: mov [rsp+0x60],rdx
        0x48, 0x8b, 0x00, // ASM: mov rax,[rax]
        0x48, 0x83, 0xc4, 0x78, // ASM: add rsp,0x78
        0xc3, // ASM: ret
    ]);
    ordered(&lifted(&p, 0x1_4000_1000), "local_10 = a2;", "return ");
    replays_clean(&p, &Analysis::compute(&p), &[0x1_4000_1000]);
}
