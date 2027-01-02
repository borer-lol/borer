//! Slots read before a call: a value the callee may change is saved before
//! it, and any other reads as its slot where it is used.

use borer_engine::analysis::decompile::decompile;
use borer_engine::analysis::decompile::replay::{replay, replay_tsv};
use borer_engine::analysis::protos::Proto;
use borer_engine::analysis::{Analysis, Overlay};
use borer_engine::program::{Arch, BinaryFormat, Symbol, SymbolKind};

use crate::decompiled::{decompiled, program64, program64_with_data, replays_clean, runs_agree};
use crate::program64_with_imports;
use crate::raw;
use crate::values::overlaps::{holds_lines, lifted, lifted_words, ordered};

/// The entry stores a local, only one arm hands out its address, and the
/// join reads it. Replay needs each block's own stores and escapes.
#[test]
fn replay_keeps_a_local_that_escapes_on_one_arm() {
    let p = program64(&[
        0x48, 0x83, 0xec, 0x38, // ASM: sub rsp,0x38
        0x89, 0x4c, 0x24, 0x20, // ASM: mov [rsp+0x20],ecx
        0x85, 0xd2, // ASM: test edx,edx
        0x74, 0x0a, // ASM: je 0x140001016
        0x48, 0x8d, 0x4c, 0x24, 0x20, // ASM: lea rcx,[rsp+0x20]
        0xe8, 0x09, 0x00, 0x00, 0x00, // ASM: call 0x14000101f
        0x8b, 0x44, 0x24, 0x20, // ASM: mov eax,[rsp+0x20]
        0x48, 0x83, 0xc4, 0x38, // ASM: add rsp,0x38
        0xc3, // ASM: ret
        0xc7, 0x01, 0x07, 0x00, 0x00, 0x00, // ASM: mov dword [rcx],7
        0xc3, // ASM: ret
    ]);
    let entry = 0x1_4000_1000;
    let a = Analysis::compute(&p);
    let text = decompile(&p, &a, &Overlay::default(), entry).expect("text");
    assert!(text.contains("&local_"), "{text}");
    let r = replay(&p, &a, &[entry], 1);
    assert_eq!((r.checked, r.blocks), (3, 3), "{}", replay_tsv(&r));
    assert!(r.wrong().is_empty(), "{}", replay_tsv(&r));
}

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

/// Returns the lifted text of an x64 function that hands a callee
/// `&local_10` twice and reads a slot into `rbx` between the calls.
///
/// # Arguments
///
/// * `read` - The displacement read: `0x30` is `local_10`, `0x28` the slot
///   below it.
/// * `second` - How the second call's `rcx` is set.
/// * `last` - What is left in `rax`.
fn between_calls_x64(read: u8, second: [u8; 5], last: [u8; 3]) -> String {
    let mut code = vec![
        0x53, // ASM: push rbx
        0x48, 0x83, 0xec, 0x40, // ASM: sub rsp,0x40
        0x48, 0x8d, 0x4c, 0x24, 0x30, // ASM: lea rcx,[rsp+0x30]
        0xe8, 0x18, 0x00, 0x00, 0x00, // ASM: call 0x140001027
        0x48, 0x8b, 0x5c, 0x24, read, // ASM: mov rbx,[rsp+read]
    ];
    code.extend(second);
    code.extend([0xe8, 0x09, 0x00, 0x00, 0x00]); // ASM: call 0x140001027
    code.extend(last);
    code.extend([
        0x48, 0x83, 0xc4, 0x40, // ASM: add rsp,0x40
        0x5b, // ASM: pop rbx
        0xc3, // ASM: ret
        0x48, 0x89, 0x09, // ASM: mov [rcx],rcx
        0xc3, // ASM: ret
    ]);
    let p = program64(&code);
    replays_clean(&p, &Analysis::compute(&p), &[0x1_4000_1000]);
    lifted(&p, 0x1_4000_1000)
}

/// `lea rcx,[rsp+0x30]`: the second call is given the slot's address too.
const SAME_ADDRESS: [u8; 5] = [0x48, 0x8d, 0x4c, 0x24, 0x30]; // ASM: lea rcx,[rsp+0x30]

/// `mov rax,rbx`: the value read is returned.
const RETURN_READ: [u8; 3] = [0x48, 0x89, 0xd8]; // ASM: mov rax,rbx

/// A value read from a slot between two calls given its address is saved
/// before the second, which may change the slot.
#[test]
fn a_slot_read_between_two_calls_given_it_is_saved() {
    let text = between_calls_x64(0x30, SAME_ADDRESS, RETURN_READ);
    let call = "sub_140001027(&local_10);";
    holds_lines(&text, &[call, "rbx = local_10;", call, "return rbx;"]);
}

/// A slot below the one handed out is out of the callee's reach, so it is
/// read where its value is used.
#[test]
fn a_slot_no_callee_was_given_is_read_where_it_is_used() {
    let text = between_calls_x64(0x28, SAME_ADDRESS, RETURN_READ);
    assert!(text.contains("return local_18;"), "{text}");
    assert!(!text.contains("rbx = "), "{text}");
}

/// A value only the second call reads is read as that call is made.
#[test]
fn a_slot_read_for_the_second_call_alone_is_not_saved() {
    let text = between_calls_x64(
        0x30,
        [0x48, 0x89, 0xd9, 0x90, 0x90], // ASM: mov rcx,rbx; nop; nop
        [0x31, 0xc0, 0x90],             // ASM: xor eax,eax; nop
    );
    let (first, second) = ("sub_140001027(&local_10);", "sub_140001027(local_10);");
    holds_lines(&text, &[first, second]);
    assert!(!text.contains("rbx = "), "{text}");
}

/// A value still pending for another slot, out of the callee's reach, is
/// stored before the slot it was read from changes.
#[test]
fn a_slot_copied_between_two_calls_keeps_what_it_was_given() {
    let p = program64(&[
        0x48, 0x83, 0xec, 0x48, // ASM: sub rsp,0x48
        0x48, 0x8d, 0x4c, 0x24, 0x30, // ASM: lea rcx,[rsp+0x30]
        0xe8, 0x1e, 0x00, 0x00, 0x00, // ASM: call 0x14000102c
        0x48, 0x8b, 0x44, 0x24, 0x30, // ASM: mov rax,[rsp+0x30]
        0x48, 0x89, 0x44, 0x24, 0x28, // ASM: mov [rsp+0x28],rax
        0x48, 0x8d, 0x4c, 0x24, 0x30, // ASM: lea rcx,[rsp+0x30]
        0xe8, 0x0a, 0x00, 0x00, 0x00, // ASM: call 0x14000102c
        0x48, 0x8b, 0x44, 0x24, 0x28, // ASM: mov rax,[rsp+0x28]
        0x48, 0x83, 0xc4, 0x48, // ASM: add rsp,0x48
        0xc3, // ASM: ret
        0x48, 0x89, 0x09, // ASM: mov [rcx],rcx
        0xc3, // ASM: ret
    ]);
    let text = lifted(&p, 0x1_4000_1000);
    let call = "sub_14000102c(&local_10);";
    holds_lines(
        &text,
        &[call, "local_18 = local_10;", call, "return local_18;"],
    );
}

/// Returns the lifted text of a 32-bit function that hands a callee the
/// address of a slot twice and returns what it read of one between.
///
/// # Arguments
///
/// * `handed` - The displacement whose address is handed out: `0x10` is
///   `local_8`, `0x20` the parameter `a1`.
/// * `read` - The displacement read: one of those, or `0x0c`, `local_c`.
fn between_calls_x86(handed: u8, read: u8) -> String {
    let code = [
        0x53, // ASM: push ebx
        0x83, 0xec, 0x18, // ASM: sub esp,0x18
        0x8d, 0x44, 0x24, handed, // ASM: lea eax,[esp+handed]
        0x50,   // ASM: push eax
        0xe8, 0x1b, 0x00, 0x00, 0x00, // ASM: call 0x401029
        0x83, 0xc4, 0x04, // ASM: add esp,4
        0x8b, 0x5c, 0x24, read, // ASM: mov ebx,[esp+read]
        0x8d, 0x44, 0x24, handed, // ASM: lea eax,[esp+handed]
        0x50,   // ASM: push eax
        0xe8, 0x0a, 0x00, 0x00, 0x00, // ASM: call 0x401029
        0x83, 0xc4, 0x04, // ASM: add esp,4
        0x89, 0xd8, // ASM: mov eax,ebx
        0x83, 0xc4, 0x18, // ASM: add esp,0x18
        0x5b, // ASM: pop ebx
        0xc3, // ASM: ret
        0x8b, 0x44, 0x24, 0x04, // ASM: mov eax,[esp+4]
        0xc7, 0x00, 0x05, 0x00, 0x00, 0x00, // ASM: mov dword [eax],5
        0xc3, // ASM: ret
    ];
    lifted(&raw::image(Arch::X86, &code, &[]), 0x40_1000)
}

/// So is one in 32-bit code, a parameter whose own address was handed out
/// among them.
#[test]
fn a_32_bit_slot_read_between_two_calls_given_it_is_saved() {
    for (at, slot) in [(0x10, "local_8"), (0x20, "a1")] {
        let call = format!("sub_401029(&{slot});");
        let saved = format!("ebx = {slot};");
        let text = between_calls_x86(at, at);
        holds_lines(&text, &[&call, &saved, &call, "return ebx;"]);
    }
}

/// A local's address reaches neither the slots below it nor the
/// parameters.
#[test]
fn a_parameter_stays_as_read_past_a_call_given_a_local() {
    for (read, slot) in [(0x20, "a1"), (0x0c, "local_c")] {
        let text = between_calls_x86(0x10, read);
        assert!(text.contains(&format!("return {slot};")), "{text}");
        assert!(!text.contains("ebx = "), "{text}");
    }
}

/// An arm64 function that hands `sub_40102c` the address of `local_20`
/// twice and returns what it read of the slot between.
const BETWEEN_CALLS_ARM64: [u32; 13] = [
    0xd100_c3ff, // ASM: sub sp, sp, #0x30
    0xa902_7bf3, // ASM: stp x19, x30, [sp, #0x20]
    0x9100_43e0, // ASM: add x0, sp, #0x10
    0x9400_0008, // ASM: bl 0x40102c
    0xf940_0bf3, // ASM: ldr x19, [sp, #0x10]
    0x9100_43e0, // ASM: add x0, sp, #0x10
    0x9400_0005, // ASM: bl 0x40102c
    0xaa13_03e0, // ASM: mov x0, x19
    0xa942_7bf3, // ASM: ldp x19, x30, [sp, #0x20]
    0x9100_c3ff, // ASM: add sp, sp, #0x30
    0xd65f_03c0, // ASM: ret
    0xf900_0000, // ASM: str x0, [x0]
    0xd65f_03c0, // ASM: ret
];

/// An arm64 call saves what it may change under its reader, and nothing
/// else.
#[test]
fn an_arm64_slot_read_between_two_calls_given_it_is_saved() {
    let call = "sub_40102c(&local_20);";
    let text = lifted_words(Arch::Arm64, &BETWEEN_CALLS_ARM64);
    holds_lines(&text, &[call, "x19 = local_20;", call, "return x19;"]);
    let mut below = BETWEEN_CALLS_ARM64;
    below[4] = 0xf940_07f3; // ASM: ldr x19, [sp, #8]
    let text = lifted_words(Arch::Arm64, &below);
    assert!(text.contains("return local_28;"), "{text}");
    assert!(!text.contains("x19 = "), "{text}");
    let mut passed = BETWEEN_CALLS_ARM64;
    passed[5] = 0xaa13_03e0; // ASM: mov x0, x19
    passed[7] = 0xd280_0000; // ASM: mov x0, #0
    let text = lifted_words(Arch::Arm64, &passed);
    holds_lines(&text, &[call, "sub_40102c(local_20);"]);
    assert!(!text.contains("x19 = "), "{text}");
}

/// An ARM32 function that hands `sub_401028` the address of `local_10`
/// twice and returns what it read of the slot between.
const BETWEEN_CALLS_ARM: [u32; 12] = [
    0xe92d_4010, // ASM: push {r4, lr}
    0xe24d_d010, // ASM: sub sp, sp, #0x10
    0xe28d_0008, // ASM: add r0, sp, #8
    0xeb00_0005, // ASM: bl 0x401028
    0xe59d_4008, // ASM: ldr r4, [sp, #8]
    0xe28d_0008, // ASM: add r0, sp, #8
    0xeb00_0002, // ASM: bl 0x401028
    0xe1a0_0004, // ASM: mov r0, r4
    0xe28d_d010, // ASM: add sp, sp, #0x10
    0xe8bd_8010, // ASM: pop {r4, pc}
    0xe580_0000, // ASM: str r0, [r0]
    0xe12f_ff1e, // ASM: bx lr
];

/// So does an ARM32 call.
#[test]
fn an_arm32_slot_read_between_two_calls_given_it_is_saved() {
    let call = "sub_401028(&local_10);";
    let text = lifted_words(Arch::Arm, &BETWEEN_CALLS_ARM);
    holds_lines(&text, &[call, "r4 = local_10;", call, "return r4;"]);
    let mut below = BETWEEN_CALLS_ARM;
    below[4] = 0xe59d_4004; // ASM: ldr r4, [sp, #4]
    let text = lifted_words(Arch::Arm, &below);
    assert!(text.contains("return local_14;"), "{text}");
    assert!(!text.contains("r4 = "), "{text}");
    let mut passed = BETWEEN_CALLS_ARM;
    passed[5] = 0xe1a0_0004; // ASM: mov r0, r4
    passed[7] = 0xe3a0_0000; // ASM: mov r0, #0
    let text = lifted_words(Arch::Arm, &passed);
    holds_lines(&text, &[call, "sub_401028(local_10);"]);
    assert!(!text.contains("r4 = "), "{text}");
}

/// So does a RISC-V call.
#[test]
fn a_riscv_slot_read_between_two_calls_given_it_is_saved() {
    let words = [
        0xfe01_0113, // ASM: addi sp, sp, -32
        0x0011_3c23, // ASM: sd ra, 24(sp)
        0x0081_3823, // ASM: sd s0, 16(sp)
        0x0081_0513, // ASM: addi a0, sp, 8
        0x0240_00ef, // ASM: jal ra, 0x401034
        0x0081_3403, // ASM: ld s0, 8(sp)
        0x0081_0513, // ASM: addi a0, sp, 8
        0x0180_00ef, // ASM: jal ra, 0x401034
        0x0004_0513, // ASM: mv a0, s0
        0x0181_3083, // ASM: ld ra, 24(sp)
        0x0101_3403, // ASM: ld s0, 16(sp)
        0x0201_0113, // ASM: addi sp, sp, 32
        0x0000_8067, // ASM: ret
        0x00a5_3023, // ASM: sd a0, 0(a0)
        0x0000_8067, // ASM: ret
    ];
    let text = lifted_words(Arch::RiscV64, &words);
    let call = "sub_401034(&local_18);";
    holds_lines(&text, &[call, "s0 = local_18;", call]);
}

/// A parameter's address with an index of no known bound, written out to a
/// register first, reaches the parameter as well.
#[test]
fn a_parameter_read_between_calls_given_its_indexed_address_is_saved() {
    let code = [
        0x53, // ASM: push ebx
        0x56, // ASM: push esi
        0xe8, 0x1b, 0x00, 0x00, 0x00, // ASM: call 0x401022
        0x8d, 0x74, 0x84, 0x0c, // ASM: lea esi,[esp+eax*4+0xc]
        0xe8, 0x18, 0x00, 0x00, 0x00, // ASM: call 0x401028
        0x8b, 0x5c, 0x24, 0x0c, // ASM: mov ebx,[esp+0xc]
        0x56, // ASM: push esi
        0xe8, 0x11, 0x00, 0x00, 0x00, // ASM: call 0x40102b
        0x83, 0xc4, 0x04, // ASM: add esp,4
        0x89, 0xd8, // ASM: mov eax,ebx
        0x5e, // ASM: pop esi
        0x5b, // ASM: pop ebx
        0xc3, // ASM: ret
        0xa1, 0x00, 0x20, 0x40, 0x00, // ASM: mov eax,[0x402000]
        0xc3, // ASM: ret
        0x31, 0xc0, // ASM: xor eax,eax
        0xc3, // ASM: ret
        0x8b, 0x44, 0x24, 0x04, // ASM: mov eax,[esp+4]
        0xc7, 0x00, 0x05, 0x00, 0x00, 0x00, // ASM: mov dword [eax],5
        0xc3, // ASM: ret
    ];
    let text = lifted(&raw::image(Arch::X86, &code, &[]), 0x40_1000);
    holds_lines(&text, &["ebx = a1;", "sub_40102b(esi);", "return ebx;"]);
}

/// A stack word the call passes is the callee's to write, so a register
/// that read it before the call is saved.
#[test]
fn a_stack_word_read_before_the_call_passing_it_is_saved() {
    let code = [
        0x8b, 0x4c, 0x24, 0x04, // ASM: mov ecx,[esp+4]
        0x8b, 0x54, 0x24, 0x08, // ASM: mov edx,[esp+8]
        0x53, // ASM: push ebx
        0x51, // ASM: push ecx
        0x85, 0xd2, // ASM: test edx,edx
        0x74, 0x03, // ASM: je 0x401011
        0x89, 0x14, 0x24, // ASM: mov [esp],edx
        0x8b, 0x1c, 0x24, // ASM: mov ebx,[esp]
        0xe8, 0x07, 0x00, 0x00, 0x00, // ASM: call 0x401020
        0x83, 0xc4, 0x04, // ASM: add esp,4
        0x89, 0xd8, // ASM: mov eax,ebx
        0x5b, // ASM: pop ebx
        0xc3, // ASM: ret
        0xff, 0x4c, 0x24, 0x04, // ASM: dec dword [esp+4]
        0x8b, 0x44, 0x24, 0x04, // ASM: mov eax,[esp+4]
        0xc3, // ASM: ret
    ];
    let text = lifted(&raw::image(Arch::X86, &code, &[]), 0x40_1000);
    let call = "sub_401020(local_4);";
    holds_lines(&text, &["ebx = local_4;", call, "return ebx;"]);
}

/// An arm64 function that calls through `x20` twice with the address of
/// `local_30` in `x8`, where a large result is written, and returns what it
/// read of the slot between.
const RESULT_BETWEEN_CALLS: [u32; 16] = [
    0xd101_03ff, // ASM: sub sp, sp, #0x40
    0xa902_53f3, // ASM: stp x19, x20, [sp, #0x20]
    0xf900_1bfe, // ASM: str x30, [sp, #0x30]
    0xaa00_03f4, // ASM: mov x20, x0
    0x9100_43e8, // ASM: add x8, sp, #0x10
    0xd63f_0280, // ASM: blr x20
    0xf940_0bf3, // ASM: ldr x19, [sp, #0x10]
    0x9100_43e8, // ASM: add x8, sp, #0x10
    0xd63f_0280, // ASM: blr x20
    0xaa13_03e0, // ASM: mov x0, x19
    0xa942_53f3, // ASM: ldp x19, x20, [sp, #0x20]
    0xf940_1bfe, // ASM: ldr x30, [sp, #0x30]
    0x9101_03ff, // ASM: add sp, sp, #0x40
    0xd65f_03c0, // ASM: ret
    0xd280_0000, // ASM: mov x0, #0
    0xd65f_03c0, // ASM: ret
];

/// A result's address in `x8` escapes to a callee nothing shows the body
/// of, and to no callee whose body leaves `x8` alone.
#[test]
fn an_arm64_result_read_between_two_indirect_calls_is_saved() {
    let text = lifted_words(Arch::Arm64, &RESULT_BETWEEN_CALLS);
    holds_lines(&text, &["x19 = local_30;", "return x19;"]);
    let mut below = RESULT_BETWEEN_CALLS;
    below[6] = 0xf940_07f3; // ASM: ldr x19, [sp, #8]
    let text = lifted_words(Arch::Arm64, &below);
    assert!(text.contains("return local_38;"), "{text}");
    assert!(!text.contains("x19 = "), "{text}");
    let mut known = RESULT_BETWEEN_CALLS;
    known[5] = 0x9400_0009; // ASM: bl 0x401038
    known[8] = 0x9400_0006; // ASM: bl 0x401038
    let text = lifted_words(Arch::Arm64, &known);
    assert!(text.contains("return local_30;"), "{text}");
    assert!(!text.contains("x19 = "), "{text}");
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

/// A callee nothing shows the body of may take `ecx` and `edx`, whether or
/// not the call shows them as arguments.
#[test]
fn a_slot_whose_address_a_register_hands_an_unseen_callee_is_saved() {
    let ecx = 0x4c; // ASM: lea ecx,[esp+8]
    let edx = 0x54; // ASM: lea edx,[esp+8]
    for register in [ecx, edx] {
        let code = [
            0x53, // ASM: push ebx
            0x83, 0xec, 0x10, // ASM: sub esp,0x10
            0x8d, register, 0x24, 0x08, // ASM: lea register,[esp+8]
            0xff, 0x15, 0x00, 0x20, 0x40, 0x00, // ASM: call [0x402000]
            0x8b, 0x5c, 0x24, 0x08, // ASM: mov ebx,[esp+8]
            0x8d, register, 0x24, 0x08, // ASM: lea register,[esp+8]
            0xff, 0x15, 0x00, 0x20, 0x40, 0x00, // ASM: call [0x402000]
            0x89, 0xd8, // ASM: mov eax,ebx
            0x83, 0xc4, 0x10, // ASM: add esp,0x10
            0x5b, // ASM: pop ebx
            0xc3, // ASM: ret
        ];
        let text = lifted(&raw::image(Arch::X86, &code, &[]), 0x40_1000);
        holds_lines(&text, &["ebx = local_8;", "return ebx;"]);
    }
}

/// Returns the lifted text of a function that reads `local_10` into `rbx`,
/// calls, passes `rbx` to a second call and the address of `local_10` to a
/// third.
///
/// # Arguments
///
/// * `then` - What follows the third call, at 0x140001021.
fn address_leaves_last(then: [u8; 4]) -> String {
    let mut code = vec![
        0x53, // ASM: push rbx
        0x48, 0x83, 0xec, 0x40, // ASM: sub rsp,0x40
        0x48, 0x8b, 0x5c, 0x24, 0x30, // ASM: mov rbx,[rsp+0x30]
        0xe8, 0x20, 0x00, 0x00, 0x00, // ASM: call 0x14000102f
        0x48, 0x89, 0xd9, // ASM: mov rcx,rbx
        0xe8, 0x14, 0x00, 0x00, 0x00, // ASM: call 0x14000102b
        0x48, 0x8d, 0x4c, 0x24, 0x30, // ASM: lea rcx,[rsp+0x30]
        0xe8, 0x0a, 0x00, 0x00, 0x00, // ASM: call 0x14000102b
    ];
    code.extend(then);
    code.extend([
        0x48, 0x83, 0xc4, 0x40, // ASM: add rsp,0x40
        0x5b, // ASM: pop rbx
        0xc3, // ASM: ret
        0x48, 0x8b, 0x01, // ASM: mov rax,[rcx]
        0xc3, // ASM: ret
        0x31, 0xc0, // ASM: xor eax,eax
        0xc3, // ASM: ret
    ]);
    let p = program64(&code);
    replays_clean(&p, &Analysis::compute(&p), &[0x1_4000_1000]);
    lifted(&p, 0x1_4000_1000)
}

/// A callee cannot use an address that leaves later, so a slot read before
/// that gets no line. In a loop the address has left by the second round.
#[test]
fn a_slot_is_saved_only_once_its_address_has_left() {
    let text = address_leaves_last([0x0f, 0x1f, 0x40, 0x00]); // ASM: nop dword [rax]
    let address = "sub_14000102b(&local_10)";
    ordered(&text, "sub_14000102b(local_10)", address);
    assert!(!text.contains("rbx = "), "{text}");
    let text = address_leaves_last([
        0x85, 0xc0, // ASM: test eax,eax
        0x75, 0xe0, // ASM: jne 0x140001005
    ]);
    ordered(&text, "rbx = local_10;", "sub_14000102f(");
    ordered(&text, "sub_14000102b(rbx)", address);
}

/// Returns the lifted text of an x64 function that reads a parameter off
/// the stack, hands a callee `&a5`, and returns what it read.
///
/// # Arguments
///
/// * `read` - The displacement read: `0x50` is `a5`, `0x58` is `a6`.
fn past_a_call_given_a5(read: u8) -> String {
    let p = program64(&[
        0x53, // ASM: push rbx
        0x48, 0x83, 0xec, 0x20, // ASM: sub rsp,0x20
        0x48, 0x8b, 0x5c, 0x24, read, // ASM: mov rbx,[rsp+read]
        0x48, 0x8d, 0x4c, 0x24, 0x50, // ASM: lea rcx,[rsp+0x50]
        0xe8, 0x09, 0x00, 0x00, 0x00, // ASM: call 0x14000101d
        0x48, 0x89, 0xd8, // ASM: mov rax,rbx
        0x48, 0x83, 0xc4, 0x20, // ASM: add rsp,0x20
        0x5b, // ASM: pop rbx
        0xc3, // ASM: ret
        0x48, 0x89, 0x09, // ASM: mov [rcx],rcx
        0xc3, // ASM: ret
    ]);
    replays_clean(&p, &Analysis::compute(&p), &[0x1_4000_1000]);
    lifted(&p, 0x1_4000_1000)
}

/// An x64 parameter is an object of its own, so the address of one reaches
/// no other.
///
/// 32-bit code passes a structure's words by value, one after the
/// other, and the address of the first reaches the next.
#[test]
fn a_parameter_is_reached_from_the_one_before_only_where_structures_are_passed_whole() {
    let text = past_a_call_given_a5(0x58);
    assert!(text.contains("return a6;"), "{text}");
    assert!(!text.contains("rbx = "), "{text}");
    holds_lines(&past_a_call_given_a5(0x50), &["rbx = a5;", "return rbx;"]);
    let text = between_calls_x86(0x20, 0x24);
    holds_lines(&text, &["ebx = a2;", "return ebx;"]);
}

/// Returns the lifted text of a function that calls an import through a
/// stub reading its slot at 0x402000.
///
/// # Arguments
///
/// * `arch` - The instruction set.
/// * `words` - The function and the stub.
/// * `import` - The import's mangled name.
fn lifted_importing(arch: Arch, words: &[u32], import: &str) -> String {
    let code: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
    let mut p = raw::image(arch, &code, &[]);
    p.format = BinaryFormat::Pe;
    p.symbols.push(Symbol {
        name: format!("maker.dll!{import}"),
        addr: 0x40_2000,
        kind: SymbolKind::Import,
    });
    lifted(&p, 0x40_1000)
}

/// A callee may change the words it is passed on the stack, and a call
/// that passes none leaves the caller's lowest slot alone.
#[test]
fn an_arm64_slot_passed_as_the_ninth_argument_is_saved() {
    let code = [
        0xd100_c3ff, // ASM: sub sp, sp, #0x30
        0xa902_7bf3, // ASM: stp x19, x30, [sp, #0x20]
        0xf940_03f3, // ASM: ldr x19, [sp]
        0x9400_0005, // ASM: bl 0x401020
        0xaa13_03e0, // ASM: mov x0, x19
        0xa942_7bf3, // ASM: ldp x19, x30, [sp, #0x20]
        0x9100_c3ff, // ASM: add sp, sp, #0x30
        0xd65f_03c0, // ASM: ret
        0xb000_0010, // ASM: adrp x16, 0x402000
        0xf940_0210, // ASM: ldr x16, [x16]
        0xd61f_0200, // ASM: br x16
    ];
    let text = lifted_importing(Arch::Arm64, &code, "?put@@YAXHHHHHHHHH@Z");
    holds_lines(&text, &["x19 = local_30;", "return x19;"]);
    let text = lifted_importing(Arch::Arm64, &code, "?put@@YAXHHHHHHHH@Z");
    assert!(text.contains("return local_30;"), "{text}");
    assert!(!text.contains("x19 = "), "{text}");
}

/// An import's mangled name lists no hidden result among its parameters, so
/// the address of one escapes from whatever register holds it.
#[test]
fn a_result_an_import_writes_is_read_before_the_next_call() {
    let mut code = BETWEEN_CALLS_ARM[..10].to_vec();
    code.extend([
        0xe302_c000, // ASM: movw r12, #0x2000
        0xe340_c040, // ASM: movt r12, #0x40
        0xe59c_f000, // ASM: ldr pc, [r12]
    ]);
    let text = lifted_importing(Arch::Arm, &code, "?make@@YA?AUBig@@XZ");
    holds_lines(&text, &["r4 = local_10;", "return r4;"]);
    let mut code = RESULT_BETWEEN_CALLS[..14].to_vec();
    code[4] = 0x9100_43e1; // ASM: add x1, sp, #0x10
    code[5] = 0x9400_0009; // ASM: bl 0x401038
    code[7] = 0x9100_43e1; // ASM: add x1, sp, #0x10
    code[8] = 0x9400_0006; // ASM: bl 0x401038
    code.extend([
        0xb000_0010, // ASM: adrp x16, 0x402000
        0xf940_0210, // ASM: ldr x16, [x16]
        0xd61f_0200, // ASM: br x16
    ]);
    let text = lifted_importing(Arch::Arm64, &code, "?get@Maker@@QEAA?AUBig@@XZ");
    holds_lines(&text, &["x19 = local_30;", "return x19;"]);
}

/// An ARM32 structure split between `r2`, `r3` and the stack lies whole in the
/// frame once the callee stores the registers right below the stack, so its
/// address reaches the words passed there.
///
/// Below a saved register no local is part of one.
#[test]
fn an_arm32_structure_split_over_the_registers_reaches_the_stack() {
    let words = [
        0xe24d_d008, // ASM: sub sp, sp, #8
        0xe92d_4010, // ASM: push {r4, lr}
        0xe28d_c008, // ASM: add ip, sp, #8
        0xe88c_000c, // ASM: stm ip, {r2, r3}
        0xe28d_0008, // ASM: add r0, sp, #8
        0xeb00_0006, // ASM: bl 0x401034
        0xe59d_4010, // ASM: ldr r4, [sp, #0x10]
        0xe28d_0008, // ASM: add r0, sp, #8
        0xeb00_0003, // ASM: bl 0x401034
        0xe1a0_0004, // ASM: mov r0, r4
        0xe8bd_4010, // ASM: pop {r4, lr}
        0xe28d_d008, // ASM: add sp, sp, #8
        0xe12f_ff1e, // ASM: bx lr
        0xe580_0000, // ASM: str r0, [r0]
        0xe12f_ff1e, // ASM: bx lr
    ];
    let text = lifted_words(Arch::Arm, &words);
    let call = "sub_401034(&local_8);";
    holds_lines(&text, &[call, "r4 = a5;", call, "return r4;"]);
    let mut saved = BETWEEN_CALLS_ARM;
    saved[4] = 0xe59d_4018; // ASM: ldr r4, [sp, #0x18]
    let text = lifted_words(Arch::Arm, &saved);
    assert!(text.contains("return a5;"), "{text}");
    assert!(!text.contains("r4 = "), "{text}");
}

/// A double read after the call, whose one single nothing else reads, is
/// saved in both halves.
#[test]
fn an_arm32_double_made_of_two_slot_reads_is_saved_whole() {
    let words = [
        0xe92d_4010, // ASM: push {r4, lr}
        0xed2d_8b02, // ASM: vpush {d8}
        0xe24d_d010, // ASM: sub sp, sp, #0x10
        0xed9d_8a02, // ASM: vldr s16, [sp, #8]
        0xeddd_8a03, // ASM: vldr s17, [sp, #12]
        0xe28d_0008, // ASM: add r0, sp, #8
        0xeb00_0005, // ASM: bl 0x401034
        0xee18_0a10, // ASM: vmov r0, s16
        0xec53_2b18, // ASM: vmov r2, r3, d8
        0xe080_0003, // ASM: add r0, r0, r3
        0xe28d_d010, // ASM: add sp, sp, #0x10
        0xecbd_8b02, // ASM: vpop {d8}
        0xe8bd_8010, // ASM: pop {r4, pc}
        0xe580_0000, // ASM: str r0, [r0]
        0xe12f_ff1e, // ASM: bx lr
    ];
    let text = lifted_words(Arch::Arm, &words);
    let call = "sub_401034(&local_18);";
    ordered(&text, "s16 = ", call);
    ordered(&text, "s17 = ", call);
    let after = text.split_once(call).map_or("", |(_, after)| after);
    assert!(after.contains("s17"), "{text}");
    assert!(!after.contains("local_14"), "{text}");
}

/// The `/GS` cookie mixed with the stack pointer hands no address out, so a
/// slot read across a call gains no line.
///
/// Mixed with a global that is not
/// known as the cookie, the address may be taken apart again.
#[test]
fn the_cookie_a_prologue_stores_escapes_nothing() {
    let code = [
        0x53, // ASM: push rbx
        0x48, 0x83, 0xec, 0x30, // ASM: sub rsp,0x30
        0x48, 0x8b, 0x05, 0xf4, 0x0f, 0x00, 0x00, // ASM: mov rax,[0x140002000]
        0x48, 0x31, 0xe0, // ASM: xor rax,rsp
        0x48, 0x89, 0x44, 0x24, 0x28, // ASM: mov [rsp+0x28],rax
        0x48, 0x8b, 0x5c, 0x24, 0x20, // ASM: mov rbx,[rsp+0x20]
        0xe8, 0x16, 0x00, 0x00, 0x00, // ASM: call 0x140001034
        0x48, 0x89, 0xd8, // ASM: mov rax,rbx
        0x48, 0x8b, 0x4c, 0x24, 0x28, // ASM: mov rcx,[rsp+0x28]
        0x48, 0x31, 0xe1, // ASM: xor rcx,rsp
        0xe8, 0x12, 0x00, 0x00, 0x00, // ASM: call 0x140001040
        0x48, 0x83, 0xc4, 0x30, // ASM: add rsp,0x30
        0x5b, // ASM: pop rbx
        0xc3, // ASM: ret
        0x31, 0xc0, // ASM: xor eax,eax
        0xc3, // ASM: ret
        0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, // ASM: int3 (padding)
        0x48, 0x3b, 0x0d, 0xb9, 0x0f, 0x00, 0x00, // ASM: cmp rcx,[0x140002000]
        0x75, 0x10, // ASM: jne 0x140001059
        0x48, 0xc1, 0xc1, 0x10, // ASM: rol rcx,0x10
        0x66, 0xf7, 0xc1, 0xff, 0xff, // ASM: test cx,0xffff
        0x75, 0x01, // ASM: jne 0x140001055
        0xc3, // ASM: ret
        0x48, 0xc1, 0xc9, 0x10, // ASM: ror rcx,0x10
        0xcc, // ASM: int3
    ];
    let mut p = program64_with_data(&code, &0x2b99_2ddf_a232_u64.to_le_bytes());
    let entry = 0x1_4000_1000;
    holds_lines(&lifted(&p, entry), &["rbx = local_10;", "return rbx;"]);
    p.headers.security_cookie = Some(0x1_4000_2000);
    let a = Analysis::compute(&p);
    let r = replay(&p, &a, &[entry], 1);
    assert_eq!((r.checked, r.blocks), (3, 3), "{}", replay_tsv(&r));
    replays_clean(&p, &a, &[entry]);
    let text = lifted(&p, entry);
    assert!(text.contains("return local_10;"), "{text}");
    assert!(!text.contains("rbx = "), "{text}");
    assert!(!text.contains("escapes"), "{text}");
}

/// A local's address mixed with the cookie is no guard but an encoded
/// pointer, and escapes.
#[test]
fn a_local_address_mixed_with_the_cookie_escapes() {
    let code = [
        0x53, // ASM: push rbx
        0x48, 0x83, 0xec, 0x30, // ASM: sub rsp,0x30
        0x48, 0x8d, 0x44, 0x24, 0x20, // ASM: lea rax,[rsp+0x20]
        0x48, 0x33, 0x05, 0xef, 0x0f, 0x00, 0x00, // ASM: xor rax,[0x140002000]
        0x48, 0x89, 0x44, 0x24, 0x28, // ASM: mov [rsp+0x28],rax
        0x48, 0x8b, 0x5c, 0x24, 0x20, // ASM: mov rbx,[rsp+0x20]
        0xe8, 0x09, 0x00, 0x00, 0x00, // ASM: call 0x140001029
        0x48, 0x89, 0xd8, // ASM: mov rax,rbx
        0x48, 0x83, 0xc4, 0x30, // ASM: add rsp,0x30
        0x5b, // ASM: pop rbx
        0xc3, // ASM: ret
        0x31, 0xc0, // ASM: xor eax,eax
        0xc3, // ASM: ret
    ];
    let mut p = program64_with_data(&code, &0x2b99_2ddf_a232_u64.to_le_bytes());
    p.headers.security_cookie = Some(0x1_4000_2000);
    let text = lifted(&p, 0x1_4000_1000);
    holds_lines(&text, &["rbx = local_10;", "return rbx;"]);
}

/// A call made where the stack pointer is unknown may change any slot, so
/// one stored in an earlier block is written before it.
#[test]
fn a_slot_of_an_earlier_block_is_stored_before_a_call_at_an_unknown_depth() {
    let code = [
        0x55, // ASM: push ebp
        0x8b, 0xec, // ASM: mov ebp,esp
        0x83, 0xec, 0x10, // ASM: sub esp,0x10
        0x8b, 0x45, 0x08, // ASM: mov eax,[ebp+8]
        0x89, 0x45, 0xfc, // ASM: mov [ebp-4],eax
        0x85, 0xc0, // ASM: test eax,eax
        0x74, 0x02, // ASM: je 0x401012
        0x6a, 0x01, // ASM: push 1
        0xe8, 0x09, 0x00, 0x00, 0x00, // ASM: call 0x401020
        0x8b, 0x45, 0xfc, // ASM: mov eax,[ebp-4]
        0xc9, // ASM: leave
        0xc3, // ASM: ret
        0xcc, 0xcc, 0xcc, 0xcc, // ASM: int3; int3; int3; int3
        0xff, 0x05, 0x00, 0x20, 0x40, 0x00, // ASM: inc dword [0x402000]
        0xc3, // ASM: ret
    ];
    let text = lifted(&raw::image(Arch::X86, &code, &[0; 4]), 0x40_1000);
    holds_lines(
        &text,
        &["local_4 = a1;", "sub_401020();", "return local_4;"],
    );
}

/// So is one the code after it may read through an index, which names no
/// slot of its own.
#[test]
fn slots_read_through_an_index_are_stored_before_a_call_at_an_unknown_depth() {
    let code = [
        0x55, // ASM: push ebp
        0x8b, 0xec, // ASM: mov ebp,esp
        0x83, 0xec, 0x10, // ASM: sub esp,0x10
        0xc7, 0x45, 0xf0, 0x05, 0x00, 0x00, 0x00, // ASM: mov dword [ebp-0x10],5
        0xc7, 0x45, 0xf4, 0x07, 0x00, 0x00, 0x00, // ASM: mov dword [ebp-0xc],7
        0x8b, 0x45, 0x08, // ASM: mov eax,[ebp+8]
        0x85, 0xc0, // ASM: test eax,eax
        0x74, 0x02, // ASM: je 0x40101d
        0x6a, 0x01, // ASM: push 1
        0xe8, 0x0e, 0x00, 0x00, 0x00, // ASM: call 0x401030
        0x8b, 0x4d, 0x08, // ASM: mov ecx,[ebp+8]
        0x83, 0xe1, 0x01, // ASM: and ecx,1
        0x8b, 0x44, 0x8d, 0xf0, // ASM: mov eax,[ebp+ecx*4-0x10]
        0xc9, // ASM: leave
        0xc3, // ASM: ret
        0xcc, 0xcc, // ASM: int3; int3
        0xff, 0x05, 0x00, 0x20, 0x40, 0x00, // ASM: inc dword [0x402000]
        0xc3, // ASM: ret
    ];
    let text = lifted(&raw::image(Arch::X86, &code, &[0; 4]), 0x40_1000);
    ordered(&text, "= 5;", "sub_401030(");
    ordered(&text, "= 7;", "sub_401030(");
}

/// An argument an earlier call took and the caller popped is no read of the
/// later call's, whose depth is unknown, nor of anything after it.
#[test]
fn a_popped_argument_is_not_stored_before_a_call_at_an_unknown_depth() {
    let mut code = vec![
        0x55, // ASM: push ebp
        0x8b, 0xec, // ASM: mov ebp,esp
        0x6a, 0x07, // ASM: push 7
        0x6a, 0x06, // ASM: push 6
        0xe8, 0x24, 0x00, 0x00, 0x00, // ASM: call 0x401030
        0x83, 0xc4, 0x08, // ASM: add esp,8
        0x8b, 0x45, 0x08, // ASM: mov eax,[ebp+8]
        0x85, 0xc0, // ASM: test eax,eax
        0x74, 0x02, // ASM: je 0x401018
        0x6a, 0x01, // ASM: push 1
        0xe8, 0x23, 0x00, 0x00, 0x00, // ASM: call 0x401040
        0xc9, // ASM: leave
        0xc3, // ASM: ret
    ];
    code.resize(0x30, 0xcc); // ASM: int3
    code.extend([
        0x8b, 0x44, 0x24, 0x04, // ASM: mov eax,[esp+4]
        0x03, 0x44, 0x24, 0x08, // ASM: add eax,[esp+8]
        0xa3, 0x00, 0x20, 0x40, 0x00, // ASM: mov [0x402000],eax
        0xc3, // ASM: ret
        0xcc, 0xcc, // ASM: int3; int3
        0xff, 0x05, 0x00, 0x20, 0x40, 0x00, // ASM: inc dword [0x402000]
        0xc3, // ASM: ret
    ]);
    let text = lifted(&raw::image(Arch::X86, &code, &[0; 4]), 0x40_1000);
    ordered(&text, "sub_401030(6, 7);", "sub_401040(");
    assert!(!text.contains("= 6;"), "{text}");
}

/// Without a handler to read it, a slot no callee may change stays the
/// value it was given, across a call as well.
#[test]
fn a_slot_of_a_function_without_handlers_is_not_stored() {
    let p = program64(&[
        0x48, 0x83, 0xec, 0x38, // ASM: sub rsp,0x38
        0x48, 0x89, 0x54, 0x24, 0x30, // ASM: mov [rsp+0x30],rdx
        0xe8, 0x0b, 0x00, 0x00, 0x00, // ASM: call 0x140001019
        0x48, 0x8b, 0x44, 0x24, 0x30, // ASM: mov rax,[rsp+0x30]
        0x48, 0x83, 0xc4, 0x38, // ASM: add rsp,0x38
        0xc3, // ASM: ret
        0xcc, // ASM: int3
        0x48, 0x89, 0x09, // ASM: mov [rcx],rcx
        0xc3, // ASM: ret
    ]);
    let text = lifted(&p, 0x1_4000_1000);
    holds_lines(&text, &["sub_140001019(a1);", "return a2;"]);
    assert!(!text.contains("local_0"), "{text}");
}

/// Returns the lifted text of an x64 function that passes a system call
/// stub `&local_8` in its fifth and sixth arguments and returns what
/// `local_8` then holds.
///
/// # Arguments
///
/// * `service` - The stub's name.
fn through_a_system_call_stub(service: &str) -> String {
    let mut p = program64(&[
        0x48, 0x83, 0xec, 0x48, // ASM: sub rsp,0x48
        0x48, 0x89, 0x4c, 0x24, 0x38, // ASM: mov [rsp+0x38],rcx
        0x48, 0x8d, 0x44, 0x24, 0x38, // ASM: lea rax,[rsp+0x38]
        0x48, 0x89, 0x44, 0x24, 0x20, // ASM: mov [rsp+0x20],rax
        0x48, 0x89, 0x44, 0x24, 0x28, // ASM: mov [rsp+0x28],rax
        0x31, 0xd2, // ASM: xor edx,edx
        0x45, 0x31, 0xc0, // ASM: xor r8d,r8d
        0x45, 0x31, 0xc9, // ASM: xor r9d,r9d
        0xe8, 0x0b, 0x00, 0x00, 0x00, // ASM: call 0x140001030
        0x48, 0x8b, 0x44, 0x24, 0x38, // ASM: mov rax,[rsp+0x38]
        0x48, 0x83, 0xc4, 0x48, // ASM: add rsp,0x48
        0xc3, // ASM: ret
        0xcc, // ASM: int3
        0x4c, 0x8b, 0xd1, // ASM: mov r10,rcx
        0xb8, 0x41, 0x00, 0x00, 0x00, // ASM: mov eax,0x41
        0x0f, 0x05, // ASM: syscall
        0xc3, // ASM: ret
    ]);
    p.symbols.push(Symbol {
        name: service.to_owned(),
        addr: 0x1_4000_1030,
        kind: SymbolKind::Local,
    });
    lifted(&p, 0x1_4000_1000)
}

/// The kernel reads the stack arguments of a system call stub whose body
/// reads none, so with no declaration to count them they stay stored.
#[test]
fn stack_arguments_of_an_undeclared_system_call_stay_stored() {
    let text = through_a_system_call_stub("NtNoSuchService");
    let call = "NtNoSuchService(a1);";
    for store in [
        "local_8 = a1;",
        "local_20 = &local_8;",
        "local_18 = &local_8;",
    ] {
        ordered(&text, store, call);
    }
    ordered(&text, call, "return local_8;");
}

/// A declared service says how many it takes, so the call lists them.
#[test]
fn stack_arguments_of_a_declared_system_call_are_listed() {
    let text = through_a_system_call_stub("NtAdjustPrivilegesToken");
    let call = "NtAdjustPrivilegesToken(a1, 0, 0, 0, &local_8, &local_8);";
    ordered(&text, "local_8 = a1;", call);
    ordered(&text, call, "return local_8;");
}

/// Returns the lifted text of an x64 function at `0x140001000` with two
/// callees: one at `0x140001050` that writes through its argument, one at
/// `0x140001060` that returns the sum of its five.
///
/// # Arguments
///
/// * `code` - The function, at most `0x50` bytes.
fn beside_two_callees(code: &[u8]) -> String {
    let mut code = code.to_vec();
    code.resize(0x50, 0xcc); // ASM: int3
    code.extend([
        0x48, 0x89, 0x09, // ASM: mov [rcx],rcx
        0xc3, // ASM: ret
    ]);
    code.resize(0x60, 0xcc); // ASM: int3
    code.extend([
        0x48, 0x01, 0xd1, // ASM: add rcx,rdx
        0x4c, 0x01, 0xc1, // ASM: add rcx,r8
        0x4c, 0x01, 0xc9, // ASM: add rcx,r9
        0x48, 0x03, 0x4c, 0x24, 0x28, // ASM: add rcx,[rsp+0x28]
        0x48, 0x89, 0xc8, // ASM: mov rax,rcx
        0xc3, // ASM: ret
    ]);
    lifted(&program64(&code), 0x1_4000_1000)
}

/// Returns the lifted text of an x64 function that stores what `local_8`
/// holds as a fifth argument, in `local_20`, makes a call, and then one that
/// may change `local_8`.
///
/// # Arguments
///
/// * `callee` - How far the first call reaches: `0x39` is the callee that
///   takes five arguments, `0x29` the one that takes one.
/// * `read` - The displacement returned last: `0x20` is `local_20`, `0x38`
///   is `local_8`.
fn past_a_fifth_argument(callee: u8, read: u8) -> String {
    beside_two_callees(&[
        0x48, 0x83, 0xec, 0x48, // ASM: sub rsp,0x48
        0x48, 0x8d, 0x4c, 0x24, 0x38, // ASM: lea rcx,[rsp+0x38]
        0xe8, 0x42, 0x00, 0x00, 0x00, // ASM: call 0x140001050
        0x48, 0x8b, 0x44, 0x24, 0x38, // ASM: mov rax,[rsp+0x38]
        0x48, 0x89, 0x44, 0x24, 0x20, // ASM: mov [rsp+0x20],rax
        0x31, 0xc9, // ASM: xor ecx,ecx
        0x31, 0xd2, // ASM: xor edx,edx
        0x45, 0x31, 0xc0, // ASM: xor r8d,r8d
        0x45, 0x31, 0xc9, // ASM: xor r9d,r9d
        0xe8, callee, 0x00, 0x00, 0x00, // ASM: call callee
        0x48, 0x8d, 0x4c, 0x24, 0x38, // ASM: lea rcx,[rsp+0x38]
        0xe8, 0x1f, 0x00, 0x00, 0x00, // ASM: call 0x140001050
        0x48, 0x8b, 0x44, 0x24, read, // ASM: mov rax,[rsp+read]
        0x48, 0x83, 0xc4, 0x48, // ASM: add rsp,0x48
        0xc3, // ASM: ret
    ])
}

/// A stack argument is the callee's once it is called, so the word is not
/// stored for the calls after it.
#[test]
fn a_stack_argument_is_not_stored_past_the_call_that_took_it() {
    let text = past_a_fifth_argument(0x39, 0x38);
    let call = "sub_140001060(0, 0, 0, 0, local_8);";
    holds_lines(&text, &[call, "sub_140001050(&local_8);"]);
    assert!(!text.contains("local_20 ="), "{text}");
}

/// One the call before does not take stays stored for a later one.
#[test]
fn a_stack_word_no_call_took_is_stored() {
    let text = past_a_fifth_argument(0x29, 0x38);
    ordered(&text, "local_20 = local_8;", "sub_140001050(&local_8);");
}

/// A stack argument the function reads again is stored before the call that
/// may change what it was read from.
#[test]
fn a_stack_argument_read_after_the_call_is_stored_before_it() {
    let text = past_a_fifth_argument(0x39, 0x20);
    ordered(&text, "local_20 = local_8;", "sub_140001060(0, 0, 0, 0, ");
    ordered(&text, "sub_140001060(", "return local_20;");
}

/// An array read at an index of no known bound is no read of the stack
/// arguments below it, and one that starts at them is.
#[test]
fn a_stack_argument_is_stored_for_an_indexed_read_from_it_up_only() {
    let text = |start: u8| {
        beside_two_callees(&[
            0x48, 0x83, 0xec, 0x48, // ASM: sub rsp,0x48
            0x48, 0xc7, 0x44, 0x24, 0x20, 0x07, 0x00, 0x00,
            0x00, // ASM: mov qword [rsp+0x20],7
            0x31, 0xc9, // ASM: xor ecx,ecx
            0x31, 0xd2, // ASM: xor edx,edx
            0x45, 0x31, 0xc0, // ASM: xor r8d,r8d
            0x45, 0x31, 0xc9, // ASM: xor r9d,r9d
            0xe8, 0x44, 0x00, 0x00, 0x00, // ASM: call 0x140001060
            0x0f, 0xb6, 0x44, 0x04, start, // ASM: movzx eax,byte [rsp+rax+start]
            0x48, 0x83, 0xc4, 0x48, // ASM: add rsp,0x48
            0xc3, // ASM: ret
        ])
    };
    let (above, from) = (text(0x30), text(0x20));
    let call = "sub_140001060(0, 0, 0, 0, 7)";
    assert!(above.contains(call), "{above}");
    assert!(!above.contains("local_20 ="), "{above}");
    assert!(from.contains("local_20 = 7;"), "{from}");
}

/// An array at the bottom of the frame is not taken for the stack arguments
/// of a callee nothing is known of: its words stay stored for a loop that
/// counts up to its end from below zero.
#[test]
fn an_array_shown_as_guessed_arguments_is_stored_for_its_loop() {
    let text = beside_two_callees(&[
        0x48, 0x83, 0xec, 0x48, // ASM: sub rsp,0x48
        0x48, 0x89, 0xc8, // ASM: mov rax,rcx
        0x48, 0xc7, 0x44, 0x24, 0x20, 0x01, 0x00, 0x00, 0x00, // ASM: mov qword [rsp+0x20],1
        0x48, 0xc7, 0x44, 0x24, 0x28, 0x02, 0x00, 0x00, 0x00, // ASM: mov qword [rsp+0x28],2
        0x31, 0xc9, // ASM: xor ecx,ecx
        0x31, 0xd2, // ASM: xor edx,edx
        0x45, 0x31, 0xc0, // ASM: xor r8d,r8d
        0x45, 0x31, 0xc9, // ASM: xor r9d,r9d
        0xff, 0xd0, // ASM: call rax
        0x48, 0xc7, 0xc1, 0xf0, 0xff, 0xff, 0xff, // ASM: mov rcx,-0x10
        0x31, 0xc0, // ASM: xor eax,eax
        0x48, 0x03, 0x44, 0x0c, 0x30, // ASM: add rax,[rsp+rcx+0x30]
        0x48, 0x83, 0xc1, 0x08, // ASM: add rcx,8
        0x75, 0xf5, // ASM: jne 0x14000102e
        0x48, 0x83, 0xc4, 0x48, // ASM: add rsp,0x48
        0xc3, // ASM: ret
    ]);
    for stored in ["local_20 = 1;", "local_18 = 2;"] {
        assert!(text.contains(stored), "{stored}\n{text}");
    }
}

/// Neither is one for the stack words of a System V `printf` whose doubles
/// all pass in vector registers, which the call does not list either.
#[test]
fn a_float_in_a_vector_register_takes_no_stack_word() {
    let code = [
        0x48, 0x83, 0xec, 0x18, // ASM: sub rsp,0x18
        0x48, 0xc7, 0x04, 0x24, 0x01, 0x00, 0x00, 0x00, // ASM: mov qword [rsp],1
        0x48, 0xc7, 0x44, 0x24, 0x08, 0x02, 0x00, 0x00, 0x00, // ASM: mov qword [rsp+8],2
        0x0f, 0x57, 0xc0, // ASM: xorps xmm0,xmm0
        0x0f, 0x57, 0xc9, // ASM: xorps xmm1,xmm1
        0x0f, 0x57, 0xd2, // ASM: xorps xmm2,xmm2
        0x0f, 0x57, 0xdb, // ASM: xorps xmm3,xmm3
        0x0f, 0x57, 0xe4, // ASM: xorps xmm4,xmm4
        0x0f, 0x57, 0xed, // ASM: xorps xmm5,xmm5
        0x48, 0x8d, 0x3d, 0xe2, 0x0f, 0x00, 0x00, // ASM: lea rdi,[0x140002010]
        0xb8, 0x06, 0x00, 0x00, 0x00, // ASM: mov eax,6
        0xff, 0x15, 0xc7, 0x0f, 0x00, 0x00, // ASM: call [0x140002000]
        0x48, 0xc7, 0xc1, 0xf0, 0xff, 0xff, 0xff, // ASM: mov rcx,-0x10
        0x31, 0xc0, // ASM: xor eax,eax
        0x48, 0x03, 0x44, 0x0c, 0x10, // ASM: add rax,[rsp+rcx+0x10]
        0x48, 0x83, 0xc1, 0x08, // ASM: add rcx,8
        0x75, 0xf5, // ASM: jne 0x140001042
        0x48, 0x83, 0xc4, 0x18, // ASM: add rsp,0x18
        0xc3, // ASM: ret
    ];
    let mut data = vec![0u8; 0x10];
    data.extend(b"%f %f %f %f %f %f\n\0");
    let mut p = program64_with_imports(&code, &data, &[(0x1_4000_2000, "libc.so.6!printf")]);
    p.format = BinaryFormat::Elf;
    let text = lifted(&p, 0x1_4000_1000);
    for stored in ["local_10 = 1;", "local_8 = 2;"] {
        assert!(text.contains(stored), "{stored}\n{text}");
    }
    let call = text.lines().find(|l| l.contains("printf(")).unwrap_or("");
    assert_eq!(call.matches(", ").count(), 6, "{text}");
}

/// A local shown as a guessed argument is stored before the call that is
/// handed its address, which may read it there and change it.
#[test]
fn a_local_shown_as_a_guessed_argument_is_stored_for_its_address() {
    let text = beside_two_callees(&[
        0x48, 0x83, 0xec, 0x48, // ASM: sub rsp,0x48
        0x48, 0x89, 0xc8, // ASM: mov rax,rcx
        0x48, 0xc7, 0x44, 0x24, 0x20, 0x07, 0x00, 0x00, 0x00, // ASM: mov qword [rsp+0x20],7
        0x48, 0x8d, 0x4c, 0x24, 0x20, // ASM: lea rcx,[rsp+0x20]
        0x31, 0xd2, // ASM: xor edx,edx
        0x45, 0x31, 0xc0, // ASM: xor r8d,r8d
        0x45, 0x31, 0xc9, // ASM: xor r9d,r9d
        0xff, 0xd0, // ASM: call rax
        0x48, 0x8b, 0x44, 0x24, 0x20, // ASM: mov rax,[rsp+0x20]
        0x48, 0x83, 0xc4, 0x48, // ASM: add rsp,0x48
        0xc3, // ASM: ret
    ]);
    ordered(&text, "local_20 = 7;", "(&local_20, 0, 0, 0, 7)");
    ordered(&text, "(&local_20, 0, 0, 0, 7)", "return local_20;");
}

/// So is one whose address only a later call is handed.
#[test]
fn a_local_shown_as_a_guessed_argument_is_stored_for_a_later_callee() {
    let text = beside_two_callees(&[
        0x48, 0x83, 0xec, 0x48, // ASM: sub rsp,0x48
        0x48, 0x89, 0xc8, // ASM: mov rax,rcx
        0x48, 0xc7, 0x44, 0x24, 0x20, 0x07, 0x00, 0x00, 0x00, // ASM: mov qword [rsp+0x20],7
        0x31, 0xc9, // ASM: xor ecx,ecx
        0x31, 0xd2, // ASM: xor edx,edx
        0x45, 0x31, 0xc0, // ASM: xor r8d,r8d
        0x45, 0x31, 0xc9, // ASM: xor r9d,r9d
        0xff, 0xd0, // ASM: call rax
        0x48, 0x8d, 0x4c, 0x24, 0x20, // ASM: lea rcx,[rsp+0x20]
        0xe8, 0x2a, 0x00, 0x00, 0x00, // ASM: call 0x140001050
        0x48, 0x83, 0xc4, 0x48, // ASM: add rsp,0x48
        0xc3, // ASM: ret
    ]);
    ordered(&text, "local_20 = 7;", "(0, 0, 0, 0, 7)");
    ordered(&text, "(0, 0, 0, 0, 7)", "sub_140001050(&local_20)");
}

/// The argument of a callee that states five is not stored for an address
/// that escaped before it, nor for the calls after.
#[test]
fn a_stated_argument_is_not_stored_for_an_escaped_address() {
    let text = beside_two_callees(&[
        0x48, 0x83, 0xec, 0x48, // ASM: sub rsp,0x48
        0x48, 0x8d, 0x4c, 0x24, 0x20, // ASM: lea rcx,[rsp+0x20]
        0xe8, 0x42, 0x00, 0x00, 0x00, // ASM: call 0x140001050
        0x48, 0xc7, 0x44, 0x24, 0x20, 0x07, 0x00, 0x00, 0x00, // ASM: mov qword [rsp+0x20],7
        0x31, 0xc9, // ASM: xor ecx,ecx
        0x31, 0xd2, // ASM: xor edx,edx
        0x45, 0x31, 0xc0, // ASM: xor r8d,r8d
        0x45, 0x31, 0xc9, // ASM: xor r9d,r9d
        0xe8, 0x3a, 0x00, 0x00, 0x00, // ASM: call 0x140001060
        0x48, 0x8d, 0x4c, 0x24, 0x38, // ASM: lea rcx,[rsp+0x38]
        0xe8, 0x20, 0x00, 0x00, 0x00, // ASM: call 0x140001050
        0x48, 0x83, 0xc4, 0x48, // ASM: add rsp,0x48
        0xc3, // ASM: ret
    ]);
    assert!(text.contains("sub_140001060(0, 0, 0, 0, 7)"), "{text}");
    assert!(!text.contains("local_20 ="), "{text}");
}

/// Returns the lifted text of a 32-bit function that pushes what `local_4`
/// holds for each of two calls, in `local_8` and `local_c`, and takes both
/// words off the stack after the second.
///
/// # Arguments
///
/// * `last` - The pop of `local_8`.
fn past_two_pushed_arguments(last: u8) -> String {
    let mut code = vec![
        0x83, 0xec, 0x08, // ASM: sub esp,8
        0x8d, 0x04, 0x24, // ASM: lea eax,[esp]
        0x50, // ASM: push eax
        0xe8, 0x24, 0x00, 0x00, 0x00, // ASM: call 0x401030
        0x59, // ASM: pop ecx
        0x8b, 0x04, 0x24, // ASM: mov eax,[esp]
        0x50, // ASM: push eax
        0xe8, 0x2a, 0x00, 0x00, 0x00, // ASM: call 0x401040
        0x8b, 0x44, 0x24, 0x04, // ASM: mov eax,[esp+4]
        0x50, // ASM: push eax
        0xe8, 0x20, 0x00, 0x00, 0x00, // ASM: call 0x401040
        0x59, // ASM: pop ecx
        last, // ASM: pop reg
        0x83, 0xc4, 0x08, // ASM: add esp,8
        0xc3, // ASM: ret
    ];
    code.resize(0x30, 0xcc); // ASM: int3
    code.extend([
        0x8b, 0x44, 0x24, 0x04, // ASM: mov eax,[esp+4]
        0xc7, 0x00, 0x05, 0x00, 0x00, 0x00, // ASM: mov dword [eax],5
        0xc3, // ASM: ret
    ]);
    code.resize(0x40, 0xcc); // ASM: int3
    code.extend([
        0x8b, 0x44, 0x24, 0x04, // ASM: mov eax,[esp+4]
        0xa3, 0x00, 0x20, 0x40, 0x00, // ASM: mov [0x402000],eax
        0xc3, // ASM: ret
    ]);
    lifted(&raw::image(Arch::X86, &code, &[0; 4]), 0x40_1000)
}

/// So is a pushed one, also where a pop into a register nothing reads takes
/// it off the stack.
///
/// One popped into a register that is read is stored, before the first of the
/// calls that may change what it was read from.
#[test]
fn a_pushed_argument_is_stored_past_its_call_only_for_a_pop_that_is_read() {
    let call = "sub_401040(local_4);";
    let text = past_two_pushed_arguments(0x59); // ASM: pop ecx
    ordered(&text, call, call);
    assert!(!text.contains("local_8 ="), "{text}");
    assert!(!text.contains("local_c ="), "{text}");
    let text = past_two_pushed_arguments(0x58); // ASM: pop eax
    let stored = text.split_once("local_8 = local_4;").map(|(_, rest)| rest);
    let calls = stored.map(|rest| rest.matches("sub_401040(").count());
    assert_eq!(calls, Some(2), "{text}");
    assert!(text.contains("return local_8;"), "{text}");
}

/// Returns the lifted text of a 32-bit function beside two callees: one at
/// `0x401030` that reads two stack words, and one at `0x401040` that reads
/// three.
///
/// # Arguments
///
/// * `code` - The function's code, at most `0x30` bytes.
fn beside_two_stack_callees(code: &[u8]) -> String {
    let mut code = code.to_vec();
    code.resize(0x30, 0xcc); // ASM: int3
    code.extend([
        0x8b, 0x44, 0x24, 0x04, // ASM: mov eax,[esp+4]
        0x03, 0x44, 0x24, 0x08, // ASM: add eax,[esp+8]
        0xa3, 0x00, 0x20, 0x40, 0x00, // ASM: mov [0x402000],eax
        0xc3, // ASM: ret
    ]);
    code.resize(0x40, 0xcc); // ASM: int3
    code.extend([
        0x8b, 0x44, 0x24, 0x04, // ASM: mov eax,[esp+4]
        0x03, 0x44, 0x24, 0x08, // ASM: add eax,[esp+8]
        0x03, 0x44, 0x24, 0x0c, // ASM: add eax,[esp+0xc]
        0xa3, 0x00, 0x20, 0x40, 0x00, // ASM: mov [0x402000],eax
        0xc3, // ASM: ret
    ]);
    lifted(&raw::image(Arch::X86, &code, &[0; 4]), 0x40_1000)
}

/// A computed word a call shows is stored when a later call in another block,
/// which pushes fewer words than its callee reads, names its slot, after the
/// register it was computed from changed.
#[test]
fn a_stack_word_a_call_of_another_block_lists_is_stored() {
    let text = beside_two_stack_callees(&[
        0x57, // ASM: push edi
        0x8d, 0x47, 0x01, // ASM: lea eax,[edi+1]
        0x50, // ASM: push eax
        0x6a, 0x07, // ASM: push 7
        0xe8, 0x24, 0x00, 0x00, 0x00, // ASM: call 0x401030
        0x59, // ASM: pop ecx
        0x31, 0xff, // ASM: xor edi,edi
        0x6a, 0x08, // ASM: push 8
        0xe8, 0x1a, 0x00, 0x00, 0x00, // ASM: call 0x401030
        0x59, // ASM: pop ecx
        0x47, // ASM: inc edi
        0x83, 0xff, 0x03, // ASM: cmp edi,3
        0x75, 0xf2, // ASM: jne 0x40100f
        0x83, 0xc4, 0x04, // ASM: add esp,4
        0x5f, // ASM: pop edi
        0xc3, // ASM: ret
    ]);
    assert!(text.contains("sub_401030(8, local_4)"), "{text}");
    ordered(&text, "local_4 = ", "sub_401030(8, local_4)");
}

/// One that a double's store in the later call's block covers is not: what
/// that call is handed there is the double's upper half.
#[test]
fn a_stack_word_a_later_double_covers_is_not_stored() {
    let text = beside_two_stack_callees(&[
        0x6a, 0x09, // ASM: push 9
        0x6a, 0x07, // ASM: push 7
        0xe8, 0x27, 0x00, 0x00, 0x00, // ASM: call 0x401030
        0x83, 0xc4, 0x08, // ASM: add esp,8
        0xdd, 0x44, 0x24, 0x04, // ASM: fld qword [esp+4]
        0x83, 0xec, 0x08, // ASM: sub esp,8
        0xdd, 0x1c, 0x24, // ASM: fstp qword [esp]
        0x6a, 0x01, // ASM: push 1
        0xe8, 0x23, 0x00, 0x00, 0x00, // ASM: call 0x401040
        0x83, 0xc4, 0x0c, // ASM: add esp,0xc
        0xc3, // ASM: ret
    ]);
    ordered(&text, "sub_401030(7, 9)", "sub_401040(1, ");
    assert!(!text.contains("local_0 = 9;"), "{text}");
}

/// A callee that sets the four dwords at `rcx` to 7, 1, 5 and 1.
const FILL: [u8; 28] = [
    0xc7, 0x01, 0x07, 0x00, 0x00, 0x00, // ASM: mov dword [rcx],7
    0xc7, 0x41, 0x04, 0x01, 0x00, 0x00, 0x00, // ASM: mov dword [rcx+4],1
    0xc7, 0x41, 0x08, 0x05, 0x00, 0x00, 0x00, // ASM: mov dword [rcx+8],5
    0xc7, 0x41, 0x0c, 0x01, 0x00, 0x00, 0x00, // ASM: mov dword [rcx+0xc],1
    0xc3, // ASM: ret
];

/// Returns the text of an x64 function beside the code at `0x140001040`,
/// after it ran as the binary does.
///
/// # Arguments
///
/// * `code` - The function's code, at most `0x40` bytes.
/// * `beside` - The code after it.
fn agrees_beside(code: &[u8], beside: &[u8]) -> String {
    let mut code = code.to_vec();
    code.resize(0x40, 0xcc); // ASM: int3
    code.extend(beside);
    runs_agree(&program64(&code), 0x1_4000_1000)
}

/// The low dword of a slot declared 16 bytes wide is read through its
/// address.
#[test]
fn a_dword_of_a_16_byte_slot_agrees_with_the_emulator() {
    let text = agrees_beside(
        &[
            0x48, 0x83, 0xec, 0x38, // ASM: sub rsp,0x38
            0x0f, 0x57, 0xc0, // ASM: xorps xmm0,xmm0
            0x0f, 0x11, 0x44, 0x24, 0x20, // ASM: movups [rsp+0x20],xmm0
            0x48, 0x8d, 0x4c, 0x24, 0x20, // ASM: lea rcx,[rsp+0x20]
            0xe8, 0x2a, 0x00, 0x00, 0x00, // ASM: call 0x140001040
            0x83, 0x7c, 0x24, 0x20, 0x07, // ASM: cmp dword [rsp+0x20],7
            0x0f, 0x94, 0xc0, // ASM: sete al
            0x0f, 0xb6, 0xc0, // ASM: movzx eax,al
            0x48, 0x83, 0xc4, 0x38, // ASM: add rsp,0x38
            0xc3, // ASM: ret
        ],
        &FILL,
    );
    assert!(text.contains("*(uint32_t*)&local_10 == 7"), "{text}");
}

/// A 32-bit difference handed to a call wraps at 32 bits, as the register's
/// write does.
///
/// The callee reads `ecx` first and hands all of `rcx` back, so bits the
/// text leaves above the low word show in the result.
#[test]
fn a_dword_difference_handed_to_a_call_agrees_with_the_emulator() {
    let mut callees = FILL.to_vec();
    callees.resize(0x40, 0xcc); // ASM: int3
    callees.extend([
        0x89, 0xca, // ASM: mov edx,ecx
        0x48, 0x89, 0xc8, // ASM: mov rax,rcx
        0xc3, // ASM: ret
    ]);
    let text = agrees_beside(
        &[
            0x48, 0x83, 0xec, 0x48, // ASM: sub rsp,0x48
            0x0f, 0x57, 0xc0, // ASM: xorps xmm0,xmm0
            0x0f, 0x11, 0x44, 0x24, 0x20, // ASM: movups [rsp+0x20],xmm0
            0x48, 0x8d, 0x4c, 0x24, 0x20, // ASM: lea rcx,[rsp+0x20]
            0xe8, 0x2a, 0x00, 0x00, 0x00, // ASM: call 0x140001040
            0x8b, 0x4c, 0x24, 0x28, // ASM: mov ecx,[rsp+0x28]
            0x2b, 0x4c, 0x24, 0x20, // ASM: sub ecx,[rsp+0x20]
            0xe8, 0x5d, 0x00, 0x00, 0x00, // ASM: call 0x140001080
            0x48, 0x83, 0xc4, 0x48, // ASM: add rsp,0x48
            0xc3, // ASM: ret
        ],
        &callees,
    );
    assert!(
        text.contains("sub_140001080(local_18 - *(uint32_t*)&local_20)"),
        "{text}"
    );
}

/// Hands `ecx = (uint32_t)([rcx] - [rcx+8])` to the function at 0x140001040.
const HANDS_DIFFERENCE: [u8; 22] = [
    0x48, 0x83, 0xec, 0x28, // ASM: sub rsp,0x28
    0x48, 0x8b, 0x01, // ASM: mov rax,[rcx]
    0x2b, 0x41, 0x08, // ASM: sub eax,[rcx+8]
    0x89, 0xc1, // ASM: mov ecx,eax
    0xe8, 0x2f, 0x00, 0x00, 0x00, // ASM: call 0x140001040
    0x48, 0x83, 0xc4, 0x28, // ASM: add rsp,0x28
    0xc3, // ASM: ret
];

/// One a 64-bit load takes part in is cut to 32 bits where the callee may
/// read more, since C computes it in 64 and a difference below zero borrows
/// into the upper half.
///
/// A read of `ecx` before one of `rcx` does not say how wide the parameter
/// is, and neither does a function it is handed on to.
#[test]
fn a_dword_difference_from_a_qword_agrees_with_the_emulator() {
    let first_read = [
        0x89, 0xca, // ASM: mov edx,ecx
        0x48, 0x89, 0xc8, // ASM: mov rax,rcx
        0xc3, // ASM: ret
    ];
    let one_path = [
        0x89, 0xc8, // ASM: mov eax,ecx
        0x85, 0xc9, // ASM: test ecx,ecx
        0x79, 0x03, // ASM: jns 0x140001049
        0x48, 0x89, 0xc8, // ASM: mov rax,rcx
        0xc3, // ASM: ret
    ];
    let home = [
        0x48, 0x89, 0x4c, 0x24, 0x08, // ASM: mov [rsp+8],rcx
        0x8b, 0x44, 0x24, 0x08, // ASM: mov eax,[rsp+8]
        0xc3, // ASM: ret
    ];
    let mut tail_call = vec![
        0x89, 0xca, // ASM: mov edx,ecx
        0xe9, 0x19, 0x00, 0x00, 0x00, // ASM: jmp 0x140001060
    ];
    tail_call.resize(0x20, 0xcc); // ASM: int3
    tail_call.extend([0x48, 0x89, 0xc8, 0xc3]); // ASM: mov rax,rcx; ret
    for callee in [&first_read[..], &one_path, &home, &tail_call] {
        let text = agrees_beside(&HANDS_DIFFERENCE, callee);
        assert!(
            text.contains("sub_140001040((*(uint64_t*)a1 - *(uint32_t*)(a1 + 8)) & 0xffffffff)"),
            "{callee:x?}\n{text}"
        );
    }
}

/// One handed to a function that reads the low half alone on every path
/// needs no cut: neither the machine nor the text can tell.
///
/// `lea eax, [rcx+1]` keeps the low half of a sum, and the write of `ecx`
/// before `mov rax, rcx` clears what the caller left above it.
#[test]
fn a_function_that_reads_a_low_half_takes_no_cut() {
    let branches = [
        0x85, 0xc9, // ASM: test ecx,ecx
        0x74, 0x04, // ASM: je 0x140001048
        0x8d, 0x41, 0x01, // ASM: lea eax,[rcx+1]
        0xc3, // ASM: ret
        0x31, 0xc0, // ASM: xor eax,eax
        0xc3, // ASM: ret
    ];
    let rewritten = [
        0x83, 0xc1, 0x05, // ASM: add ecx,5
        0x48, 0x89, 0xc8, // ASM: mov rax,rcx
        0xc3, // ASM: ret
    ];
    for callee in [&branches[..], &rewritten] {
        let text = agrees_beside(&HANDS_DIFFERENCE, callee);
        assert!(
            text.contains("sub_140001040(*(uint64_t*)a1 - *(uint32_t*)(a1 + 8))"),
            "{callee:x?}\n{text}"
        );
    }
}

/// A function that hands `rdx` back as a second result hands back all of
/// it, though its body never names more than `cl`.
#[test]
fn a_second_result_reads_its_argument_whole() {
    let mut code = vec![
        0x48, 0x83, 0xec, 0x28, // ASM: sub rsp,0x28
        0x48, 0x8b, 0x01, // ASM: mov rax,[rcx]
        0x2b, 0x41, 0x08, // ASM: sub eax,[rcx+8]
        0x89, 0xc2, // ASM: mov edx,eax
        0xe8, 0x2f, 0x00, 0x00, 0x00, // ASM: call 0x140001040
        0x48, 0x01, 0xd0, // ASM: add rax,rdx
        0x48, 0x83, 0xc4, 0x28, // ASM: add rsp,0x28
        0xc3, // ASM: ret
    ];
    code.resize(0x40, 0xcc); // ASM: int3
    code.extend([
        0x84, 0xc9, // ASM: test cl,cl
        0x75, 0x02, // ASM: jne 0x140001046
        0x31, 0xd2, // ASM: xor edx,edx
        0xb8, 0x01, 0x00, 0x00, 0x00, // ASM: mov eax,1
        0xc3, // ASM: ret
    ]);
    let p = program64(&code);
    let mut o = Overlay::default();
    let proto = Proto::parse("uint64_t Pick(uint64_t a, uint64_t b)").unwrap();
    o.prototypes.insert(0x1_4000_1040, proto);
    let text = decompile(&p, &Analysis::compute(&p), &o, 0x1_4000_1000).unwrap();
    assert!(text.contains("& 0xffffffff)"), "{text}");
}

/// A virtual call may run an override that reads more than the method it
/// resolves to, so that method's body proves nothing.
///
/// The shared image's `Wrap::Call` calls slot 1 of the `WBase` at `this+8`,
/// here a method that stores `edx` alone. No other register holds the
/// difference, so it stays in the call and no `uint32_t` local cuts it
/// instead.
#[test]
fn a_virtual_calls_argument_is_cut_whatever_the_resolved_body_reads() {
    let mut p = crate::common::fixture();
    let call = [
        0x49, 0x8b, 0x10, // ASM: mov rdx,[r8]
        0x41, 0x2b, 0x50, 0x08, // ASM: sub edx,[r8+8]
        0x48, 0x8b, 0x41, 0x08, // ASM: mov rax,[rcx+8]
        0xff, 0x50, 0x08, // ASM: call qword ptr [rax+8]
        0x48, 0x8d, 0x15, 0xeb, 0xdb, 0xff, 0xff, // ASM: lea rdx,[rip+..] -> 0x3430
        0xc3, // ASM: ret
    ];
    let method = [0x89, 0x51, 0x10, 0xc3]; // ASM: mov [rcx+0x10],edx; ret
    p.bytes[0x4830..0x4830 + call.len()].copy_from_slice(&call);
    p.bytes[0x4876..0x4876 + method.len()].copy_from_slice(&method);
    let a = Analysis::compute(&p);
    let text = decompile(&p, &a, &Overlay::default(), 0x5830).unwrap();
    assert!(text.contains("WBase::vfunc_1(this, "), "{text}");
    assert!(text.contains("& 0xffffffff)"), "{text}");
}

/// The cut stays when the arguments are read again after the vtable pointer
/// was written out, which leaves the call no class to resolve through.
///
/// `rbx` holds the object and takes its next value before the call, so the
/// registers that read it are written out first. Both objects come from the
/// shared image's `Fac::Get`, and slot 1 of `Der` stores `edx` alone.
#[test]
fn a_virtual_calls_argument_read_again_is_still_cut() {
    let mut p = crate::common::fixture();
    let caller = [
        0xe8, 0x9b, 0xba, 0xff, 0xff, // ASM: call 0x17a0
        0x48, 0x89, 0xc3, // ASM: mov rbx,rax
        0xe8, 0x93, 0xba, 0xff, 0xff, // ASM: call 0x17a0
        0x48, 0x8b, 0x10, // ASM: mov rdx,[rax]
        0x2b, 0x50, 0x08, // ASM: sub edx,[rax+8]
        0x48, 0x89, 0xd9, // ASM: mov rcx,rbx
        0x4c, 0x8b, 0x13, // ASM: mov r10,[rbx]
        0x48, 0x8d, 0x58, 0x08, // ASM: lea rbx,[rax+8]
        0x41, 0xff, 0x52, 0x08, // ASM: call qword ptr [r10+8]
        0x48, 0x89, 0xd8, // ASM: mov rax,rbx
        0xc3, // ASM: ret
    ];
    let method = [0x89, 0x51, 0x10, 0xc3]; // ASM: mov [rcx+0x10],edx; ret
    p.bytes[0x4d00..0x4d00 + caller.len()].copy_from_slice(&caller);
    p.bytes[0x200..0x200 + method.len()].copy_from_slice(&method);
    p.symbols.push(Symbol {
        name: "exported_again".to_owned(),
        addr: 0x5d00,
        kind: SymbolKind::Export,
    });
    let a = Analysis::compute(&p);
    let text = decompile(&p, &a, &Overlay::default(), 0x5d00).unwrap();
    assert!(!text.contains("vfunc_1("), "{text}");
    assert!(text.contains("& 0xffffffff)"), "{text}");
}

/// One handed to a variable argument is zero-extended to the 64 bits the
/// format reads, whether C computes it in 32 bits or in 64, where a
/// difference below zero borrows into the upper half.
#[test]
fn a_dword_difference_a_format_reads_whole_is_zero_extended() {
    let dwords = [
        0x48, 0x83, 0xec, 0x28, // ASM: sub rsp,0x28
        0x8b, 0x11, // ASM: mov edx,[rcx]
        0x2b, 0x51, 0x04, // ASM: sub edx,[rcx+4]
        0x48, 0x8d, 0x0d, 0x00, 0x10, 0x00, 0x00, // ASM: lea rcx,[0x140002010]
        0xff, 0x15, 0xea, 0x0f, 0x00, 0x00, // ASM: call [0x140002000]
        0x48, 0x83, 0xc4, 0x28, // ASM: add rsp,0x28
        0xc3, // ASM: ret
    ];
    let from_a_qword = [
        0x48, 0x83, 0xec, 0x28, // ASM: sub rsp,0x28
        0x48, 0x8b, 0x11, // ASM: mov rdx,[rcx]
        0x2b, 0x51, 0x08, // ASM: sub edx,[rcx+8]
        0x48, 0x8d, 0x0d, 0xff, 0x0f, 0x00, 0x00, // ASM: lea rcx,[0x140002010]
        0xff, 0x15, 0xe9, 0x0f, 0x00, 0x00, // ASM: call [0x140002000]
        0x48, 0x83, 0xc4, 0x28, // ASM: add rsp,0x28
        0xc3, // ASM: ret
    ];
    let mut data = vec![0u8; 0x10];
    data.extend(b"%llu\n\0");
    for (code, argument) in [
        (
            &dwords[..],
            "(uint64_t)(*(uint32_t*)a1 - *(uint32_t*)(a1 + 4))",
        ),
        (
            &from_a_qword,
            "(*(uint64_t*)a1 - *(uint32_t*)(a1 + 8)) & 0xffffffff",
        ),
    ] {
        let p = program64_with_imports(code, &data, &[(0x1_4000_2000, "msvcrt.dll!printf")]);
        let text = decompiled(&p, 0x1_4000_1000);
        let call = format!(r#"printf("%llu\n", {argument});"#);
        assert!(text.contains(&call), "{text}");
    }
}

/// A double stored over the low half of a 16-byte slot leaves the upper
/// half as it was.
#[test]
fn a_double_over_a_16_byte_slot_agrees_with_the_emulator() {
    let text = runs_agree(
        &program64(&[
            0x48, 0x83, 0xec, 0x58, // ASM: sub rsp,0x58
            0x0f, 0x57, 0xc0, // ASM: xorps xmm0,xmm0
            0x0f, 0x11, 0x44, 0x24, 0x28, // ASM: movups [rsp+0x28],xmm0
            0xf2, 0x0f, 0x10, 0x09, // ASM: movsd xmm1,[rcx]
            0xf2, 0x0f, 0x11, 0x4c, 0x24, 0x28, // ASM: movsd [rsp+0x28],xmm1
            0x48, 0x8d, 0x4c, 0x24, 0x28, // ASM: lea rcx,[rsp+0x28]
            0xe8, 0x05, 0x00, 0x00, 0x00, // ASM: call 0x140001025
            0x48, 0x83, 0xc4, 0x58, // ASM: add rsp,0x58
            0xc3, // ASM: ret
            0x48, 0xc7, 0x01, 0x05, 0x00, 0x00, 0x00, // ASM: mov qword [rcx],5
            0xc3, // ASM: ret
        ]),
        0x1_4000_1000,
    );
    assert!(text.contains("\n*(double*)&local_28 = "), "{text}");
}

/// Sixteen bytes stored over a slot declared 8 bytes wide reach the slot
/// above it.
#[test]
fn a_16_byte_store_over_a_qword_slot_agrees_with_the_emulator() {
    let text = agrees_beside(
        &[
            0x48, 0x83, 0xec, 0x38, // ASM: sub rsp,0x38
            0x48, 0x89, 0x4c, 0x24, 0x20, // ASM: mov [rsp+0x20],rcx
            0x48, 0x89, 0x4c, 0x24, 0x28, // ASM: mov [rsp+0x28],rcx
            0x48, 0x8d, 0x4c, 0x24, 0x20, // ASM: lea rcx,[rsp+0x20]
            0xe8, 0x28, 0x00, 0x00, 0x00, // ASM: call 0x140001040
            0x0f, 0x57, 0xc0, // ASM: xorps xmm0,xmm0
            0x0f, 0x11, 0x44, 0x24, 0x20, // ASM: movups [rsp+0x20],xmm0
            0x48, 0x8d, 0x4c, 0x24, 0x20, // ASM: lea rcx,[rsp+0x20]
            0xe8, 0x16, 0x00, 0x00, 0x00, // ASM: call 0x140001040
            0x48, 0x8b, 0x44, 0x24, 0x28, // ASM: mov rax,[rsp+0x28]
            0x48, 0x83, 0xc4, 0x38, // ASM: add rsp,0x38
            0xc3, // ASM: ret
        ],
        &[
            0x48, 0xff, 0x41, 0x08, // ASM: inc qword [rcx+8]
            0xc3, // ASM: ret
        ],
    );
    assert!(text.contains("*(uint128_t*)&local_10 = 0;"), "{text}");
}

/// Sixteen bytes read from the stack arguments are the fifth and the sixth.
#[test]
fn a_16_byte_read_of_a_stack_argument_takes_the_next_one_with_it() {
    let text = lifted(
        &program64(&[
            0x0f, 0x10, 0x44, 0x24, 0x28, // ASM: movups xmm0,[rsp+0x28]
            0x0f, 0x11, 0x01, // ASM: movups [rcx],xmm0
            0xc3, // ASM: ret
        ]),
        0x1_4000_1000,
    );
    assert!(text.contains("= *(uint128_t*)&a5;"), "{text}");
}
