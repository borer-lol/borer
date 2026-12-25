//! Slots read before a call: a value the callee may change is saved before
//! it, and any other reads as its slot where it is used.

use borer_engine::analysis::Analysis;
use borer_engine::program::Arch;

use super::overlaps::{holds_lines, lifted, lifted_words, ordered};
use crate::decompiled::{program64, replays_clean};
use crate::raw;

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
