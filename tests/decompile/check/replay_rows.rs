//! Statements whose text once disagreed with the machine on a block of a
//! system library, each cut down to the instructions that disagreed.

#![expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]

use borer_engine::analysis::decompile::decompile_raw;
use borer_engine::analysis::decompile::replay::{replay, replay_tsv};
use borer_engine::analysis::{Analysis, Overlay};
use borer_engine::program::Program;

use crate::decompiled::{decompiled, program64, program64_with_data, replays_clean, runs_agree};

/// Decompiles the function at the start of `p` and requires its text to
/// agree with the machine on every block.
///
/// # Arguments
///
/// * `p` - The program, its function at 0x140001000.
///
/// # Returns
///
/// The text, for the caller's own assertions.
fn replayed(p: &Program) -> String {
    let text = decompiled(p, 0x1_4000_1000);
    let a = Analysis::compute(p);
    replays_clean(p, &a, &[0x1_4000_1000]);
    text
}

/// A `movq` between vector registers keeps the low qword and clears the
/// rest, so packed work over the copy sees zero upper lanes.
///
/// `movdqu xmm7,[rcx]; movq xmm3,xmm7; paddd xmm3,xmm3; movdqu
/// [rdx],xmm3; ret`, the copy of a loop's constant vector a system
/// library's allocator makes, once copied all sixteen bytes; and the
/// truncated copy widened back into the vector is zero-extended, not
/// sign-extended through `int64_t`.
#[test]
fn a_qword_move_between_vector_registers_clears_the_upper_lanes() {
    let code = [
        0xf3, 0x0f, 0x6f, 0x39, // ASM: movdqu xmm7,[rcx]
        0xf3, 0x0f, 0x7e, 0xdf, // ASM: movq xmm3,xmm7
        0x66, 0x0f, 0xfe, 0xdb, // ASM: paddd xmm3,xmm3
        0xf3, 0x0f, 0x7f, 0x1a, // ASM: movdqu [rdx],xmm3
        0xc3, // ASM: ret
    ];
    let text = replayed(&program64(&code));
    assert!(
        text.contains("(uint128_t)(uint64_t)*(uint128_t*)a1"),
        "{text}"
    );
}

/// A frame read through a sign-extended index may read a slot below the
/// array it indexes.
///
/// A store pending in that slot is written before the read, and a later
/// store to it is not moved before the read.
///
/// `mov [rsp],rdx; mov [rsp+8],r8; movsxd rax,ecx; mov
/// rax,[rsp+rax*8+8]; ...; mov [rsp],r9; mov [r9],rax`: an index of -1
/// reads `[rsp]`, as `movsxd` indexing a local table may.
#[test]
fn a_signed_index_into_the_frame_may_read_a_slot_below_it() {
    let code = [
        0x48, 0x83, 0xec, 0x38, // ASM: sub rsp,0x38
        0x48, 0x89, 0x14, 0x24, // ASM: mov [rsp],rdx
        0x4c, 0x89, 0x44, 0x24, 0x08, // ASM: mov [rsp+8],r8
        0x48, 0x63, 0xc1, // ASM: movsxd rax,ecx
        0x48, 0x8b, 0x44, 0xc4, 0x08, // ASM: mov rax,[rsp+rax*8+8]
        0x4d, 0x85, 0xc9, // ASM: test r9,r9
        0x74, 0x05, // ASM: je +5
        0x4c, 0x89, 0x0c, 0x24, 0x90, // ASM: mov [rsp],r9; nop
        0x49, 0x89, 0x01, // ASM: mov [r9],rax
        0x48, 0x8b, 0x04, 0x24, 0x90, // ASM: mov rax,[rsp]; nop
        0x48, 0x83, 0xc4, 0x38, // ASM: add rsp,0x38
        0xc3, // ASM: ret
    ];
    replayed(&program64(&code));
}

/// A compare of a sign-extended value stays one when a store keeps only the
/// value's low dword.
///
/// `movsxd rax,ecx; mov [rsp+8],eax; cmp rax,rdx` once compared the dword in
/// the slot, zero-extended: for `ecx` of -1 and `rdx` of `1 << 40` the binary
/// returns -1 and the text returned 5.
///
/// # Panics
///
/// When the text compares the slot or disagrees with the binary.
#[test]
fn a_sign_extended_compare_outlives_the_store_of_its_low_dword() {
    let code = [
        0x48, 0x83, 0xec, 0x18, // ASM: sub rsp,0x18
        0x48, 0x63, 0xc1, // ASM: movsxd rax,ecx
        0x89, 0x44, 0x24, 0x08, // ASM: mov [rsp+8],eax
        0x48, 0x3b, 0xc2, // ASM: cmp rax,rdx
        0x73, 0x08, // ASM: jae +8
        0xc7, 0x44, 0x24, 0x08, 0x05, 0x00, 0x00, 0x00, // ASM: mov dword [rsp+8],5
        0x8b, 0x44, 0x24, 0x08, // ASM: mov eax,[rsp+8]
        0x48, 0x83, 0xc4, 0x18, // ASM: add rsp,0x18
        0xc3, // ASM: ret
    ];
    let p = program64(&code);
    replayed(&p);
    let text = runs_agree(&p, 0x1_4000_1000);
    assert!(text.contains("(int32_t a1, uint64_t a2)"), "{text}");
    assert!(text.contains("if ((uint64_t)a1 < a2) {"), "{text}");
}

/// A value read whole stays itself where a register keeps only its low dword.
///
/// `movsxd rax,ecx; mov r8d,eax; cmp rax,rdx` once compared `r8`, the dword
/// zero-extended: for `ecx` of -1 and `rdx` of `1 << 40` the binary returns
/// -1 and the text returned 5. A store and a call's argument took the name
/// of such a register too, where the write-out of it changes what they read.
///
/// # Panics
///
/// When a text disagrees with its binary.
#[test]
fn a_whole_read_outlives_the_register_that_keeps_its_low_dword() {
    let compared = [
        0x48, 0x63, 0xc1, // ASM: movsxd rax,ecx
        0x41, 0x89, 0xc0, // ASM: mov r8d,eax
        0x48, 0x3b, 0xc2, // ASM: cmp rax,rdx
        0x73, 0x06, // ASM: jae +6
        0x41, 0xb8, 0x05, 0x00, 0x00, 0x00, // ASM: mov r8d,5
        0x44, 0x89, 0xc0, // ASM: mov eax,r8d
        0xc3, // ASM: ret
    ];
    let stored = [
        0x49, 0x63, 0x00, // ASM: movsxd rax,[r8]
        0x41, 0x89, 0xc0, // ASM: mov r8d,eax
        0x48, 0x89, 0x02, // ASM: mov [rdx],rax
        0x44, 0x89, 0xc0, // ASM: mov eax,r8d
        0xc3, // ASM: ret
    ];
    let mut passed = vec![
        0x53, // ASM: push rbx
        0x48, 0x83, 0xec, 0x20, // ASM: sub rsp,0x20
        0x48, 0x8b, 0xd9, // ASM: mov rbx,rcx
        0x48, 0x85, 0xd2, // ASM: test rdx,rdx
        0x74, 0x03, // ASM: je +3
        0x48, 0x8b, 0xda, // ASM: mov rbx,rdx
        0x48, 0x63, 0x0b, // ASM: movsxd rcx,[rbx]
        0x8b, 0xd9, // ASM: mov ebx,ecx
        0xe8, 0x26, 0x00, 0x00, 0x00, // ASM: call 0x140001040
        0x48, 0x03, 0xc3, // ASM: add rax,rbx
        0x48, 0x83, 0xc4, 0x20, // ASM: add rsp,0x20
        0x5b, // ASM: pop rbx
        0xc3, // ASM: ret
    ];
    passed.resize(0x40, 0xcc);
    passed.extend([
        0x48, 0x8b, 0xc1, // ASM: mov rax,rcx
        0x48, 0x85, 0xc9, // ASM: test rcx,rcx
        0x79, 0x03, // ASM: jns +3
        0x48, 0xd1, 0xf8, // ASM: sar rax,1
        0xc3, // ASM: ret
    ]);
    for code in [&compared[..], &stored[..], &passed[..]] {
        let p = program64(code);
        replayed(&p);
        runs_agree(&p, 0x1_4000_1000);
    }
}

/// A compare of a load through a computed frame address is taken before the
/// slot it may read is written for a join.
///
/// `movsxd rax,[rsp+rcx*4+0x10]` with `ecx` of 1 reads `[rsp+0x14]`, which
/// `mov [rsp+0x14],r8d` replaces before `cmp rax,r9; jl`. For `edx` of 6,
/// `r8d` of 100 and `r9` of 10 the binary returns 103, and the text that
/// read the frame in the condition returned 12.
///
/// # Panics
///
/// When the text disagrees with its binary.
#[test]
fn a_compare_of_a_frame_load_is_taken_before_the_slot_it_reads_is_written() {
    let p = program64(&[
        0x48, 0x83, 0xec, 0x28, // ASM: sub rsp,0x28
        0xd1, 0xea, // ASM: shr edx,1
        0x89, 0x54, 0x24, 0x10, // ASM: mov [rsp+0x10],edx
        0x89, 0x54, 0x24, 0x14, // ASM: mov [rsp+0x14],edx
        0x83, 0xe1, 0x01, // ASM: and ecx,1
        0x48, 0x63, 0x44, 0x8c, 0x10, // ASM: movsxd rax,[rsp+rcx*4+0x10]
        0x41, 0x89, 0xc2, // ASM: mov r10d,eax
        0x44, 0x89, 0x44, 0x24, 0x14, // ASM: mov [rsp+0x14],r8d
        0x4c, 0x39, 0xc8, // ASM: cmp rax,r9
        0x7c, 0x0e, // ASM: jl +0xe
        0x41, 0xba, 0x05, 0x00, 0x00, 0x00, // ASM: mov r10d,5
        0xc7, 0x44, 0x24, 0x14, 0x07, 0x00, 0x00, 0x00, // ASM: mov dword [rsp+0x14],7
        0x44, 0x89, 0xd0, // ASM: mov eax,r10d
        0x03, 0x44, 0x24, 0x14, // ASM: add eax,[rsp+0x14]
        0x48, 0x83, 0xc4, 0x28, // ASM: add rsp,0x28
        0xc3, // ASM: ret
    ]);
    replayed(&p);
    runs_agree(&p, 0x1_4000_1000);
}

/// A second branch on a compare of a frame load does not read the frame after
/// the slot it may read was written.
///
/// `cmp rax,r9; je; jl` tests one compare in two blocks, and
/// `mov [rsp+0x14],r8d` is written out at the end of the first. For `ecx` of 1,
/// `edx` of 6, `r8d` of 100 and `r9` of 10 the binary returns 9, and the text
/// whose second test loaded `[rsp+0x14]` again returned 7.
///
/// # Panics
///
/// When the text disagrees with its binary.
#[test]
fn a_second_branch_on_a_frame_load_reads_what_the_compare_read() {
    let p = program64(&[
        0x48, 0x83, 0xec, 0x28, // ASM: sub rsp,0x28
        0xd1, 0xea, // ASM: shr edx,1
        0x89, 0x54, 0x24, 0x10, // ASM: mov [rsp+0x10],edx
        0x89, 0x54, 0x24, 0x14, // ASM: mov [rsp+0x14],edx
        0x83, 0xe1, 0x01, // ASM: and ecx,1
        0x48, 0x63, 0x44, 0x8c, 0x10, // ASM: movsxd rax,[rsp+rcx*4+0x10]
        0x44, 0x89, 0x44, 0x24, 0x14, // ASM: mov [rsp+0x14],r8d
        0x4c, 0x39, 0xc8, // ASM: cmp rax,r9
        0x74, 0x0a, // ASM: je +0xa
        0x7c, 0x11, // ASM: jl +0x11
        0xc7, 0x44, 0x24, 0x14, 0x07, 0x00, 0x00, 0x00, // ASM: mov dword [rsp+0x14],7
        0x8b, 0x44, 0x24, 0x14, // ASM: mov eax,[rsp+0x14]
        0x48, 0x83, 0xc4, 0x28, // ASM: add rsp,0x28
        0xc3, // ASM: ret
        0xb8, 0x09, 0x00, 0x00, 0x00, // ASM: mov eax,9
        0x48, 0x83, 0xc4, 0x28, // ASM: add rsp,0x28
        0xc3, // ASM: ret
    ]);
    runs_agree(&p, 0x1_4000_1000);
}

/// A 64-bit test two paths share does not read the 32-bit copy both made of
/// the value they test.
///
/// `movsxd rax,ecx; mov r8d,eax; test rax,rax` and the same through `r10` meet
/// at one `js`. `r8` is an alias of both registers but for its upper half: for
/// `ecx` of -1 and `r9` of 1 the binary returns 5, and the text that tested
/// `r8` returned 0xffffffff.
///
/// # Panics
///
/// When the text disagrees with its binary.
#[test]
fn a_shared_test_does_not_read_a_dword_copy_of_its_register() {
    let p = program64(&[
        0x4d, 0x85, 0xc9, // ASM: test r9,r9
        0x74, 0x0b, // ASM: je +0xb
        0x48, 0x63, 0xc1, // ASM: movsxd rax,ecx
        0x41, 0x89, 0xc0, // ASM: mov r8d,eax
        0x48, 0x85, 0xc0, // ASM: test rax,rax
        0xeb, 0x09, // ASM: jmp +9
        0x4c, 0x63, 0xd2, // ASM: movsxd r10,edx
        0x45, 0x89, 0xd0, // ASM: mov r8d,r10d
        0x4d, 0x85, 0xd2, // ASM: test r10,r10
        0x78, 0x04, // ASM: js +4
        0x44, 0x89, 0xc0, // ASM: mov eax,r8d
        0xc3, // ASM: ret
        0xb8, 0x05, 0x00, 0x00, 0x00, // ASM: mov eax,5
        0xc3, // ASM: ret
    ]);
    replayed(&p);
    runs_agree(&p, 0x1_4000_1000);
}

/// A second result a 32-bit write left is handed back with its upper half
/// clear.
///
/// `movsxd rax,ecx; mov edx,eax; ret`, whose caller adds the two: for `ecx` of
/// -1 the binary returns 0xfffffffe, and the text, which set `rdx` to the
/// sign-extended value, returned -2.
///
/// # Panics
///
/// When the caller's text disagrees with its binary.
#[test]
fn a_dword_second_result_is_handed_back_zero_extended() {
    let mut code = vec![
        0xe8, 0x0b, 0x00, 0x00, 0x00, // ASM: call 0x140001010
        0x48, 0x03, 0xc2, // ASM: add rax,rdx
        0xc3, // ASM: ret
    ];
    code.resize(0x10, 0xcc);
    code.extend([
        0x48, 0x63, 0xc1, // ASM: movsxd rax,ecx
        0x89, 0xc2, // ASM: mov edx,eax
        0xc3, // ASM: ret
    ]);
    runs_agree(&program64(&code), 0x1_4000_1000);
}

/// A switch on a register compared at 32 bits reads the name of the
/// register that keeps its low dword.
///
/// `mov [r8],ecx` between the table's load and `jmp r9` writes the load
/// out, so the index is the `eax` the check compared, and `r11d` holds it
/// for the arm two cases share.
///
/// # Panics
///
/// When the text disagrees with its binary, or the switch computes the sum
/// again.
#[test]
fn a_switch_on_a_dword_reads_the_register_that_keeps_it() {
    let code = [
        0x8d, 0x04, 0x11, // ASM: lea eax,[rcx+rdx]
        0x41, 0x89, 0xc3, // ASM: mov r11d,eax
        0x83, 0xf8, 0x02, // ASM: cmp eax,2
        0x77, 0x24, // ASM: ja 0x14000102f
        0x4c, 0x8d, 0x15, 0xee, 0x0f, 0x00, 0x00, // ASM: lea r10,[0x140002000]
        0x4d, 0x63, 0x0c, 0x82, // ASM: movsxd r9,[r10+rax*4]
        0x4d, 0x01, 0xd1, // ASM: add r9,r10
        0x41, 0x89, 0x08, // ASM: mov [r8],ecx
        0x41, 0xff, 0xe1, // ASM: jmp r9
        0x41, 0xbb, 0x05, 0x00, 0x00, 0x00, // ASM: mov r11d,5  (0x14000101f)
        0x44, 0x89, 0xd8, // ASM: mov eax,r11d  (0x140001025)
        0xc3, // ASM: ret
        0xb8, 0x09, 0x00, 0x00, 0x00, // ASM: mov eax,9  (0x140001029)
        0xc3, // ASM: ret
        0x31, 0xc0, // ASM: xor eax,eax  (0x14000102f)
        0xc3, // ASM: ret
    ];
    let arms = [0x1_4000_101f, 0x1_4000_1025, 0x1_4000_1029];
    let p = program64_with_data(&code, &crate::rel32_entries(0x1_4000_2000, &arms));
    replayed(&p);
    let text = runs_agree(&p, 0x1_4000_1000);
    for part in ["uint32_t var1;", "var1 = a1 + a2;", "switch (var1) {"] {
        assert!(text.contains(part), "missing `{part}`\n{text}");
    }
}

/// A frame read through an index that may wrap the address space reads
/// whatever slot it lands on, so the store pending in a slot below the
/// array is written before it.
///
/// `mov [rsp+0x10],rdx; sub rcx,1; mov [rsp],rcx; mov
/// rax,[rsp+rcx*8+0x10]`, the pop of `qsort`'s explicit stack: an index
/// of `2^63 - 2` reads `[rsp]`, the index itself.
#[test]
fn an_index_into_the_frame_that_wraps_reads_the_slot_it_lands_on() {
    let code = [
        0x48, 0x83, 0xec, 0x48, // ASM: sub rsp,0x48
        0x48, 0x89, 0x54, 0x24, 0x10, // ASM: mov [rsp+0x10],rdx
        0x48, 0x83, 0xe9, 0x01, // ASM: sub rcx,1
        0x48, 0x89, 0x0c, 0x24, // ASM: mov [rsp],rcx
        0x48, 0x8b, 0x44, 0xcc, 0x10, // ASM: mov rax,[rsp+rcx*8+0x10]
        0x48, 0x83, 0xc4, 0x48, // ASM: add rsp,0x48
        0xc3, // ASM: ret
    ];
    replayed(&program64(&code));
}

/// A dword stored over a slot whose wider store is still pending keeps
/// the value it read from the slot before that store.
///
/// `mov [rsp+8],rcx; mov ecx,[rsp+8]; mov [rsp+8],rdx; and ecx,0x100;
/// btr edx,8; or ecx,edx; mov [rsp+8],ecx; mov rax,[rsp+8]`, how a
/// feature toggle's flags merge one bit into a configuration word: the
/// write-out of `[rsp+8] = rdx` once came before the merged value that
/// reads the old `[rsp+8]`.
#[test]
fn a_dword_merged_into_a_wider_slot_store_keeps_what_it_read() {
    let code = [
        0x48, 0x89, 0x4c, 0x24, 0x08, // ASM: mov [rsp+8],rcx
        0x8b, 0x4c, 0x24, 0x08, // ASM: mov ecx,[rsp+8]
        0x48, 0x89, 0x54, 0x24, 0x08, // ASM: mov [rsp+8],rdx
        0x81, 0xe1, 0x00, 0x01, 0x00, 0x00, // ASM: and ecx,0x100
        0x0f, 0xba, 0xf2, 0x08, // ASM: btr edx,8
        0x0b, 0xca, // ASM: or ecx,edx
        0x89, 0x4c, 0x24, 0x08, // ASM: mov [rsp+8],ecx
        0x48, 0x8b, 0x44, 0x24, 0x08, // ASM: mov rax,[rsp+8]
        0xc3, // ASM: ret
    ];
    replayed(&program64(&code));
}

/// A frame store through an index read from a slot keeps the index the
/// slot held, though the store writes out a later store to that slot.
///
/// `mov rax,[rsp+0x30]; mov qword [rsp+0x30],0; mov [rsp+rax+0x40],cx`,
/// the terminator a system library writes into a local buffer at the
/// length a call left in a local it then clears.
#[test]
fn a_frame_store_through_an_index_read_from_a_slot_keeps_the_index() {
    let code = [
        0x48, 0x83, 0xec, 0x68, // ASM: sub rsp,0x68
        0x48, 0x8b, 0x44, 0x24, 0x30, // ASM: mov rax,[rsp+0x30]
        0x48, 0xc7, 0x44, 0x24, 0x30, 0x00, 0x00, 0x00, 0x00, // ASM: mov qword [rsp+0x30],0
        0x66, 0x89, 0x4c, 0x04, 0x40, // ASM: mov [rsp+rax+0x40],cx
        0x48, 0x8b, 0x44, 0x24, 0x40, // ASM: mov rax,[rsp+0x40]
        0x48, 0x83, 0xc4, 0x68, // ASM: add rsp,0x68
        0xc3, // ASM: ret
    ];
    replayed(&program64(&code));
}

/// A frame store through an index computed from a register keeps the
/// register's old value, though the store writes out the register's newer
/// one, read from a slot the store may land on.
///
/// `call f; lea r8,[rax+2]; mov rax,[rsp+0x60]; mov byte
/// [rsp+r8+0x86],0x7b`, a formatter writing a `{` into a local buffer: the
/// write-out of `rax = local_60` once came before the store whose index
/// reads the `rax` the call returned.
#[test]
fn a_frame_store_through_an_index_keeps_the_register_it_read() {
    let mut code = vec![
        0x48, 0x81, 0xec, 0x08, 0x01, 0x00, 0x00, // ASM: sub rsp,0x108
        0xe8, 0x34, 0x00, 0x00, 0x00, // ASM: call 0x140001040
        0x4c, 0x8d, 0x40, 0x02, // ASM: lea r8,[rax+2]
        0x48, 0x8b, 0x44, 0x24, 0x60, // ASM: mov rax,[rsp+0x60]
        0x48, 0xc7, 0x84, 0x24, 0x88, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00,
        0x00, // ASM: mov qword [rsp+0x88],1
        0x42, 0xc6, 0x84, 0x04, 0x86, 0x00, 0x00, 0x00,
        0x7b, // ASM: mov byte [rsp+r8+0x86],0x7b
        0x48, 0x03, 0x84, 0x24, 0x88, 0x00, 0x00, 0x00, // ASM: add rax,[rsp+0x88]
        0x48, 0x81, 0xc4, 0x08, 0x01, 0x00, 0x00, // ASM: add rsp,0x108
        0xc3, // ASM: ret
    ];
    code.resize(0x40, 0xcc);
    code.extend([
        0x48, 0x8b, 0x01, // ASM: mov rax,[rcx]
        0xc3, // ASM: ret
    ]);
    replayed(&program64(&code));
}

/// A call into a thunk that jumps through `rax` reads `rax`, so the load
/// into it before an intervening store is kept, not dropped as dead.
///
/// `mov rax,[rcx+0x38]; mov dword [rcx+0x20],0; call T; ret` with `T:
/// jmp rax`, the control-flow-guard dispatch a generic table's delete
/// makes to its free routine: the store once wrote out every value read
/// from memory but forgot `rax`, which no instruction seemed to read, and
/// the call went through a stale `rax`.
#[test]
fn a_call_through_a_dispatch_thunk_keeps_the_register_it_jumps_through() {
    let mut code = vec![
        0x48, 0x8b, 0x41, 0x38, // ASM: mov rax,[rcx+0x38]
        0xc7, 0x41, 0x20, 0x00, 0x00, 0x00, 0x00, // ASM: mov dword [rcx+0x20],0
        0xe8, 0x30, 0x00, 0x00, 0x00, // ASM: call 0x140001040
        0xc3, // ASM: ret
    ];
    code.resize(0x40, 0xcc);
    code.extend([0xff, 0xe0]);
    let text = replayed(&program64(&code));
    assert!(text.contains("(a1 + 0x38)"), "{text}");
}

/// Returns a function that keeps its callee's double in the slot
/// `[rsp+0x28]`, loads it back in a later block and hands the register to
/// `next`, which a branch skips when `[rbx]` is zero.
///
/// The loading block holds an `xorps`, a packed instruction, for which the
/// replay draws the upper half of every vector register.
///
/// # Arguments
///
/// * `load` - The load's `ModRM` byte: `0x44` for `xmm0`, `0x4c` for `xmm1`.
/// * `next` - The last block's code, at most 20 bytes.
fn reloaded_double(load: u8, next: &[u8]) -> Program {
    let skip = |code: &[u8]| u8::try_from(code.len()).unwrap_or(u8::MAX);
    let body = [
        &[
            0x0f, 0x57, 0xd2, // ASM: xorps xmm2,xmm2
            0xf2, 0x0f, 0x10, load, 0x24, 0x28, // ASM: movsd xmm,[rsp+0x28]
            0x83, 0x3b, 0x00, // ASM: cmp dword [rbx],0
            0x74, // ASM: je past next
        ][..],
        &[skip(next)],
        next,
    ]
    .concat();
    let mut code = vec![
        0x53, // ASM: push rbx
        0x48, 0x83, 0xec, 0x30, // ASM: sub rsp,0x30
        0x48, 0x89, 0xcb, // ASM: mov rbx,rcx
        0xe8, 0x33, 0x00, 0x00, 0x00, // ASM: call 0x140001040
        0xf2, 0x0f, 0x11, 0x44, 0x24, 0x28, // ASM: movsd [rsp+0x28],xmm0
        0x48, 0x85, 0xdb, // ASM: test rbx,rbx
        0x74, // ASM: je past the body
    ];
    code.push(skip(&body));
    code.extend(&body);
    code.extend([
        0x48, 0x83, 0xc4, 0x30, // ASM: add rsp,0x30
        0x5b, // ASM: pop rbx
        0xc3, // ASM: ret
    ]);
    code.resize(0x40, 0xcc);
    code.extend([0xf2, 0x48, 0x0f, 0x2a, 0xc1, 0xc3]); // ASM: cvtsi2sd xmm0,rcx; ret
    program64(&code)
}

/// A `double` has no upper half in C, so where nothing reads the register
/// whole, a load that clears that half agrees though the text names the
/// register the slot was filled from.
///
/// Debug builds of two functions of borer's own reload a callee's double
/// before a compare, one into the register it came in and one into another.
#[test]
fn a_reloaded_double_nothing_reads_whole_agrees() {
    for (load, stored) in [(0x44, 0x03), (0x4c, 0x0b)] {
        let p = reloaded_double(load, &[0xf2, 0x0f, 0x11, stored]); // ASM: movsd [rbx],xmm
        let a = Analysis::compute(&p);
        replays_clean(&p, &a, &[0x1_4000_1000]);
        let text = decompile_raw(&p, &a, &Overlay::default(), 0x1_4000_1000).unwrap_or_default();
        assert!(text.contains(" = xmm0;"), "{text}");
        assert!(!text.contains("= local_10"), "{text}");
    }
}

/// Requires the replay of a program's first function to report a wrong value.
///
/// # Arguments
///
/// * `p` - The program.
/// * `place` - How the wrong value's place starts.
fn reported(p: &Program, place: &str) {
    let r = replay(p, &Analysis::compute(p), &[0x1_4000_1000], 1);
    assert!(
        r.wrong().iter().any(|d| d.place.starts_with(place)),
        "{}",
        replay_tsv(&r)
    );
}

/// Where the next block stores the whole register, the upper half the load
/// cleared and the text did not is a wrong value, and it is reported.
#[test]
fn a_reloaded_double_a_later_block_stores_whole_is_reported() {
    for (load, stored, place) in [(0x44, 0x03, "xmm0+8 at"), (0x4c, 0x0b, "xmm1+8 at")] {
        let p = reloaded_double(load, &[0x0f, 0x11, stored]); // ASM: movups [rbx],xmm
        reported(&p, place);
    }
}

/// A 128-bit value the text shifts in C reads bits the machine's 64-bit
/// shift does not, so the upper half a `movq` through a slot cleared is
/// still claimed where the machine reads 64 bits alone.
#[test]
fn a_whole_sum_kept_past_a_qword_reload_is_reported() {
    let p = program64(&[
        0x48, 0x83, 0xec, 0x38, // ASM: sub rsp,0x38
        0xf3, 0x0f, 0x6f, 0x01, // ASM: movdqu xmm0,[rcx]
        0x66, 0x0f, 0xfe, 0xc0, // ASM: paddd xmm0,xmm0
        0x66, 0x0f, 0xd6, 0x44, 0x24, 0x28, // ASM: movq [rsp+0x28],xmm0
        0xf3, 0x0f, 0x7e, 0x4c, 0x24, 0x28, // ASM: movq xmm1,[rsp+0x28]
        0x48, 0x85, 0xd2, // ASM: test rdx,rdx
        0x74, 0x0c, // ASM: je 0x140001029
        0x66, 0x48, 0x0f, 0x7e, 0xc8, // ASM: movq rax,xmm1
        0x48, 0xc1, 0xe8, 0x20, // ASM: shr rax,0x20
        0x48, 0x89, 0x02, // ASM: mov [rdx],rax
        0x48, 0x83, 0xc4, 0x38, // ASM: add rsp,0x38
        0xc3, // ASM: ret
    ]);
    reported(&p, "xmm1+8 at");
}
