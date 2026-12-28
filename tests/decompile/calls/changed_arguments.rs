//! Stack arguments read again after the call that took them: the word is the
//! callee's own, and holds what the callee left in it.

use borer_engine::num::{from_usize, lo8};
use borer_engine::program::{Arch, Program};

use crate::decompiled::{program64, runs_agree};
use crate::raw;

/// Returns a 64-bit caller that for an odd `ecx` runs `stores`, calls its
/// callee and runs `reads`, and returns 0 for an even one, before that callee.
///
/// # Arguments
///
/// * `stores` - What it stores for the call, which follows at
///   `0x140001009` and their length.
/// * `reads` - What it reads into `eax` after the call.
/// * `callee` - The callee's code, at `0x140001040`.
fn calls_when_odd(stores: &[u8], reads: &[u8], callee: &[u8]) -> Vec<u8> {
    const RETURN: [u8; 5] = [
        0x48, 0x83, 0xc4, 0x38, // ASM: add rsp,0x38
        0xc3, // ASM: ret
    ];
    let mut code = vec![
        0x48, 0x83, 0xec, 0x38, // ASM: sub rsp,0x38
        0xf6, 0xc1, 0x01, // ASM: test cl,1
        0x74, 0x00, // ASM: jz past the first ret
    ];
    code.extend_from_slice(stores);
    code.extend([0xe8, lo8(from_usize(0x40 - code.len() - 5)), 0, 0, 0]); // ASM: call 0x140001040
    code.extend_from_slice(reads);
    code.extend(RETURN);
    code[8] = lo8(from_usize(code.len() - 9));
    code.extend([0x31, 0xc0]); // ASM: xor eax,eax
    code.extend(RETURN);
    code.resize(0x40, 0xcc);
    code.extend_from_slice(callee);
    code
}

/// Returns a 64-bit caller that passes 1 as its fifth argument for an odd
/// `ecx` and returns that word after the call, before its callee.
///
/// # Arguments
///
/// * `callee` - The callee's code, at `0x140001040`.
fn returns_its_fifth_argument(callee: &[u8]) -> Vec<u8> {
    calls_when_odd(
        &[
            0xc7, 0x44, 0x24, 0x20, 0x01, 0x00, 0x00, 0x00, // ASM: mov dword [rsp+0x20],1
        ],
        &[
            0x8b, 0x44, 0x24, 0x20, // ASM: mov eax,[rsp+0x20]
        ],
        callee,
    )
}

/// Returns a 32-bit caller that pushes 1 for an odd argument and pops that
/// word into `eax` after the call, before its callee.
///
/// # Arguments
///
/// * `callee` - The callee's code, at `0x401020`.
fn pops_its_argument(callee: &[u8]) -> Vec<u8> {
    let mut code = vec![
        0xf6, 0x44, 0x24, 0x04, 0x01, // ASM: test byte [esp+4],1
        0x74, 0x09, // ASM: jz 0x401010
        0x6a, 0x01, // ASM: push 1
        0xe8, 0x12, 0x00, 0x00, 0x00, // ASM: call 0x401020
        0x58, // ASM: pop eax
        0xc3, // ASM: ret
        0x31, 0xc0, // ASM: xor eax,eax
        0xc3, // ASM: ret
    ];
    code.resize(0x20, 0xcc);
    code.extend_from_slice(callee);
    code
}

/// A callee that adds to its fifth argument changes the caller's word, so the
/// caller does not return the 1 it stored.
#[test]
fn a_fifth_argument_its_callee_changes_is_not_read_as_stored() {
    let code = returns_its_fifth_argument(&[
        0x01, 0x4c, 0x24, 0x28, // ASM: add [rsp+0x28],ecx
        0xc3, // ASM: ret
    ]);
    let text = runs_agree(&program64(&code), 0x1_4000_1000);
    assert!(text.contains("arg_after_call(0x140001011, 0)"), "{text}");
}

/// A callee that changes its second stack word alone leaves the first one
/// known.
#[test]
fn only_the_stack_word_its_callee_changes_is_not_read_as_stored() {
    let code = calls_when_odd(
        &[
            0xc7, 0x44, 0x24, 0x20, 0x01, 0x00, 0x00, 0x00, // ASM: mov dword [rsp+0x20],1
            0xc7, 0x44, 0x24, 0x28, 0x02, 0x00, 0x00, 0x00, // ASM: mov dword [rsp+0x28],2
        ],
        &[
            0x8b, 0x44, 0x24, 0x28, // ASM: mov eax,[rsp+0x28]
            0x03, 0x44, 0x24, 0x20, // ASM: add eax,[rsp+0x20]
        ],
        &[
            0x01, 0x4c, 0x24, 0x30, // ASM: add [rsp+0x30],ecx
            0xc3, // ASM: ret
        ],
    );
    let text = runs_agree(&program64(&code), 0x1_4000_1000);
    assert!(text.contains("arg_after_call(0x140001019, 1)"), "{text}");
    assert!(!text.contains("arg_after_call(0x140001019, 0)"), "{text}");
}

/// A store in the upper half of a word reads that half back, not the lower.
#[test]
fn the_upper_half_of_a_changed_argument_is_read_as_that_half() {
    let code = calls_when_odd(
        &[
            0xc7, 0x44, 0x24, 0x20, 0x02, 0x00, 0x00, 0x00, // ASM: mov dword [rsp+0x20],2
            0xc7, 0x44, 0x24, 0x24, 0x01, 0x00, 0x00, 0x00, // ASM: mov dword [rsp+0x24],1
        ],
        &[
            0x8b, 0x44, 0x24, 0x24, // ASM: mov eax,[rsp+0x24]
        ],
        &[
            0x48, 0x8b, 0x44, 0x24, 0x28, // ASM: mov rax,[rsp+0x28]
            0x01, 0x4c, 0x24, 0x2c, // ASM: add [rsp+0x2c],ecx
            0xc3, // ASM: ret
        ],
    );
    let text = runs_agree(&program64(&code), 0x1_4000_1000);
    assert!(
        text.contains("arg_after_call(0x140001019, 0) >> 32"),
        "{text}"
    );
}

/// The same for a pushed word on a 32-bit target.
#[test]
fn a_pushed_argument_its_callee_changes_is_not_read_as_stored() {
    let code = pops_its_argument(&[
        0xff, 0x44, 0x24, 0x04, // ASM: inc dword [esp+4]
        0xc3, // ASM: ret
    ]);
    let text = runs_agree(&raw::image(Arch::X86, &code, &[]), 0x40_1000);
    assert!(text.contains("arg_after_call(0x401009, 0)"), "{text}");
}

/// A frame pointer reaches the argument as the stack pointer does.
#[test]
fn an_argument_changed_through_a_frame_pointer_is_not_read_as_stored() {
    let code = pops_its_argument(&[
        0x55, // ASM: push ebp
        0x8b, 0xec, // ASM: mov ebp,esp
        0xff, 0x45, 0x08, // ASM: inc dword [ebp+8]
        0x5d, // ASM: pop ebp
        0xc3, // ASM: ret
    ]);
    let text = runs_agree(&raw::image(Arch::X86, &code, &[]), 0x40_1000);
    assert!(text.contains("arg_after_call(0x401009, 0)"), "{text}");
}

/// Returns the 64-bit program of `returns_its_fifth_argument`, its callee and
/// the function that jumps on to, at `0x140001050`, declared apart.
///
/// # Arguments
///
/// * `callee` - The callee's code, at most sixteen bytes.
/// * `target` - The code it jumps on to.
fn hands_its_arguments_on(callee: &[u8], target: &[u8]) -> Program {
    let mut both = callee.to_vec();
    both.resize(0x10, 0xcc);
    both.extend_from_slice(target);
    let mut p = program64(&returns_its_fifth_argument(&both));
    p.function_ranges = [
        (0x1000, 0x26),
        (0x1040, callee.len()),
        (0x1050, target.len()),
    ]
    .map(|(at, len)| (0x1_4000_0000 + at, 0x1_4000_0000 + at + from_usize(len)))
    .into();
    p
}

/// A callee that jumps on hands its stack words over with it, so the word
/// changes in the function it reaches, past work of its own or none.
#[test]
fn an_argument_changed_past_a_tail_jump_is_not_read_as_stored() {
    let adds = [
        0x01, 0x4c, 0x24, 0x28, // ASM: add [rsp+0x28],ecx
        0xc3, // ASM: ret
    ];
    let works = [
        0xff, 0xc1, // ASM: inc ecx
        0xe9, 0x09, 0x00, 0x00, 0x00, // ASM: jmp 0x140001050
    ];
    let link = [
        0xe9, 0x0b, 0x00, 0x00, 0x00, // ASM: jmp 0x140001050
    ];
    for callee in [&works[..], &link[..]] {
        let text = runs_agree(&hands_its_arguments_on(callee, &adds), 0x1_4000_1000);
        assert!(text.contains("arg_after_call(0x140001011, 0)"), "{text}");
    }
}

/// Two functions that jump to each other end the search for what changes the
/// word, which the second of them clears.
#[test]
fn an_argument_changed_in_a_cycle_of_tail_jumps_is_not_read_as_stored() {
    let p = hands_its_arguments_on(
        &[
            0x8b, 0x44, 0x24, 0x28, // ASM: mov eax,[rsp+0x28]
            0xe9, 0x07, 0x00, 0x00, 0x00, // ASM: jmp 0x140001050
        ],
        &[
            0x83, 0x64, 0x24, 0x28, 0x00, // ASM: and dword [rsp+0x28],0
            0x85, 0xc0, // ASM: test eax,eax
            0x74, 0x05, // ASM: jz 0x14000105e
            0xe9, 0xe2, 0xff, 0xff, 0xff, // ASM: jmp 0x140001040
            0xc3, // ASM: ret
        ],
    );
    let text = runs_agree(&p, 0x1_4000_1000);
    assert!(text.contains("arg_after_call(0x140001011, 0)"), "{text}");
}

/// A jump with a register still saved puts the target's first stack word one
/// below the caller's, in the home space, so the argument keeps its value.
#[test]
fn an_argument_kept_past_a_jump_from_an_open_frame_keeps_its_value() {
    let p = hands_its_arguments_on(
        &[
            0x53, // ASM: push rbx
            0xe9, 0x0a, 0x00, 0x00, 0x00, // ASM: jmp 0x140001050
        ],
        &[
            0x01, 0x4c, 0x24, 0x28, // ASM: add [rsp+0x28],ecx
            0x5b, // ASM: pop rbx
            0xc3, // ASM: ret
        ],
    );
    let text = runs_agree(&p, 0x1_4000_1000);
    assert!(!text.contains("arg_after_call"), "{text}");
}

/// A callee that only reads its argument leaves the stored value known.
#[test]
fn an_argument_its_callee_only_reads_keeps_its_value() {
    let wide = returns_its_fifth_argument(&[
        0x8b, 0x44, 0x24, 0x28, // ASM: mov eax,[rsp+0x28]
        0xc3, // ASM: ret
    ]);
    let narrow = pops_its_argument(&[
        0x8b, 0x44, 0x24, 0x04, // ASM: mov eax,[esp+4]
        0xc3, // ASM: ret
    ]);
    for text in [
        runs_agree(&program64(&wide), 0x1_4000_1000),
        runs_agree(&raw::image(Arch::X86, &narrow, &[]), 0x40_1000),
    ] {
        assert!(!text.contains("arg_after_call"), "{text}");
    }
}
