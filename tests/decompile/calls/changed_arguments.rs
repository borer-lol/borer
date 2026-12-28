//! Stack arguments read again after the call that took them: the word is the
//! callee's own, and holds what the callee left in it.

use borer_engine::program::Arch;

use crate::decompiled::{program64, runs_agree};
use crate::raw;

/// Returns a 64-bit caller that passes 1 as its fifth argument for an odd
/// `ecx` and returns that word after the call, before its callee.
///
/// # Arguments
///
/// * `callee` - The callee's code, at `0x140001040`.
fn returns_its_fifth_argument(callee: &[u8]) -> Vec<u8> {
    let mut code = vec![
        0x48, 0x83, 0xec, 0x38, // ASM: sub rsp,0x38
        0xf6, 0xc1, 0x01, // ASM: test cl,1
        0x74, 0x16, // ASM: jz 0x14000101f
        0xc7, 0x44, 0x24, 0x20, 0x01, 0x00, 0x00, 0x00, // ASM: mov dword [rsp+0x20],1
        0xe8, 0x2a, 0x00, 0x00, 0x00, // ASM: call 0x140001040
        0x8b, 0x44, 0x24, 0x20, // ASM: mov eax,[rsp+0x20]
        0x48, 0x83, 0xc4, 0x38, // ASM: add rsp,0x38
        0xc3, // ASM: ret
        0x31, 0xc0, // ASM: xor eax,eax
        0x48, 0x83, 0xc4, 0x38, // ASM: add rsp,0x38
        0xc3, // ASM: ret
    ];
    code.resize(0x40, 0xcc);
    code.extend_from_slice(callee);
    code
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
