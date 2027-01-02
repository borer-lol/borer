//! Go amd64 stack growth checks for frames large enough to wrap.

use crate::{decompiled, elfgen};
use borer_engine::program::Program;

/// Loads register ABI code at 0x1000 with a stripped Go function table.
///
/// # Arguments
///
/// * `text` - The instructions.
/// * `funcs` - Offsets and names relative to the first instruction.
#[expect(clippy::expect_used, reason = "a malformed fixture is a test failure")]
pub(super) fn amd64(text: &[u8], funcs: &[(u32, &str)]) -> Program {
    use elfgen::{A, AX, EM_X86_64, ET_EXEC, PROGBITS, Sec};
    let table = elfgen::pclntab(funcs, u32::try_from(text.len()).expect("tiny fixture"));
    let bytes = elfgen::build(
        ET_EXEC,
        EM_X86_64,
        0x1000,
        &[
            Sec::new(".text", PROGBITS, AX, 0x1000, text.to_vec()),
            Sec::new(".gopclntab", PROGBITS, A, 0x2000, table),
        ],
    );
    Program::from_bytes("frame.elf".into(), bytes).expect("loads")
}

/// Both checks go to the same call. The retry reloads the original argument.
const FRAME: &[u8] = &[
    0x49, 0x89, 0xe4, // ASM: mov r12,rsp
    0x49, 0x81, 0xec, 0xf0, 0x19, 0, 0, // ASM: sub r12,0x19f0
    0x72, 0x0b, // ASM: jb slow
    0x4d, 0x3b, 0x66, 0x10, // ASM: cmp r12,[r14+16]
    0x76, 0x05, // ASM: jbe slow
    0x48, 0x8d, 0x40, 0x07, 0xc3, // ASM: lea rax,[rax+7]; ret
    0x48, 0x89, 0x44, 0x24, 0x08, // ASM: slow: mov [rsp+8],rax
    0xe8, 0x07, 0, 0, 0, // ASM: call runtime.morestack_noctxt
    0x48, 0x8b, 0x44, 0x24, 0x08, // ASM: mov rax,[rsp+8]
    0xeb, 0xd8, // ASM: jmp entry
    0xc3, // ASM: runtime.morestack_noctxt: ret
];

/// Decompiles a guard with the given slow path.
///
/// # Arguments
///
/// * `bytes` - The fixture with one optional mutation.
/// * `helper` - The function called before the jump back to entry.
fn show(bytes: &[u8], helper: &str) -> String {
    decompiled(&amd64(bytes, &[(0, "main.large"), (40, helper)]), 0x1000)
}

/// Preserves the real result and removes both incoming retry edges.
#[test]
fn a_large_go_frame_checks_for_underflow_before_the_guard() {
    let code = show(FRAME, "runtime.morestack_noctxt");
    assert!(code.contains("go stack check folded:"), "{code}");
    assert!(code.contains("+ 7") && code.contains("return "), "{code}");
    assert!(
        !code.contains("while (") && !code.contains("runtime_morestack"),
        "{code}"
    );
}

/// A lookalike guard must keep the original conditional paths.
#[test]
fn a_large_go_frame_needs_the_entire_retry() {
    for (index, replacement) in [
        (2, 0xdc),
        (10, 0x74),
        (15, 0x18),
        (16, 0x77),
        (37, 16),
        (39, 0xe4),
    ] {
        let mut bytes = FRAME.to_vec();
        bytes[index] = replacement;
        let code = show(&bytes, "runtime.morestack_noctxt");
        assert!(
            !code.is_empty() && !code.contains("go stack check folded:"),
            "{index}: {code}"
        );
    }
    let code = show(FRAME, "runtime.morestack_example");
    assert!(code.contains("runtime_morestack_example"), "{code}");
}
