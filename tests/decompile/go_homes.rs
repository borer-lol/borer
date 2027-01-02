//! Go register saves and incoming stack arguments on amd64.

use crate::decompiled::decompiled;
use crate::go_stack::amd64;

/// A framed leaf saves its register arguments in the caller's frame.
/// Both its signature and its call take exactly those two registers.
#[test]
fn go_register_homes_add_no_parameters_to_a_leaf_or_its_call() {
    let text = [
        0xb8, 3, 0, 0, 0, // ASM: mov eax,3
        0xbb, 5, 0, 0, 0, // ASM: mov ebx,5
        0xe8, 1, 0, 0, 0,    // ASM: call 0x1010
        0xc3, // ASM: ret
        0x55, // ASM: push rbp
        0x48, 0x89, 0xe5, // ASM: mov rbp,rsp
        0x48, 0x83, 0xec, 8, // ASM: sub rsp,8
        0x48, 0x89, 0x44, 0x24, 24, // ASM: mov [rsp+24],rax
        0x48, 0x89, 0x5c, 0x24, 32, // ASM: mov [rsp+32],rbx
        0x48, 0x01, 0xd8, // ASM: add rax,rbx
        0x48, 0x83, 0xc4, 8, // ASM: add rsp,8
        0x5d, 0xc3, // ASM: pop rbp; ret
    ];
    let p = amd64(&text, &[(0, "main.main"), (0x10, "main.Sum")]);
    let leaf = decompiled(&p, 0x1010);
    assert!(
        leaf.contains("main_Sum(uint64_t a1, uint64_t a2)"),
        "{leaf}"
    );
    assert!(
        leaf.contains("a1 + a2") || leaf.contains("a2 + a1"),
        "{leaf}"
    );
    let caller = decompiled(&p, 0x1000);
    assert!(caller.contains("main_Sum(3, 5)"), "{caller}");
}

/// A later block can reload a register saved on every path from entry.
#[test]
fn go_home_reloaded_after_a_branch_stays_one_argument() {
    let text = [
        0x48, 0x89, 0x44, 0x24, 8, // ASM: mov [rsp+8],rax
        0x48, 0x85, 0xc0, // ASM: test rax,rax
        0x74, 5, // ASM: jz done
        0x48, 0x8b, 0x44, 0x24, 8,    // ASM: mov rax,[rsp+8]
        0xc3, // ASM: done: ret
    ];
    let leaf = decompiled(&amd64(&text, &[(0, "main.keep")]), 0x1000);
    assert!(leaf.contains("main_keep(uint64_t a1)"), "{leaf}");
}

/// A prior read, a gap before the saves, a partial overwrite or explicit
/// stack cleanup leaves the stack argument in the signature.
#[test]
fn go_homes_require_full_entry_writes_of_every_candidate_word() {
    let cases: &[(&str, &[u8])] = &[
        (
            "a10",
            &[
                0x48, 0x8b, 0x4c, 0x24, 8, // ASM: mov rcx,[rsp+8]
                0x48, 0x89, 0x44, 0x24, 8, // ASM: mov [rsp+8],rax
                0x48, 0x89, 0xc8, 0xc3, // ASM: mov rax,rcx; ret
            ],
        ),
        (
            "a10",
            &[
                0x48, 0x89, 0x44, 0x24, 16, // ASM: mov [rsp+16],rax
                0x48, 0x8b, 0x44, 0x24, 8,    // ASM: mov rax,[rsp+8]
                0xc3, // ASM: ret
            ],
        ),
        (
            "a11",
            &[
                0x48, 0x89, 0x44, 0x24, 8, // ASM: mov [rsp+8],rax
                0x48, 0x8b, 0x44, 0x24, 16,   // ASM: mov rax,[rsp+16]
                0xc3, // ASM: ret
            ],
        ),
        (
            "a10",
            &[
                0x88, 0x44, 0x24, 8, // ASM: mov [rsp+8],al
                0x48, 0x8b, 0x44, 0x24, 8,    // ASM: mov rax,[rsp+8]
                0xc3, // ASM: ret
            ],
        ),
        (
            "a10",
            &[
                0x48, 0x89, 0x44, 0x24, 8, // ASM: mov [rsp+8],rax
                0xc2, 8, 0, // ASM: ret 8
            ],
        ),
    ];
    for &(last, text) in cases {
        let leaf = decompiled(&amd64(text, &[(0, "main.take")]), 0x1000);
        assert!(
            leaf.lines()
                .any(|l| l.starts_with("// signature:") && l.contains(last)),
            "{leaf}"
        );
    }
}
