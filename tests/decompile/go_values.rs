//! Go 1.27.4 linux/amd64 leaves from `go tool compile -S`, with answers from the source.

use crate::go_stack::amd64;
use borer_engine::analysis::{Analysis, Overlay, render::run_tsv};

/// Requires the machine to return the source answer and the printed C to agree.
///
/// # Arguments
///
/// * `name` - The Go symbol.
/// * `code` - The leaf's instructions.
/// * `cases` - Pairs of argument words in Go register order and expected results.
#[expect(
    clippy::expect_used,
    reason = "a rejected input is a signature failure"
)]
fn answers(name: &str, code: &[u8], cases: &[(&str, &str)]) {
    let p = amd64(code, &[(0, name)]);
    let a = Analysis::compute(&p);
    let o = Overlay::default();
    for (input, want) in cases {
        let out = run_tsv(&p, &a, &o, &format!("0x1000/{input}")).expect("Go arguments fit");
        assert!(
            out.contains(&format!("\t{want}\treturned\t")) && out.contains("\tagrees\n"),
            "{name}({input}) should return {want}\n{out}"
        );
    }
}

/// Checks `if uint(i) < uint(len(s)) { return int(s[i]) }` with a fallback of -1.
#[test]
fn go_string_index_checks_both_bounds_and_reads_unsigned_bytes() {
    let code = [
        0x48, 0x89, 0x44, 0x24, 8, // ASM: mov [rsp+8],rax
        0x48, 0x39, 0xcb, // ASM: cmp rbx,rcx
        0x76, 5, // ASM: jbe fallback
        0x0f, 0xb6, 4, 8, 0xc3, // ASM: movzx eax,byte [rax+rcx]; ret
        0x48, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff, 0xc3, // ASM: fallback: mov rax,-1; ret
    ];
    answers(
        "sample.Pick",
        &code,
        &[
            ("0,0,0", "-1"),
            ("hex:00fe,2,-1", "-1"),
            ("hex:00fe,2,0", "0"),
            ("hex:00fe,2,1", "0xfe"),
            ("hex:00fe,2,2", "-1"),
        ],
    );
}

/// Checks `cap(b) - len(b)` on a nil, full and partially filled slice.
#[test]
fn go_slice_capacity_follows_length() {
    let code = [
        0x48, 0x89, 0x44, 0x24, 8, // ASM: mov [rsp+8],rax
        0x48, 0x29, 0xd9, // ASM: sub rcx,rbx
        0x48, 0x89, 0xc8, 0xc3, // ASM: mov rax,rcx; ret
    ];
    answers(
        "sample.Spare",
        &code,
        &[("0,0,0", "0"), ("out:8,8,8", "0"), ("out:8,3,8", "5")],
    );
}

/// Checks `int64(x) + int64(y)` for `x int8` and `y uint16` with unrelated upper bits.
#[test]
fn go_mixed_width_sum_extends_each_argument_separately() {
    let code = [
        0x48, 0x0f, 0xbe, 0xc8, // ASM: movsx rcx,al
        0x0f, 0xb7, 0xd3, // ASM: movzx edx,bx
        0x48, 0x8d, 4, 0x11, 0xc3, // ASM: lea rax,[rcx+rdx]; ret
    ];
    answers(
        "sample.Pair",
        &code,
        &[
            ("0xff,0", "-1"),
            ("0x180,0x1ffff", "0xff7f"),
            ("127,1", "0x80"),
        ],
    );
}

/// Checks `x < y` on signed 16-bit integers, returning a Go bool in `al`.
#[test]
fn go_signed_comparison_returns_only_the_result_byte() {
    let code = [
        0x66, 0x39, 0xc3, // ASM: cmp bx,ax
        0x0f, 0x9f, 0xc0, 0xc3, // ASM: setg al; ret
    ];
    answers(
        "sample.Less",
        &code,
        &[
            ("0x8000,0x7fff", "1"),
            ("0x7fff,0x8000", "0"),
            ("0xffff,-1", "0"),
        ],
    );
}

/// Checks `a > 3 && b < 23 || a+b == 6`. The two arms share a return.
/// The false result for (256, 256) must not retain bit 8 of the input.
#[test]
fn go_short_circuit_boolean_returns_the_same_lane_on_both_paths() {
    let mut code = [
        0x48, 0x83, 0xf8, 3, 0x7e, 13, // ASM: cmp rax,3; jle sum
        0x48, 0x83, 0xfb, 23, 0x7d, 7, // ASM: cmp rbx,23; jge sum
        0xb8, 1, 0, 0, 0, 0xeb, 11, // ASM: mov eax,1; jmp done
        0x48, 0x8d, 0x0c, 0x18, // ASM: sum: lea rcx,[rax+rbx]
        0x48, 0x83, 0xf9, 6, // ASM: cmp rcx,6
        0x0f, 0x94, 0xc0, 0xc3, // ASM: sete al; done: ret
    ];
    let show =
        |bytes: &[u8]| crate::decompiled::decompiled(&amd64(bytes, &[(0, "sample.Guard")]), 0x1000);
    let text = show(&code);
    assert!(text.contains("uint8_t sample_Guard("), "{text}");
    answers(
        "sample.Guard",
        &code,
        &[
            ("256,256", "0"),
            ("-1,7", "1"),
            ("256,1", "1"),
            ("3,4", "0"),
            ("4,23", "0"),
            ("4,22", "1"),
        ],
    );
    code[13..15].copy_from_slice(&[0, 1]);
    let text = show(&code);
    assert!(text.contains("uint32_t sample_Guard("), "{text}");
    answers("sample.Guard", &code, &[("4,1", "0x100")]);
    code[13..15].copy_from_slice(&[1, 0]);
    code[19..30].copy_from_slice(&[
        0xb8, 0, 1, 0, 0, // ASM: sum: mov eax,256
        0x48, 0x85, 0xdb, // ASM: test rbx,rbx
        0x0f, 0x94, 0xc0, // ASM: sete al
    ]);
    let text = show(&code);
    assert!(text.contains("uint32_t sample_Guard("), "{text}");
    answers("sample.Guard", &code, &[("0,0", "0x101"), ("0,1", "0x100")]);
}
