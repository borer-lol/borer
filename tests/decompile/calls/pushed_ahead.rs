//! Arguments pushed ahead of a call that does not take them, for a later call
//! that does.

use borer_engine::program::{Program, Symbol, SymbolKind};

use crate::decompiled::decompiled;
use crate::x86_image::image;

/// `int __stdcall bar(int, int)`.
const BAR: &str = "?bar@@YGHHH@Z";

/// Returns an image of `entry` at 0x401000, `body` at 0x401040 and a function
/// that returns 5 at 0x401060, with an import through the slot at 0x402000.
///
/// # Arguments
///
/// * `import` - The import's name, without its library's.
/// * `entry` - The caller's code, at most 0x40 bytes.
/// * `body` - The code of the function it calls, at most 0x20 bytes.
fn calls(import: &str, entry: &[u8], body: &[u8]) -> Program {
    let mut code = entry.to_vec();
    code.resize(0x40, 0xcc);
    code.extend_from_slice(body);
    code.resize(0x60, 0xcc);
    code.extend_from_slice(&[
        0xb8, 0x05, 0x00, 0x00, 0x00, // ASM: mov eax,5
        0xc3, // ASM: ret
    ]);
    let mut p = image(&code);
    p.symbols = vec![Symbol {
        name: format!("Foo.dll!{import}"),
        addr: 0x40_2000,
        kind: SymbolKind::Import,
    }];
    p
}

/// A function that pushes `ecx`, then calls another for the argument above it.
const PUSHES_AHEAD: [u8; 14] = [
    0x51, // ASM: push ecx
    0xe8, 0x1a, 0x00, 0x00, 0x00, // ASM: call 0x401060
    0x50, // ASM: push eax
    0xff, 0x15, 0x00, 0x20, 0x40, 0x00, // ASM: call [0x402000]
    0xc3, // ASM: ret
];

/// The register is the function's parameter, and its caller passes it.
#[test]
fn a_register_pushed_ahead_of_another_call_is_a_parameter() {
    let p = calls(
        BAR,
        &[
            0xb9, 0x44, 0x33, 0x22, 0x11, // ASM: mov ecx,0x11223344
            0xe8, 0x36, 0x00, 0x00, 0x00, // ASM: call 0x401040
            0xc3, // ASM: ret
        ],
        &PUSHES_AHEAD,
    );
    let text = decompiled(&p, 0x40_1040);
    assert!(text.contains("(void *this)"), "{text}");
    let passed = |l: &str| l.contains("bar(") && l.contains("this)");
    assert!(text.lines().any(passed), "{text}");
    let text = decompiled(&p, 0x40_1000);
    assert!(text.contains("sub_401040(0x11223344)"), "{text}");
}

/// A wrapper that calls such a function straight on takes the register too.
#[test]
fn a_wrapper_hands_on_a_register_pushed_ahead() {
    let p = calls(
        BAR,
        &[
            0xe8, 0x3b, 0x00, 0x00, 0x00, // ASM: call 0x401040
            0xc3, // ASM: ret
        ],
        &PUSHES_AHEAD,
    );
    let text = decompiled(&p, 0x40_1000);
    assert!(text.contains("(void *this)"), "{text}");
    assert!(text.contains("sub_401040(this)"), "{text}");
}

/// A push that only makes room for a value stored over it reads nothing.
#[test]
fn a_pushed_word_stored_over_is_no_parameter() {
    let p = calls(
        BAR,
        &[
            0x51, // ASM: push ecx
            0xe8, 0x5a, 0x00, 0x00, 0x00, // ASM: call 0x401060
            0x89, 0x04, 0x24, // ASM: mov [esp],eax
            0x6a, 0x01, // ASM: push 1
            0xff, 0x15, 0x00, 0x20, 0x40, 0x00, // ASM: call [0x402000]
            0xc3, // ASM: ret
        ],
        &[],
    );
    let text = decompiled(&p, 0x40_1000);
    assert!(!text.contains("this"), "{text}");
}

/// Checks that the function at 0x401000 takes no parameter.
///
/// # Arguments
///
/// * `import` - The import's name ([`calls`]).
/// * `entry` - The function's code.
/// * `body` - The code of the function at 0x401040.
///
/// # Panics
///
/// When its text lists one.
fn takes_nothing(import: &str, entry: &[u8], body: &[u8]) {
    let text = decompiled(&calls(import, entry, body), 0x40_1000);
    assert!(text.contains("sub_401000()"), "{import}: {text}");
}

/// An import that takes its parameter in `ecx` takes no word of the stack.
#[test]
fn a_fastcall_import_takes_no_pushed_word() {
    let entry = [
        0x51, // ASM: push ecx
        0xe8, 0x5a, 0x00, 0x00, 0x00, // ASM: call 0x401060
        0x8b, 0xc8, // ASM: mov ecx,eax
        0xff, 0x15, 0x00, 0x20, 0x40, 0x00, // ASM: call [0x402000]
        0xc3, // ASM: ret
    ];
    takes_nothing("?baz@@YIHH@Z", &entry, &[]);
}

/// How many words a class takes by value, and whether one comes back through a
/// pointer, is not known, so neither proves that the pushed word is taken.
#[test]
fn an_import_with_a_class_by_value_proves_no_pushed_word() {
    let entry = [
        0x51, // ASM: push ecx
        0xe8, 0x5a, 0x00, 0x00, 0x00, // ASM: call 0x401060
        0x50, // ASM: push eax
        0xff, 0x15, 0x00, 0x20, 0x40, 0x00, // ASM: call [0x402000]
        0xc3, // ASM: ret
    ];
    takes_nothing("?bar@@YGHHUtag@@@Z", &entry, &[]);
    takes_nothing("?get@@YG?AUP@@H@Z", &entry, &[]);
}

/// A word an earlier call was passed is that callee's to change, so the import
/// that takes it later proves nothing about the register.
#[test]
fn a_word_an_earlier_call_takes_is_not_handed_on() {
    let entry = [
        0x51, // ASM: push ecx
        0xe8, 0x5a, 0x00, 0x00, 0x00, // ASM: call 0x401060
        0xe8, 0x35, 0x00, 0x00, 0x00, // ASM: call 0x401040
        0x50, // ASM: push eax
        0xff, 0x15, 0x00, 0x20, 0x40, 0x00, // ASM: call [0x402000]
        0xc3, // ASM: ret
    ];
    let body = [
        0x8b, 0x44, 0x24, 0x04, // ASM: mov eax,[esp+4]
        0xc3, // ASM: ret
    ];
    takes_nothing(BAR, &entry, &body);
}

/// A word an earlier call pops unread is gone when the import is called.
#[test]
fn a_word_an_earlier_call_pops_is_not_handed_on() {
    let entry = [
        0x6a, 0x01, // ASM: push 1
        0x51, // ASM: push ecx
        0xe8, 0x58, 0x00, 0x00, 0x00, // ASM: call 0x401060
        0xe8, 0x33, 0x00, 0x00, 0x00, // ASM: call 0x401040
        0x50, // ASM: push eax
        0xff, 0x15, 0x00, 0x20, 0x40, 0x00, // ASM: call [0x402000]
        0xc3, // ASM: ret
    ];
    let body = [
        0xb8, 0x05, 0x00, 0x00, 0x00, // ASM: mov eax,5
        0xc2, 0x04, 0x00, // ASM: ret 4
    ];
    takes_nothing(BAR, &entry, &body);
}

/// An import that takes one word leaves the one below it.
#[test]
fn a_word_below_what_the_import_takes_is_no_parameter() {
    let entry = [
        0x51, // ASM: push ecx
        0xe8, 0x5a, 0x00, 0x00, 0x00, // ASM: call 0x401060
        0x50, // ASM: push eax
        0xff, 0x15, 0x00, 0x20, 0x40, 0x00, // ASM: call [0x402000]
        0x59, // ASM: pop ecx
        0xc3, // ASM: ret
    ];
    takes_nothing("?one@@YGHH@Z", &entry, &[]);
}

/// A branch between the push and the import ends the search.
#[test]
fn a_word_pushed_ahead_of_a_branch_is_not_followed() {
    let entry = [
        0x51, // ASM: push ecx
        0xe8, 0x5a, 0x00, 0x00, 0x00, // ASM: call 0x401060
        0x85, 0xc0, // ASM: test eax,eax
        0x74, 0x08, // ASM: jz 0x401012
        0x50, // ASM: push eax
        0xff, 0x15, 0x00, 0x20, 0x40, 0x00, // ASM: call [0x402000]
        0xc3, // ASM: ret
        0x59, // ASM: pop ecx
        0xc3, // ASM: ret
    ];
    takes_nothing(BAR, &entry, &[]);
}
