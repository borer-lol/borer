//! C++ method calls from Clang for `i686-pc-windows-msvc` at `-O2`.
//! Each wrapper returns its last parameter,
//! a `volatile int tag` read from the stack after the call.

use super::*;
use borer_engine::emulate::{Emulator, Stop};

/// Builds the call to an ordinary `__thiscall` method returning `void`.
///
/// # Arguments
///
/// * `method` - The imported method's decorated name.
/// * `pushes` - Instructions passing the value before the trailing 7.
/// * `tag` - The wrapper parameter to read back, numbered from one.
fn meter_call(method: &str, pushes: &[u8], tag: u8) -> String {
    let mut code = vec![
        0x8b, 0x4c, 0x24, 0x04, // ASM: mov ecx,[esp+4]
        0x6a, 0x07, // ASM: push 7
    ];
    code.extend_from_slice(pushes);
    let offset = 4 * tag;
    code.extend([
        0xff, 0x15, 0x00, 0x20, 0x40, 0x00, // ASM: call dword [0x402000]
        0x8b, 0x44, 0x24, offset, // ASM: mov eax,[esp+offset]
        0xc3,   // ASM: ret
    ]);
    check_wrapper(&code, method, tag)
}

/// Checks that both the decompiled text and the emulator read back the tag.
///
/// # Arguments
///
/// * `code` - The wrapper calling the import at `0x402000`.
/// * `method` - The imported method's decorated name.
/// * `tag` - The wrapper parameter to read back, numbered from one.
fn check_wrapper(code: &[u8], method: &str, tag: u8) -> String {
    let mut p = image(code);
    p.symbols.push(Symbol {
        name: format!("meter.dll!{method}"),
        addr: 0x402000,
        kind: SymbolKind::Import,
    });
    let text = decompiled(&p, 0x401000);
    assert!(text.contains(&format!("return a{tag};")), "{text}");
    let returned = Emulator::new(&p, 16).map(|mut emu| {
        emu.install_imports();
        if tag > 1 {
            emu.set_arg(0, 0x402010);
        }
        if tag == 3 {
            emu.set_arg(1, 0x402018);
        }
        emu.set_arg(usize::from(tag - 1), 93);
        (emu.run(0x401000).stop, emu.register("rax"))
    });
    assert_eq!(returned, Some((Stop::Returned, Some(93))), "{method}");
    text
}

/// Both signed and unsigned overloads of `m.record(0x200000001LL, 7)`
/// pass the receiver in `ecx`, then two words for the value and one for 7.
#[test]
fn wide_integers_keep_the_following_argument() {
    for method in ["?record@Meter@@QAEX_JH@Z", "?record@Meter@@QAEX_KH@Z"] {
        let pushes = [
            0x6a, 0x02, // ASM: push 2
            0x6a, 0x01, // ASM: push 1
        ];
        let text = meter_call(method, &pushes, 2);
        assert!(text.contains("Meter::record(a1, 1, 2, 7)"), "{text}");
    }
}

/// A `const long long &` passes just the address in `m.borrow(value, 7)`.
#[test]
fn a_reference_to_a_wide_integer_takes_one_word() {
    let pushes = [
        0xff, 0x74, 0x24, 0x0c, // ASM: push dword [esp+12]
    ];
    let text = meter_call("?borrow@Meter@@QAEXAB_JH@Z", &pushes, 3);
    assert!(text.contains("Meter::borrow(a1, a2, 7)"), "{text}");
}

/// `m.record(2.0, 7)` pushes one more word than `m.record(2.0f, 7)`.
#[test]
fn a_double_takes_two_words_and_a_float_one() {
    let pushes = [
        0x68, 0, 0, 0, 0x40, // ASM: push 0x40000000
        0x6a, 0x00, // ASM: push 0
    ];
    let double = meter_call("?record@Meter@@QAEXNH@Z", &pushes, 2);
    assert!(
        double.contains("Meter::record(a1, 0, 0x40000000, 7)"),
        "{double}"
    );
    let single = meter_call("?record@Meter@@QAEXMH@Z", &pushes[..5], 2);
    assert!(
        single.contains("Meter::record(a1, 0x40000000, 7)"),
        "{single}"
    );
}

/// Returning `struct Totals { int lo, mid, hi; }` by value adds a pointer
/// to the caller's storage before the two words for the value and the 7.
#[test]
fn a_member_pops_the_result_pointer_and_the_wide_value() {
    let code = [
        0x83, 0xec, 0x0c, // ASM: sub esp,12
        0x8b, 0x4c, 0x24, 0x10, // ASM: mov ecx,[esp+16]
        0x89, 0xe0, // ASM: mov eax,esp
        0x6a, 0x07, // ASM: push 7
        0x6a, 0x02, // ASM: push 2
        0x6a, 0x01, // ASM: push 1
        0x50, // ASM: push eax
        0xff, 0x15, 0x00, 0x20, 0x40, 0x00, // ASM: call dword [0x402000]
        0x8b, 0x44, 0x24, 0x14, // ASM: mov eax,[esp+20]
        0x83, 0xc4, 0x0c, // ASM: add esp,12
        0xc3, // ASM: ret
    ];
    let text = check_wrapper(&code, "?make@Meter@@QAE?AUTotals@@_JH@Z", 2);
    assert!(text.contains("Meter::make(a1, &local_"), "{text}");
    assert!(text.contains(", 1, 2, 7)"), "{text}");
}

/// An explicit `__stdcall` member receives `this` on the stack too.
#[test]
fn a_stdcall_member_pops_the_receiver_and_the_wide_value() {
    let code = [
        0x6a, 0x07, // ASM: push 7
        0x6a, 0x02, // ASM: push 2
        0x6a, 0x01, // ASM: push 1
        0xff, 0x74, 0x24, 0x10, // ASM: push dword [esp+16]
        0xff, 0x15, 0x00, 0x20, 0x40, 0x00, // ASM: call dword [0x402000]
        0x8b, 0x44, 0x24, 0x08, // ASM: mov eax,[esp+8]
        0xc3, // ASM: ret
    ];
    let text = check_wrapper(&code, "?record@Meter@@QAGX_JH@Z", 2);
    assert!(text.contains("Meter::record(a1, 1, 2, 7)"), "{text}");
}

/// A free or static `__stdcall` function returning `struct Small { int val; }`
/// uses `eax`. The caller pushes just the wide argument and the trailing 7.
#[test]
fn a_small_free_or_static_result_takes_no_stack_word() {
    let code = [
        0x6a, 0x07, // ASM: push 7
        0x6a, 0x02, // ASM: push 2
        0x6a, 0x01, // ASM: push 1
        0xff, 0x15, 0x00, 0x20, 0x40, 0x00, // ASM: call dword [0x402000]
        0x8b, 0x44, 0x24, 0x04, // ASM: mov eax,[esp+4]
        0xc3, // ASM: ret
    ];
    for symbol in [
        "?get_small@@YG?AUSmall@@_JH@Z",
        "?get_small@Meter@@SG?AUSmall@@_JH@Z",
    ] {
        let text = check_wrapper(&code, symbol, 1);
        assert!(text.contains("get_small(1, 2, 7)"), "{text}");
    }
}

/// The caller can restore a saved register after releasing the return buffer.
#[test]
fn a_saved_register_is_separate_from_a_free_result_pointer() {
    let code = [
        0x53, // ASM: push ebx
        0x83, 0xec, 0x0c, // ASM: sub esp,12
        0x54, // ASM: push esp
        0xff, 0x15, 0x00, 0x20, 0x40, 0x00, // ASM: call dword [0x402000]
        0x8b, 0x44, 0x24, 0x14, // ASM: mov eax,[esp+20]
        0x83, 0xc4, 0x0c, // ASM: add esp,12
        0x5b, 0xc3, // ASM: pop ebx; ret
    ];
    let text = check_wrapper(&code, "?make@@YG?AUTotals@@XZ", 1);
    assert!(text.contains("make(&local_"), "{text}");
}

/// A twelve-byte `Totals` needs a buffer even for a free function. The
/// caller releases twelve bytes, leaving the callee to pop the address.
#[test]
fn a_free_function_pops_the_large_result_pointer_when_the_stack_shows_it() {
    let prefix = [
        0x83, 0xec, 0x0c, // ASM: sub esp,12
        0x54, // ASM: push esp
        0xff, 0x15, 0x00, 0x20, 0x40, 0x00, // ASM: call dword [0x402000]
        0x8b, 0x44, 0x24, 0x10, // ASM: mov eax,[esp+16]
    ];
    for suffix in [
        &[0x83, 0xc4, 0x0c, 0xc3][..],   // ASM: add esp,12; ret
        &[0x8d, 0x64, 0x24, 0x0c, 0xc3], // ASM: lea esp,[esp+12]; ret
    ] {
        let code = [prefix.as_slice(), suffix].concat();
        let text = check_wrapper(&code, "?make@@YG?AUTotals@@XZ", 1);
        assert!(text.contains("make(&local_"), "{text}");
    }
}
