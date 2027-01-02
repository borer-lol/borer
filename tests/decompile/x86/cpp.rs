//! C++ method calls from Clang for `i686-pc-windows-msvc` at `-O2`.
//! Each wrapper takes a `Meter &` first and returns its last parameter,
//! a `volatile int tag` read from the stack after the call.

use super::*;
use borer_engine::emulate::{Emulator, Stop};

/// Checks the stack after the method returns and decompiles the wrapper.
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
    code.extend([
        0xff,
        0x15,
        0x00,
        0x20,
        0x40,
        0x00, // ASM: call dword [0x402000]
        0x8b,
        0x44,
        0x24,
        4 * tag, // ASM: mov eax,[esp+4*tag]
        0xc3,    // ASM: ret
    ]);
    let mut p = image(&code);
    p.symbols.push(Symbol {
        name: format!("meter.dll!{method}"),
        addr: 0x402000,
        kind: SymbolKind::Import,
    });
    let text = decompiled(&p, 0x401000);
    assert!(text.contains(&format!("return a{tag};")), "{text}");
    let mut emu = Emulator::new(&p, 16).expect("x86 emulates");
    emu.install_imports();
    emu.set_arg(usize::from(tag - 1), 93);
    assert_eq!(emu.run(0x401000).stop, Stop::Returned, "{method}");
    assert_eq!(emu.register("rax"), Some(93), "{method}");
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
