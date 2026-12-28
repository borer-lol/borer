//! Calls of 32-bit `__fastcall` imports, which take their first two parameters
//! in `ecx` and `edx`.

use borer_engine::program::{BinaryFormat, Program, Symbol, SymbolKind};

use crate::decompiled::decompiled;
use crate::x86_image::image;

/// Returns a 32-bit PE of `code` at 0x401000 with an import through the slot at
/// 0x402000.
///
/// # Arguments
///
/// * `import` - The import, as `dll!name`.
/// * `code` - The code.
fn imports(import: &str, code: &[u8]) -> Program {
    let mut p = image(code);
    p.format = BinaryFormat::Pe;
    p.symbols = vec![Symbol {
        name: import.to_owned(),
        addr: 0x40_2000,
        kind: SymbolKind::Import,
    }];
    p
}

/// The call passes both registers and pops nothing, so the word read after it
/// is the function's second argument, whether the SDK or a mangled name
/// declares the import.
#[test]
fn a_fastcall_import_takes_its_parameters_in_registers() {
    let code = [
        0x8b, 0x4c, 0x24, 0x04, // ASM: mov ecx,[esp+4]
        0xba, 0x01, 0x00, 0x00, 0x00, // ASM: mov edx,1
        0xff, 0x15, 0x00, 0x20, 0x40, 0x00, // ASM: call [0x402000]
        0x8b, 0x44, 0x24, 0x08, // ASM: mov eax,[esp+8]
        0xc3, // ASM: ret
    ];
    for (import, call) in [
        (
            "ntoskrnl.exe!ObfDereferenceObjectWithTag",
            "ObfDereferenceObjectWithTag(",
        ),
        ("Foo.dll!?baz@@YIXHH@Z", "baz("),
    ] {
        let text = decompiled(&imports(import, &code), 0x40_1000);
        let passed = |l: &str| l.contains(call) && l.contains("a1, 1)");
        assert!(text.lines().any(passed), "{text}");
        assert!(text.contains("return a2;"), "{text}");
    }
}

/// The queue number of a spin lock is an `enum` of four bytes on a 32-bit
/// target, so it passes in `ecx`.
#[test]
fn a_queued_spin_lock_takes_its_number_in_a_register() {
    let code = [
        0xb9, 0x07, 0x00, 0x00, 0x00, // ASM: mov ecx,7
        0xff, 0x15, 0x00, 0x20, 0x40, 0x00, // ASM: call [0x402000]
        0x8b, 0x44, 0x24, 0x04, // ASM: mov eax,[esp+4]
        0xc3, // ASM: ret
    ];
    let p = imports("ntoskrnl.exe!KeAcquireQueuedSpinLock", &code);
    let text = decompiled(&p, 0x40_1000);
    assert!(text.contains("KeAcquireQueuedSpinLock(7)"), "{text}");
    assert!(text.contains("return a1;"), "{text}");
}

/// A 64-bit parameter takes two stack words, which the callee pops, so the word
/// read after the call is the function's own argument.
#[test]
fn an_eight_byte_parameter_pops_two_words() {
    let wide = [
        0x6a, 0x00, // ASM: push 0
        0x6a, 0x05, // ASM: push 5
        0xb9, 0x01, 0x00, 0x00, 0x00, // ASM: mov ecx,1
        0xff, 0x15, 0x00, 0x20, 0x40, 0x00, // ASM: call [0x402000]
        0x8b, 0x44, 0x24, 0x04, // ASM: mov eax,[esp+4]
        0xc3, // ASM: ret
    ];
    for import in ["Foo.dll!?baz@@YIH_JH@Z", "Foo.dll!?bar@@YGHN@Z"] {
        let text = decompiled(&imports(import, &wide), 0x40_1000);
        assert!(text.contains("return a1;"), "{import}: {text}");
    }
}

/// A `__stdcall` import behind a thunk reads no register, so a wrapper of a
/// call to it hands none on.
#[test]
fn a_stdcall_import_behind_a_thunk_reads_no_register() {
    let mut code = vec![
        0xe8, 0x1b, 0x00, 0x00, 0x00, // ASM: call 0x401020
        0xc3, // ASM: ret
    ];
    code.resize(0x20, 0xcc);
    code.extend([
        0x6a, 0x05, // ASM: push 5
        0xe8, 0x19, 0x00, 0x00, 0x00, // ASM: call 0x401040
        0xc3, // ASM: ret
    ]);
    code.resize(0x40, 0xcc);
    code.extend([
        0xff, 0x25, 0x00, 0x20, 0x40, 0x00, // ASM: jmp [0x402000]
    ]);
    let text = decompiled(&imports("Foo.dll!?one@@YGHH@Z", &code), 0x40_1000);
    assert!(text.contains("sub_401000()"), "{text}");
}

/// A function that jumps on to such an import hands its registers over.
#[test]
fn a_jump_to_a_fastcall_import_hands_its_registers_on() {
    let code = [
        0x42, // ASM: inc edx
        0xff, 0x25, 0x00, 0x20, 0x40, 0x00, // ASM: jmp [0x402000]
    ];
    let text = decompiled(&imports("Foo.dll!?baz@@YIXHH@Z", &code), 0x40_1000);
    assert!(text.contains("baz(a1, a2 + 1)"), "{text}");
}
