//! Calls of 32-bit `__fastcall` imports, which take their first two parameters
//! in `ecx` and `edx`.

use borer_engine::program::{BinaryFormat, Symbol, SymbolKind};

use crate::decompiled::decompiled;
use crate::x86_image::image;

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
        let mut p = image(&code);
        p.format = BinaryFormat::Pe;
        p.symbols = vec![Symbol {
            name: import.to_owned(),
            addr: 0x40_2000,
            kind: SymbolKind::Import,
        }];
        let text = decompiled(&p, 0x40_1000);
        let passed = |l: &str| l.contains(call) && l.contains("a1, 1)");
        assert!(text.lines().any(passed), "{text}");
        assert!(text.contains("return a2;"), "{text}");
    }
}

/// A function that jumps on to such an import hands its registers over.
#[test]
fn a_jump_to_a_fastcall_import_hands_its_registers_on() {
    let mut p = image(&[
        0x42, // ASM: inc edx
        0xff, 0x25, 0x00, 0x20, 0x40, 0x00, // ASM: jmp [0x402000]
    ]);
    p.symbols = vec![Symbol {
        name: "Foo.dll!?baz@@YIXHH@Z".to_owned(),
        addr: 0x40_2000,
        kind: SymbolKind::Import,
    }];
    let text = decompiled(&p, 0x40_1000);
    assert!(text.contains("baz(a1, a2 + 1)"), "{text}");
}
