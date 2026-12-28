//! The callers a cross-reference listing names.

#![expect(
    clippy::missing_panics_doc,
    clippy::expect_used,
    reason = "assertions are the point of a test"
)]

use borer_engine::analysis::render::{XrefView, xref_rows_of_import};
use borer_engine::analysis::{Analysis, Overlay, RefKind};
use borer_engine::program::{Arch, Symbol, SymbolKind};

use crate::raw::image;

/// An import's listing names every function that runs a call of it, though
/// two functions jump into the one place that holds the call.
#[test]
fn an_import_called_from_shared_code_lists_each_function() {
    let code = [
        0xe8, 0x06, 0, 0, 0, // ASM: call 0x40100b
        0xe8, 0x08, 0, 0, 0,    // ASM: call 0x401012
        0xc3, // ASM: ret
        0x31, 0xc0, // ASM: 0x40100b: xor eax, eax
        0xe9, 0x08, 0, 0, 0, // ASM: jmp 0x40101a
        0xff, 0xc1, // ASM: 0x401012: inc ecx
        0xe9, 0x01, 0, 0, 0,    // ASM: jmp 0x40101a
        0xcc, // ASM: int3
        0xff, 0x15, 0xe0, 0x0f, 0, 0,    // ASM: 0x40101a: call [0x402000]
        0xc3, // ASM: ret
    ];
    let mut p = image(Arch::X86_64, &code, &[]);
    p.symbols.push(Symbol {
        name: "puts".to_owned(),
        addr: 0x402000,
        kind: SymbolKind::Import,
    });
    let a = Analysis::compute(&p);
    let page = XrefView::Page {
        offset: 0,
        limit: 60,
    };
    let listed =
        xref_rows_of_import(&p, &a, &Overlay::default(), 0x402000, page).expect("an import");
    let mut callers: Vec<_> = listed
        .rows
        .into_iter()
        .map(|r| (r.entry, r.sites))
        .collect();
    callers.sort_unstable();
    let call = vec![(0x40101a, RefKind::Call)];
    assert_eq!(
        callers,
        [(Some(0x40100b), call.clone()), (Some(0x401012), call)]
    );
    assert_eq!(listed.sites, 2);
}
