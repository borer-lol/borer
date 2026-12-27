//! Raw 32-bit images of hand-assembled functions.

use super::raw;
use borer_engine::program::{Arch, Program, Symbol, SymbolKind};

/// Builds a raw 32-bit image with `code` in `.text` at 0x401000, entered
/// there, and `data` in a read-only `.rdata` at 0x402000.
///
/// # Arguments
///
/// * `code` - The bytes of `.text`.
/// * `data` - The bytes of `.rdata`.
pub(crate) fn image_with_data(code: &[u8], data: &[u8]) -> Program {
    raw::image(Arch::X86, code, data)
}

/// Builds a raw 32-bit image with `code` at 0x401000 and no data.
///
/// # Arguments
///
/// * `code` - The bytes of `.text`.
pub(crate) fn image(code: &[u8]) -> Program {
    image_with_data(code, &[])
}

/// Builds an image whose 0x401000 calls 0x401010, which calls the import
/// `GetTickCount` through its slot at 0x402000, with no thunk.
pub(crate) fn import_call_image() -> Program {
    let mut code = vec![0xcc; 0x17];
    code[..6].copy_from_slice(&[0xe8, 0x0b, 0x00, 0x00, 0x00, 0xc3]);
    code[0x10..0x17].copy_from_slice(&[0xff, 0x15, 0x00, 0x20, 0x40, 0x00, 0xc3]);
    let mut p = image_with_data(&code, &[0u8; 4]);
    p.symbols = vec![Symbol {
        name: "KERNEL32.dll!GetTickCount".to_owned(),
        addr: 0x402000,
        kind: SymbolKind::Import,
    }];
    p
}
