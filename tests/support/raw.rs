//! A raw two-section image at a PE's base, for tests that hand-assemble
//! one function: `.text` at 0x401000, entered there, and a read-only
//! `.rdata` at 0x402000, each a page.

use borer_engine::program::{Arch, Program, Section};

/// Builds a raw image with `code` in `.text` at 0x401000, entered there,
/// and `data` in a read-only `.rdata` at 0x402000.
///
/// The base keeps small constants out of the mapped range, as a PE's does.
///
/// # Arguments
///
/// * `arch` - The instruction set `code` is written in.
/// * `code` - The bytes of `.text`, at most a page.
/// * `data` - The bytes of `.rdata`, at most a page.
///
/// # Panics
///
/// When `code` or `data` exceeds a page.
pub(crate) fn image(arch: Arch, code: &[u8], data: &[u8]) -> Program {
    let mut bytes = vec![0u8; 0x2000];
    bytes[..code.len()].copy_from_slice(code);
    bytes[0x1000..0x1000 + data.len()].copy_from_slice(data);
    Program::raw(
        bytes,
        arch,
        0x400000,
        Some(0x401000),
        vec![
            Section::mapped(".text", 0x401000, 0, 0x1000, false, true),
            Section::mapped(".rdata", 0x402000, 0x1000, 0x1000, false, false),
        ],
    )
}

/// Builds a raw program from `bytes`, mapped by no section.
///
/// # Arguments
///
/// * `bytes` - The file.
pub(crate) fn unmapped(bytes: &[u8]) -> Program {
    Program::raw(bytes.to_vec(), Arch::Unknown, 0, None, Vec::new())
}

/// Builds a raw x86-64 program with `.text` at 0x1000 and `.data` at 0x2000.
///
/// `.data` has a 0x100-byte zero-filled tail beyond its file bytes.
///
/// # Arguments
///
/// * `text` - Bytes of `.text`.
/// * `data` - File-backed bytes of `.data`.
pub(crate) fn two_section_program(text: Vec<u8>, data: Vec<u8>) -> Program {
    let text_len = text.len() as u64;
    let data_len = data.len() as u64;
    let mut bytes = text;
    bytes.extend(data);
    Program::raw(
        bytes,
        Arch::X86_64,
        0,
        Some(0x1000),
        vec![
            Section::mapped(".text", 0x1000, 0, text_len, false, true),
            Section {
                vsize: data_len + 0x100,
                ..Section::mapped(".data", 0x2000, text_len, data_len, true, false)
            },
        ],
    )
}
