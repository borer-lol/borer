//! Raw RISC-V images of hand-encoded routines.

use borer_engine::program::{Arch, Program, Section};

/// Where a routine is placed and run.
pub(crate) const AT: u64 = 0x1_0000;

/// Lays out encodings one after the other: a 16-bit one takes two bytes,
/// a 32-bit one four.
///
/// # Arguments
///
/// * `parts` - Each encoding and its length in bytes.
pub(crate) fn assemble(parts: &[(u32, usize)]) -> Vec<u8> {
    parts
        .iter()
        .flat_map(|&(w, n)| w.to_le_bytes().into_iter().take(n))
        .collect()
}

/// A raw RISC-V image of `code` at [`AT`], one page of executable and
/// writable memory.
///
/// # Arguments
///
/// * `code` - The bytes.
/// * `arch` - [`Arch::RiscV64`] or [`Arch::RiscV32`].
pub(crate) fn image(code: &[u8], arch: Arch) -> Program {
    let mut bytes = code.to_vec();
    bytes.resize(0x1000, 0);
    let text = Section::mapped(".text", AT, 0, 0x1000, true, true);
    Program::raw(bytes, arch, 0, Some(AT), vec![text])
}
