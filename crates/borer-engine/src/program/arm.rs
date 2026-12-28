//! Which instruction set ARM32 code is in, read from what the file says:
//! the interworking bit on an entry point or a function's address, and an
//! ELF's mapping symbols.
//!
//! A32 and T32 code mix in one image, and an address names a T32
//! function with its low bit set (an ELF `STT_FUNC` symbol, a Windows
//! export and entry point, a Mach-O symbol the loader marks so). The
//! loader clears that bit, so every address the engine holds is the
//! instruction's own, and records the instruction set instead
//! ([`crate::isa::a32::Modes`]).

use super::{Program, Section, Symbol, SymbolKind, declared_in};
use crate::isa::a32::{Mode, Modes};

/// What [`settle`] reads and clears the interworking bit on.
pub(super) struct Code<'a> {
    /// The entry point.
    pub entry: &'a mut Option<u64>,
    /// The symbols.
    pub symbols: &'a mut [Symbol],
    /// The function extents the file declares.
    pub ranges: &'a mut [(u64, u64)],
    /// The functions `IRELATIVE` relocations call.
    pub resolvers: &'a mut [u64],
    /// The sections, for which addresses hold code.
    pub sections: &'a [Section],
}

/// Words of an M-profile vector table read: the initial stack pointer,
/// the reset handler and the fourteen system exception handlers.
const VECTORS: usize = 16;

/// The bytes of an RP2040 image's second-stage boot loader, which its boot
/// ROM loads from before the vector table.
const BOOT2: u64 = 0x100;

/// Returns the lowest read-only section the file backs, where an image
/// without an operating system has its vectors.
///
/// # Arguments
///
/// * `sections` - The sections.
fn lowest(sections: &[Section]) -> Option<&Section> {
    sections
        .iter()
        .filter(|s| !s.writable && s.file_size >= 8)
        .min_by_key(|s| s.va.0)
}

/// Returns the first `count` words of a section.
///
/// # Arguments
///
/// * `s` - The section.
/// * `bytes` - The file.
/// * `count` - How many words.
///
/// # Returns
///
/// `None` when the file ends before them.
fn opening(s: &Section, bytes: &[u8], count: usize) -> Option<Vec<u32>> {
    let off = usize::try_from(s.file_off.0).ok()?;
    let words = bytes.get(off..off.checked_add(4 * count)?)?;
    (0..count)
        .map(|k| crate::num::u32_le(words, 4 * k))
        .collect()
}

/// Tells whether the image opens with an M-profile vector table, whose
/// processor runs T32 code alone.
///
/// The table fills the first words of the lowest read-only section, or of
/// the one after an RP2040's boot loader ([`BOOT2`]): the initial stack
/// pointer, no code address, then the reset handler and every system
/// exception handler present, each an odd address of code. The eighth word
/// may instead bring the sum of the first eight to zero, as the boot ROM of
/// NXP's processors asks. A Cortex-M image's entry point may be even all the
/// same, and without this its code would be read as A32.
///
/// # Arguments
///
/// * `sections` - The sections.
/// * `bytes` - The file.
pub(crate) fn vector_table(sections: &[Section], bytes: &[u8]) -> bool {
    let executable = |va: u64| {
        sections
            .iter()
            .any(|s| s.executable && va >= s.va.0 && va - s.va.0 < s.vsize)
    };
    let thumb = |v: u32| v & 1 == 1 && executable(u64::from(v) - 1);
    let table = |s: &Section| {
        let words = opening(s, bytes, VECTORS).unwrap_or_default();
        let [stack, reset, handlers @ ..] = words.as_slice() else {
            return false;
        };
        let summed = words.iter().take(8).fold(0, |n: u32, w| n.wrapping_add(*w)) == 0;
        !executable(u64::from(*stack))
            && thumb(*reset)
            && handlers
                .iter()
                .zip(2..)
                .all(|(&v, at)| v == 0 || thumb(v) || (at == 7 && summed))
    };
    lowest(sections).is_some_and(|first| {
        table(first)
            || (first.vsize == BOOT2
                && sections.iter().any(|s| {
                    !s.writable && s.va.0.checked_sub(BOOT2) == Some(first.va.0) && table(s)
                }))
    })
}

/// Tells whether the image opens with the exception vectors of an ARM
/// processor that is not M-profile.
///
/// They fill the first eight words of the lowest read-only section, each an
/// A32 branch or a load of `pc` from near it; the sixth is reserved and may
/// hold anything, such as the checksum an NXP boot ROM asks for.
///
/// # Arguments
///
/// * `sections` - The sections.
/// * `bytes` - The file.
pub(crate) fn exception_vectors(sections: &[Section], bytes: &[u8]) -> bool {
    /// The reserved vector.
    const RESERVED: usize = 5;
    let leaves = |w: u32| {
        let branch = w >> 24 == 0xea;
        let load = w & 0xff7f_f000 == 0xe51f_f000;
        branch || load
    };
    lowest(sections)
        .filter(|s| s.executable)
        .and_then(|s| opening(s, bytes, 8))
        .is_some_and(|words| (0..).zip(words).all(|(k, w)| k == RESERVED || leaves(w)))
}

/// Reads an ELF's mapping symbols: `$a` opens A32 code, `$t` T32 code
/// (each also with a `.n` suffix); `$d` data, which names no instruction
/// set.
///
/// # Arguments
///
/// * `elf` - The parsed file.
///
/// # Returns
///
/// The marks, in file order.
pub(super) fn mapping_symbols(elf: &goblin::elf::Elf<'_>) -> Vec<(u64, Mode)> {
    elf.syms
        .iter()
        .filter(|s| goblin::elf::sym::st_type(s.st_info) == goblin::elf::sym::STT_NOTYPE)
        .filter_map(|s| {
            let name = elf.strtab.get_at(s.st_name)?;
            let base = name.split('.').next().unwrap_or(name);
            let mode = match base {
                "$a" => Mode::Arm,
                "$t" => Mode::Thumb,
                _ => return None,
            };
            Some((s.st_value, mode))
        })
        .collect()
}

/// Clears the interworking bit from the entry point, the code symbols, the
/// functions relocations call and the declared extents, and returns which instruction set each stretch of
/// code is in.
///
/// An odd address in an executable section names T32 code at the address
/// below it; an even one, A32 code, unless the mapping symbols already
/// say. Code no mark covers is in `default`. An image without marks
/// that opens with an M-profile vector table ([`vector_table`]) is T32
/// throughout.
///
/// # Arguments
///
/// * `code` - The addresses to settle.
/// * `mapping` - The marks the file states outright, which win.
/// * `default` - The instruction set of code nothing marks.
/// * `bytes` - The file.
pub(super) fn settle(
    code: &mut Code<'_>,
    mapping: &[(u64, Mode)],
    default: Mode,
    bytes: &[u8],
) -> Modes {
    let index = Program::index_sections(code.sections);
    let executable = |va: u64| declared_in(code.sections, &index, va).is_some_and(|s| s.executable);
    let mut marks = mapping.to_vec();
    marks.push((0, default));
    let settle_one = |va: &mut u64, marks: &mut Vec<(u64, Mode)>| {
        if *va & 1 == 1 && executable(*va - 1) {
            *va -= 1;
            marks.push((*va, Mode::Thumb));
        } else if executable(*va) {
            marks.push((*va, Mode::Arm));
        }
    };
    let mut symbol_marks = Vec::new();
    if let Some(e) = code.entry.as_mut() {
        settle_one(e, &mut symbol_marks);
    }
    for s in code.symbols.iter_mut() {
        if matches!(s.kind, SymbolKind::Export | SymbolKind::Local) {
            settle_one(&mut s.addr, &mut symbol_marks);
        }
    }
    for va in code.resolvers.iter_mut() {
        settle_one(va, &mut symbol_marks);
    }
    for r in code.ranges.iter_mut() {
        if r.0 & 1 == 1 && executable(r.0 - 1) {
            r.0 -= 1;
            r.1 = r.1.saturating_sub(1);
        }
    }
    if mapping.is_empty() && vector_table(code.sections, bytes) {
        return Modes::from_marks(vec![(0, Mode::Thumb)]);
    }
    let stated = marks.len() > 1;
    marks.extend(
        symbol_marks
            .into_iter()
            .filter(|&(_, m)| !stated || m == Mode::Thumb),
    );
    Modes::from_marks(marks)
}

#[cfg(test)]
mod tests {
    use super::{Section, exception_vectors, vector_table};

    /// The vector table of an RP2040 image is in the section after its
    /// boot loader's 256 bytes, and in no section at another distance.
    ///
    /// # Panics
    ///
    /// When the table is not found, or found elsewhere.
    #[test]
    fn a_vector_table_follows_a_boot_loader() {
        let found = |loader: usize| {
            let mut bytes = vec![0u8; loader + 0x80];
            let mut put = |at: usize, v: u32| {
                bytes[at..at + 4].copy_from_slice(&v.to_le_bytes());
            };
            put(0, 0x4b32_b500); // ASM: push {lr}; ldr r3, [pc, #200]
            put(loader, 0x2004_2000);
            put(loader + 4, 0x1000_0141);
            let size = u64::try_from(loader).unwrap_or_default();
            let sections = [
                Section::mapped(".boot2", 0x1000_0000, 0, size, false, true),
                Section::mapped(".text", 0x1000_0000 + size, size, 0x80, false, true),
            ];
            assert!(!exception_vectors(&sections, &bytes));
            vector_table(&sections, &bytes)
        };
        assert!(found(0x100));
        assert!(!found(0x180));
    }
}
