//! The dynamic tables of an ELF whose address no segment of the file maps, kept
//! from the parser.
//!
//! goblin reads such a table from file offset 0, so the ELF header came back as
//! names, symbols and relocations, and the symbol numbers of those relocations
//! sized the symbol table. Each table's stated size is zero for the length of the
//! parse, and the symbol table, whose size nothing states, is emptied after it.

use goblin::container::Ctx;
use goblin::elf::dynamic::{DT_PLTRELSZ, DT_RELASZ, DT_RELSZ, DT_STRSZ, DT_SYMTAB};
use goblin::elf::{Dynamic, Elf, Header, ProgramHeader};

use super::caught;
use super::pe::{Loosened, Patch};
use crate::num::saturating_usize;

/// Reads an ELF's header and its program headers.
///
/// # Arguments
///
/// * `bytes` - The whole file.
///
/// # Returns
///
/// Them and the class and byte order they are in, or `None` when one does not
/// read.
pub(super) fn segments(bytes: &[u8]) -> Option<(Header, Ctx, Vec<ProgramHeader>)> {
    let header = Elf::parse_header(bytes).ok()?;
    let ctx = Ctx::new(header.container().ok()?, header.endianness().ok()?);
    let at = saturating_usize(header.e_phoff);
    let segments = ProgramHeader::parse(bytes, at, usize::from(header.e_phnum), ctx).ok()?;
    Some((header, ctx, segments))
}

/// A dynamic table whose address the file maps nowhere.
struct Unmapped {
    /// What the table holds.
    name: &'static str,
    /// The file offsets of the four-byte parts of its stated size, none for the
    /// symbol table, which states no size.
    size: Vec<usize>,
}

/// Finds the dynamic tables whose address no segment maps, or that state a size and
/// no address.
///
/// # Arguments
///
/// * `bytes` - The whole file.
///
/// # Returns
///
/// The tables, or `None` when the file has no dynamic section that reads.
fn unmapped(bytes: &[u8]) -> Option<Vec<Unmapped>> {
    let (_, ctx, segments) = segments(bytes)?;
    let dynamic = Dynamic::parse(bytes, &segments, ctx).ok()??;
    let table = segments
        .iter()
        .find(|s| s.p_type == goblin::elf::program_header::PT_DYNAMIC)?;
    let word = if ctx.is_big() { 8 } else { 4 };
    let last = |tag: u64| dynamic.dyns.iter().rposition(|d| d.d_tag == tag);
    let info = &dynamic.info;
    let mut found = Vec::new();
    for (name, at, tag) in [
        ("string table", info.strtab, DT_STRSZ),
        ("table of relocations with addends", info.rela, DT_RELASZ),
        ("table of relocations without addends", info.rel, DT_RELSZ),
        ("table of PLT relocations", info.jmprel, DT_PLTRELSZ),
    ] {
        let Some(row) = last(tag).filter(|_| at == 0) else {
            continue;
        };
        if dynamic.dyns.get(row).is_none_or(|d| d.d_val == 0) {
            continue;
        }
        let value = saturating_usize(table.p_offset).checked_add(row * 2 * word + word)?;
        let size = (value..value.checked_add(word)?).step_by(4).collect();
        found.push(Unmapped { name, size });
    }
    if info.symtab == 0 && last(DT_SYMTAB).is_some() {
        let name = "symbol table";
        let size = Vec::new();
        found.push(Unmapped { name, size });
    }
    Some(found)
}

/// Zeroes the size of each dynamic table the file maps nowhere, for the length of a
/// parse.
///
/// # Arguments
///
/// * `bytes` - The whole file, patched in place.
///
/// # Returns
///
/// What was changed, and a note for each such table.
pub(super) fn loosen_elf(bytes: &mut [u8]) -> (Loosened, Vec<String>) {
    let found = caught(|| unmapped(bytes)).ok().flatten();
    let mut patches = Vec::new();
    let mut notes = Vec::new();
    for table in found.unwrap_or_default() {
        for at in table.size {
            if let Some(part) = bytes.get_mut(at..).and_then(|b| b.first_chunk_mut::<4>()) {
                patches.push(Patch { at, saved: *part });
                *part = [0; 4];
            }
        }
        notes.push(format!(
            "the dynamic section's {} lies at no address the file maps: it is not read",
            table.name
        ));
    }
    (Loosened::patched(patches), notes)
}

/// Empties an ELF's dynamic symbol table when the file maps it nowhere.
///
/// # Arguments
///
/// * `elf` - The parsed file.
pub(super) fn drop_unmapped_symbols(elf: &mut Elf<'_>) {
    let mapped = |d: &Dynamic| d.info.symtab != 0;
    if !elf.dynamic.as_ref().is_some_and(mapped) {
        elf.dynsyms = goblin::elf::Symtab::default();
    }
}
