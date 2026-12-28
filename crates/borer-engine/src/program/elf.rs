//! The dynamic tables of an ELF whose address no segment of the file maps, kept
//! from the parser.
//!
//! goblin reads such a table from file offset 0, so the ELF header came back as
//! names, symbols and relocations, and the symbol numbers of those relocations
//! sized the symbol table. One in the part of a segment past the bytes the file has
//! came back as whatever follows them. Each table's stated size is zero for the length
//! of the parse, the tag of a hash table, which counts the symbols, is one goblin
//! passes over, and the symbol table, whose size nothing states, is emptied after it.

use goblin::container::Ctx;
use goblin::elf::dynamic::{
    DT_GNU_HASH, DT_HASH, DT_JMPREL, DT_PLTRELSZ, DT_REL, DT_RELA, DT_RELASZ, DT_RELSZ, DT_STRSZ,
    DT_STRTAB, DT_SYMTAB,
};
use goblin::elf::program_header::{PT_DYNAMIC, PT_LOAD};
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

/// Tells whether the file holds the bytes at an address: the segment goblin reads them
/// through is the first that maps it, and may run on past the bytes the file has.
///
/// # Arguments
///
/// * `segments` - The program headers.
/// * `va` - The address of the first.
/// * `len` - How many.
fn held(segments: &[ProgramHeader], va: u64, len: u64) -> bool {
    segments
        .iter()
        .filter(|s| s.p_type == PT_LOAD)
        .find_map(|s| {
            let at = va.checked_sub(s.p_vaddr)?;
            let end = at.checked_add(len);
            (at < s.p_memsz).then_some(end.is_some_and(|end| end <= s.p_filesz))
        })
        .unwrap_or(false)
}

/// Bytes of a symbol, a GNU hash table's header and a hash table's: the least a table
/// that states no size has.
const LEAST: [u64; 3] = [16, 16, 8];

/// A dynamic table the file does not hold whole.
struct Unmapped {
    /// What the table holds.
    name: &'static str,
    /// Whether the file holds its first byte.
    begins: bool,
    /// What an answer lacks for it beside the table itself.
    lost: &'static str,
    /// The file offsets of the four-byte parts of the dynamic section that lead the
    /// parser to it, none for the symbol table, which states no size.
    parts: Vec<usize>,
    /// What each part reads as during the parse.
    during: [u8; 4],
}

/// Finds the dynamic tables the file does not hold whole, or that state a size and no
/// address.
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
    let table = segments.iter().find(|s| s.p_type == PT_DYNAMIC)?;
    let start = saturating_usize(table.p_offset);
    let word = if ctx.is_big() { 8 } else { 4 };
    let parts = |row: usize, field: usize| {
        let at = start.checked_add((row * 2 + field) * word)?;
        Some((at..at.checked_add(word)?).step_by(4))
    };
    let last = |tag: u64| dynamic.dyns.iter().rposition(|d| d.d_tag == tag);
    let value = |tag: u64| Some(dynamic.dyns.get(last(tag)?)?.d_val);
    let whole = |tag: u64, len: u64| value(tag).is_some_and(|va| held(&segments, va, len));
    let [symbol, gnu, hash] = LEAST;
    let mut found = Vec::new();
    for (name, at, size) in [
        ("string table", DT_STRTAB, DT_STRSZ),
        ("table of relocations with addends", DT_RELA, DT_RELASZ),
        ("table of relocations without addends", DT_REL, DT_RELSZ),
        ("table of PLT relocations", DT_JMPREL, DT_PLTRELSZ),
    ] {
        if value(size).is_some_and(|len| len != 0 && !whole(at, len)) {
            found.push(Unmapped {
                name,
                begins: whole(at, 1),
                lost: "",
                parts: last(size).and_then(|row| parts(row, 1))?.collect(),
                during: [0; 4],
            });
        }
    }
    if value(DT_SYMTAB).is_some() && !whole(DT_SYMTAB, symbol) {
        found.push(Unmapped {
            name: "symbol table",
            begins: whole(DT_SYMTAB, 1),
            lost: "",
            parts: Vec::new(),
            during: [0; 4],
        });
    }
    let counted = whole(DT_GNU_HASH, gnu) || whole(DT_HASH, hash);
    for (name, at, len) in [
        ("GNU hash table", DT_GNU_HASH, gnu),
        ("hash table", DT_HASH, hash),
    ] {
        if value(at).is_some() && !whole(at, len) {
            let rows = || (0..).zip(&dynamic.dyns).filter(|(_, d)| d.d_tag == at);
            let mut tags = Vec::with_capacity(rows().count() * (word / 4));
            tags.extend(rows().filter_map(|(row, _)| parts(row, 0)).flatten());
            found.push(Unmapped {
                name,
                begins: whole(at, 1),
                lost: if counted {
                    ""
                } else {
                    ", and an export that no relocation names may be missing"
                },
                parts: tags,
                during: [0xff; 4],
            });
        }
    }
    Some(found)
}

/// Hides each dynamic table the file does not hold from the parser, for the length of
/// a parse: its size reads as zero, or the tag of one that states no size as unknown.
///
/// # Arguments
///
/// * `bytes` - The whole file, patched in place.
///
/// # Returns
///
/// What was changed, and a note for each such table.
pub(super) fn loosen_elf(bytes: &mut [u8]) -> (Loosened, Vec<String>) {
    let found = caught(|| unmapped(bytes))
        .ok()
        .flatten()
        .unwrap_or_default();
    let mut patches = Vec::with_capacity(found.iter().map(|t| t.parts.len()).sum());
    let mut notes = Vec::new();
    for table in found {
        for at in table.parts {
            if let Some(part) = bytes.get_mut(at..).and_then(|b| b.first_chunk_mut::<4>()) {
                patches.push(Patch { at, saved: *part });
                *part = table.during;
            }
        }
        let why = if table.begins {
            "runs past the bytes its segment has in the file"
        } else {
            "lies at no address the file maps"
        };
        notes.push(format!(
            "the dynamic section's {} {why}: it is not read{}",
            table.name, table.lost
        ));
    }
    (Loosened::patched(patches), notes)
}

/// Empties an ELF's dynamic symbol table when the file does not hold it.
///
/// # Arguments
///
/// * `elf` - The parsed file.
pub(super) fn drop_unmapped_symbols(elf: &mut Elf<'_>) {
    let stated = elf
        .dynamic
        .as_ref()
        .and_then(|d| d.dyns.iter().rfind(|d| d.d_tag == DT_SYMTAB));
    if !stated.is_some_and(|d| held(&elf.program_headers, d.d_val, LEAST[0])) {
        elf.dynsyms = goblin::elf::Symtab::default();
    }
}
