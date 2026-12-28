//! The dynamic tables of an ELF whose address no segment of the file maps, kept
//! from the parser.
//!
//! goblin reads such a table from file offset 0, so the ELF header came back as
//! names, symbols and relocations, and the symbol numbers of those relocations
//! sized the symbol table. One in the part of a segment past the bytes the file has
//! came back as whatever follows them. Each table's stated size is zero for the length
//! of the parse, or what the file has of a string table, the tag of a hash table, which counts the symbols, is one goblin
//! passes over, and the symbol table, whose size nothing states, is emptied after it.

use goblin::container::Ctx;
use goblin::elf::dynamic::{
    DT_GNU_HASH, DT_HASH, DT_INIT, DT_JMPREL, DT_PLTRELSZ, DT_REL, DT_RELA, DT_RELASZ, DT_RELSZ,
    DT_STRSZ, DT_STRTAB, DT_SYMTAB, DT_VERDEF, DT_VERNEED, DT_VERSYM,
};
use goblin::elf::program_header::{PT_DYNAMIC, PT_LOAD};
use goblin::elf::{Dynamic, Elf, Header, ProgramHeader};

use super::caught;
use super::file::strtab_entries_max;
use super::pe::{Loosened, Patch};
use crate::num::{from_usize, lo32, saturating_usize};
use crate::reloc::DT_RELR;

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

/// Returns the bytes the file holds from an address to the end of its segment, none
/// when it holds none.
///
/// The segment goblin reads them through is the first that maps the address, and may
/// run on past the bytes the file has.
///
/// # Arguments
///
/// * `bytes` - The whole file.
/// * `segments` - The program headers.
/// * `va` - The address of the first.
fn held<'a>(bytes: &'a [u8], segments: &[ProgramHeader], va: u64) -> &'a [u8] {
    segments
        .iter()
        .filter(|s| s.p_type == PT_LOAD)
        .find_map(|s| {
            let at = va.checked_sub(s.p_vaddr).filter(|&at| at < s.p_memsz)?;
            let start = saturating_usize(s.p_offset.saturating_add(at));
            let end = saturating_usize(s.p_offset.saturating_add(s.p_filesz));
            Some(bytes.get(start..end.min(bytes.len())).unwrap_or(&[]))
        })
        .unwrap_or(&[])
}

/// Returns how many bytes at the start of a string table are strings, when nothing says
/// where it ends and it runs on into something else.
///
/// goblin refuses a table of too many strings that are not UTF-8 and keeps an entry for
/// each, an empty one too, so they end before the first that is not and at the most
/// one parse may hold ([`strtab_entries_max`]).
///
/// # Arguments
///
/// * `table` - The bytes from the table's start.
/// * `most` - Most strings to take.
fn text_len(table: &[u8], most: usize) -> usize {
    table
        .split_inclusive(|&b| b == 0)
        .take(most)
        .take_while(|s| std::str::from_utf8(s).is_ok())
        .map(<[u8]>::len)
        .sum()
}

/// Bytes of a symbol, a GNU hash table's header and a hash table's: the least a table
/// that states no size has.
const LEAST: [usize; 3] = [16, 16, 8];

/// The rows of a dynamic section that state the address of what linkers put behind its
/// string table, which ends where the next of them starts when its own size is too large.
const PLACES: [u64; 11] = [
    DT_SYMTAB,
    DT_RELA,
    DT_REL,
    DT_RELR,
    DT_JMPREL,
    DT_GNU_HASH,
    DT_HASH,
    DT_VERSYM,
    DT_VERDEF,
    DT_VERNEED,
    DT_INIT,
];

/// A dynamic table the file does not hold whole.
struct Unmapped {
    /// What the load says of it.
    note: String,
    /// The file offsets of the four-byte parts of the dynamic section that lead the
    /// parser to it, and what each reads as during the parse. None for the symbol
    /// table, which states no size.
    parts: Vec<(usize, [u8; 4])>,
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
    let parts = |row: usize, field: usize, reads: u64| {
        let at = start.checked_add((row * 2 + field) * word)?;
        let little = ctx.is_little_endian();
        let (low, high) = (lo32(reads), lo32(reads >> 32));
        let order = if little || word == 4 {
            [low, high]
        } else {
            [high, low]
        };
        let shown = order.map(|half| {
            if little {
                half.to_le_bytes()
            } else {
                half.to_be_bytes()
            }
        });
        Some((at..).step_by(4).zip(shown).take(word / 4))
    };
    let last = |tag: u64| dynamic.dyns.iter().rposition(|d| d.d_tag == tag);
    let value = |tag: u64| Some(dynamic.dyns.get(last(tag)?)?.d_val);
    let table = |tag: u64| value(tag).map_or(&[][..], |va| held(bytes, &segments, va));
    let why = |tag: u64| {
        if table(tag).is_empty() {
            "lies at no address the file maps"
        } else {
            "runs past the bytes its segment has in the file"
        }
    };
    let strings = || {
        let there = table(DT_STRTAB);
        let starts = PLACES.iter().filter_map(|&other| value(other));
        let gaps = starts.filter_map(|other| other.checked_sub(value(DT_STRTAB)?));
        let next = gaps.filter(|&gap| gap != 0).min().map(saturating_usize);
        next.filter(|&gap| gap <= there.len())
            .unwrap_or_else(|| text_len(there, strtab_entries_max(bytes.len())))
    };
    let [symbol, gnu, hash] = LEAST;
    let mut found = Vec::new();
    for (name, at, size) in [
        ("string table", DT_STRTAB, DT_STRSZ),
        ("table of relocations with addends", DT_RELA, DT_RELASZ),
        ("table of relocations without addends", DT_REL, DT_RELSZ),
        ("table of PLT relocations", DT_JMPREL, DT_PLTRELSZ),
    ] {
        let Some(stated) = value(size).filter(|&len| len > from_usize(table(at).len())) else {
            continue;
        };
        let read = if at == DT_STRTAB { strings() } else { 0 };
        let what = if read == 0 {
            "it is not read".to_owned()
        } else {
            format!("the first {read} of its {stated} bytes are read")
        };
        let row = last(size)?;
        found.push(Unmapped {
            note: format!("the dynamic section's {name} {}: {what}", why(at)),
            parts: parts(row, 1, from_usize(read))?.collect(),
        });
    }
    if value(DT_SYMTAB).is_some() && table(DT_SYMTAB).len() < symbol {
        let why = why(DT_SYMTAB);
        found.push(Unmapped {
            note: format!("the dynamic section's symbol table {why}: it is not read"),
            parts: Vec::new(),
        });
    }
    let lost = if table(DT_GNU_HASH).len() < gnu && table(DT_HASH).len() < hash {
        ", and an export that no relocation names may be missing"
    } else {
        ""
    };
    for (name, at, len) in [
        ("GNU hash table", DT_GNU_HASH, gnu),
        ("hash table", DT_HASH, hash),
    ] {
        if value(at).is_some() && table(at).len() < len {
            let rows = || (0..).zip(&dynamic.dyns).filter(|(_, d)| d.d_tag == at);
            let mut tags = Vec::with_capacity(rows().count() * (word / 4));
            let hidden = rows().filter_map(|(row, _)| parts(row, 0, u64::MAX));
            tags.extend(hidden.flatten());
            let why = why(at);
            found.push(Unmapped {
                note: format!("the dynamic section's {name} {why}: it is not read{lost}"),
                parts: tags,
            });
        }
    }
    Some(found)
}

/// Keeps what the file does not hold of its dynamic tables from the parser, for the
/// length of a parse.
///
/// The stated size reads as zero, a string table's as what is there, and the tag of one
/// that states no size as unknown.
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
    let mut notes = Vec::with_capacity(found.len());
    for table in found {
        for (at, reads) in table.parts {
            if let Some(part) = bytes.get_mut(at..).and_then(|b| b.first_chunk_mut::<4>()) {
                patches.push(Patch { at, saved: *part });
                *part = reads;
            }
        }
        notes.push(table.note);
    }
    (Loosened::patched(patches), notes)
}

/// Empties an ELF's dynamic symbol table when the file does not hold it.
///
/// # Arguments
///
/// * `elf` - The parsed file.
/// * `bytes` - Its bytes.
pub(super) fn drop_unmapped_symbols(elf: &mut Elf<'_>, bytes: &[u8]) {
    let stated = elf
        .dynamic
        .as_ref()
        .and_then(|d| d.dyns.iter().rfind(|d| d.d_tag == DT_SYMTAB));
    if !stated.is_some_and(|d| held(bytes, &elf.program_headers, d.d_val).len() >= LEAST[0]) {
        elf.dynsyms = goblin::elf::Symtab::default();
    }
}
