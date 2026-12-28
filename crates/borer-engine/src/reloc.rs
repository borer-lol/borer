//! ELF dynamic relocations, applied to the image the way the loader does,
//! and the words any loader's fixups claim, settled into one relocated
//! image.
//!
//! A position-independent ELF states every absolute pointer it holds as a
//! dynamic relocation: the `.rela.dyn`/`.rel.dyn` entries, the packed
//! `DT_RELR` table and the GOT slots `.rela.plt` binds. lld writes a value
//! into its slot only when asked (`--apply-dynamic-relocs`), so in the
//! clang, Android, Chromium and Rust builds it links, vtables, callback
//! arrays and `.data.rel.ro` tables are zeros on disk: a reader of the file
//! sees no pointer there, and the functions reached only through them go
//! missing. [`read_elf`] computes what the loader writes for an image
//! loaded at its link address (base 0 for a PIE, whose addresses are the
//! ones every tool prints) and keeps it beside the file in [`Relocs`]. The
//! file's own bytes never change, since its hash is what identifies it;
//! only the ranges a relocation writes into are copied, with the words in
//! place, and [`crate::program::Program`]'s reads of the image go through
//! them.
//!
//! Applied are `RELATIVE` (`B + A`), the absolute word (`R_X86_64_64`,
//! `R_386_32`, `R_AARCH64_ABS64`: `S + A`) and the GOT binds (`GLOB_DAT`,
//! `JUMP_SLOT`: `S`, or `S + A` on arm64) of x86-64, i386 and arm64. A word
//! bound to a symbol the image imports keeps what the file holds, and its
//! slot is handed back to be named after the import. Every other type
//! (`COPY`, the TLS and `IRELATIVE` types) is left alone. Entries whose slot
//! no file-backed section holds, that land on a word another entry already
//! wrote, or that come past the cap are refused and counted, never
//! applied.
//!
//! A Mach-O's fixups ([`crate::dyld`]) claim words the same way and settle
//! through [`Claims::settle`] into the same [`Relocs`], so every read of either
//! format's image goes through one relocated copy.

use std::fmt::Write as _;

use crate::num::{saturating_usize, word_le};
use crate::program::{Program, Section, SectionRow, section_in};

/// Most entries read from one relocation table, whatever its size claims,
/// and most words one Mach-O's fixups claim.
pub(crate) const ENTRIES_MAX: usize = 1 << 20;

/// `DT_RELRSZ`: the size in bytes of the `DT_RELR` table.
pub(crate) const DT_RELRSZ: u64 = 35;

/// `DT_RELR`: the address of the packed relative relocations.
pub(crate) const DT_RELR: u64 = 36;

/// `DT_RELRENT`: the size of one `DT_RELR` entry.
const DT_RELRENT: u64 = 37;

/// What a relocation type writes into its slot.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Kind {
    /// `B + A`: an address in the image itself.
    Relative,
    /// `S + A`: a symbol's address plus an addend.
    Absolute,
    /// `S` (`S + A` on arm64): a GOT slot bound to a symbol.
    Bind,
}

/// Reads what a relocation type of a machine writes.
///
/// # Arguments
///
/// * `machine` - The ELF `e_machine`.
/// * `r_type` - The relocation type.
///
/// # Returns
///
/// The kind, or `None` for a type this does not apply.
fn kind(machine: u16, r_type: u32) -> Option<Kind> {
    /// `EM_386`.
    const EM_386: u16 = 3;
    /// `EM_X86_64`.
    const EM_X86_64: u16 = 62;
    /// `EM_AARCH64`.
    const EM_AARCH64: u16 = 183;
    match (machine, r_type) {
        (EM_X86_64 | EM_386, 8) | (EM_AARCH64, 1027) => Some(Kind::Relative),
        (EM_X86_64 | EM_386, 1) | (EM_AARCH64, 257) => Some(Kind::Absolute),
        (EM_X86_64 | EM_386, 6 | 7) | (EM_AARCH64, 1025 | 1026) => Some(Kind::Bind),
        _ => None,
    }
}

/// The table a loader's fixups came from, which names them in the summary.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(crate) enum Table {
    /// An ELF's dynamic relocations.
    #[default]
    Elf,
    /// A Mach-O's chained fixups, in the pointer format named.
    Chained(&'static str),
    /// A Mach-O's `LC_DYLD_INFO` rebase and bind opcodes.
    Opcodes,
}

/// A symbol a Mach-O's binds name.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Import {
    /// Its name as the table spells it, cut to its head
    /// ([`crate::text::head`]) with the C underscore kept, made safe for a
    /// line once its program is adopted ([`crate::text::adopt`]).
    pub(crate) name: String,
    /// The library ordinal it binds from: `1` on for the linked libraries
    /// in load-command order, `0` the image itself, `-1` the main
    /// executable, `-2` a flat lookup and `-3` a weak lookup.
    pub(crate) ordinal: i64,
    /// A weak import: the slot reads zero when no library defines it.
    pub(crate) weak: bool,
    /// Whether [`Import::name`] is already a `<name n>` budget placeholder.
    pub(crate) replaced: bool,
}

/// One slot a Mach-O's bind fixes up.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Bind {
    /// The slot's address.
    pub(crate) slot: u64,
    /// The import, as an index into [`Relocs::imports`].
    pub(crate) import: usize,
    /// What the loader adds to the import's address.
    pub(crate) addend: i64,
    /// Bound on the first call through a lazy pointer, not at load.
    pub(crate) lazy: bool,
}

/// The image as the dynamic relocations or fixups leave it.
///
/// Empty for a PE, and for an ELF whose relocations write nothing the file
/// does not already hold (GNU ld writes the values into the slots of a
/// RELA image itself).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Relocs {
    /// Copies of the file ranges the relocations write into, as `(file
    /// offset, bytes)` with the relocated words in place: sorted by offset,
    /// disjoint, each the union of the section extents written to.
    patched: Vec<(u64, Vec<u8>)>,
    /// Every relocated pointer word's address (`RELATIVE`, absolute and
    /// `DT_RELR` entries) of a position-independent image (`ET_DYN`),
    /// sorted and unique: where a word the loader leaves alone is no
    /// pointer. Empty for any other image, whose pointers need none.
    pub(crate) sites: Vec<u64>,
    /// Entries applied: a word written, a pointer recorded, or an import's
    /// slot named.
    pub(crate) applied: usize,
    /// Entries refused: a slot no file-backed section holds, a word another
    /// entry already wrote, a malformed `DT_RELR` table, a word past the
    /// room of the file ([`Claims::room`]), or past the cap.
    pub(crate) refused: usize,
    /// The table the entries came from.
    pub(crate) table: Table,
    /// Every slot a Mach-O bind names, sorted by slot and unique; empty for
    /// an ELF, whose bound slots are named through its dynamic symbols.
    pub(crate) binds: Vec<Bind>,
    /// The symbols [`Relocs::binds`] name, in the table's order.
    pub(crate) imports: Vec<Import>,
    /// Of the entries applied, each arm64e pointer the loader signs and how,
    /// sorted by its slot: the word reads with its authentication bits
    /// stripped, and this keeps what they said.
    pub(crate) signed: Vec<(u64, Signing)>,
}

/// The key an arm64e pointer is signed with: one of the two instruction
/// keys or the two data keys.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Key {
    /// `IA`, the instruction key A: return addresses and most code pointers.
    Ia,
    /// `IB`, the instruction key B.
    Ib,
    /// `DA`, the data key A.
    Da,
    /// `DB`, the data key B.
    Db,
}

/// How the loader signs an arm64e pointer: its key and its discriminator,
/// a constant blended, when the address bit is set, with the slot's own
/// address.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Signing {
    /// The key.
    pub key: Key,
    /// Whether the slot's address is blended into the discriminator, so a
    /// copy of the pointer elsewhere fails to authenticate.
    pub address: bool,
    /// The constant discriminator, 16 bits.
    pub diversity: u16,
}

impl Signing {
    /// Reads the signing of an authenticated chained pointer: the
    /// discriminator in bits 32 to 47, the address bit 48 and the key in bits
    /// 49 and 50, where every arm64e and kernel cache format puts them.
    ///
    /// # Arguments
    ///
    /// * `w` - The chained word as the file holds it.
    #[must_use]
    pub(crate) fn of(w: u64) -> Self {
        let key = match (w >> 49) & 3 {
            0 => Key::Ia,
            1 => Key::Ib,
            2 => Key::Da,
            _ => Key::Db,
        };
        Signing {
            key,
            address: (w >> 48) & 1 == 1,
            diversity: crate::num::lo16(w >> 32),
        }
    }
}

impl std::fmt::Display for Signing {
    /// Writes the signing as `IA, address-diversified, 0x1234`, the middle
    /// part only when the slot's address is blended in.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let key = match self.key {
            Key::Ia => "IA",
            Key::Ib => "IB",
            Key::Da => "DA",
            Key::Db => "DB",
        };
        let address = if self.address {
            ", address-diversified"
        } else {
            ""
        };
        write!(f, "{key}{address}, {:#x}", self.diversity)
    }
}

impl Relocs {
    /// Reads the bytes at file offsets `start..end` as the loader leaves
    /// them.
    ///
    /// # Arguments
    ///
    /// * `start` - File offset of the first byte.
    /// * `end` - File offset one past the last byte.
    ///
    /// # Returns
    ///
    /// The relocated bytes, or `None` when no copied range holds the whole
    /// span, where the file's bytes are the image's.
    pub(crate) fn slice(&self, start: u64, end: u64) -> Option<&[u8]> {
        let k = self
            .patched
            .partition_point(|(off, _)| *off <= start)
            .checked_sub(1)?;
        let (off, bytes) = self.patched.get(k)?;
        let from = usize::try_from(start - off).ok()?;
        let to = usize::try_from(end.checked_sub(*off)?).ok()?;
        bytes.get(from..to)
    }

    /// Writes the relocated words over a copy of the file, for an image
    /// rebuilt from the file's bytes.
    ///
    /// # Arguments
    ///
    /// * `bytes` - The copy, in file order; a range past its end is skipped.
    pub(crate) fn bake(&self, bytes: &mut [u8]) {
        for (off, patched) in &self.patched {
            let start = saturating_usize(*off);
            if let Some(dst) = bytes.get_mut(start..start.saturating_add(patched.len())) {
                dst.copy_from_slice(patched);
            }
        }
    }

    /// Finds the import a Mach-O bind names at a slot.
    ///
    /// # Arguments
    ///
    /// * `slot` - The slot's address.
    ///
    /// # Returns
    ///
    /// The import, or `None` when no bind names the slot.
    pub(crate) fn bound_at(&self, slot: u64) -> Option<&Import> {
        let k = self.binds.binary_search_by_key(&slot, |b| b.slot).ok()?;
        self.imports.get(self.binds.get(k)?.import)
    }

    /// Renders what was applied as a summary line, empty when the image has
    /// no dynamic relocations or fixups this applies.
    pub(crate) fn render(&self) -> String {
        if self.applied == 0 && self.refused == 0 {
            return String::new();
        }
        let how = match self.table {
            Table::Elf => None,
            Table::Chained(format) => Some(format!("chained fixups, {format}")),
            Table::Opcodes => Some("dyld info opcodes".to_owned()),
        };
        let mut out = match &how {
            None => format!(
                "relocs:  {} dynamic relocation(s) applied to the image",
                self.applied
            ),
            Some(how) => {
                let weak = self
                    .binds
                    .iter()
                    .filter(|b| self.imports.get(b.import).is_some_and(|i| i.weak))
                    .count();
                let lazy = self.binds.iter().filter(|b| b.lazy).count();
                let mut line = format!(
                    "fixups:  {} rebase(s) and {} bind(s) applied to the image ({how})",
                    self.applied.saturating_sub(self.binds.len()),
                    self.binds.len()
                );
                for (n, what) in [
                    (self.signed.len(), "authenticated"),
                    (weak, "weak"),
                    (lazy, "lazy"),
                ] {
                    if n > 0 {
                        let _ = write!(line, "; {n} {what}");
                    }
                }
                line
            }
        };
        if self.refused > 0 {
            let why = if how.is_none() {
                format!(
                    "a slot outside the file-backed image, a word another entry wrote, a malformed DT_RELR table, more words than the file has room for, or past the cap of {ENTRIES_MAX} per table"
                )
            } else {
                format!(
                    "a slot outside its segment or the file-backed image, a word another fixup wrote, a chain running into one already walked, a pointer format or opcode this does not read, an import the table does not hold, more words than the file has room for, or past the cap of {ENTRIES_MAX}"
                )
            };
            out.push_str(&format!("; {} refused ({why})", self.refused));
        }
        out.push('\n');
        out
    }
}

/// Where `len` bytes at `va` sit in the file.
///
/// # Arguments
///
/// * `sections` - The mapped sections, as the loader reads the image.
/// * `index` - Their lookup rows ([`Program::index_sections`]), built once
///   per image so each word costs a binary search, not a scan.
/// * `va` - The first byte's address.
/// * `len` - The byte count.
///
/// # Returns
///
/// The first byte's file offset and the file extent of the section holding
/// them all, or `None` when no file-backed section does.
fn file_range(
    sections: &[Section],
    index: &[SectionRow],
    va: u64,
    len: u64,
) -> Option<(u64, (u64, u64))> {
    let s = section_in(sections, index, va)?;
    let rel = va - s.va.0;
    let end = rel.checked_add(len)?;
    let extent_end = s.file_off.0.checked_add(s.file_size)?;
    (end <= s.file_size).then_some((s.file_off.0 + rel, (s.file_off.0, extent_end)))
}

/// Reads a little-endian word of the file.
///
/// # Arguments
///
/// * `bytes` - The file.
/// * `off` - Its file offset.
/// * `word` - Its width in bytes, 4 or 8.
fn file_word(bytes: &[u8], off: u64, word: u64) -> Option<u64> {
    word_le(bytes, usize::try_from(off).ok()?, saturating_usize(word))
}

/// What one ELF's dynamic relocations do to its image.
#[derive(Debug, Default)]
pub(crate) struct Applied {
    /// The relocated image.
    pub(crate) relocs: Relocs,
    /// The slots bound to a symbol the image imports, as `(dynamic symbol
    /// index, slot address)` in table order: each names its slot after
    /// the import.
    pub(crate) bound: Vec<(usize, u64)>,
}

/// Applies an ELF's dynamic relocations to its image.
///
/// # Arguments
///
/// * `elf` - The parsed ELF.
/// * `bytes` - The file.
/// * `sections` - The mapped sections, already fit to the file.
///
/// # Returns
///
/// The relocated image and the slots bound to imports; empty for an image
/// with no dynamic relocations.
pub(crate) fn read_elf(elf: &goblin::elf::Elf<'_>, bytes: &[u8], sections: &[Section]) -> Applied {
    let machine = elf.header.e_machine;
    let word = if elf.is_64 { 8 } else { 4 };
    let mut out = Applied::default();
    let mut claims = Claims::new(bytes, sections, word);
    let tables = [&elf.dynrelas, &elf.dynrels, &elf.pltrelocs];
    let entries = tables.iter().map(|t| t.len().min(ENTRIES_MAX)).sum();
    claims.reserve(entries);
    out.bound.reserve_exact(entries);
    for table in tables {
        out.relocs.refused += table.len().saturating_sub(ENTRIES_MAX);
        for r in table.iter().take(ENTRIES_MAX) {
            let Some(kind) = kind(machine, r.r_type) else {
                continue;
            };
            let Some(held) = claims.held(r.r_offset) else {
                out.relocs.refused += 1;
                continue;
            };
            let sym = (r.r_sym != 0).then(|| elf.dynsyms.get(r.r_sym)).flatten();
            let defined = sym.as_ref().filter(|s| s.st_shndx != 0).map(|s| s.st_value);
            let stated = r.r_addend.map(i64::cast_unsigned);
            let addend = stated.unwrap_or(held);
            let value = match (kind, defined) {
                (Kind::Relative, _) => addend,
                (Kind::Absolute, Some(s)) => s.wrapping_add(addend),
                (Kind::Absolute, None) if r.r_sym == 0 => addend,
                (Kind::Bind, Some(s)) => match machine {
                    goblin::elf::header::EM_AARCH64 => s.wrapping_add(stated.unwrap_or(0)),
                    _ => s,
                },
                (Kind::Absolute | Kind::Bind, None) => {
                    out.bound.push((r.r_sym, r.r_offset));
                    out.relocs.applied += 1;
                    continue;
                }
            };
            let site = matches!(kind, Kind::Relative | Kind::Absolute);
            claims.claim(r.r_offset, value, site);
        }
    }
    out.bound.shrink_to_fit();
    relr(elf, bytes, &mut claims);
    claims.settle(
        elf.header.e_type == goblin::elf::header::ET_DYN,
        &mut out.relocs,
    );
    out
}

/// One word a relocation or fixup claims, before overlaps are settled.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Claim {
    /// The slot's address.
    va: u64,
    /// The value the loader leaves in the slot, which may be the one it holds.
    value: u64,
    /// How many were claimed before it: of two for one slot, the first is kept.
    order: u32,
    /// Whether the word is a pointer into the image, which every relative
    /// and absolute word is and a GOT bind to a defined symbol is not.
    site: bool,
}

/// The words an image's relocations or fixups claim.
pub(crate) struct Claims<'a> {
    /// The file.
    bytes: &'a [u8],
    /// The image's mapped sections, already fit to the file.
    sections: &'a [Section],
    /// Their lookup rows, for [`file_range`].
    index: Vec<SectionRow>,
    /// The width of each word in bytes.
    word: u64,
    /// The words claimed one by one, in table order.
    list: Vec<Claim>,
    /// The slots a packed table claims: pointers that hold their value.
    packed: Vec<u64>,
    /// The words refused.
    refused: usize,
}

impl<'a> Claims<'a> {
    /// Starts with no word claimed.
    ///
    /// # Arguments
    ///
    /// * `bytes` - The file.
    /// * `sections` - The mapped sections, already fit to the file.
    /// * `word` - The width of each word in bytes, 4 or 8.
    pub(crate) fn new(bytes: &'a [u8], sections: &'a [Section], word: u64) -> Self {
        Claims {
            bytes,
            sections,
            index: Program::index_sections(sections),
            word,
            list: Vec::new(),
            packed: Vec::new(),
            refused: 0,
        }
    }

    /// Returns how many more words may be claimed: one for each the file holds,
    /// since no two slots share one.
    fn room(&self) -> usize {
        let words = self.bytes.len() / saturating_usize(self.word);
        words.saturating_sub(self.list.len() + self.packed.len())
    }

    /// Makes room for the words of the tables ahead, as far as the file goes, so the
    /// list is never copied as it grows.
    ///
    /// # Arguments
    ///
    /// * `count` - The entries of the tables.
    fn reserve(&mut self, count: usize) {
        self.list.reserve_exact(count.min(self.room()));
    }

    /// Finds a slot in the file.
    ///
    /// # Arguments
    ///
    /// * `va` - The slot's address.
    ///
    /// # Returns
    ///
    /// The slot's file offset and its section's file extent, or `None` when no
    /// file-backed section holds it.
    fn at(&self, va: u64) -> Option<(u64, (u64, u64))> {
        file_range(self.sections, &self.index, va, self.word)
    }

    /// Reads the word the file holds in a slot.
    ///
    /// # Arguments
    ///
    /// * `va` - The slot's address.
    ///
    /// # Returns
    ///
    /// The word, or `None` when no file-backed section holds it.
    pub(crate) fn held(&self, va: u64) -> Option<u64> {
        file_word(self.bytes, self.at(va)?.0, self.word)
    }

    /// Claims one word, or refuses it when the file has no room for more.
    ///
    /// # Arguments
    ///
    /// * `va` - The slot's address, one [`Claims::held`] reads.
    /// * `value` - What the loader leaves in it.
    /// * `site` - Whether that is a pointer into the image.
    pub(crate) fn claim(&mut self, va: u64, value: u64, site: bool) {
        match u32::try_from(self.list.len()) {
            Ok(order) if self.room() > 0 => self.list.push(Claim {
                va,
                value,
                order,
                site,
            }),
            _ => self.refused += 1,
        }
    }

    /// Claims a slot of a packed table, or refuses it when no file-backed section
    /// holds it or the file has no room for more.
    ///
    /// # Arguments
    ///
    /// * `va` - The slot's address.
    fn claim_packed(&mut self, va: u64) {
        if self.room() > 0 && self.at(va).is_some() {
            self.packed.push(va);
        } else {
            self.refused += 1;
        }
    }

    /// Settles the words claimed into the relocated image: of two that overlap the
    /// lower is kept, and of two for one slot the first claimed.
    ///
    /// # Arguments
    ///
    /// * `pic` - Whether the image relocates every pointer it holds, so the
    ///   pointer words are recorded as [`Relocs::sites`].
    /// * `relocs` - Receives the copies, the sites and the counts, and loses the
    ///   binds and signings of the words refused.
    pub(crate) fn settle(mut self, pic: bool, relocs: &mut Relocs) {
        relocs.refused += self.refused;
        self.list.sort_unstable_by_key(|c| (c.va, c.order));
        self.packed.sort_unstable();
        if pic {
            let most = self.list.len() + self.packed.len();
            relocs.sites.reserve_exact(most);
        }
        let mut packed = std::mem::take(&mut self.packed).into_iter().peekable();
        let mut last_end = 0u64;
        let mut keep = |va: u64, site: bool| {
            if va < last_end {
                relocs.refused += 1;
                return false;
            }
            last_end = va.saturating_add(self.word);
            relocs.applied += 1;
            if site && pic {
                relocs.sites.push(va);
            }
            true
        };
        self.list.retain(|c| {
            while let Some(va) = packed.next_if(|va| *va < c.va) {
                keep(va, true);
            }
            keep(c.va, c.site)
        });
        for va in packed {
            keep(va, true);
        }
        relocs.sites.shrink_to_fit();
        let kept = |va: u64| self.list.binary_search_by_key(&va, |c| c.va).is_ok();
        relocs.binds.retain(|b| kept(b.slot));
        relocs.binds.sort_unstable_by_key(|b| b.slot);
        relocs.signed.retain(|(va, _)| kept(*va));
        relocs.signed.sort_unstable_by_key(|(va, _)| *va);
        relocs.patched = self.patched();
    }

    /// Copies the section extents a kept word changes and puts each such word in
    /// place.
    ///
    /// Overlapping extents merge into one copy, so the copies together are at
    /// most the file's size.
    ///
    /// # Returns
    ///
    /// The copies, sorted by file offset and disjoint.
    fn patched(&self) -> Vec<(u64, Vec<u8>)> {
        let width = saturating_usize(self.word);
        let changed = || {
            self.list.iter().filter_map(|c| {
                let (off, extent) = self.at(c.va)?;
                let le = c.value.to_le_bytes();
                let held = file_word(self.bytes, off, self.word);
                (held != word_le(&le, 0, width)).then_some((off, extent, le))
            })
        };
        let mut extents: Vec<(u64, u64)> = Vec::new();
        for (_, extent, _) in changed() {
            if extents.last() != Some(&extent) {
                extents.push(extent);
            }
        }
        extents.sort_unstable();
        let mut merged: Vec<(u64, u64)> = Vec::new();
        for (start, end) in extents {
            match merged.last_mut() {
                Some(last) if start <= last.1 => last.1 = last.1.max(end),
                _ => merged.push((start, end)),
            }
        }
        let mut out: Vec<(u64, Vec<u8>)> = merged
            .into_iter()
            .filter_map(|(start, end)| {
                let file = saturating_usize(start)..saturating_usize(end);
                Some((start, self.bytes.get(file)?.to_vec()))
            })
            .collect();
        for (off, _, le) in changed() {
            let next = out.partition_point(|(start, _)| *start <= off);
            let Some((start, copy)) = next.checked_sub(1).and_then(|k| out.get_mut(k)) else {
                continue;
            };
            let at = saturating_usize(off - *start);
            if let Some(dst) = copy.get_mut(at..at.saturating_add(width)) {
                dst.copy_from_slice(le.get(..width).unwrap_or(&le));
            }
        }
        out
    }
}

/// Returns the value of the first dynamic entry with a tag: the address
/// or the size the dynamic table states for it.
///
/// # Arguments
///
/// * `dynamic` - The parsed dynamic table.
/// * `tag` - The `DT_*` tag.
///
/// # Returns
///
/// The entry's `d_val`, or `None` when no entry has the tag.
pub(crate) fn dynamic_value(dynamic: &goblin::elf::Dynamic, tag: u64) -> Option<u64> {
    dynamic
        .dyns
        .iter()
        .find(|d| d.d_tag == tag)
        .map(|d| d.d_val)
}

/// Decodes the packed `DT_RELR` table into the pointer words it relocates.
///
/// Each entry is relative with its addend in the slot, so loaded at the
/// link address it writes nothing; what it says is where the pointers are.
/// An even entry is a slot's address; an odd one a bitmap whose bit `i + 1`
/// stands for the word `i` words past the last slot, after which the
/// bitmap's reach moves on by the bits it has.
///
/// # Arguments
///
/// * `elf` - The parsed ELF.
/// * `bytes` - The file.
/// * `claims` - Receives the slots, and counts what is refused.
fn relr(elf: &goblin::elf::Elf<'_>, bytes: &[u8], claims: &mut Claims<'_>) {
    let Some(dynamic) = &elf.dynamic else {
        return;
    };
    let word = claims.word;
    let tag = |t: u64| dynamic_value(dynamic, t);
    let (Some(at), Some(size)) = (tag(DT_RELR), tag(DT_RELRSZ).filter(|s| *s > 0)) else {
        return;
    };
    let table = file_range(claims.sections, &claims.index, at, size)
        .filter(|_| tag(DT_RELRENT).is_none_or(|e| e == word))
        .and_then(|(off, _)| {
            let start = usize::try_from(off).ok()?;
            bytes.get(start..start.checked_add(usize::try_from(size).ok()?)?)
        });
    let Some(table) = table else {
        claims.refused += 1;
        return;
    };
    let width = saturating_usize(word);
    let stated = table.len() / width;
    claims.refused += stated.saturating_sub(ENTRIES_MAX);
    let entries = || (0..stated.min(ENTRIES_MAX)).filter_map(|k| word_le(table, k * width, width));
    let slots = |e: u64| if e & 1 == 0 { 1 } else { (e >> 1).count_ones() };
    let count: u64 = entries().map(|e| u64::from(slots(e))).sum();
    let room = claims.room();
    claims
        .packed
        .reserve_exact(saturating_usize(count).min(room));
    let bits = word * 8 - 1;
    let mut next = 0u64;
    for e in entries() {
        if e & 1 == 0 {
            claims.claim_packed(e);
            next = e.wrapping_add(word);
            continue;
        }
        let mut bitmap = e >> 1;
        while bitmap != 0 {
            let i = u64::from(bitmap.trailing_zeros());
            claims.claim_packed(next.wrapping_add(i.wrapping_mul(word)));
            bitmap &= bitmap - 1;
        }
        next = next.wrapping_add(bits.wrapping_mul(word));
    }
}
