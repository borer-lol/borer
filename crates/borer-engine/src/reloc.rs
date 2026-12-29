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
//! `R_386_32`, `R_ARM_ABS32`, `R_AARCH64_ABS64`, `R_RISCV_64`: `S + A`) and
//! the GOT binds (`GLOB_DAT`, `JUMP_SLOT`: `S`, or `S + A` on arm64) of
//! x86-64, i386, ARM32, arm64 and RISC-V, whose GOT holds absolute words. A word
//! bound to a symbol the image imports keeps what the file holds, and its
//! slot is handed back to be named after the import. Every other type
//! (`COPY`, the TLS and `IRELATIVE` types) is left alone, save that the function an
//! `IRELATIVE` calls for the value is kept ([`Relocs::resolvers`]). Entries whose slot
//! no file-backed section holds or that land on a word another entry already
//! wrote are refused and counted, never applied. Tables that lie over each
//! other are read no further than the entries the file has room for.
//!
//! A Mach-O's fixups ([`crate::dyld`]) claim words the same way and settle
//! through [`Claims::settle`] into the same [`Relocs`], so every read of either
//! format's image goes through one relocated copy.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::num::NonZeroU64;

use goblin::elf::SectionHeader;
use goblin::elf::reloc::{Reloc, RelocSection};

use crate::num::{saturating_usize, word_le};
use crate::program::{Program, Section, SectionRow, section_in};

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
/// * `word` - The width of an address in bytes.
/// * `r_type` - The relocation type.
///
/// # Returns
///
/// The kind, or `None` for a type this does not apply. What a thread-local one, a
/// `COPY` and an `IRELATIVE` leave in the slot is not in the file: a module or an
/// offset in its block, another file's data, and what a resolver returns.
fn kind(machine: u16, word: u64, r_type: u32) -> Option<Kind> {
    /// `EM_386`.
    const EM_386: u16 = 3;
    /// `EM_ARM`.
    const EM_ARM: u16 = 40;
    /// `EM_X86_64`.
    const EM_X86_64: u16 = 62;
    /// `EM_AARCH64`.
    const EM_AARCH64: u16 = 183;
    /// `EM_RISCV`.
    const EM_RISCV: u16 = 243;
    /// `R_RISCV_32`.
    const R_RISCV_32: u32 = 1;
    /// `R_RISCV_64`.
    const R_RISCV_64: u32 = 2;
    let riscv_word = if word == 8 { R_RISCV_64 } else { R_RISCV_32 };
    match (machine, r_type) {
        (EM_X86_64 | EM_386, 8) | (EM_AARCH64, 1027) | (EM_RISCV, 3) | (EM_ARM, 23) => {
            Some(Kind::Relative)
        }
        (EM_X86_64 | EM_386, 1) | (EM_AARCH64, 257) | (EM_ARM, 2) => Some(Kind::Absolute),
        (EM_X86_64 | EM_386, 6 | 7)
        | (EM_AARCH64, 1025 | 1026)
        | (EM_RISCV, 5)
        | (EM_ARM, 21 | 22) => Some(Kind::Bind),
        (EM_RISCV, t) if t == riscv_word => Some(Kind::Absolute),
        _ => None,
    }
}

/// Tells whether a relocation type of a machine is its `IRELATIVE`: the loader calls
/// the function its addend names and writes what that returns.
///
/// # Arguments
///
/// * `machine` - The ELF `e_machine`.
/// * `r_type` - The relocation type.
fn calls_resolver(machine: u16, r_type: u32) -> bool {
    use goblin::elf::header::{EM_386, EM_AARCH64, EM_ARM, EM_RISCV, EM_X86_64};
    matches!(
        (machine, r_type),
        (EM_X86_64, 37) | (EM_386, 42) | (EM_ARM, 160) | (EM_AARCH64, 1032) | (EM_RISCV, 58)
    )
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
    /// What the loader adds to the import's address.
    pub(crate) addend: i64,
    /// The import, as an index into [`Relocs::imports`].
    pub(crate) import: u32,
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
    /// disjoint, each the extent of a section written to or the union of those that
    /// overlap it.
    patched: Vec<(u64, Vec<u8>)>,
    /// Every relocated pointer word's address (`RELATIVE`, absolute and
    /// `DT_RELR` entries) of a position-independent image (`ET_DYN`),
    /// sorted and unique: where a word the loader leaves alone is no
    /// pointer. Empty for any other image, whose pointers need none.
    pub(crate) sites: Vec<u64>,
    /// The functions `IRELATIVE` entries call for the value of their slot, sorted
    /// and unique, as the entries state them but for the bit that says Thumb,
    /// which the load clears. A static image has no dynamic
    /// section: its startup code applies the loaded relocation sections.
    pub(crate) resolvers: Vec<u64>,
    /// Entries applied: a word written, a pointer recorded, or an import's
    /// slot named.
    pub(crate) applied: usize,
    /// Entries refused: a slot no file-backed section holds, a word another
    /// entry already wrote, a malformed `DT_RELR` table, or one past as many
    /// as the file has room for, an entry being two words at least.
    pub(crate) refused: usize,
    /// The table the entries came from.
    pub(crate) table: Table,
    /// Every slot a Mach-O bind names, sorted by slot and unique; empty for
    /// an ELF, whose bound slots are named through its dynamic symbols.
    pub(crate) binds: Vec<Bind>,
    /// The symbols [`Relocs::binds`] name, in the order the binds are read.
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
        self.import(self.binds.get(k)?)
    }

    /// Returns the import a Mach-O bind names, `None` for one the table lacks.
    ///
    /// # Arguments
    ///
    /// * `bind` - One of [`Relocs::binds`].
    pub(crate) fn import(&self, bind: &Bind) -> Option<&Import> {
        self.imports.get(saturating_usize(u64::from(bind.import)))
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
                    .filter(|b| self.import(b).is_some_and(|i| i.weak))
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
                "a slot outside the file-backed image, a word another entry wrote, a malformed DT_RELR table, or more entries than the file has room for"
            } else {
                "a slot outside its segment or the file-backed image, a word another fixup wrote, a chain running into one already walked, a pointer format or opcode this does not read, an import the table does not hold or the file has no room for, or more fixups than the file has words"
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
/// The first byte's file offset, or `None` when no file-backed section holds
/// them all.
fn file_range(sections: &[Section], index: &[SectionRow], va: u64, len: u64) -> Option<u64> {
    let s = section_in(sections, index, va)?;
    let rel = va - s.va.0;
    (rel.checked_add(len)? <= s.file_size).then_some(s.file_off.0.checked_add(rel)?)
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

/// Tells whether an ELF's PLT relocations lie inside a table it states beside them,
/// as a linker that counts them in `DT_RELASZ` or `DT_RELSZ` leaves them.
///
/// # Arguments
///
/// * `elf` - The parsed ELF.
fn plt_inside(elf: &goblin::elf::Elf<'_>) -> bool {
    let Some(info) = elf.dynamic.as_ref().map(|d| &d.info) else {
        return false;
    };
    let (table, start, size) = if info.pltrel == goblin::elf::dynamic::DT_RELA {
        (&elf.dynrelas, info.rela, info.relasz)
    } else {
        (&elf.dynrels, info.rel, info.relsz)
    };
    let end = info.jmprel.checked_add(info.pltrelsz);
    !table.is_empty()
        && start <= info.jmprel
        && end
            .zip(start.checked_add(size))
            .is_some_and(|(end, whole)| end <= whole)
}

/// Lists the functions the `IRELATIVE` entries of a table call.
///
/// # Arguments
///
/// * `machine` - The ELF `e_machine`.
/// * `word` - The width of an address in bytes, which an addend is cut to.
/// * `claims` - Reads the slot of an entry that states no addend.
/// * `rows` - The entries.
///
/// # Returns
///
/// Their addresses, sorted and unique.
fn resolvers(
    machine: u16,
    word: u64,
    claims: &Claims<'_>,
    rows: impl Iterator<Item = Reloc>,
) -> Vec<u64> {
    let cut = if word == 8 {
        u64::MAX
    } else {
        u64::from(u32::MAX)
    };
    let mut out: Vec<u64> = rows
        .filter(|r| calls_resolver(machine, r.r_type))
        .filter_map(|r| {
            let stated = r.r_addend.map(i64::cast_unsigned);
            stated.or_else(|| claims.held(r.r_offset))
        })
        .map(|va| va & cut)
        .collect();
    out.sort_unstable();
    out.dedup();
    out.shrink_to_fit();
    out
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
    let word: u64 = if elf.is_64 { 8 } else { 4 };
    let pic = elf.header.e_type == goblin::elf::header::ET_DYN;
    let mut out = Applied::default();
    let mut claims = Claims::new(bytes, sections, word, pic);
    let plt = (!plt_inside(elf)).then_some(&elf.pltrelocs);
    let tables = || [&elf.dynrelas, &elf.dynrels].into_iter().chain(plt);
    let most = claims.words() / 2;
    let stated = tables()
        .map(RelocSection::len)
        .fold(0, usize::saturating_add);
    claims.refused += stated.saturating_sub(most);
    let rows = || tables().flat_map(|t| t.iter()).take(most);
    let loaded = |k: usize| {
        elf.section_headers
            .get(k)
            .is_some_and(SectionHeader::is_alloc)
    };
    let by_section = elf.shdr_relocs.iter();
    let startup = by_section.filter(|(k, _)| elf.dynamic.is_none() && loaded(*k));
    let called = rows().chain(startup.flat_map(|(_, t)| t.iter())).take(most);
    out.relocs.resolvers = resolvers(machine, word, &claims, called);
    let entries = || rows().filter_map(|r| Some((kind(machine, word, r.r_type)?, r)));
    let (mut sites, mut bound) = (0, 0);
    for (kind, _) in entries() {
        sites += usize::from(kind != Kind::Bind);
        bound += usize::from(kind != Kind::Relative);
    }
    claims.reserve(sites);
    out.bound.reserve_exact(bound.min(claims.words()));
    for (kind, r) in entries() {
        let Some(held) = claims.held(r.r_offset) else {
            claims.refused += 1;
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
                if claims.claim(r.r_offset, None, false) {
                    out.bound.push((r.r_sym, r.r_offset));
                }
                continue;
            }
        };
        claims.claim(r.r_offset, Some(value), kind != Kind::Bind);
    }
    out.bound.shrink_to_fit();
    relr(elf, bytes, &mut claims);
    claims.settle(&mut out.relocs);
    out
}

/// The words an image's relocations or fixups claim, each written as it is claimed.
///
/// Of two that share a byte of the file the first is kept, so there are at most as
/// many as the file has words.
pub(crate) struct Claims<'a> {
    /// The file.
    bytes: &'a [u8],
    /// The image's mapped sections, already fit to the file.
    sections: &'a [Section],
    /// Their lookup rows, for [`file_range`].
    index: Vec<SectionRow>,
    /// The width of each word in bytes.
    word: u64,
    /// Whether the image relocates every pointer it holds, so the pointer words are
    /// kept as [`Relocs::sites`].
    pic: bool,
    /// One bit for each byte of the file, set where a claimed word lies; empty until
    /// the first is.
    taken: Vec<u8>,
    /// The file extents of the sections, sorted, those that overlap merged.
    extents: Vec<(u64, u64)>,
    /// A copy of each extent a word changed, by its start.
    copies: BTreeMap<u64, Vec<u8>>,
    /// The pointer words claimed.
    sites: Vec<u64>,
    /// How many words were claimed.
    applied: usize,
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
    /// * `pic` - Whether the image relocates every pointer it holds.
    pub(crate) fn new(bytes: &'a [u8], sections: &'a [Section], word: u64, pic: bool) -> Self {
        let mut backed: Vec<(u64, u64)> = sections
            .iter()
            .filter(|s| s.file_size > 0)
            .map(|s| (s.file_off.0, s.file_off.0.saturating_add(s.file_size)))
            .collect();
        backed.sort_unstable();
        backed.dedup_by(|next, last| {
            let shared = next.0 < last.1;
            if shared {
                last.1 = last.1.max(next.1);
            }
            shared
        });
        Claims {
            bytes,
            sections,
            index: Program::index_sections(sections),
            word,
            pic,
            taken: Vec::new(),
            extents: backed,
            copies: BTreeMap::new(),
            sites: Vec::new(),
            applied: 0,
            refused: 0,
        }
    }

    /// Returns how many words the file holds: the most that can be claimed.
    pub(crate) fn words(&self) -> usize {
        self.bytes.len() / saturating_usize(self.word)
    }

    /// Makes room for the pointer words of the tables ahead, as far as the file goes,
    /// so the list is not copied as it grows.
    ///
    /// # Arguments
    ///
    /// * `count` - How many the tables state.
    pub(crate) fn reserve(&mut self, count: usize) {
        if self.pic {
            let room = self.words().saturating_sub(self.sites.len());
            self.sites.reserve_exact(count.min(room));
        }
    }

    /// Finds a slot in the file.
    ///
    /// # Arguments
    ///
    /// * `va` - The slot's address.
    ///
    /// # Returns
    ///
    /// The slot's file offset, or `None` when no file-backed section holds it.
    fn at(&self, va: u64) -> Option<u64> {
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
    fn held(&self, va: u64) -> Option<u64> {
        file_word(self.bytes, self.at(va)?, self.word)
    }

    /// Returns where the bits of a word's bytes are in [`Claims::taken`]: the first of
    /// two bytes, and the bits set in them.
    ///
    /// # Arguments
    ///
    /// * `off` - The word's file offset.
    fn bits(&self, off: u64) -> (usize, u16) {
        (
            saturating_usize(off / 8),
            ((1u16 << self.word) - 1) << (off % 8),
        )
    }

    /// Tells whether a claimed word shares a byte with a slot.
    ///
    /// # Arguments
    ///
    /// * `va` - The slot's address.
    pub(crate) fn taken(&self, va: u64) -> bool {
        self.at(va).is_some_and(|off| self.taken_at(off))
    }

    /// Tells whether a claimed word shares a byte with the word at a file offset.
    ///
    /// # Arguments
    ///
    /// * `off` - The file offset.
    fn taken_at(&self, off: u64) -> bool {
        let (at, bits) = self.bits(off);
        let pair = self.taken.get(at..).and_then(|b| b.first_chunk::<2>());
        pair.is_some_and(|pair| u16::from_le_bytes(*pair) & bits != 0)
    }

    /// Claims one word and writes it, or refuses it when no file-backed section holds
    /// it or a word claimed before shares a byte with it.
    ///
    /// # Arguments
    ///
    /// * `va` - The slot's address.
    /// * `value` - What the loader leaves in it, `None` for what it holds.
    /// * `site` - Whether that is a pointer into the image.
    ///
    /// # Returns
    ///
    /// Whether the word was claimed.
    pub(crate) fn claim(&mut self, va: u64, value: Option<u64>, site: bool) -> bool {
        let Some(off) = self.at(va).filter(|&off| !self.taken_at(off)) else {
            self.refused += 1;
            return false;
        };
        if self.taken.is_empty() {
            self.taken = vec![0; self.bytes.len() / 8 + 2];
        }
        let (at, bits) = self.bits(off);
        let pair = self.taken.get_mut(at..);
        if let Some(pair) = pair.and_then(|b| b.first_chunk_mut::<2>()) {
            *pair = (u16::from_le_bytes(*pair) | bits).to_le_bytes();
        }
        self.applied += 1;
        if site && self.pic {
            self.sites.push(va);
        }
        if let Some(value) = value {
            self.write(off, value);
        }
        true
    }

    /// Writes a word into the copy of its extent, made at the first word that changes
    /// a byte of it.
    ///
    /// # Arguments
    ///
    /// * `off` - The word's file offset.
    /// * `value` - The value, cut to the word.
    fn write(&mut self, off: u64, value: u64) {
        let width = saturating_usize(self.word);
        let le = value.to_le_bytes();
        let new = le.get(..width).unwrap_or(&le);
        let at = saturating_usize(off);
        if self.bytes.get(at..at.saturating_add(width)) == Some(new) {
            return;
        }
        let next = self.extents.partition_point(|(start, _)| *start <= off);
        let Some(&(start, end)) = next.checked_sub(1).and_then(|k| self.extents.get(k)) else {
            return;
        };
        let copy = self.copies.entry(start).or_insert_with(|| {
            let extent = saturating_usize(start)..saturating_usize(end);
            self.bytes.get(extent).unwrap_or_default().to_vec()
        });
        let at = saturating_usize(off - start);
        if let Some(dst) = copy.get_mut(at..at.saturating_add(width)) {
            dst.copy_from_slice(new);
        }
    }

    /// Settles the words claimed into the relocated image.
    ///
    /// # Arguments
    ///
    /// * `relocs` - Receives the copies, the sites and the counts, and has its binds
    ///   and signings sorted.
    pub(crate) fn settle(mut self, relocs: &mut Relocs) {
        relocs.applied += self.applied;
        relocs.refused += self.refused;
        self.sites.sort_unstable();
        self.sites.shrink_to_fit();
        relocs.sites = self.sites;
        relocs.binds.sort_unstable_by_key(|b| b.slot);
        relocs.signed.sort_unstable_by_key(|(va, _)| *va);
        relocs.patched = self.copies.into_iter().collect();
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
/// bitmap's reach moves on by the bits it has. A bitmap of eight bytes names up to 63
/// words, so no more are read than the file has.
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
        .and_then(|off| {
            let start = usize::try_from(off).ok()?;
            bytes.get(start..start.checked_add(usize::try_from(size).ok()?)?)
        });
    let Some(table) = table else {
        claims.refused += 1;
        return;
    };
    let width = saturating_usize(word);
    let entries = || (0..table.len() / width).filter_map(|k| word_le(table, k * width, width));
    let slots = |e: u64| if e & 1 == 0 { 1 } else { (e >> 1).count_ones() };
    let count: u64 = entries().map(|e| u64::from(slots(e))).sum();
    claims.reserve(saturating_usize(count));
    let most = claims.words();
    claims.refused += saturating_usize(count).saturating_sub(most);
    let mut next = 0u64;
    let named = entries().flat_map(|e| {
        let (first, bits, reach) = if e & 1 == 0 {
            (e, 1, 1)
        } else {
            (next, e >> 1, word * 8 - 1)
        };
        next = first.wrapping_add(reach * word);
        let rest = |b: &NonZeroU64| NonZeroU64::new(b.get() & (b.get() - 1));
        let set = std::iter::successors(NonZeroU64::new(bits), rest);
        set.map(move |b| first.wrapping_add(u64::from(b.trailing_zeros()) * word))
    });
    for va in named.take(most) {
        claims.claim(va, None, true);
    }
}
