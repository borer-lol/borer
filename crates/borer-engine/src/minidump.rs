//! Minidump (`.dmp`) loading: the memory a crash or a snapshot caught,
//! mapped as a program.
//!
//! A minidump holds no image - it holds address ranges. Every memory
//! range the writer captured becomes one section whose file extent is
//! where the dump holds its bytes, so reading, disassembly, emulation and
//! analysis work on the crashed process's memory exactly as they do on a
//! file image, purely and on any platform. The module list names each
//! image's base, the system-info stream states the architecture, and the
//! exception stream's thread context supplies the address the crash
//! stopped at as the program's entry.
//!
//! Everything reads the dump defensively: a count that runs past the
//! file, or a range the file does not hold, is skipped or clamped, the
//! way a half-written dump still answers for the pages it did write.

use crate::num::{u16_le, u32_le, u64_le};
use crate::program::{Arch, Program, Section, Symbol, SymbolKind};

/// Most entries read from one list stream.
const ENTRIES_MAX: usize = 0x1_0000;

/// Limits a list to the supported prefix, recording any truncation.
///
/// # Arguments
///
/// * `count` - The declared length.
/// * `available` - Entries whose required fields fit in the stream.
/// * `name` - The stream's display name.
/// * `notes` - The warnings shown in the file summary.
///
/// # Returns
///
/// The number of entries to read after applying the list cap.
fn limited(count: u64, available: usize, name: &str, notes: &mut Vec<String>) -> usize {
    let n = available.min(ENTRIES_MAX);
    if count > crate::num::from_usize(n) {
        notes.push(format!("{name} limited to {n} of {count} entries"));
    }
    crate::num::saturating_usize(count).min(n)
}

/// The stream directory entry size: type, size, rva.
const DIR_ENTRY: usize = 12;
/// `ThreadListStream`: the threads the dump holds, with their stacks.
const THREADS: u32 = 3;
/// `ModuleListStream`: the images the process had loaded.
const MODULES: u32 = 4;
/// `MemoryListStream`: memory ranges, each at its own file offset.
const MEMORY: u32 = 5;
/// `ExceptionStream`: the crash, with the context of its thread.
const EXCEPTION: u32 = 6;
/// `SystemInfoStream`: the machine the process ran on.
const SYSTEM: u32 = 7;
/// `Memory64ListStream`: memory ranges packed after the directory.
const MEMORY64: u32 = 9;
/// `MemoryInfoListStream`: what the OS said about each page.
const MEMORY_INFO: u32 = 16;
/// `PROCESSOR_ARCHITECTURE_INTEL`: x86.
const ARCH_X86: u16 = 0;
/// `PROCESSOR_ARCHITECTURE_AMD64`: x86-64.
const ARCH_X64: u16 = 9;
/// `PROCESSOR_ARCHITECTURE_ARM64`.
const ARCH_ARM64: u16 = 12;
/// The x64 `CONTEXT` offset of `Rip`.
const X64_RIP: usize = 0xf8;
/// The x86 `CONTEXT` offset of `Eip`.
const X86_EIP: usize = 0xb8;

/// One memory range the dump holds.
#[derive(Debug, Clone, Copy)]
struct Range {
    /// Where the bytes sit in memory.
    start: u64,
    /// How many.
    size: u64,
    /// Where they sit in the file.
    at: u64,
}

/// The minidump's streams: the first directory entry of each type.
struct Streams<'a> {
    /// The whole dump.
    bytes: &'a [u8],
    /// Each entry's `(type, size, rva)`.
    dir: Vec<(u32, u32, u32)>,
    /// Bytes occupied by the directory itself, never a reliable stream boundary.
    directory: std::ops::Range<usize>,
}

impl<'a> Streams<'a> {
    /// Reads the dump's stream directory, or `None` when the header or
    /// the directory does not sit in the file.
    fn read(bytes: &'a [u8]) -> Option<Streams<'a>> {
        let count = usize::try_from(u32_le(bytes, 8)?).ok()?;
        let start = usize::try_from(u32_le(bytes, 12)?).ok()?;
        let directory = start..start.checked_add(count.checked_mul(DIR_ENTRY)?)?;
        let entries = bytes.get(directory.clone())?.as_chunks::<DIR_ENTRY>().0;
        let mut dir = Vec::with_capacity(entries.len());
        for entry in entries {
            dir.push((u32_le(entry, 0)?, u32_le(entry, 4)?, u32_le(entry, 8)?));
        }
        Some(Streams {
            bytes,
            dir,
            directory,
        })
    }

    /// The first stream of `want`, as `(size, rva)`.
    fn first(&self, want: u32) -> Option<(u32, u32)> {
        self.dir
            .iter()
            .find(|(t, ..)| *t == want)
            .map(|&(_, size, rva)| (size, rva))
    }

    /// Bounds stream data at the next credible stream address or end of file.
    ///
    /// A damaged directory can overlap the header and point back into itself.
    /// Such offsets cannot establish where a neighboring stream begins.
    ///
    /// # Arguments
    ///
    /// * `rva` - File offset of the stream.
    ///
    /// # Returns
    ///
    /// The available bytes, or `None` if the offset is out of bounds.
    fn extent(&self, rva: u32) -> Option<&'a [u8]> {
        let end = self
            .dir
            .iter()
            .filter(|&&(_, size, offset)| size != 0 && offset > rva)
            .filter_map(|&(_, _, offset)| usize::try_from(offset).ok())
            .filter(|at| !self.directory.contains(at))
            .min()
            .unwrap_or(self.bytes.len())
            .min(self.bytes.len());
        self.bytes.get(usize::try_from(rva).ok()?..end)
    }

    /// Reads a stream without crossing its size or the next stream.
    ///
    /// # Arguments
    ///
    /// * `kind` - The requested stream type.
    ///
    /// # Returns
    ///
    /// The declared bytes available, or `None` if absent or out of bounds.
    fn data(&self, kind: u32) -> Option<&'a [u8]> {
        let (size, rva) = self.first(kind)?;
        let bytes = self.extent(rva)?;
        Some(
            &bytes[..bytes
                .len()
                .min(crate::num::saturating_usize(u64::from(size)))],
        )
    }

    /// Reads the memory ranges of the `MemoryListStream`: a count, then
    /// each range's start, size and file offset. Reports a partial list when
    /// the declared stream, the next stream or the range limit cuts it short.
    /// A stale size can be recovered when the counted list ends exactly at
    /// the next stream or file boundary. The discrepancy is reported.
    fn memory(&self) -> (Vec<Range>, Option<String>) {
        let Some((size, rva)) = self.first(MEMORY) else {
            return (Vec::new(), None);
        };
        let stream = self.extent(rva).unwrap_or_default();
        let size = usize::try_from(size).unwrap_or(usize::MAX);
        let Some(count) =
            u32_le(&stream[..size.min(stream.len())], 0).and_then(|c| usize::try_from(c).ok())
        else {
            return (Vec::new(), Some("incomplete memory list header".to_owned()));
        };
        let available = &stream[4..];
        let declared = size.saturating_sub(4);
        let recover = declared < available.len() && count.checked_mul(16) == Some(available.len());
        let data = if recover {
            available
        } else {
            &available[..declared.min(available.len())]
        };
        let mut out = Vec::new();
        for entry in data.as_chunks::<16>().0.iter().take(count.min(ENTRIES_MAX)) {
            let (Some(start), Some(size), Some(at)) = (
                u64_le(entry, 0),
                u32_le(entry, 8).map(u64::from),
                u32_le(entry, 12).map(u64::from),
            ) else {
                break;
            };
            out.push(Range { start, size, at });
        }
        let read = out.len();
        let note = if read < count {
            Some(format!("read {read} of {count} memory list entries"))
        } else {
            recover.then(|| {
                format!("recovered {read} memory list entries despite a short stream size")
            })
        };
        (out, note)
    }

    /// Reads the memory ranges of the `Memory64ListStream`: a count, the
    /// file offset the ranges are packed from, then each range's start
    /// and size.
    ///
    /// # Arguments
    ///
    /// * `notes` - Receives a diagnostic if the list exceeds the supported count.
    ///
    /// # Returns
    ///
    /// The readable prefix of the packed memory range list.
    fn memory64(&self, notes: &mut Vec<String>) -> Vec<Range> {
        let bytes = self.data(MEMORY64).unwrap_or_default();
        let (Some(count), Some(base)) = (u64_le(bytes, 0), u64_le(bytes, 8)) else {
            return Vec::new();
        };
        let count = limited(count, (bytes.len() - 16) / 16, "memory64 list", notes);
        let mut out = Vec::new();
        let mut cursor = base;
        for k in 0..count {
            let entry = 16 + k * 16;
            let (Some(start), Some(size)) = (u64_le(bytes, entry), u64_le(bytes, entry + 8)) else {
                break;
            };
            out.push(Range {
                start,
                size,
                at: cursor,
            });
            cursor = cursor.saturating_add(size);
        }
        out
    }

    /// Reads the thread stacks of the `ThreadListStream`, which a dump
    /// without the memory lists still holds.
    ///
    /// # Arguments
    ///
    /// * `notes` - Receives a diagnostic if the list exceeds the supported count.
    ///
    /// # Returns
    ///
    /// The readable stack ranges in thread order.
    fn stacks(&self, notes: &mut Vec<String>) -> Vec<Range> {
        let bytes = self.data(THREADS).unwrap_or_default();
        let count = u32_le(bytes, 0).unwrap_or_default();
        let mut out = Vec::new();
        for k in 0..limited(
            u64::from(count),
            bytes.len().saturating_sub(4) / 48,
            "thread list",
            notes,
        ) {
            let entry = 4 + k * 48;
            let (Some(start), Some(size), Some(at)) = (
                u64_le(bytes, entry + 24),
                u32_le(bytes, entry + 32).map(u64::from),
                u32_le(bytes, entry + 36).map(u64::from),
            ) else {
                break;
            };
            out.push(Range { start, size, at });
        }
        out
    }

    /// Reads the loaded images of the `ModuleListStream`: each module's
    /// base, size and name.
    ///
    /// # Arguments
    ///
    /// * `notes` - Receives a diagnostic if the list exceeds the supported count.
    ///
    /// # Returns
    ///
    /// Each available image's base address, byte size and name.
    fn modules(&self, notes: &mut Vec<String>) -> Vec<(u64, u64, String)> {
        let bytes = self.data(MODULES).unwrap_or_default();
        let count = u32_le(bytes, 0).unwrap_or_default();
        let mut out = Vec::new();
        // ASM: only the first 24 bytes of each 108-byte module are read.
        let entries = bytes.len().checked_sub(4 + 24).map_or(0, |n| 1 + n / 108);
        for k in 0..limited(u64::from(count), entries, "module list", notes) {
            let entry = 4 + k * 108;
            let (Some(base), Some(size), Some(name_at)) = (
                u64_le(bytes, entry),
                u32_le(bytes, entry + 8).map(u64::from),
                u32_le(bytes, entry + 20).map(u64::from),
            ) else {
                break;
            };
            let name = usize::try_from(name_at)
                .ok()
                .and_then(|n| string_at(self.bytes, n))
                .unwrap_or_default();
            out.push((base, size, name));
        }
        out
    }

    /// The architecture the `SystemInfoStream` states.
    fn arch(&self) -> Arch {
        match self.data(SYSTEM).and_then(|b| u16_le(b, 0)) {
            Some(ARCH_X86) => Arch::X86,
            Some(ARCH_X64) => Arch::X86_64,
            Some(ARCH_ARM64) => Arch::Arm64,
            _ => Arch::Unknown,
        }
    }

    /// The address the `ExceptionStream`'s context stopped at, as the
    /// program's entry.
    ///
    /// A context too small to hold the architecture's stop register, or
    /// one whose bytes do not sit in the file, states nothing.
    fn stopped_at(&self, arch: Arch) -> Option<u64> {
        let stream = self.data(EXCEPTION)?;
        let bytes = self.bytes;
        // ASM: MINIDUMP_EXCEPTION_STREAM: ThreadId, alignment, the
        // exception record, then the context location.
        let (size, rva) = (u32_le(stream, 160)?, u32_le(stream, 164)?);
        let rva = usize::try_from(rva).ok()?;
        let (rip, width) = match arch {
            Arch::X86_64 => (X64_RIP, 8),
            Arch::X86 => (X86_EIP, 4),
            _ => return None,
        };
        if usize::try_from(size).ok()? < rip + width {
            return None;
        }
        let at = rva.checked_add(rip)?;
        match arch {
            Arch::X86 => u32_le(bytes, at).map(u64::from),
            _ => u64_le(bytes, at),
        }
    }

    /// The protections the `MemoryInfoListStream` states, read once and
    /// sorted by base so each range finds its own by a binary search
    /// ([`protection_at`]) rather than a scan of every entry.
    ///
    /// # Arguments
    ///
    /// * `notes` - Receives a diagnostic if the list exceeds the supported count.
    ///
    /// # Returns
    ///
    /// Each entry as `(base, end, executable, writable)`, by base and then
    /// list order; empty when the stream is missing or does not read.
    fn protections(&self, notes: &mut Vec<String>) -> Vec<(u64, u64, bool, bool)> {
        let mut out = self.protection_list(notes).unwrap_or_default();
        out.sort_by_key(|&(base, ..)| base);
        out
    }

    /// Reads the `MemoryInfoListStream`'s entries in list order, stopping
    /// at the first that does not sit in the file.
    ///
    /// # Arguments
    ///
    /// * `notes` - Receives a diagnostic if the list exceeds the supported count.
    ///
    /// # Returns
    ///
    /// The entries as [`Streams::protections`] states them, or `None` when
    /// the stream's header does not read.
    fn protection_list(&self, notes: &mut Vec<String>) -> Option<Vec<(u64, u64, bool, bool)>> {
        let bytes = self.data(MEMORY_INFO)?;
        let (header, entry, count) = (u32_le(bytes, 0)?, u32_le(bytes, 4)?, u64_le(bytes, 8)?);
        let entry = usize::try_from(entry).ok()?;
        let header = usize::try_from(header).ok()?;
        if !(40..=64).contains(&entry) || !(16..=bytes.len()).contains(&header) {
            notes.push("invalid memory info list header or entry size".to_owned());
            return None;
        }
        let bytes = &bytes[header..];
        let count = limited(count, bytes.len() / entry, "memory info list", notes);
        let mut out = Vec::with_capacity(count);
        for k in 0..count {
            let e = k * entry;
            let (Some(base), Some(size), Some(protect)) = (
                u64_le(bytes, e),
                u64_le(bytes, e + 24),
                u32_le(bytes, e + 36),
            ) else {
                break;
            };
            // ASM: the execute protections run 0x10..0x80 with no low
            // bits; the writable ones are 0x04, 0x08, 0x40 and 0x80.
            let exec = protect & 0xf0 != 0 && protect & 0x0f == 0;
            let write = protect & (0x04 | 0x08 | 0x40 | 0x80) != 0;
            out.push((base, base.saturating_add(size), exec, write));
        }
        Some(out)
    }
}

/// The protection stated for an address, as `(executable, writable)`.
///
/// # Arguments
///
/// * `table` - [`Streams::protections`]: sorted by base.
/// * `addr` - The address a memory range starts at.
///
/// # Returns
///
/// The protection of the entry with the highest base at or below `addr`
/// (the first listed, of several there) when it holds `addr`, or `None`.
fn protection_at(table: &[(u64, u64, bool, bool)], addr: u64) -> Option<(bool, bool)> {
    let below = table.partition_point(|&(base, ..)| base <= addr);
    let last = table.get(below.checked_sub(1)?)?.0;
    let first = table.partition_point(|&(base, ..)| base < last);
    table
        .get(first)
        .filter(|&&(_, end, ..)| addr < end)
        .map(|&(_, _, exec, write)| (exec, write))
}

/// The furthest end the spans added so far reach from each start, a
/// prefix-maximum tree over every start a span may have, so asking whether
/// the spans hold one whole costs a logarithm, not a scan.
struct Reach {
    /// Every start a span may have, sorted and distinct.
    starts: Vec<u64>,
    /// The tree: entry `k` holds the furthest end of the spans whose
    /// start's place falls in the block `k` covers.
    far: Vec<u64>,
}

impl Reach {
    /// Starts with no span added.
    ///
    /// # Arguments
    ///
    /// * `starts` - Every start a span added or asked about may have.
    fn new(mut starts: Vec<u64>) -> Self {
        starts.sort_unstable();
        starts.dedup();
        let far = vec![0; starts.len()];
        Reach { starts, far }
    }

    /// Adds a span.
    ///
    /// # Arguments
    ///
    /// * `start` - Its start, one [`Reach::new`] was given.
    /// * `end` - One past its last address.
    fn add(&mut self, start: u64, end: u64) {
        let Ok(mut k) = self.starts.binary_search(&start) else {
            return;
        };
        while let Some(slot) = self.far.get_mut(k) {
            *slot = (*slot).max(end);
            k |= k + 1;
        }
    }

    /// Whether an added span holds `(start, end)` whole.
    ///
    /// # Arguments
    ///
    /// * `start` - The span's start.
    /// * `end` - One past its last address.
    ///
    /// # Returns
    ///
    /// `true` when an added span starts at or below `start` and ends at or
    /// past `end`.
    fn holds(&self, start: u64, end: u64) -> bool {
        let mut upto = self.starts.partition_point(|&s| s <= start);
        let mut far = 0;
        while upto > 0 {
            far = far.max(self.far.get(upto - 1).copied().unwrap_or(0));
            upto &= upto - 1;
        }
        far >= end
    }
}

/// Reads a `MINIDUMP_STRING`: a byte length and UTF-16 code units.
///
/// # Arguments
///
/// * `bytes` - The whole dump.
/// * `at` - The string's file offset.
///
/// # Returns
///
/// The name, lossily decoded, cut at 260 characters.
fn string_at(bytes: &[u8], at: usize) -> Option<String> {
    let len = usize::try_from(u32_le(bytes, at)?).ok()?;
    if len > 0x1000 || len % 2 != 0 {
        return None;
    }
    let units = bytes
        .get(at.checked_add(4)?..)?
        .get(..len)?
        .as_chunks::<2>()
        .0
        .iter()
        .map(|&pair| u16::from_le_bytes(pair))
        .take_while(|&u| u != 0);
    Some(
        char::decode_utf16(units)
            .map(|c| c.unwrap_or(char::REPLACEMENT_CHARACTER))
            .take(260)
            .collect(),
    )
}

/// Builds a program out of a minidump: every captured range a section,
/// every module base a data symbol.
///
/// The first module the list names is the image base - a dump of one
/// process names the executable first - and the exception stream's
/// context supplies the entry. A range the file does not hold is clamped
/// to what it does, and one that runs past the top of the address space
/// to what fits below it, so a section's end is always an address; the
/// memory-info stream's protections set the section flags where it states
/// them, and a range it does not stays readable, writable and executable,
/// the way a snapshot answers for every page it caught. The module names
/// are escaped as an image's names are ([`crate::text::adopt`]).
///
/// # Arguments
///
/// * `path` - The dump's path, recorded.
/// * `bytes` - The whole dump, moved into the program.
///
/// # Returns
///
/// The program, or `None` when the header or the stream directory does
/// not sit in the file.
#[must_use]
pub(crate) fn program(path: std::path::PathBuf, bytes: Vec<u8>) -> Option<Program> {
    let streams = Streams::read(&bytes)?;
    let arch = streams.arch();
    let (mut ranges, note) = streams.memory();
    let mut notes: Vec<_> = note.into_iter().collect();
    ranges.extend(streams.memory64(&mut notes));
    let stacks = streams.stacks(&mut notes);
    let mut reach = Reach::new(ranges.iter().chain(&stacks).map(|r| r.start).collect());
    for r in &ranges {
        reach.add(r.start, r.start.saturating_add(r.size));
    }
    for stack in stacks {
        let end = stack.start.saturating_add(stack.size);
        if !reach.holds(stack.start, end) {
            reach.add(stack.start, end);
            ranges.push(stack);
        }
    }
    ranges.sort_unstable_by_key(|r| r.start);
    let protections = streams.protections(&mut notes);
    let file_len = crate::num::from_usize(bytes.len());
    let mut sections: Vec<Section> = Vec::new();
    for (k, r) in ranges.iter().enumerate() {
        let room = u64::MAX - r.start;
        if r.size == 0 || r.at >= file_len || room == 0 {
            continue;
        }
        let held = r.size.min(file_len - r.at).min(room);
        let (exec, write) = protection_at(&protections, r.start).unwrap_or((true, true));
        sections.push(Section {
            name: format!("mem{k}"),
            va: crate::program::Va(r.start),
            vsize: r.size.min(room),
            file_off: crate::program::FileOff(r.at),
            file_size: held,
            lost: r.size.min(room) - held,
            thread_local: false,
            readable: true,
            writable: write,
            executable: exec,
        });
    }
    let modules = streams.modules(&mut notes);
    let symbols: Vec<Symbol> = modules
        .iter()
        .filter(|(base, ..)| *base != 0)
        .map(|&(base, _, ref name)| Symbol {
            name: name.clone(),
            addr: base,
            kind: SymbolKind::Data,
        })
        .collect();
    let entry = streams.stopped_at(arch);
    let image_base = modules.first().map_or(0, |&(base, ..)| base);
    let mut p = Program::raw(bytes, arch, image_base, entry, sections);
    p.path = path;
    p.symbols = symbols;
    p.headers.kind = Some("minidump");
    p.headers.lenient.extend(notes);
    p.headers.machine = Some(match arch {
        Arch::X86 => "x86".to_owned(),
        Arch::X86_64 => "x86-64".to_owned(),
        Arch::Arm64 => "arm64".to_owned(),
        Arch::Arm => "arm".to_owned(),
        Arch::RiscV64 => "riscv64".to_owned(),
        Arch::RiscV32 => "riscv32".to_owned(),
        Arch::Unknown => "unknown".to_owned(),
    });
    crate::text::adopt(&mut p);
    Some(p)
}

/// A stream beyond the file cannot wrap back into the header. Each
/// auxiliary list reports its cap even when the first record is missing.
///
/// # Panics
///
/// If a bad offset is read or a capped list goes unreported.
#[test]
fn stream_offsets_and_list_limits_are_checked() {
    let count = (crate::num::from_usize(ENTRIES_MAX) + 1).to_le_bytes();
    let mut bytes = [0; 16];
    bytes[..8].copy_from_slice(&count);
    bytes[4] = 48;
    bytes[8..].copy_from_slice(&count);
    let streams = Streams {
        bytes: &bytes,
        directory: 0..0,
        dir: vec![
            (EXCEPTION, 168, u32::MAX),
            (MEMORY, 3, 0),
            (THREADS, 4, 0),
            (MODULES, 4, 0),
            (MEMORY64, 16, 0),
            (MEMORY_INFO, 16, 0),
        ],
    };
    assert_eq!(streams.stopped_at(Arch::X86_64), None);
    assert!(streams.memory().1.is_some());
    let mut notes = Vec::new();
    assert!(streams.stacks(&mut notes).is_empty());
    assert!(streams.modules(&mut notes).is_empty());
    assert!(streams.memory64(&mut notes).is_empty());
    assert!(streams.protections(&mut notes).is_empty());
    assert_eq!(notes.len(), 4);
}

/// Checks that a pointer into the directory cannot cut a readable stream short.
///
/// # Panics
///
/// If the directory is lost or the next real stream fails to bound the read.
#[test]
fn stream_boundaries_skip_directory_bytes() {
    let mut bytes = [0; 128];
    bytes[8] = 3;
    bytes[12] = 32;
    bytes[32] = 3;
    bytes[36] = 96;
    bytes[40] = 24;
    bytes[44] = 7;
    bytes[48] = 2;
    bytes[52] = 48;
    bytes[56] = 4;
    bytes[60] = 8;
    bytes[64] = 96;
    let streams = Streams::read(&bytes).expect("three streams");
    assert_eq!(streams.data(THREADS), Some(&bytes[24..96]));
}

/// Checks declared stream bounds separately from file bounds.
///
/// # Panics
///
/// If the next stream supplies a missing record or an invalid stride is used.
#[test]
fn adjacent_streams_cannot_supply_missing_records() {
    let mut bytes = [0; 112];
    bytes[0] = 1;
    bytes[16] = 16;
    bytes[20] = 8;
    bytes[24] = 1;
    let streams = Streams {
        bytes: &bytes,
        directory: 0..0,
        dir: vec![(THREADS, 52, 0), (MODULES, 4, 0), (MEMORY_INFO, 64, 16)],
    };
    let mut notes = Vec::new();
    assert!(streams.stacks(&mut notes).is_empty());
    assert!(streams.modules(&mut notes).is_empty());
    assert!(streams.protections(&mut notes).is_empty());
    assert_eq!(notes.len(), 3);
}
