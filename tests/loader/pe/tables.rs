//! The tables a PE's data directories name, each sound and with one kind
//! of damage at a time: base relocations, x64 exception entries, exports
//! and imports, and section rows that overlap or are empty.
//!
//! Every answer is written out, so a reader that takes a damaged row for a
//! sound one, or drops a sound row beside a damaged one, fails here.

#![expect(
    clippy::missing_panics_doc,
    clippy::expect_used,
    reason = "assertions are the point of a test"
)]

use std::path::PathBuf;

use crate::pegen::{CODE, DATA, HEADERS, IMAGE_BASE, PE_AT, Sec, pe, put16, put32, put64};
use borer_engine::program::{Program, SymbolKind};

/// The export directory's slot.
const EXPORT_DIR: usize = 0;
/// The import directory's slot.
const IMPORT_DIR: usize = 1;
/// The exception directory's slot.
const EXCEPTION_DIR: usize = 3;
/// The base relocation directory's slot.
const RELOCATION_DIR: usize = 5;
/// Where `.text` maps.
const TEXT: u32 = 0x1000;
/// Where `.rdata` maps.
const RDATA: u32 = 0x2000;
/// Where the section holding the table under test maps, the file's last.
const TABLE: u32 = 0x3000;
/// An address no section maps.
const NOWHERE: u32 = 0x9000;

/// Returns the length of `b` as a 32-bit field.
fn len32(b: &[u8]) -> u32 {
    u32::try_from(b.len()).expect("a test table fits a u32")
}

/// Returns a PE32+ of `.text`, `.rdata` holding `rdata` and `.table`
/// holding `table`, whose directory `slot` states `.table` with `size`
/// bytes.
fn image(slot: usize, rdata: Vec<u8>, table: Vec<u8>, size: u32) -> Vec<u8> {
    pe(
        &[
            Sec::sound(".text", TEXT, vec![0xc3; 0x200], CODE),
            Sec::sound(".rdata", RDATA, rdata, DATA),
            Sec::sound(".table", TABLE, table, DATA),
        ],
        &[(slot, TABLE, size)],
    )
}

/// Loads `bytes`.
fn load(bytes: Vec<u8>) -> Program {
    Program::from_bytes(PathBuf::from("tables.exe"), bytes).expect("the image loads")
}

/// Returns a base relocation block: the page, the stated size, the entries.
fn block(page: u32, size: u32, entries: &[u16]) -> Vec<u8> {
    let mut b = page.to_le_bytes().to_vec();
    b.extend(size.to_le_bytes());
    b.extend(entries.iter().flat_map(|e| e.to_le_bytes()));
    b
}

/// Returns the relocated words' addresses, relative to the image base, of
/// an image whose relocation table is `blocks`, `size` bytes of it stated.
fn relocated(blocks: &[Vec<u8>], size: Option<u32>) -> Vec<u64> {
    let table = blocks.concat();
    let size = size.unwrap_or_else(|| len32(&table));
    let p = load(image(RELOCATION_DIR, vec![0; 0x200], table, size));
    let words = p.relocated_words();
    words.iter().map(|va| va - IMAGE_BASE).collect()
}

/// A base relocation table lists each `DIR64` word of its blocks once, in
/// address order, whatever order the blocks and entries are in.
#[test]
fn base_relocations_list_each_word_once_in_order() {
    let blocks = [
        block(RDATA, 12, &[0xa100, 0]),
        block(TEXT, 14, &[0xa010, 0xa008, 0xa010]),
        block(0x5000, 8, &[]),
        block(TEXT, 10, &[0xa010]),
    ];
    assert_eq!(relocated(&blocks, None), [0x1008, 0x1010, 0x2100]);
}

/// An entry of another type and one whose word no file byte holds are left
/// out, and the entries beside them stay.
#[test]
fn base_relocations_leave_out_what_is_no_pointer_of_the_image() {
    for (what, entries, want) in [
        ("padding", [0x0010, 0xa020], [0x1020].as_slice()),
        ("a 32-bit word", [0x3010, 0xa020], &[0x1020]),
        ("the high half", [0x1010, 0xa020], &[0x1020]),
        ("the last word", [0xa1f8, 0xa020], &[0x1020, 0x11f8]),
        ("a word past the end", [0xa1f9, 0xa020], &[0x1020]),
    ] {
        let words = relocated(&[block(TEXT, 12, &entries)], None);
        assert_eq!(words, want, "{what}");
    }
    let outside = [
        block(NOWHERE, 10, &[0xa010]),
        block(u32::MAX, 10, &[0xafff]),
        block(TEXT, 10, &[0xa020]),
    ];
    assert_eq!(relocated(&outside, None), [0x1020]);
}

/// A block whose stated size cannot be true ends the table at what it
/// holds: the blocks before it stay, and one after it is not guessed at.
#[test]
fn a_damaged_relocation_block_ends_the_table() {
    let sound = block(TEXT, 12, &[0xa010, 0]);
    let last = block(RDATA, 12, &[0xa100, 0]);
    for (what, size, want) in [
        ("zero", 0, [0x1010].as_slice()),
        ("under its header", 7, &[0x1010]),
        ("past the table", 0x1000, &[0x1010, 0x1020]),
        ("all ones", u32::MAX, &[0x1010, 0x1020]),
    ] {
        let words = relocated(&[sound.clone(), block(TEXT, size, &[0xa020, 0])], None);
        assert_eq!(words, want, "a block size {what}");
    }
    for (what, size, want) in [
        ("nothing", 0, [].as_slice()),
        ("half a header", 4, &[]),
        ("half an entry", 9, &[]),
        ("one block", 12, &[0x1010]),
        ("one block and a page", 16, &[0x1010]),
        ("both but the padding", 22, &[0x1010, 0x2100]),
    ] {
        let words = relocated(&[sound.clone(), last.clone()], Some(size));
        assert_eq!(words, want, "a table of {what}");
    }
}

/// A base relocation table that states more than its section holds gives the blocks
/// that are there, and the summary says how much is missing.
#[test]
fn a_relocation_table_past_its_section_gives_what_it_holds() {
    let mut table = block(TEXT, 12, &[0xa010, 0]);
    table.resize(0x200, 0);
    for (what, rva, size, words, held) in [
        (
            "whole",
            TABLE,
            0x200,
            [IMAGE_BASE + 0x1010].as_slice(),
            None,
        ),
        (
            "a byte past",
            TABLE,
            0x201,
            &[IMAGE_BASE + 0x1010],
            Some(0x200),
        ),
        (
            "all ones",
            TABLE,
            u32::MAX,
            &[IMAGE_BASE + 0x1010],
            Some(0x200),
        ),
        ("nowhere", NOWHERE, 12, &[], Some(0)),
    ] {
        let mut bytes = image(RELOCATION_DIR, vec![0; 0x200], table.clone(), size);
        put32(&mut bytes, PE_AT + 24 + 112 + RELOCATION_DIR * 8, rva);
        let p = load(bytes);
        assert_eq!(p.relocated_words(), words, "{what}");
        let note = held.map(|held| {
            format!(
                "the base relocation table states {size} bytes, its section holds {held}: the pointers past them are not known"
            )
        });
        let notes = p.headers.lenient.iter();
        let mut notes = notes.filter(|n| n.starts_with("the base relocation table"));
        assert_eq!(notes.next(), note.as_ref(), "{what}");
    }
}

/// Returns an x64 exception table's rows.
fn rows(entries: &[(u32, u32, u32)]) -> Vec<u8> {
    let words = entries
        .iter()
        .flat_map(|&(start, end, info)| [start, end, info]);
    words.flat_map(u32::to_le_bytes).collect()
}

/// Unwind info that registers nothing.
const PLAIN: u32 = RDATA;
/// Unwind info of no codes that names an exception handler at `0x1080`.
const HANDLED: u32 = RDATA + 0x10;
/// Unwind info of one code that names a termination handler at `0x1090`.
const TERMINATED: u32 = RDATA + 0x20;
/// Unwind info chained to the function at `0x1000`.
const CHAINED: u32 = RDATA + 0x40;
/// Unwind info of a version there is not, its flags naming a handler.
const FUTURE: u32 = RDATA + 0x60;

/// Returns the `.rdata` holding [`PLAIN`], [`HANDLED`], [`TERMINATED`],
/// [`CHAINED`] and [`FUTURE`].
fn unwind_infos() -> Vec<u8> {
    let mut b = vec![0u8; 0x200];
    b[0] = 0x01;
    b[0x10] = 0x09;
    put32(&mut b, 0x14, 0x1080);
    b[0x20..0x26].copy_from_slice(&[0x11, 0x04, 0x01, 0x00, 0x04, 0x42]);
    put32(&mut b, 0x28, 0x1090);
    b[0x40] = 0x21;
    put32(&mut b, 0x44, 0x1000);
    put32(&mut b, 0x48, 0x1010);
    put32(&mut b, 0x4c, PLAIN);
    b[0x60] = 0x0b;
    put32(&mut b, 0x64, 0x1080);
    b
}

/// What an exception table states, relative to the image base.
#[derive(Debug, PartialEq, Eq)]
struct Stated {
    /// Each function's start and end.
    functions: Vec<(u64, u64)>,
    /// Each chunk's start and end.
    chunks: Vec<(u64, u64)>,
    /// Each handler's function, address and data.
    handlers: Vec<(u64, u64, u64)>,
}

/// Returns what the loader reads of a table of `entries`, `size` bytes of
/// it stated, in a file that lacks its last `cut` bytes.
fn stated(entries: &[(u32, u32, u32)], size: Option<u32>, cut: usize) -> Stated {
    let table = rows(entries);
    let size = size.unwrap_or_else(|| len32(&table));
    let mut bytes = image(EXCEPTION_DIR, unwind_infos(), table, size);
    bytes.truncate(bytes.len() - cut);
    let p = load(bytes);
    let extents = |list: &[(u64, u64)]| {
        let relative = |&(start, end): &(u64, u64)| (start - IMAGE_BASE, end - IMAGE_BASE);
        list.iter().map(relative).collect()
    };
    let handlers = p.headers.exception_handlers.iter();
    Stated {
        functions: extents(&p.function_ranges),
        chunks: extents(&p.headers.chained_chunks),
        handlers: handlers
            .map(|h| {
                (
                    h.function - IMAGE_BASE,
                    h.handler - IMAGE_BASE,
                    h.data - IMAGE_BASE,
                )
            })
            .collect(),
    }
}

/// An x64 exception table states each function, the handler it registers
/// with its data past the aligned codes, and the chunks of a function.
#[test]
fn exception_entries_state_functions_handlers_and_chunks() {
    let entries = [
        (0x1000, 0x1010, PLAIN),
        (0x1010, 0x1030, HANDLED),
        (0x1030, 0x1040, TERMINATED),
        (0x1040, 0x1050, CHAINED),
    ];
    let want = Stated {
        functions: vec![(0x1000, 0x1010), (0x1010, 0x1030), (0x1030, 0x1040)],
        chunks: vec![(0x1040, 0x1050)],
        handlers: vec![(0x1010, 0x1080, 0x2018), (0x1030, 0x1090, 0x202c)],
    };
    assert_eq!(stated(&entries, None, 0), want);
    let mut unsorted = entries;
    unsorted.swap(0, 3);
    let read = stated(&unsorted, None, 0);
    assert_eq!(read, want, "a table out of order");
}

/// A damaged entry is left out, or kept as a function that registers no
/// handler where only its unwind info is damaged, and the sound entry
/// after it stays.
#[test]
fn a_damaged_exception_entry_leaves_the_next_one() {
    let last = (0x1040, 0x1050);
    for (what, entry, functions) in [
        ("empty", (0x1000, 0x1000, PLAIN), vec![last]),
        ("backwards", (0x1010, 0x1000, HANDLED), vec![last]),
        ("zero", (0, 0, 0), vec![last]),
        (
            "unwind info nowhere",
            (0x1000, 0x1010, NOWHERE),
            vec![(0x1000, 0x1010), last],
        ),
        (
            "unwind info of a later version",
            (0x1000, 0x1010, FUTURE),
            vec![(0x1000, 0x1010), last],
        ),
        (
            "naming itself",
            (0x1000, 0x1010, TABLE + 1),
            vec![(0x1000, 0x1010), last],
        ),
        (
            "naming the middle of an entry",
            (0x1000, 0x1010, TABLE + 5),
            vec![(0x1000, 0x1010), last],
        ),
    ] {
        let read = stated(&[entry, (0x1040, 0x1050, PLAIN)], None, 0);
        let want = Stated {
            functions,
            chunks: Vec::new(),
            handlers: Vec::new(),
        };
        assert_eq!(read, want, "an entry {what}");
    }
}

/// Two entries naming each other's unwind info stay functions, and an
/// entry naming another's shares its handler.
#[test]
fn exception_entries_naming_other_entries_are_followed_and_bounded() {
    let circle = [(0x1000, 0x1010, TABLE + 13), (0x1010, 0x1020, TABLE + 1)];
    let read = stated(&circle, None, 0);
    assert_eq!(read.functions, [(0x1000, 0x1010), (0x1010, 0x1020)]);
    assert!(read.handlers.is_empty(), "{read:x?}");
    let shared = [(0x1000, 0x1010, TABLE + 13), (0x1010, 0x1020, HANDLED)];
    let read = stated(&shared, None, 0);
    assert_eq!(read.functions, [(0x1000, 0x1010), (0x1010, 0x1020)]);
    assert_eq!(
        read.handlers,
        [(0x1000, 0x1080, 0x2018), (0x1010, 0x1080, 0x2018)]
    );
}

/// An exception table gives its whole entries: a stated size that ends
/// inside one, none, one past the section and a file cut inside one.
#[test]
fn an_exception_table_gives_its_whole_entries() {
    let entries = [(0x1000, 0x1010, PLAIN), (0x1010, 0x1020, PLAIN)];
    let first = [(0x1000, 0x1010)];
    let both = [(0x1000, 0x1010), (0x1010, 0x1020)];
    for (what, size, cut, want) in [
        ("whole", 24, 0, both.as_slice()),
        ("of no size", 0, 0, &[]),
        ("of half an entry", 11, 0, &[]),
        ("of an entry and a half", 23, 0, &first),
        ("past the end of the file", 0x7fff_ffff, 0, &both),
        ("cut before an entry's last byte", 24, 0x200 - 23, &first),
        ("cut after an entry", 24, 0x200 - 24, &both),
    ] {
        let read = stated(&entries, Some(size), cut);
        assert_eq!(read.functions, want, "a table {what}");
    }
}

/// Where the export table's strings begin in [`exports`].
const NAMES: usize = 0xa0;

/// Returns an export directory of ordinal base 5 and four address slots.
///
/// Slot 0 is `Alpha` at `0x1000`, slot 1 the forwarder `Fwd`, slot 2 empty
/// and slot 3 the code at `0x1010` no name points at.
fn exports() -> Vec<u8> {
    let at = |off: u32| TABLE + off;
    let mut b = vec![0u8; 0x200];
    for (off, v) in [
        (12, at(0x90)),
        (16, 5),
        (20, 4),
        (24, 2),
        (28, at(0x40)),
        (32, at(0x60)),
        (36, at(0x80)),
        (0x40, 0x1000),
        (0x44, at(0xc0)),
        (0x4c, 0x1010),
        (0x60, at(0xa0)),
        (0x64, at(0xb0)),
    ] {
        put32(&mut b, off, v);
    }
    put16(&mut b, 0x82, 1);
    b[0x90..0x96].copy_from_slice(b"T.dll\0");
    b[NAMES..NAMES + 6].copy_from_slice(b"Alpha\0");
    b[0xb0..0xb4].copy_from_slice(b"Fwd\0");
    b[0xc0..0xc7].copy_from_slice(b"U.Real\0");
    b
}

/// Returns what is read of [`exports`] with 32-bit words replaced: each export as
/// `(name, address relative to the image base, forwarder)`, and the notes on the
/// table.
fn exported(damage: &[(usize, u32)]) -> (Vec<(String, u64, bool)>, Vec<String>) {
    let mut table = exports();
    for &(at, v) in damage {
        put32(&mut table, at, v);
    }
    let p = load(image(EXPORT_DIR, vec![0; 0x200], table, 0x100));
    assert_eq!(p.headers.implausible_exports, None);
    let notes = p.headers.lenient.iter();
    let notes = notes.filter(|n| n.starts_with("the export table"));
    let read = p.symbols.iter();
    let read = read.filter_map(|s| match s.kind {
        SymbolKind::Export => Some((s.name.clone(), s.addr - IMAGE_BASE, false)),
        SymbolKind::Forwarder => Some((s.name.clone(), s.addr - IMAGE_BASE, true)),
        _ => None,
    });
    (read.collect(), notes.cloned().collect())
}

/// An export table's names, its forwarder and the code only an ordinal
/// names are read, and each damaged field costs only what it states.
#[test]
fn an_export_table_loses_only_what_is_damaged() {
    let alpha = ("Alpha", 0x1000, false);
    let forwarder = ("Fwd", 0x30c0, true);
    let unnamed = ("Ordinal_8", 0x1010, false);
    let by_ordinal = [
        ("Ordinal_5", 0x1000, false),
        ("Ordinal_6", 0x30c0, true),
        unnamed,
    ];
    for (what, damage, want) in [
        (
            "nothing",
            [].as_slice(),
            [alpha, forwarder, unnamed].as_slice(),
        ),
        (
            "two names of one ordinal",
            &[(0x80, 0)],
            &[alpha, ("Fwd", 0x1000, false), by_ordinal[1], unnamed],
        ),
        (
            "an ordinal past the addresses",
            &[(0x80, 0x0001_0009)],
            &[forwarder, by_ordinal[0], unnamed],
        ),
        (
            "a name nowhere",
            &[(0x60, NOWHERE)],
            &[("sub_1000", 0x1000, false), forwarder, unnamed],
        ),
        ("no names", &[(24, 0)], &by_ordinal),
        ("names nowhere", &[(32, NOWHERE)], &by_ordinal),
        ("ordinals nowhere", &[(36, NOWHERE)], &by_ordinal),
        ("addresses nowhere", &[(28, NOWHERE)], &[]),
        ("no addresses", &[(20, 0)], &[]),
        ("fewer addresses than ordinals", &[(20, 1)], &[alpha]),
    ] {
        let (read, _) = exported(damage);
        let read: Vec<_> = read
            .iter()
            .map(|(n, at, f)| (n.as_str(), *at, *f))
            .collect();
        assert_eq!(read, want, "{what}");
    }
}

/// An export table says how many of its names and addresses the file lacks, and
/// nothing when it holds them all.
#[test]
fn a_damaged_export_table_says_what_is_missing() {
    let names = |lost: u32| {
        format!(
            "the export table states 2 names, {lost} of them with no name, ordinal or address in the file: a function left without a name is listed by its ordinal"
        )
    };
    let addresses =
        "the export table states 4 addresses, the file holds 0: the others are not listed";
    for (what, damage, want) in [
        ("nothing", (24, 2), vec![]),
        ("no names", (24, 0), vec![]),
        ("names nowhere", (32, NOWHERE), vec![names(2)]),
        ("ordinals nowhere", (36, NOWHERE), vec![names(2)]),
        ("an ordinal past the addresses", (0x80, 9), vec![names(1)]),
        (
            "addresses nowhere",
            (28, NOWHERE),
            vec![names(2), addresses.to_owned()],
        ),
    ] {
        assert_eq!(exported(&[damage]).1, want, "{what}");
    }
}

/// Returns the imports read of a table of two descriptors with 32-bit
/// words replaced, as `(name, slot relative to the image base)`.
///
/// `K.dll` states a lookup table, of ordinal 7 and the name `Foo`, and its
/// address table is bound; `W.dll` states only its address table, of the
/// name `Bar`.
fn imported(damage: &[(usize, u32)], size: u32) -> Vec<(String, u64)> {
    let at = |off: u32| TABLE + off;
    let mut b = vec![0u8; 0x200];
    for (off, v) in [
        (0, at(0x80)),
        (12, at(0x60)),
        (16, at(0xa0)),
        (32, at(0x68)),
        (36, at(0xc0)),
    ] {
        put32(&mut b, off, v);
    }
    b[0x60..0x66].copy_from_slice(b"K.dll\0");
    b[0x68..0x6e].copy_from_slice(b"W.dll\0");
    put64(&mut b, 0x80, (1 << 63) | 7);
    put64(&mut b, 0x88, u64::from(at(0xe0)));
    put64(&mut b, 0xa0, 0x7ff8_0000_1000);
    put64(&mut b, 0xa8, 0x7ff8_0000_2000);
    put64(&mut b, 0xc0, u64::from(at(0xe8)));
    b[0xe2..0xe6].copy_from_slice(b"Foo\0");
    b[0xea..0xee].copy_from_slice(b"Bar\0");
    for &(off, v) in damage {
        put32(&mut b, off, v);
    }
    let p = load(image(IMPORT_DIR, vec![0; 0x200], b, size));
    p.symbols
        .iter()
        .filter(|s| s.kind == SymbolKind::Import)
        .map(|s| (s.name.clone(), s.addr - IMAGE_BASE))
        .collect()
}

/// An import table's names and ordinals sit at their slots, and each
/// damaged field costs only what it states.
#[test]
fn an_import_table_loses_only_what_is_damaged() {
    let by_ordinal = ("K.dll!k_ord7", 0x30a0);
    let foo = ("K.dll!Foo", 0x30a8);
    let bar = ("W.dll!Bar", 0x30c0);
    let sound = [by_ordinal, foo, bar];
    for (what, damage, size, want) in [
        ("nothing", [].as_slice(), 60, sound.as_slice()),
        ("a size of zero", &[], 0, &sound),
        ("a size of half a descriptor", &[], 10, &sound),
        (
            "bits over an ordinal",
            &[(0x80, 0x0001_2345)],
            60,
            &[("K.dll!k_ord9029", 0x30a0), foo, bar],
        ),
        (
            "a name nowhere",
            &[(0x88, NOWHERE)],
            60,
            &[by_ordinal, ("K.dll!(unnamed)", 0x30a8), bar],
        ),
        (
            "a module nowhere",
            &[(12, NOWHERE)],
            60,
            &[
                ("(unnamed)!_unnamed__ord7", 0x30a0),
                ("(unnamed)!Foo", 0x30a8),
                bar,
            ],
        ),
        ("an address table nowhere", &[(16, NOWHERE)], 60, &[bar]),
        ("an empty lookup table", &[(0x80, 0), (0x84, 0)], 60, &[bar]),
        ("no module", &[(12, 0)], 60, &[]),
        ("no second module", &[(32, 0)], 60, &[by_ordinal, foo]),
    ] {
        let read = imported(damage, size);
        let read: Vec<_> = read.iter().map(|(n, at)| (n.as_str(), *at)).collect();
        assert_eq!(read, want, "{what}");
    }
}

/// Section rows that overlap or are empty all stay in the table as they
/// state themselves, and an address two rows hold reads from the first of
/// them that has file bytes.
#[test]
fn overlapping_and_empty_rows_keep_what_they_state() {
    let filled = |byte: u8| vec![byte; 0x200];
    let bytes = pe(
        &[
            Sec {
                vsize: 0x1000,
                ..Sec::sound(".bss", 0x1000, Vec::new(), DATA)
            },
            Sec::sound(".a", 0x1000, filled(0xaa), CODE),
            Sec::sound(".b", 0x1100, filled(0xbb), CODE),
            Sec {
                vsize: 0,
                ..Sec::sound(".c", 0x3000, filled(0xcc), DATA)
            },
            Sec::sound(".none", 0x4000, Vec::new(), DATA),
        ],
        &[],
    );
    let p = load(bytes);
    let headers = u64::try_from(HEADERS).expect("fits");
    let rows = p.sections.iter();
    let rows: Vec<(&str, u64, u64, u64, u64)> = rows
        .map(|s| {
            let rva = s.va.0 - IMAGE_BASE;
            (s.name.as_str(), rva, s.vsize, s.file_off.0, s.file_size)
        })
        .collect();
    assert_eq!(
        rows,
        [
            (".bss", 0x1000, 0x1000, headers, 0),
            (".a", 0x1000, 0x200, headers, 0x200),
            (".b", 0x1100, 0x200, headers + 0x200, 0x200),
            (".c", 0x3000, 0, headers + 0x400, 0x200),
            (".none", 0x4000, 0, headers + 0x600, 0),
        ]
    );
    assert_eq!(p.headers.dropped_sections, 0);
    let read = |rva: u64| p.read_va(IMAGE_BASE + rva, 1);
    assert_eq!(read(0x10ff), Some([0xaa].as_slice()));
    assert_eq!(read(0x1100), Some([0xaa].as_slice()));
    assert_eq!(read(0x1200), Some([0xbb].as_slice()));
    assert_eq!(read(0x1300), None, "only the row without bytes holds it");
    assert_eq!(read(0x31ff), Some([0xcc].as_slice()));
    assert_eq!(read(0x4000), None);
}
