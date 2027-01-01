//! The tables an ELF's section headers and dynamic section name, each sound
//! and with one kind of damage at a time.
//!
//! They are the build id's note, the symbol table, the needed libraries, and
//! the dynamic relocations of arm64, of entries without an addend and of
//! `DT_RELR`.
//!
//! Every answer is written out, so a reader that takes a damaged entry for
//! a sound one, or drops a sound entry beside a damaged one, fails here.

#![expect(
    clippy::missing_panics_doc,
    clippy::expect_used,
    reason = "assertions are the point of a test"
)]

use std::path::PathBuf;

use crate::elfgen::{
    self, A, AX, DYNAMIC, DYNSYM, EM_X86_64, ET_DYN, ET_EXEC, PROGBITS, RELA, RELR, STRTAB, SYMTAB,
    Sec, WA,
};
use borer_engine::num::from_usize;
use borer_engine::program::{Program, SymbolKind};

/// `EM_AARCH64`.
const EM_AARCH64: u16 = 183;
/// Where `.text` maps.
const TEXT: u64 = 0x1000;
/// Where the pointers a relocation writes map.
const DATA: u64 = 0x2000;
/// Where the table under test lies.
const TABLE: u64 = 0x3000;
/// An address nothing maps.
const NOWHERE: u64 = 0x9000_0000;

/// Loads `bytes`.
fn load(bytes: Vec<u8>) -> Program {
    Program::from_bytes(PathBuf::from("tables.elf"), bytes).expect("the image loads")
}

/// Returns a `.text` of 0x40 `ret` bytes at [`TEXT`].
fn text() -> Sec {
    Sec::new(".text", PROGBITS, AX, TEXT, vec![0xc3; 0x40])
}

/// Returns a file offset or a size as an index.
fn index(v: u64) -> usize {
    usize::try_from(v).expect("a test offset fits")
}

/// Overwrites the 64-bit field `field` bytes into section header `section`,
/// counting the null section as 0.
fn put_header(bytes: &mut [u8], section: usize, field: usize, v: u64) {
    let table = bytes[0x28..0x30].try_into().expect("eight bytes");
    let at = index(u64::from_le_bytes(table)) + section * 64 + field;
    bytes[at..at + 8].copy_from_slice(&v.to_le_bytes());
}

/// Returns a note, its name and descriptor padded to four bytes.
///
/// The section states an alignment of eight, so an owner of four or twelve
/// bytes keeps the two paddings the same.
fn note(owner: &[u8], kind: u32, desc: &[u8]) -> Vec<u8> {
    let mut b = Vec::new();
    for v in [owner.len(), desc.len()] {
        b.extend(u32::try_from(v).expect("fits").to_le_bytes());
    }
    b.extend(kind.to_le_bytes());
    for part in [owner, desc] {
        b.extend(part);
        b.resize(b.len().next_multiple_of(4), 0);
    }
    b
}

/// Returns the debug id read of a file whose `.note.gnu.build-id` holds
/// `notes`.
fn build_id(notes: Vec<u8>) -> Option<String> {
    /// `SHT_NOTE`.
    const NOTES: u32 = 7;
    let secs = [
        text(),
        Sec::new(".note.gnu.build-id", NOTES, A, TABLE, notes),
    ];
    let p = load(elfgen::build(ET_EXEC, EM_X86_64, TEXT, &secs));
    p.headers.debug_id
}

/// The build id is the GNU note of its kind, found past other notes, and a
/// note whose stated sizes its section cannot hold, or of no id, names none.
#[test]
fn a_build_id_is_read_from_its_own_note() {
    /// `NT_GNU_BUILD_ID`.
    const BUILD_ID: u32 = 3;
    let digest: Vec<u8> = (0..20).collect();
    let id = note(b"GNU\0", BUILD_ID, &digest);
    let sized = |at: usize, v: u32| {
        let mut b = id.clone();
        b[at..at + 4].copy_from_slice(&v.to_le_bytes());
        b
    };
    let stated = Some("build-id 000102030405060708090a0b0c0d0e0f10111213");
    for (what, notes, want) in [
        ("alone", id.clone(), stated),
        (
            "after another kind",
            [note(b"GNU\0", 5, &[0; 16]), id.clone()].concat(),
            stated,
        ),
        (
            "after another owner's",
            [note(b"Acme Linker\0", BUILD_ID, &[9; 8]), id.clone()].concat(),
            stated,
        ),
        ("of another owner", note(b"GNX\0", BUILD_ID, &digest), None),
        ("of another kind", note(b"GNU\0", 4, &digest), None),
        ("a name of all ones", sized(0, u32::MAX), None),
        ("a descriptor of all ones", sized(4, u32::MAX), None),
        ("a descriptor past the file", sized(4, 0x10_0000), None),
        ("a descriptor past its section", sized(4, 21), None),
        ("a descriptor of no size", sized(4, 0), None),
        (
            "after one of no size",
            [note(b"GNU\0", BUILD_ID, &[]), id.clone()].concat(),
            stated,
        ),
        ("nothing", Vec::new(), None),
    ] {
        assert_eq!(build_id(notes).as_deref(), want, "{what}");
    }
}

/// An id of 32 bytes is shown whole, a longer one by its first 32 bytes and its
/// length, so it cannot fill an answer.
#[test]
fn a_long_build_id_is_cut_and_states_its_length() {
    /// `NT_GNU_BUILD_ID`.
    const BUILD_ID: u32 = 3;
    let head = "ab".repeat(32);
    for (len, want) in [
        (32, format!("build-id {head}")),
        (33, format!("build-id {head}... (33 bytes)")),
        (40_000, format!("build-id {head}... (40000 bytes)")),
    ] {
        let notes = note(b"GNU\0", BUILD_ID, &vec![0xab; len]);
        assert_eq!(build_id(notes), Some(want), "{len} bytes");
    }
}

/// Where [`symbols`] places its string table.
const STRINGS: u64 = 0x3100;

/// A symbol's name, address and kind.
type Named = (String, u64, SymbolKind);

/// Returns the symbols and the function ranges read of a file with the
/// functions `alpha`, 16 bytes, and `beta`, of no size, and the object
/// `table`, `damage` done to its bytes.
fn symbols(damage: impl FnOnce(&mut [u8])) -> (Vec<Named>, Vec<(u64, u64)>) {
    let table = [
        elfgen::sym(0, 0, 0, 0),
        elfgen::sym_sized(1, 0x12, 1, 0x1000, 0x10),
        elfgen::sym_sized(7, 0x12, 1, 0x1020, 0),
        elfgen::sym_sized(12, 0x11, 2, 0x2000, 8),
    ];
    let mut secs = [
        text(),
        Sec::new(".data", PROGBITS, WA, DATA, vec![0; 0x20]),
        Sec::new(".symtab", SYMTAB, 0, TABLE, table.concat()),
        Sec::new(
            ".strtab",
            STRTAB,
            0,
            STRINGS,
            b"\0alpha\0beta\0table\0".to_vec(),
        ),
    ];
    secs[2].link = 4;
    secs[2].info = 1;
    secs[2].entsize = 24;
    let mut bytes = elfgen::build(ET_EXEC, EM_X86_64, TEXT, &secs);
    damage(&mut bytes);
    let p = load(bytes);
    let named = p.symbols.into_iter().map(|s| (s.name, s.addr, s.kind));
    (named.collect(), p.function_ranges)
}

/// A symbol table names its functions and objects, a symbol's bad name
/// costs that name alone, and a table whose place, entry size or string
/// table cannot be true names nothing.
#[test]
fn a_symbol_table_loses_only_what_is_damaged() {
    /// `.symtab`'s and `.strtab`'s section headers.
    const HEADERS: [usize; 2] = [3, 4];
    let sound = |name: &str| match name {
        "table" => (name.to_owned(), 0x2000, SymbolKind::Data),
        "beta" => (name.to_owned(), 0x1020, SymbolKind::Local),
        _ => (name.to_owned(), 0x1000, SymbolKind::Local),
    };
    let [alpha, beta, table] = ["alpha", "beta", "table"].map(sound);
    let ranges = vec![(0x1000, 0x1010)];
    let (named, functions) = symbols(|_| ());
    assert_eq!(named, [alpha.clone(), beta.clone(), table.clone()]);
    assert_eq!(functions, ranges);

    let name_at = |symbol: usize| index(TABLE) + 24 * symbol;
    let (named, functions) = symbols(|b| {
        b[name_at(1)..][..4].copy_from_slice(&0x7fff_ffffu32.to_le_bytes());
    });
    assert_eq!(named, [beta.clone(), table], "a name past the strings");
    assert!(functions.is_empty(), "{functions:x?}");

    let (named, functions) = symbols(|b| put_header(b, HEADERS[0], 32, 24 * 3 + 23));
    assert_eq!(named, [alpha, beta], "a table cut inside its last entry");
    assert_eq!(functions, ranges);

    for (what, section, field, v) in [
        ("a table past the file", HEADERS[0], 24, 0x10_0000),
        ("entries of no size", HEADERS[0], 56, 0),
        ("no entries", HEADERS[0], 32, 0),
        ("no string table", HEADERS[0], 40, 0),
        ("a string table there is not", HEADERS[0], 40, 99),
        ("strings of no size", HEADERS[1], 32, 0),
    ] {
        let (named, functions) = symbols(|b| put_header(b, section, field, v));
        assert!(named.is_empty(), "{what}: {named:x?}");
        assert!(functions.is_empty(), "{what}: {functions:x?}");
    }
}

/// Returns the libraries read of a dynamic table of `rows`, `size` bytes of
/// it stated by its segment.
fn libraries(rows: &[(u64, u64)], size: Option<u64>) -> Vec<String> {
    let secs = [
        text(),
        Sec::new(
            ".dynstr",
            STRTAB,
            A,
            STRINGS,
            b"\0liba.so\0libb.so\0".to_vec(),
        ),
        Sec::new(".dynamic", DYNAMIC, WA, TABLE, elfgen::dynamic(rows)),
    ];
    let mut bytes = elfgen::build(ET_DYN, EM_X86_64, TEXT, &secs);
    if let Some(size) = size {
        bytes[0x78 + 32..0x78 + 40].copy_from_slice(&size.to_le_bytes());
    }
    load(bytes).headers.libraries
}

/// A dynamic table names the needed libraries up to its end, and one it
/// cannot spell is left out beside the others.
#[test]
fn a_dynamic_table_ends_where_it_says() {
    /// `DT_NEEDED`.
    const NEEDED: u64 = 1;
    let strings = [(5, STRINGS), (10, 17)];
    let [first, second] = [(NEEDED, 1), (NEEDED, 9)];
    let row = 16;
    for (what, rows, size, want) in [
        (
            "whole",
            [first, second],
            None,
            ["liba.so", "libb.so"].as_slice(),
        ),
        (
            "a name past the strings",
            [(NEEDED, 0x7fff), second],
            None,
            &["libb.so"],
        ),
        ("an end before a row", [first, (0, 0)], None, &["liba.so"]),
        (
            "no end",
            [first, second],
            Some(4 * row),
            &["liba.so", "libb.so"],
        ),
        (
            "a cut row",
            [first, second],
            Some(4 * row - 1),
            &["liba.so"],
        ),
        ("no rows", [first, second], Some(0), &[]),
        (
            "a size past the file",
            [first, second],
            Some(0x10_0000),
            &[],
        ),
    ] {
        let rows = [strings[0], strings[1], rows[0], rows[1]];
        assert_eq!(libraries(&rows, size), want, "{what}");
    }
    let unsized_strings = [strings[0], first, second];
    assert!(libraries(&unsized_strings, None).is_empty());
}

/// Returns a shared object of `machine` whose words at [`DATA`] hold
/// `words`, whose dynamic table is `rows`, and whose relocations, `table`
/// of section type `kind`, lie at [`TABLE`].
///
/// Symbol 1 is the import `puts`, symbol 2 the function `helper` at
/// `0x1020`. The segment is longer in memory than the file, as one with `.bss` is.
fn relocated(
    machine: u16,
    words: &[(usize, u64)],
    rows: &[(u64, u64)],
    (kind, table): (u32, Vec<u8>),
) -> Program {
    let mut data = vec![0u8; 0x400];
    for &(at, v) in words {
        data[at..at + 8].copy_from_slice(&v.to_le_bytes());
    }
    let names = b"\0puts\0helper\0".to_vec();
    let symbols = [
        elfgen::sym(0, 0, 0, 0),
        elfgen::sym(1, 0x12, 0, 0),
        elfgen::sym(6, 0x12, 1, 0x1020),
    ];
    let mut stated = vec![(5, STRINGS), (10, 13), (6, 0x3200), (11, 24)];
    stated.extend(rows);
    let secs = [
        text(),
        Sec::new(".data", PROGBITS, WA, DATA, data),
        Sec::new(".relocs", kind, A, TABLE, table),
        Sec::new(".dynstr", STRTAB, A, STRINGS, names),
        Sec::new(".dynsym", DYNSYM, A, 0x3200, symbols.concat()),
        Sec::new(".dynamic", DYNAMIC, WA, 0x3300, elfgen::dynamic(&stated)),
    ];
    let mut bytes = elfgen::build(ET_DYN, machine, TEXT, &secs);
    bytes[0x68..0x70].copy_from_slice(&0x1_0000u64.to_le_bytes());
    load(bytes)
}

/// A dynamic table whose address the file holds no byte of gives nothing, says
/// so, and costs no other table.
///
/// Neither the header at the start of the file is read for it nor, when its
/// segment is longer in memory, the section headers behind the segment.
#[test]
fn an_unmapped_dynamic_table_is_not_read() {
    /// `R_X86_64_64`, `R_X86_64_RELATIVE` and `R_X86_64_JUMP_SLOT`.
    const TYPES: [u32; 3] = [1, 8, 7];
    /// `DT_STRTAB`, `DT_SYMTAB`, `DT_RELA`, `DT_REL`, `DT_JMPREL`, `DT_GNU_HASH` and
    /// `DT_HASH`.
    const PLACES: [u64; 7] = [5, 6, 7, 17, 23, 0x6fff_fef5, 4];
    /// An address of the segment past its bytes in the file, at whose offset the file
    /// holds section headers.
    const PAST: u64 = 0x3480;
    let table = [
        elfgen::rela(DATA, 0, TYPES[1], 0x1010),
        elfgen::rela(DATA + 8, 2, TYPES[0], 0),
        elfgen::rela(DATA + 0x10, 1, TYPES[2], 0),
    ]
    .concat();
    let read = |unmapped: Option<u64>, nowhere: u64| {
        let mut rows = vec![(1, 1), (7, TABLE), (8, 72), (9, 24)];
        if let Some(tag @ (17 | 23)) = unmapped {
            rows.extend([
                (tag, nowhere),
                (if tag == 17 { 18 } else { 2 }, 0x40),
                (20, 7),
            ]);
        } else if let Some(tag) = unmapped {
            rows.push((tag, nowhere));
        }
        let p = relocated(EM_X86_64, &[], &rows, (RELA, table.clone()));
        let named = p.symbols.iter().map(|s| s.name.clone());
        let mut named: Vec<String> = named.collect();
        named.sort();
        (
            p.headers.libraries.clone(),
            named,
            p.relocated_words(),
            table_notes(&p),
        )
    };
    let note = |name: &str| {
        vec![format!(
            "the dynamic section's {name} lies at no address the file maps: it is not read"
        )]
    };
    let libraries = vec!["puts".to_owned()];
    let symbols = vec!["helper".to_owned(), "puts".to_owned()];
    let words = vec![DATA, DATA + 8];
    let whole = (libraries.clone(), symbols.clone(), words.clone(), vec![]);
    assert_eq!(read(None, 0), whole);
    for nowhere in [NOWHERE, PAST] {
        let [strings, named, rela, rel, plt, gnu, hash] =
            PLACES.map(|tag| read(Some(tag), nowhere));
        assert_eq!(
            strings,
            (vec![], vec![], words.clone(), note("string table"))
        );
        assert_eq!(
            named,
            (libraries.clone(), vec![], vec![DATA], note("symbol table"))
        );
        assert_eq!(rela.0, libraries);
        assert_eq!(rela.2, Vec::<u64>::new());
        assert_eq!(rela.3, note("table of relocations with addends"));
        let kept = |name| {
            (
                libraries.clone(),
                symbols.clone(),
                words.clone(),
                note(name),
            )
        };
        assert_eq!(rel, kept("table of relocations without addends"));
        assert_eq!(plt, kept("table of PLT relocations"));
        let counts = |name| {
            let mut read = kept(name);
            read.3[0].push_str(", and an export that no relocation names may be missing");
            read
        };
        assert_eq!(gnu, counts("GNU hash table"));
        assert_eq!(hash, counts("hash table"));
    }
}

/// Returns the notes on the tables the dynamic section of `p` names.
fn table_notes(p: &Program) -> Vec<String> {
    let notes = p.headers.lenient.iter();
    let notes = notes.filter(|n| n.starts_with("the dynamic section's"));
    notes.cloned().collect()
}

/// Returns the note on a dynamic table that runs past its segment.
fn past(name: &str, what: &str) -> [String; 1] {
    [format!(
        "the dynamic section's {name} runs past the bytes its segment has in the file: {what}"
    )]
}

/// A string table that states a size past its segment's bytes is read up to the next
/// table, whatever a name in it holds, and up to the first bytes that are no text when
/// no table follows.
#[test]
fn a_string_table_past_the_bytes_of_its_segment_is_cut() {
    /// The symbols `puts` and `helper` of [`relocated`], and the counts of a hash table,
    /// both before the strings.
    const BEFORE: [(usize, u64); 4] = [
        (0x100, (3 << 32) | 1),
        (0x218, (0x12 << 32) | 1),
        (0x230, (1 << 48) | (0x12 << 32) | 6),
        (0x238, 0x1020),
    ];
    let names = |rest: &[u8]| [&b"\0puts\0helper\0"[..], rest].concat();
    let (hash, symbols) = ((4, DATA + 0x100), (6, DATA + 0x200));
    for (table, rows, library, read) in [
        (
            names(b"\xe9t\xe9\0libz\0"),
            vec![(1, 17), hash],
            "libz",
            0x200,
        ),
        (names(b"\xff\xfe"), vec![(1, 1), hash, symbols], "puts", 13),
    ] {
        let rows = [&[(5, TABLE), (10, 0x8000)][..], &rows].concat();
        let p = relocated(EM_X86_64, &BEFORE, &rows, (PROGBITS, table));
        let mut named: Vec<_> = p.symbols.iter().map(|s| s.name.clone()).collect();
        named.sort();
        assert_eq!(named, ["helper", "puts"], "{library}");
        assert_eq!(p.headers.libraries, [library]);
        let what = format!("the first {read} of its 32768 bytes are read");
        assert_eq!(table_notes(&p), past("string table", &what));
    }
}

/// The size of a string table is cut in a 32-bit and in a big-endian file too, whose
/// dynamic sections state it in fields of their own.
#[test]
fn a_string_table_is_cut_in_each_class_and_byte_order() {
    /// Where the dynamic section lies, behind the strings and the address after them.
    const DYNAMIC_AT: usize = 0x180;
    for (word, big, machine) in [(4, false, 3u64), (8, true, 21), (4, true, 20)] {
        let mut bytes = vec![0u8; 0x1d8];
        let mut put = |at: usize, size: usize, v: u64| {
            let field = &mut bytes[at..at + size];
            if big {
                field.copy_from_slice(&v.to_be_bytes()[8 - size..]);
            } else {
                field.copy_from_slice(&v.to_le_bytes()[..size]);
            }
        };
        let [header, segment] = if word == 8 { [64, 56] } else { [52, 32] };
        for (at, v) in [(16, 3), (18, machine)] {
            put(at, 2, v);
        }
        put(20, 4, 1);
        put(24 + word, word, 64);
        let sizes = 24 + 3 * word + 4;
        for (at, v) in [(0, header), (2, segment), (4, 2)] {
            put(sizes + at, 2, v);
        }
        let whole = (1, 0, 0x1d8);
        let rows = [(5, 0x100), (10, 0x8000), (6, 0x140), (1, 1), (0, 0)];
        let dynamic = (2, DYNAMIC_AT, 2 * word * rows.len());
        let mut at = 64;
        for (kind, start, size) in [whole, dynamic] {
            let (start, size) = (from_usize(start), from_usize(size));
            put(at, 4, kind);
            put(if word == 8 { at + 4 } else { at + 24 }, 4, 5);
            let fields = if word == 8 { at + 8 } else { at + 4 };
            for (k, v) in [start, start, start, size, size].into_iter().enumerate() {
                put(fields + k * word, word, v);
            }
            at += index(segment);
        }
        for (k, (tag, v)) in rows.into_iter().enumerate() {
            put(DYNAMIC_AT + 2 * k * word, word, tag);
            put(DYNAMIC_AT + (2 * k + 1) * word, word, v);
        }
        let class = if word == 8 { 2 } else { 1 };
        let order = if big { 2 } else { 1 };
        bytes[..7].copy_from_slice(&[0x7f, b'E', b'L', b'F', class, order, 1]);
        bytes[0x100..0x106].copy_from_slice(b"\0puts\0");
        let p = load(bytes);
        assert_eq!(p.headers.libraries, ["puts"], "{word} {big}");
        let what = "the first 64 of its 32768 bytes are read";
        assert_eq!(table_notes(&p), past("string table", what));
    }
}

/// A relocation table that states a size past its segment's bytes is not read, and says
/// so: the names and the symbols behind it would read as entries that name symbols the
/// file does not have.
#[test]
fn a_relocation_table_past_the_bytes_of_its_segment_is_not_read() {
    for (name, rows) in [
        (
            "table of relocations with addends",
            vec![(7, TABLE), (8, 0x8000), (9, 24)],
        ),
        (
            "table of PLT relocations",
            vec![(23, TABLE), (2, 0x7fff_ffff), (20, 7)],
        ),
    ] {
        let table = elfgen::rela(DATA, 0, 8, 0x1010);
        let hash = (4, DATA + 0x100);
        let rows = [&[(1, 1), hash][..], &rows].concat();
        let counts = [(0x100, (3 << 32) | 1)];
        let p = relocated(EM_X86_64, &counts, &rows, (RELA, table));
        let mut named: Vec<_> = p.symbols.iter().map(|s| s.name.clone()).collect();
        named.sort();
        assert_eq!(named, ["helper", "puts"], "{name}");
        assert_eq!(p.headers.libraries, ["puts"], "{name}");
        assert_eq!(p.relocated_words(), Vec::<u64>::new(), "{name}");
        assert_eq!(table_notes(&p), past(name, "it is not read"));
    }
}

/// A hash table the file does not hold costs no export while the other one, which
/// counts the symbols too, is there.
#[test]
fn a_lost_hash_table_beside_a_sound_one_loses_no_export() {
    /// One bucket and three symbols.
    const COUNTS: [u32; 6] = [1, 3, 0, 0, 0, 0];
    let table = COUNTS.map(u32::to_le_bytes).concat();
    let rows = [(0x6fff_fef5, NOWHERE), (4, TABLE)];
    let p = relocated(EM_X86_64, &[], &rows, (PROGBITS, table));
    assert!(p.symbols.iter().any(|s| s.name == "helper"));
    let note =
        "the dynamic section's GNU hash table lies at no address the file maps: it is not read";
    assert_eq!(table_notes(&p), [note]);
}

/// A relocation inside the dynamic section leaves its other rows as the file has them,
/// also those kept from the parser for a table the file does not hold.
#[test]
fn a_relocated_dynamic_section_keeps_what_the_parse_was_not_shown() {
    /// Where the value of the `DT_DEBUG` row maps.
    const DEBUG: u64 = 0x3388;
    /// Where the tag of the `DT_GNU_HASH` row maps.
    const HASH: u64 = 0x3390;
    /// Where the value of the `DT_RELSZ` row maps.
    const SIZE: u64 = 0x33b8;
    let rows = [
        (1, 1),
        (7, TABLE),
        (8, 24),
        (9, 24),
        (21, 0),
        (0x6fff_fef5, NOWHERE),
        (17, NOWHERE),
        (18, 0x40),
    ];
    let table = elfgen::rela(DEBUG, 0, 8, 0x1010);
    let p = relocated(EM_X86_64, &[], &rows, (RELA, table));
    assert_eq!(p.relocated_words(), [DEBUG]);
    assert_eq!(
        [DEBUG, HASH, SIZE].map(|va| word(&p, va)),
        [0x1010, 0x6fff_fef5, 0x40]
    );
}

/// Returns the word the image holds at `va`.
fn word(p: &Program, va: u64) -> u64 {
    let held = p.read_va(va, 8).expect("the word is mapped");
    u64::from_le_bytes(held.try_into().expect("eight bytes"))
}

/// Returns the summary's relocation line up to the reasons of a refusal,
/// empty when there is none.
fn line(p: &Program) -> String {
    let summary = p.summary();
    let line = summary.lines().find(|l| l.starts_with("relocs:"));
    let line = line.unwrap_or_default();
    let end = line.find(" (").unwrap_or(line.len());
    line[..end].to_owned()
}

/// Returns the addresses of the imports called `puts`.
fn puts_slots(p: &Program) -> Vec<u64> {
    let puts = p.symbols.iter();
    let puts = puts.filter(|s| s.kind == SymbolKind::Import && s.name == "puts");
    puts.map(|s| s.addr).collect()
}

/// arm64's relocations add their addend to a symbol, in a GOT slot too, and
/// its copies, thread-local and indirect ones are left alone.
#[test]
fn arm64_relocations_add_their_addend() {
    let table = [
        elfgen::rela(DATA, 0, 1027, 0x1010),
        elfgen::rela(DATA + 8, 2, 257, 4),
        elfgen::rela(DATA + 0x10, 2, 1025, 8),
        elfgen::rela(DATA + 0x18, 1, 1026, 0),
        elfgen::rela(DATA + 0x20, 1, 1024, 0),
        elfgen::rela(DATA + 0x28, 0, 1030, 0x10),
        elfgen::rela(DATA + 0x30, 0, 1032, 0x1020),
    ];
    let rows = [(7, TABLE), (8, 7 * 24), (9, 24)];
    let p = relocated(EM_AARCH64, &[], &rows, (RELA, table.concat()));
    let read = [0, 8, 0x10, 0x18, 0x20, 0x28, 0x30].map(|at| word(&p, DATA + at));
    assert_eq!(read, [0x1010, 0x1024, 0x1028, 0, 0, 0, 0]);
    assert_eq!(p.relocated_words(), [DATA, DATA + 8]);
    assert_eq!(puts_slots(&p), [DATA + 0x18]);
    assert_eq!(
        line(&p),
        "relocs:  4 dynamic relocation(s) applied to the image"
    );
}

/// An entry without an addend adds what its word holds: a relative one
/// reads as the file has it, an absolute one as the symbol plus the word.
#[test]
fn a_relocation_without_an_addend_adds_the_word_it_writes() {
    /// `SHT_REL`.
    const REL: u32 = 9;
    let table: Vec<u8> = [(DATA, 0, 8), (DATA + 8, 2, 1), (DATA + 0x10, 2, 6)]
        .into_iter()
        .flat_map(|(at, sym, kind)| elfgen::rela(at, sym, kind, 0).into_iter().take(16))
        .collect();
    let words = [(0, 0x1010), (8, 4), (0x10, 0x5555)];
    let rows = [(17, TABLE), (18, 3 * 16), (19, 16)];
    let p = relocated(EM_X86_64, &words, &rows, (REL, table));
    let read = [0, 8, 0x10].map(|at| word(&p, DATA + at));
    assert_eq!(read, [0x1010, 0x1024, 0x1020]);
    assert_eq!(p.relocated_words(), [DATA, DATA + 8]);
    assert_eq!(
        line(&p),
        "relocs:  3 dynamic relocation(s) applied to the image"
    );
}

/// A relocation table that ends inside an entry applies the entries before
/// it, and one of no size or that nothing maps applies none.
#[test]
fn a_relocation_table_applies_its_whole_entries() {
    let table = [
        elfgen::rela(DATA, 0, 8, 0x1010),
        elfgen::rela(DATA + 8, 0, 8, 0x1020),
    ]
    .concat();
    for (what, at, size, want) in [
        ("whole", TABLE, 48, [DATA, DATA + 8].as_slice()),
        ("cut inside an entry", TABLE, 47, &[DATA]),
        ("of no size", TABLE, 0, &[]),
        ("past the file", TABLE, 0x10_0000, &[]),
    ] {
        let rows = [(7, at), (8, size), (9, 24)];
        let p = relocated(EM_X86_64, &[], &rows, (RELA, table.clone()));
        assert_eq!(p.relocated_words(), want, "a table {what}");
    }
}

/// A `DT_RELR` table's addresses and bitmaps decode to the words they
/// state, and a damaged table or entry is refused and counted.
#[test]
fn a_relr_table_loses_only_what_is_damaged() {
    /// `DT_RELRSZ` and `DT_RELRENT`.
    const TAGS: [u64; 2] = [35, 37];
    let applied = |n: usize| format!("relocs:  {n} dynamic relocation(s) applied to the image");
    let refused = |n: usize, m: usize| format!("{}; {m} refused", applied(n));
    for (what, words, size, entry, want, said) in [
        (
            "an address alone",
            [DATA, DATA + 0x20],
            16,
            8,
            [DATA, DATA + 0x20].as_slice(),
            applied(2),
        ),
        (
            "a bitmap",
            [DATA, 0b1011],
            16,
            8,
            &[DATA, DATA + 8, DATA + 0x18],
            applied(3),
        ),
        ("an empty bitmap", [DATA, 1], 16, 8, &[DATA], applied(1)),
        ("a cut entry", [DATA, DATA + 8], 15, 8, &[DATA], applied(1)),
        (
            "an address twice",
            [DATA, DATA],
            16,
            8,
            &[DATA],
            refused(1, 1),
        ),
        (
            "an address nowhere",
            [DATA, NOWHERE],
            16,
            8,
            &[DATA],
            refused(1, 1),
        ),
        (
            "a bitmap first",
            [0b11, DATA],
            16,
            8,
            &[DATA],
            refused(1, 1),
        ),
        (
            "entries of four bytes",
            [DATA, DATA + 8],
            16,
            4,
            &[],
            refused(0, 1),
        ),
        (
            "a size past its section",
            [DATA, DATA + 8],
            0x2000,
            8,
            &[],
            refused(0, 1),
        ),
        ("no size", [DATA, DATA + 8], 0, 8, &[], String::new()),
    ] {
        let table = words.iter().flat_map(|w| w.to_le_bytes()).collect();
        let rows = [(36, TABLE), (TAGS[0], size), (TAGS[1], entry)];
        let p = relocated(EM_X86_64, &[], &rows, (RELR, table));
        assert_eq!(p.relocated_words(), want, "{what}");
        assert_eq!(line(&p), said, "{what}");
    }
    let far = [DATA, 1, 0b11].map(u64::to_le_bytes).concat();
    let p = relocated(EM_X86_64, &[], &[(36, TABLE), (35, 24)], (RELR, far));
    assert_eq!(
        p.relocated_words(),
        [DATA, DATA + 8 + 63 * 8],
        "an empty bitmap passes over 63 words, and a table need not state its entry size"
    );
}
