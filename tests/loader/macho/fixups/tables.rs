//! The tables a Mach-O's load commands name, each sound and with one kind
//! of damage at a time.
//!
//! They are the chained fixups' starts, imports and pointer formats, the
//! dyld info opcodes, the function starts and the extent of the code
//! signature.
//!
//! Every answer is written out, so a reader that takes a damaged entry for
//! a sound one, or drops a sound entry beside a damaged one, fails here.

use super::{
    DATA, LC_DYLD_CHAINED_FIXUPS, MAIN, PTR_64_OFFSET, TABLED, TEXT, bind64, chained_x86, data,
    linkedit, load, rebase64, word, x86_text,
};
use crate::machogen::{self, Starts, X86_64};
use borer_engine::program::{Program, SymbolKind};

/// Returns the summary's fixup line up to the reasons of a refusal, empty
/// when there is none.
fn line(p: &Program) -> String {
    let summary = p.summary();
    let line = summary.lines().find(|l| l.starts_with("fixups:"));
    let line = line.unwrap_or_default();
    let end = line.find(" (a slot").unwrap_or(line.len());
    line[..end].to_owned()
}

/// Returns the line of `rebases` and `binds` a chain of `format` applied.
fn chained_line(rebases: usize, binds: usize, format: &str) -> String {
    format!(
        "fixups:  {rebases} rebase(s) and {binds} bind(s) applied to the image (chained fixups, {format})"
    )
}

/// Returns the imports, each with its slot's offset in the data segment, in
/// slot order.
fn bound(p: &Program) -> Vec<(&str, u64)> {
    let imports = p.symbols.iter().filter(|s| s.kind == SymbolKind::Import);
    let mut slots: Vec<(&str, u64)> = imports.map(|s| (s.name.as_str(), s.addr - DATA)).collect();
    slots.sort_unstable_by_key(|&(_, at)| at);
    slots
}

/// Returns the chain starts of the data segment's one page, in `format`.
fn starts(format: u16) -> Starts {
    Starts {
        segment: 1,
        format,
        offset: DATA - TEXT,
        page_size: 0x1000,
        pages: vec![0],
    }
}

/// Each pointer format reads its own target, base and stride, and a word of
/// a format or a cache level it does not read is refused.
#[test]
fn each_pointer_format_reads_its_own_words() {
    let next = |distance: u64| distance << 51;
    let main = MAIN - TEXT;
    let tabled = TABLED - TEXT;
    for (format, name, first, second) in [
        (2, "64", TABLED | next(2), MAIN),
        (6, "64_OFFSET", tabled | next(2), main),
        (7, "ARM64E_KERNEL", tabled | next(2), main),
        (8, "64_KERNEL_CACHE", tabled | next(2), main),
        (9, "ARM64E_USERLAND", tabled | next(1), main),
        (10, "ARM64E_FIRMWARE", TABLED | next(2), MAIN),
        (11, "X86_64_KERNEL_CACHE", tabled | next(8), main),
        (12, "ARM64E_USERLAND24", tabled | next(1), main),
    ] {
        let payload = machogen::chained(3, &[starts(format)], &[]);
        let p = chained_x86(0x20, &[(0, first), (8, second)], payload, None);
        let read = [word(&p, DATA), word(&p, DATA + 8)];
        assert_eq!(read, [TABLED, MAIN], "{name}");
        let name = format!("DYLD_CHAINED_PTR_{name}");
        assert_eq!(line(&p), chained_line(2, 0, &name));
    }
    let high = 0xab_u64 << 56;
    for (format, at) in [(6, 36), (9, 43)] {
        let payload = machogen::chained(3, &[starts(format)], &[]);
        let p = chained_x86(0x20, &[(0, tabled | (0xab_u64 << at))], payload, None);
        assert_eq!(word(&p, DATA), TABLED | high, "format {format}");
    }
    let payload = machogen::chained(3, &[starts(8)], &[]);
    let other_level = tabled | (1 << 30) | next(2);
    let p = chained_x86(0x20, &[(0, other_level), (8, main)], payload, None);
    assert_eq!([word(&p, DATA), word(&p, DATA + 8)], [other_level, MAIN]);
    let read = chained_line(1, 0, "DYLD_CHAINED_PTR_64_KERNEL_CACHE");
    assert_eq!(line(&p), format!("{read}; 1 refused"));
}

/// A damaged field of the chain starts costs what it states: nothing
/// applies where no chain can be found, and the chains found before the
/// damage stay.
#[test]
fn damaged_chain_starts_lose_only_what_they_state() {
    const FORMAT: &str = "DYLD_CHAINED_PTR_64_OFFSET";
    const NONE: &str = "no pointer format read";
    let refused = |rebases: usize, name: &str| {
        let applied = chained_line(rebases, 0, name);
        format!("{applied}; 1 refused")
    };
    for (what, at, field, want) in [
        ("nothing", 0, [0, 0].as_slice(), chained_line(2, 0, FORMAT)),
        ("a later version", 0, &[1, 0], refused(0, NONE)),
        (
            "starts past the payload",
            4,
            &[0xff, 0x7f],
            refused(0, NONE),
        ),
        ("a segment more", 32, &[4, 0], refused(2, FORMAT)),
        ("no segments", 32, &[0, 0], String::new()),
        ("a segment without chains", 40, &[0, 0], String::new()),
        (
            "a segment past the payload",
            40,
            &[0xff, 0x7f],
            refused(0, NONE),
        ),
        ("pages of no size", 52, &[0, 0], refused(0, NONE)),
        ("a 32-bit format", 54, &[3, 0], refused(0, NONE)),
        ("a format there is not", 54, &[0xff, 0], refused(0, NONE)),
        ("a segment elsewhere", 56, &[0, 0x90], refused(0, FORMAT)),
        ("pages past the payload", 68, &[3, 0], refused(2, FORMAT)),
        ("no pages", 68, &[0, 0], String::new()),
    ] {
        let mut payload = machogen::chained(3, &[starts(PTR_64_OFFSET)], &[]);
        payload[at..at + 2].copy_from_slice(field);
        let words = [(0, rebase64(0x410, 2)), (8, rebase64(0x400, 0))];
        let p = chained_x86(0x20, &words, payload, None);
        assert_eq!(line(&p), want, "{what}");
        let read = if want.contains(" 2 rebase(s)") {
            [TABLED, MAIN]
        } else {
            words.map(|(_, held)| held)
        };
        assert_eq!([word(&p, DATA), word(&p, DATA + 8)], read, "{what}");
    }
}

/// One entry of an import table: the library ordinal as the entry holds it,
/// whether the import is weak, the name's offset and the addend.
type Entry = (u16, bool, u32, i32);

/// The names every import table here states: `_malloc` at 1, `_free` at 9
/// and `_opt` at 15.
const NAMES: &[u8] = b"\0_malloc\0_free\0_opt\0";

/// Returns a chained fixups payload whose import table holds `entries` in
/// the layout of `kind`: 1, 2 with a 32-bit addend or 3 with 64-bit fields.
fn with_imports(kind: u8, entries: &[Entry]) -> Vec<u8> {
    let mut payload = machogen::chained(3, &[starts(PTR_64_OFFSET)], &[]);
    let field = |payload: &mut Vec<u8>, k: usize, v: usize| {
        machogen::put(payload, 4 * k, borer_engine::num::from_usize(v), 4);
    };
    payload.resize(payload.len().next_multiple_of(8), 0);
    let table = payload.len();
    for &(ordinal, weak, name, addend) in entries {
        let (ordinal, weak, name) = (u64::from(ordinal), u64::from(weak), u64::from(name));
        let addend = i64::from(addend);
        if kind == 3 {
            payload.extend((ordinal | (weak << 16) | (name << 32)).to_le_bytes());
            payload.extend(addend.to_le_bytes());
        } else {
            let word = (ordinal & 0xff) | (weak << 8) | (name << 9);
            payload.extend(&word.to_le_bytes()[..4]);
            payload.extend(&addend.to_le_bytes()[..if kind == 2 { 4 } else { 0 }]);
        }
    }
    let names = payload.len();
    payload.extend(NAMES);
    field(&mut payload, 2, table);
    field(&mut payload, 3, names);
    field(&mut payload, 4, entries.len());
    field(&mut payload, 5, usize::from(kind));
    payload
}

/// Returns the image of `payload` with three slots in a row bound to the
/// imports 0, 1 and `last`.
fn three_binds(payload: Vec<u8>, last: u64) -> Program {
    let words = [(0, bind64(0, 2)), (8, bind64(1, 2)), (16, bind64(last, 0))];
    chained_x86(0x20, &words, payload, None)
}

/// The three import tables of a sound image: from the first library, by
/// the flat namespace, and weak.
const SOUND: [Entry; 3] = [
    (1, false, 1, 0),
    (0xfffe, false, 9, -8),
    (1, true, 15, 0x10),
];

/// Every layout of the import table names the slots its binds state, by a
/// library's ordinal or a special one.
#[test]
fn each_import_table_names_its_slots() {
    for kind in 1..=3 {
        let p = three_binds(with_imports(kind, &SOUND), 2);
        let names = [("malloc", 0), ("free", 8), ("opt", 16)];
        assert_eq!(bound(&p), names, "layout {kind}");
        let applied = chained_line(0, 3, "DYLD_CHAINED_PTR_64_OFFSET");
        assert_eq!(line(&p), format!("{applied}; 1 weak"), "layout {kind}");
        assert_eq!(p.relocated_words(), [0; 0], "layout {kind}");
    }
}

/// An import whose library or name cannot be true leaves its slot unbound
/// and unnamed, and the slots beside it stay bound.
#[test]
fn a_damaged_import_leaves_its_slot_alone() {
    let applied = |binds: usize, refused: usize| {
        let applied = chained_line(0, binds, "DYLD_CHAINED_PTR_64_OFFSET");
        format!("{applied}; {refused} refused")
    };
    let rest = [("free", 8), ("opt", 16)];
    for (what, entry) in [
        ("a library there is not", (2, false, 1, 0)),
        ("a special ordinal there is not", (0xfffc, false, 1, 0)),
        ("a name past the payload", (1, false, 0x7_ffff, 0)),
        ("an empty name", (1, false, 0, 0)),
    ] {
        for kind in 1..=3 {
            let entries = [entry, SOUND[1], (1, false, 15, 0)];
            let p = three_binds(with_imports(kind, &entries), 2);
            assert_eq!(bound(&p), rest, "{what}, layout {kind}");
            assert_eq!(line(&p), applied(2, 1), "{what}, layout {kind}");
            assert_eq!(word(&p, DATA), bind64(0, 2), "{what}, layout {kind}");
        }
    }
    let entries = [SOUND[0], SOUND[1]];
    let first = [("malloc", 0), ("free", 8)];
    let p = three_binds(with_imports(1, &entries), 2);
    assert_eq!(bound(&p), first, "an import past the table");
    assert_eq!(line(&p), applied(2, 1));
    let mut counted = with_imports(1, &entries);
    counted[16..20].copy_from_slice(&0x7fff_ffff_u32.to_le_bytes());
    let p = three_binds(counted, 1);
    assert_eq!(bound(&p), [("malloc", 0), ("free", 8), ("free", 16)]);
    assert_eq!(line(&p), applied(3, 1), "a count past the payload");
    for (what, field, refused) in [("a layout there is not", 20, 4), ("packed names", 24, 3)] {
        let mut payload = with_imports(1, &SOUND);
        payload[field] = 4;
        let p = three_binds(payload, 2);
        assert!(bound(&p).is_empty(), "{what}: {:x?}", p.symbols);
        assert_eq!(line(&p), applied(0, refused), "{what}");
    }
}

/// Returns an image of 64 data bytes whose dyld info holds the programs.
fn opcodes(rebase: &[u8], bind: &[u8], lazy: &[u8]) -> Program {
    let at = 0x1040;
    let place = |before: usize, program: &[u8]| {
        let off = at + borer_engine::num::from_usize(before);
        (off, program.len())
    };
    let info = machogen::dyld_info(
        place(0, rebase),
        place(rebase.len(), bind),
        place(rebase.len() + bind.len(), lazy),
    );
    let programs = [rebase, bind, lazy].concat();
    load(
        X86_64,
        &[
            x86_text(),
            data("__DATA", 0x40, &[]),
            linkedit(at, programs),
        ],
        vec![info],
    )
}

/// Returns the line of `rebases` and `binds` the opcodes applied, with what
/// follows it.
fn opcode_line(rebases: usize, binds: usize, rest: &str) -> String {
    format!(
        "fixups:  {rebases} rebase(s) and {binds} bind(s) applied to the image (dyld info opcodes){rest}"
    )
}

/// Each rebase opcode lists the words it states, and a damaged one ends the
/// program or skips the words that cannot be, the ones before it kept.
#[test]
fn rebase_opcodes_list_their_words() {
    let many = [
        0x21, 0, 0x60, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x7f,
    ];
    for (what, program, want, refused) in [
        (
            "times",
            [0x21, 0, 0x60, 3, 0].as_slice(),
            [0, 8, 0x10].as_slice(),
            0,
        ),
        ("an add after", &[0x21, 0, 0x70, 8, 0x51, 0], &[0, 0x10], 0),
        ("times skipping", &[0x21, 0, 0x80, 2, 8, 0], &[0, 0x10], 0),
        ("an add", &[0x21, 0, 0x30, 0x10, 0x51, 0], &[0x10], 0),
        ("a scaled add", &[0x21, 0, 0x42, 0x51, 0], &[0x10], 0),
        ("no end", &[0x21, 0, 0x51], &[0], 0),
        ("code after the end", &[0x21, 0, 0x51, 0, 0x51], &[0], 0),
        ("another type", &[0x12, 0x21, 0, 0x51, 0], &[], 0),
        ("a word twice", &[0x21, 0, 0x51, 0x21, 0, 0x51, 0], &[0], 1),
        ("no segment", &[0x51, 0], &[], 1),
        ("a segment there is not", &[0x29, 0, 0x51, 0], &[], 1),
        (
            "a word past the segment",
            &[0x21, 0x38, 0x52, 0],
            &[0x38],
            1,
        ),
        ("a cut offset", &[0x21, 0, 0x51, 0x21, 0x80], &[0], 1),
        ("a cut count", &[0x21, 0, 0x51, 0x60, 0x80], &[0], 1),
        ("a cut skip", &[0x21, 0, 0x51, 0x80, 2], &[0], 1),
        (
            "an opcode there is not",
            &[0x21, 0, 0x51, 0x90, 0x51],
            &[0],
            1,
        ),
        (
            "more words than are walked",
            &many,
            &[0, 8, 0x10, 0x18, 0x20, 0x28, 0x30, 0x38],
            1_048_569,
        ),
    ] {
        let p = opcodes(&[[0x11].as_slice(), program].concat(), &[], &[]);
        let words = p.relocated_words();
        let words: Vec<u64> = words.iter().map(|va| va - DATA).collect();
        assert_eq!(words, want, "{what}");
        let said = match (want.len(), refused) {
            (0, 0) => String::new(),
            (n, 0) => opcode_line(n, 0, ""),
            (n, m) => opcode_line(n, 0, &format!("; {m} refused")),
        };
        assert_eq!(line(&p), said, "{what}");
    }
}

/// Each bind opcode names the slots it states, and a damaged one ends the
/// program or skips the slot, the ones before it kept.
#[test]
fn bind_opcodes_name_their_slots() {
    let sound = b"\x11\x40_free\0\x51\x71\x00".as_slice();
    let free = [("free", 0)];
    let apart = [("free", 0), ("free", 0x10)];
    for (what, program, want, rest) in [
        ("one", b"\x90".as_slice(), free.as_slice(), ""),
        ("an add after", b"\xa0\x08\x90", &apart, ""),
        ("a scaled add after", b"\xb1\x90", &apart, ""),
        ("times skipping", b"\xc0\x02\x08", &apart, ""),
        ("an add", b"\x80\x10\x90", &apart[1..], ""),
        ("a long ordinal", b"\x20\x01\x90", &free, ""),
        ("this image", b"\x30\x90", &free, ""),
        ("the flat namespace", b"\x3e\x90", &free, ""),
        ("a negative addend", b"\x60\x7c\x90", &free, ""),
        ("a weak name", b"\x41_free\0\x90", &free, "; 1 weak"),
        ("code after the end", b"\x90\x00\x90", &free, ""),
        ("another type", b"\x52\x90", &[], ""),
        ("a library there is not", b"\x12\x90", &[], "; 1 refused"),
        (
            "a special ordinal there is not",
            b"\x3c\x90",
            &[],
            "; 1 refused",
        ),
        (
            "a segment there is not",
            b"\x79\x00\x90",
            &[],
            "; 1 refused",
        ),
        (
            "a slot past the segment",
            b"\x71\x40\x90",
            &[],
            "; 1 refused",
        ),
        (
            "a name without its end",
            b"\x90\x40_puts",
            &free,
            "; 1 refused",
        ),
        ("a cut addend", b"\x90\x60\x80", &free, "; 1 refused"),
        ("a cut skip", b"\x90\xc0\x02", &free, "; 1 refused"),
        ("a threaded bind", b"\x90\xd0\x90", &free, "; 1 refused"),
    ] {
        let p = opcodes(&[], &[sound, program].concat(), &[]);
        assert_eq!(bound(&p), want, "{what}");
        let said = if want.is_empty() && rest.is_empty() {
            String::new()
        } else {
            opcode_line(0, want.len(), rest)
        };
        assert_eq!(line(&p), said, "{what}");
    }
    let nameless = opcodes(&[], b"\x11\x71\x00\x90", &[]);
    assert_eq!(line(&nameless), opcode_line(0, 0, "; 1 refused"));
    let lazy = b"\x71\x00\x11\x40_free\0\x90\x00\x71\x08\x11\x40_puts\0\x90\x00";
    let p = opcodes(&[], &[], lazy);
    assert_eq!(bound(&p), [("free", 0), ("puts", 8)]);
    assert_eq!(line(&p), opcode_line(0, 2, "; 2 lazy"));
}

/// The function starts end at a zero step or a cut one, a start outside
/// the code is left out, and a table past the file states none.
#[test]
fn function_starts_end_where_the_table_does() {
    /// `LC_FUNCTION_STARTS`.
    const LC_FUNCTION_STARTS: u32 = 0x26;
    let both = [(MAIN, TABLED), (TABLED, MAIN + 0x20)];
    let whole = [(MAIN, MAIN + 0x20)];
    for (what, table, size, want) in [
        ("whole", [0x80, 8, 0x10, 0].as_slice(), 4, both.as_slice()),
        ("no end", &[0x80, 8, 0x10], 3, &both),
        ("a zero step", &[0x80, 8, 0, 0x10], 4, &whole),
        ("a cut step", &[0x80, 8, 0x90], 3, &whole),
        ("a start past the code", &[0x80, 8, 0x40], 3, &whole),
        ("no bytes", &[0x80, 8, 0x10, 0], 0, &[]),
        ("a size past the file", &[0x80, 8, 0x10, 0], 0x10_0000, &[]),
    ] {
        let p = load(
            X86_64,
            &[x86_text(), linkedit(0x1000, table.to_vec())],
            vec![machogen::linkedit(LC_FUNCTION_STARTS, 0x1000, size)],
        );
        assert_eq!(p.function_ranges, want, "{what}");
    }
}

/// A code signature past the last segment is part of the image, so only
/// what follows it is appended data, and one past the file ends it.
#[test]
fn a_code_signature_is_part_of_the_image() {
    /// `LC_CODE_SIGNATURE`.
    const LC_CODE_SIGNATURE: u32 = 0x1d;
    for (what, size, want) in [
        ("whole", 0x30, [(0x1030, 0x10)].as_slice()),
        ("of no size", 0, &[(0x1000, 0x40)]),
        ("to the end of the file", 0x40, &[]),
        ("past the file", 0x10_0000, &[]),
    ] {
        let signature = machogen::linkedit(LC_CODE_SIGNATURE, 0x1000, size);
        let mut bytes = machogen::build(X86_64, machogen::PIE, &[x86_text()], &[signature]);
        bytes.resize(0x1040, 0x41);
        let p = Program::from_bytes(super::PathBuf::from("signed.macho"), bytes);
        let p = p.expect("the image loads");
        assert_eq!(p.headers.overlay, want, "a signature {what}");
    }
}

/// A payload the file ends inside applies nothing and is counted once.
#[test]
fn a_cut_payload_applies_nothing() {
    let payload = machogen::chained(3, &[starts(PTR_64_OFFSET)], &[]);
    let size = payload.len();
    let segments = [
        x86_text(),
        data("__DATA_CONST", 0x20, &[(0, rebase64(0x410, 0))]),
        linkedit(0x1020, payload[..size - 1].to_vec()),
    ];
    let fixups = machogen::linkedit(LC_DYLD_CHAINED_FIXUPS, 0x1020, size);
    let p = load(X86_64, &segments, vec![fixups]);
    assert_eq!(word(&p, DATA), rebase64(0x410, 0));
    let read = chained_line(0, 0, "no pointer format read");
    assert_eq!(line(&p), format!("{read}; 1 refused"));
}
