//! Relocation tables and fixup chains of a million entries load within the heap bar.
//!
//! What an entry costs beside the file is paid a million times, so it is held to a few
//! bytes for each byte of its table and of the word it names, and an entry that names
//! a word again costs nothing.

use super::elfgen::{self, A, AX, DYNAMIC, ET_DYN, PROGBITS, Sec, WA};
use super::machogen::{self, Sect, Seg, Starts};
use super::tables::within_the_heap_bar;
use super::{SymbolKind, from_usize, serial};

/// `EM_386`.
const EM_386: u16 = 3;
/// `EM_ARM`.
const EM_ARM: u16 = 40;
/// Where the code is, which every slot points at.
const CODE_AT: u64 = 0x1000;
/// Where the relocation table is.
const TABLE_AT: u64 = 0x2000;
/// Entries of a plain table: one more than were once read of it.
const ENTRIES: usize = (1 << 20) + 1;
/// Size of a plain table in bytes.
const PLAIN_LEN: usize = 8 * ENTRIES;
/// Where `__TEXT` of a Mach-O is mapped.
const TEXT: u64 = 0x1_0000_0000;
/// The size of `__TEXT`, and where `__DATA` starts in the file.
const TEXT_LEN: u64 = 0x4000;
/// The next word of a chain, one stride of eight bytes on.
const NEXT: u64 = 1 << 51;
/// The dynamic tags that state a plain table without addends: its address, its size
/// and the size of an entry.
const PLAIN: [(u64, u64); 3] = [(17, TABLE_AT), (18, 8 * ((1 << 20) + 1)), (19, 8)];

/// Returns little-endian words of four bytes.
fn words(values: impl IntoIterator<Item = u64>) -> Vec<u8> {
    let low = |v: u64| v.to_le_bytes().into_iter().take(4);
    values.into_iter().flat_map(low).collect()
}

/// Builds a 32-bit position-independent image with a relocation table at [`TABLE_AT`].
///
/// # Arguments
///
/// * `machine` - `e_machine`.
/// * `stated` - The dynamic section's tags and values.
/// * `table` - The table, given where the slots start.
/// * `len` - Its size in bytes.
/// * `slots` - The words at the slots, each the address of the code.
fn image(
    machine: u16,
    stated: &[(u64, u64)],
    table: impl Fn(u64) -> Vec<u8>,
    len: usize,
    slots: usize,
) -> Vec<u8> {
    let at = (TABLE_AT + from_usize(len)).next_multiple_of(0x1000);
    let table = table(at);
    assert_eq!(table.len(), len);
    let stated = stated.iter().flat_map(|&(tag, value)| [tag, value]);
    elfgen::build_sized(
        4,
        ET_DYN,
        machine,
        CODE_AT,
        &[
            Sec::new(".text", PROGBITS, AX, CODE_AT, vec![0xc3; 16]), // ASM: ret
            Sec::new(".dynamic", DYNAMIC, WA, 0x1100, words(stated.chain([0, 0]))),
            Sec::new(".rel.dyn", PROGBITS, A, TABLE_AT, table),
            Sec::new(
                ".data",
                PROGBITS,
                WA,
                at,
                words(std::iter::repeat_n(CODE_AT, slots)),
            ),
        ],
    )
}

/// Returns a plain table of one relocation type whose entries go around the slots.
///
/// # Arguments
///
/// * `at` - Where the slots start.
/// * `slots` - How many there are.
/// * `kind` - The relocation type.
fn plain(at: u64, slots: usize, kind: u64) -> Vec<u8> {
    let slot = |k: usize| at + 4 * from_usize(k % slots);
    words((0..ENTRIES).flat_map(|k| [slot(k), kind]))
}

/// A plain table of a million relative words loads within the bar, each with a
/// slot of its own and all of them on a few.
#[test]
fn plain_relocations_load_within_the_heap_bar() {
    let _one = serial();
    for (machine, relative) in [(EM_386, 8), (EM_ARM, 23)] {
        for slots in [ENTRIES, 1024] {
            let table = |at: u64| plain(at, slots, relative);
            let bytes = image(machine, &PLAIN, table, PLAIN_LEN, slots);
            let p = within_the_heap_bar(bytes);
            assert_eq!(p.relocated_words().len(), slots);
        }
    }
}

/// A table the dynamic section names again as its PLT relocations is read once, and
/// one it names a third time, as entries with addends, still loads within the bar.
#[test]
fn a_table_named_twice_loads_within_the_heap_bar() {
    let _one = serial();
    let size = from_usize(PLAIN_LEN);
    let plt = [(23, TABLE_AT), (2, size), (20, 17)];
    let addends = [(7, TABLE_AT), (8, size), (9, 12)];
    let twice = [PLAIN, plt].concat();
    let thrice = [PLAIN, plt, addends].concat();
    for kind in [8, 1, 6] {
        let table = |at: u64| plain(at, ENTRIES, kind);
        for stated in [&twice, &thrice] {
            let bytes = image(EM_386, stated, table, PLAIN_LEN, ENTRIES);
            let p = within_the_heap_bar(bytes);
            if stated.len() == twice.len() {
                let summary = p.summary();
                let applied = format!("relocs:  {ENTRIES} dynamic relocation(s) applied");
                assert!(summary.contains(&applied), "{summary}");
                assert!(!summary.contains(" refused ("), "{summary}");
            }
        }
    }
}

/// A packed table loads within the bar when it covers most of the file, and when
/// each of its bitmaps names the same slots, which are claimed once.
#[test]
fn packed_relocations_load_within_the_heap_bar() {
    let _one = serial();
    /// Pairs of an address and a bitmap that covers the 31 words after it.
    const PAIRS: usize = 1 << 15;
    let bitmap = u64::from(u32::MAX);
    let stated = [(36, TABLE_AT), (35, 8 * from_usize(PAIRS)), (37, 4)];
    for (slots, spread) in [(32 * PAIRS, 128), (32, 0)] {
        let table = |at: u64| words((0..PAIRS).flat_map(|k| [at + spread * from_usize(k), bitmap]));
        let bytes = image(EM_386, &stated, table, 8 * PAIRS, slots);
        let p = within_the_heap_bar(bytes);
        assert_eq!(p.relocated_words().len(), slots);
        let refused = p.summary().contains(" refused (");
        assert_eq!(refused, slots == 32);
    }
}

/// Builds an arm64e image with one chain, which starts at the first word of `__DATA`.
///
/// # Arguments
///
/// * `data` - The bytes of `__DATA`.
/// * `imports` - The imports table: library ordinal, weak flag and name each.
fn chained(data: Vec<u8>, imports: &[(u8, bool, &str)]) -> Vec<u8> {
    /// `LC_DYLD_CHAINED_FIXUPS`.
    const CHAINED_FIXUPS: u32 = 0x8000_0034;
    let segment = |name, vmaddr, fileoff, bytes: Vec<u8>, prot, section, flags| Seg {
        name,
        vmaddr,
        fileoff,
        prot,
        sections: vec![Sect {
            name: section,
            addr: vmaddr + if fileoff == 0 { 0x1000 } else { 0 },
            size: if fileoff == 0 {
                16
            } else {
                from_usize(bytes.len())
            },
            flags,
        }],
        bytes,
    };
    let starts = Starts {
        segment: 1,
        format: 12,
        offset: TEXT_LEN,
        page_size: 0x4000,
        pages: vec![0],
    };
    let payload = machogen::chained(2, &[starts], imports);
    let payload_at = (TEXT_LEN + from_usize(data.len())).next_multiple_of(0x4000);
    let segments = [
        segment(
            "__TEXT",
            TEXT,
            0,
            vec![0; 0x4000],
            machogen::RX,
            "__text",
            machogen::CODE,
        ),
        segment(
            "__DATA",
            TEXT + TEXT_LEN,
            TEXT_LEN,
            data,
            machogen::RW,
            "__const",
            0,
        ),
    ];
    let commands = [
        machogen::dylib("/usr/lib/libSystem.B.dylib"),
        machogen::linkedit(CHAINED_FIXUPS, payload_at, payload.len()),
    ];
    let mut bytes = machogen::build(machogen::ARM64, machogen::PIE, &segments, &commands);
    bytes.resize(usize::try_from(payload_at).expect("fits"), 0);
    bytes.extend_from_slice(&payload);
    bytes
}

/// A chain through every word of an arm64e segment loads within the bar, whether its
/// words are pointers, signed pointers or signed binds.
#[test]
fn a_chain_through_a_whole_segment_loads_within_the_heap_bar() {
    let _one = serial();
    /// Words of `__DATA`: one more than were once read of it.
    const WORDS: usize = (1 << 20) + 1;
    let data_len = 8 * WORDS;
    for (what, word, binds, signed) in [
        ("pointers", 0, 0, 0),
        ("signed pointers", 1 << 63, 0, WORDS),
        ("signed binds", 3 << 62, WORDS, WORDS),
    ] {
        let mut data = u64::to_le_bytes(word | NEXT).repeat(WORDS);
        data[data_len - 8..].copy_from_slice(&u64::to_le_bytes(word));
        let p = within_the_heap_bar(chained(data, &[(1, false, "_f")]));
        assert_eq!(p.relocated_words().len(), WORDS - binds, "{what}");
        let last = TEXT + TEXT_LEN + from_usize(data_len) - 8;
        assert_eq!(p.signing(last).is_some(), signed > 0, "{what}");
        let summary = p.summary();
        let applied = format!("{} rebase(s) and {binds} bind(s) applied", WORDS - binds);
        assert!(summary.contains(&applied), "{summary}");
        assert!(!summary.contains(" refused ("), "{summary}");
    }
}

/// An imports table of distinct names loads within the bar, when no bind names an
/// entry and when each entry has a slot of its own.
///
/// An import is kept once a bind names it, and one for each 64 bytes of the file. Each
/// entry was kept, 140 bytes of heap for the 8 an entry and its name take.
#[test]
fn an_imports_table_loads_within_the_heap_bar() {
    let _one = serial();
    /// Entries of the table, as many as names of three of 64 characters.
    const IMPORTS: usize = 1 << 18;
    /// A slot bound to the import whose index is in its low bits.
    const BIND: u64 = 1 << 62;
    let digit = |k: usize| char::from(b'?' + u8::try_from(k % 64).expect("fits"));
    let names: Vec<String> = (0..IMPORTS)
        .map(|k| [k >> 12, k >> 6, k].map(digit).iter().collect())
        .collect();
    let imports: Vec<_> = names.iter().map(|n| (1, false, n.as_str())).collect();
    let bound: Vec<u8> = (0..from_usize(IMPORTS))
        .map(|k| BIND | k | (u64::from(k + 1 < from_usize(IMPORTS)) * NEXT))
        .flat_map(u64::to_le_bytes)
        .collect();
    for (data, rebases, slots) in [(vec![0; 8], 1, 0), (bound, 0, IMPORTS)] {
        let bytes = chained(data, &imports);
        let binds = slots.min(bytes.len() / 64);
        let refused = slots - binds;
        let p = within_the_heap_bar(bytes);
        let named = p.symbols.iter().filter(|s| s.kind == SymbolKind::Import);
        assert_eq!(named.count(), binds);
        let summary = p.summary();
        let applied = format!("{rebases} rebase(s) and {binds} bind(s) applied");
        assert!(summary.contains(&applied), "{summary}");
        let cut = format!("; {refused} refused (");
        assert_eq!(summary.contains(&cut), refused > 0, "{summary}");
    }
}
