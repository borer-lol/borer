//! Relocation tables of a million entries load within the heap bar.
//!
//! Every entry claims a word before the ones that name a word twice are
//! refused, so what a claim holds is paid for each entry of the table, however
//! few slots they name.

use std::path::PathBuf;

use borer_engine::program::Program;

use super::elfgen::{self, A, AX, DYNAMIC, ET_DYN, PROGBITS, Sec, WA};
use super::{LOAD_HEAP_PER_BYTE, from_usize, measured, serial};

/// `EM_386`.
const EM_386: u16 = 3;
/// `EM_ARM`.
const EM_ARM: u16 = 40;
/// Where the code is, which every slot points at.
const CODE_AT: u64 = 0x1000;
/// Where the relocation table is.
const TABLE_AT: u64 = 0x2000;
/// Entries of a plain table.
const ENTRIES: usize = 1 << 20;

/// Returns little-endian words of four bytes.
fn words(values: impl IntoIterator<Item = u64>) -> Vec<u8> {
    let low = |v: u64| v.to_le_bytes().into_iter().take(4);
    values.into_iter().flat_map(low).collect()
}

/// Loads a 32-bit position-independent image with a relocation table and checks
/// the heap it takes.
///
/// # Arguments
///
/// * `machine` - `e_machine`.
/// * `tags` - The dynamic tags of the table's address, size and entry size.
/// * `each` - Bytes of an entry.
/// * `table` - The table, given where the slots start.
/// * `len` - Its size in bytes.
/// * `slots` - The words at the slots, each the address of the code.
///
/// # Panics
///
/// When the load takes more than [`LOAD_HEAP_PER_BYTE`].
fn within_the_bar(
    machine: u16,
    tags: [u64; 3],
    each: u64,
    table: impl Fn(u64) -> Vec<u8>,
    len: usize,
    slots: usize,
) -> Program {
    let at = (TABLE_AT + from_usize(len)).next_multiple_of(0x1000);
    let table = table(at);
    assert_eq!(table.len(), len);
    let stated = [tags[0], TABLE_AT, tags[1], from_usize(len), tags[2], each];
    let bytes = elfgen::build_sized(
        4,
        ET_DYN,
        machine,
        CODE_AT,
        &[
            Sec::new(".text", PROGBITS, AX, CODE_AT, vec![0xc3; 16]), // ASM: ret
            Sec::new(
                ".dynamic",
                DYNAMIC,
                WA,
                0x1100,
                words(stated.into_iter().chain([0, 0])),
            ),
            Sec::new(".rel.dyn", PROGBITS, A, TABLE_AT, table),
            Sec::new(
                ".data",
                PROGBITS,
                WA,
                at,
                words(std::iter::repeat_n(CODE_AT, slots)),
            ),
        ],
    );
    let size = bytes.len();
    let (loaded, extra) = measured(|| Program::from_bytes(PathBuf::from("relocs.so"), bytes));
    println!("relocs: machine {machine}, {size} byte file, {extra} bytes of heap");
    assert!(
        extra <= LOAD_HEAP_PER_BYTE * size,
        "machine {machine}, {slots} slots: a {size} byte file took {extra} bytes of heap to load"
    );
    loaded.expect("the image loads")
}

/// A plain table of a million relative words loads within the bar, each with a
/// slot of its own and all of them on a few.
#[test]
fn plain_relocations_load_within_the_heap_bar() {
    let _one = serial();
    for (machine, relative) in [(EM_386, 8), (EM_ARM, 23)] {
        for slots in [ENTRIES, 1024] {
            let table = |at: u64| {
                let slot = |k: usize| at + 4 * from_usize(k % slots);
                words((0..ENTRIES).flat_map(|k| [slot(k), relative]))
            };
            let tags = [17, 18, 19];
            let p = within_the_bar(machine, tags, 8, table, 8 * ENTRIES, slots);
            if machine == EM_386 {
                assert_eq!(p.relocated_words().len(), slots);
            }
        }
    }
}

/// A packed table loads within the bar when it covers most of the file, and when
/// each of its bitmaps names the same slots: the words past what the file has room
/// for are refused, and the summary says so.
#[test]
fn packed_relocations_load_within_the_heap_bar() {
    let _one = serial();
    /// Pairs of an address and a bitmap that covers the 31 words after it.
    const PAIRS: usize = 1 << 15;
    let bitmap = u64::from(u32::MAX);
    for (slots, spread) in [(32 * PAIRS, 128), (32, 0)] {
        let table = |at: u64| words((0..PAIRS).flat_map(|k| [at + spread * from_usize(k), bitmap]));
        let p = within_the_bar(EM_386, [36, 35, 37], 4, table, 8 * PAIRS, slots);
        assert_eq!(p.relocated_words().len(), slots);
        let refused = p
            .summary()
            .contains("more words than the file has room for");
        assert_eq!(refused, slots == 32);
    }
}
