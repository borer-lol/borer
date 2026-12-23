//! A 32-bit image of many C++ classes whose run-time type information
//! shares its bases, for the bars on heap and the perf scenarios.

use borer_engine::num::from_usize;
use borer_engine::program::{Arch, Program, Section};

use crate::pegen::put32;

/// Bytes of each class's own records: its table, locator, type descriptor
/// and, under [`Spread::OwnHierarchies`], hierarchy.
const RTTI_CLASS_BYTES: usize = 0x50;
/// Where the base class descriptors of [`Spread::OwnHierarchies`] start,
/// past the shared records, one every 0x20 bytes.
const BASES_AT: usize = 0x400;
/// Where their type descriptors start, one every 0x20 bytes.
const BASE_NAMES_AT: usize = 0xc00;
/// Where the base array of [`Spread::Sliding`] starts, past the shared
/// records: one entry per class plus 64.
const SLIDING_AT: usize = 0x1400;
/// Where its base class descriptors start, one every 0x20 bytes.
const SLIDING_BASES_AT: usize = 0x3800;

/// How the classes of [`rtti_classes`] share their run-time type
/// information.
#[derive(Clone, Copy)]
pub(crate) enum Spread {
    /// Every class names one hierarchy, whose base array names one base
    /// with a long name `entries - 1` times.
    OneBase,
    /// Each class names a hierarchy of its own, and every hierarchy names
    /// one base array of `entries - 1` distinct bases.
    OwnHierarchies,
    /// Each class names a hierarchy of its own whose base array starts one
    /// entry further into one long array: descriptor `j` names base `Sj`
    /// at offset `j`, so no two classes list the same bases.
    Sliding,
}

/// Builds a 32-bit image of `classes` classes whose run-time type
/// information shares its bases as `spread` says.
///
/// One function stores every class's table at `[ecx]`, so each table is
/// referenced; each table's locator names the class's own type.
///
/// # Arguments
///
/// * `classes` - How many classes, at most 2,000.
/// * `entries` - The hierarchy's entries, the class's own first: 2 to 64.
/// * `spread` - How the classes share their hierarchy and bases.
pub(crate) fn rtti_classes(classes: usize, entries: u32, spread: Spread) -> Program {
    let code_len = 6 * classes + 0x20;
    let rdata_va = 0x401000 + from_usize(code_len).next_multiple_of(0x1000);
    let at = |off: usize| u32::try_from(rdata_va + from_usize(off)).unwrap_or(0);
    let shared = RTTI_CLASS_BYTES * classes;
    let (hierarchy, array, base, long) = (shared, shared + 0x10, shared + 0x110, shared + 0x130);
    let mut code = Vec::with_capacity(code_len);
    for i in 0..classes {
        code.extend([0xc7, 0x01]); // ASM: mov dword [ecx], table
        code.extend(at(RTTI_CLASS_BYTES * i + 4).to_le_bytes());
    }
    let slot = 0x401000 + u32::try_from(code.len() + 1).unwrap_or(0);
    code.push(0xc3); // ASM: ret
    code.extend([0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3]); // ASM: mov eax,1; ret
    code.resize(code_len, 0xcc);
    let slid = match spread {
        Spread::OneBase | Spread::OwnHierarchies => 0,
        Spread::Sliding => classes + 64,
    };
    let names_at = SLIDING_BASES_AT + 0x20 * slid;
    let mut rdata = vec![0u8; shared + (names_at + 0x20 * slid).max(BASE_NAMES_AT + 0x20 * 64)];
    let mut words = |off: usize, words: &[u32]| {
        for (k, w) in words.iter().enumerate() {
            put32(&mut rdata, off + 4 * k, *w);
        }
    };
    for i in 0..classes {
        let c = RTTI_CLASS_BYTES * i;
        let (own, first) = match spread {
            Spread::OneBase => (hierarchy, array),
            Spread::OwnHierarchies => (c + 0x38, array),
            Spread::Sliding => (c + 0x38, shared + SLIDING_AT + 4 * i),
        };
        words(c, &[at(c + 0x10), slot, slot, 0]);
        words(c + 0x10, &[0, 0, 0, at(c + 0x24), at(own)]);
        words(own, &[0, 0, entries, at(first)]);
    }
    for j in 0..slid {
        let descriptor = shared + SLIDING_BASES_AT + 0x20 * j;
        let named = shared + names_at + 0x20 * j;
        let mdisp = u32::try_from(j).unwrap_or(0);
        words(shared + SLIDING_AT + 4 * j, &[at(descriptor)]);
        words(descriptor, &[at(named), 0, mdisp, u32::MAX, 0]);
    }
    for k in 0..64 {
        let (descriptor, named) = (
            shared + BASES_AT + 0x20 * k,
            shared + BASE_NAMES_AT + 0x20 * k,
        );
        let entry = match spread {
            Spread::OneBase => base,
            Spread::OwnHierarchies | Spread::Sliding => descriptor,
        };
        words(array + 4 * k, &[at(entry)]);
        words(descriptor, &[at(named), 0, 0, u32::MAX, 0]);
    }
    words(base, &[at(long), 0, 0, u32::MAX, 0]);
    let mut name = |off: usize, text: &str| {
        rdata[off + 8..off + 8 + text.len()].copy_from_slice(text.as_bytes());
    };
    name(long, &format!(".?AV{}@@", "L".repeat(500)));
    for k in 0..64 {
        name(shared + BASE_NAMES_AT + 0x20 * k, &format!(".?AVB{k:02}@@"));
    }
    for j in 0..slid {
        name(shared + names_at + 0x20 * j, &format!(".?AVS{j:04}@@"));
    }
    for i in 0..classes {
        name(RTTI_CLASS_BYTES * i + 0x24, &format!(".?AVC{i:04}@@"));
    }
    let rdata_off = u64::try_from(code.len()).unwrap_or(0);
    let rdata_len = u64::try_from(rdata.len()).unwrap_or(0);
    let sections = vec![
        Section::mapped(".text", 0x401000, 0, rdata_off, false, true),
        Section::mapped(".rdata", rdata_va, rdata_off, rdata_len, false, false),
    ];
    code.extend(rdata);
    Program::raw(code, Arch::X86, 0x400000, Some(0x401000), sections)
}
