//! The index forms of DWARF 5, on units built by hand: a typedef, a function
//! and a variable whose names and addresses are entries of
//! `.debug_str_offsets` and `.debug_addr`.
//!
//! In both sections another unit's entries stand before this one's, so an index
//! counted from the section's start reads those.

use super::X64_PUSHED;
use crate::dwarf::{IndexSections, Strings, Text, indexed, read_in};
use crate::num::from_usize;

/// `.debug_str`: `unit.c` at 0, `scale` at 7, `width_t` at 13, `limit` at 21
/// and `unsigned int` at 27.
const STR: &[u8] = b"unit.c\0scale\0width_t\0limit\0unsigned int\0";

/// The unit's string offsets: `unsigned int`, `limit`, `width_t`, `scale`, and
/// `unit.c`, in no order of the string section.
const NAMES: [u64; 5] = [27, 21, 13, 7, 0];

/// The unit's addresses: `limit`'s and `scale`'s.
const ADDRESSES: [u64; 2] = [0x2000, 0x1000];

/// A unit and the sections its index forms read.
struct Built {
    /// `.debug_info`.
    info: Vec<u8>,
    /// `.debug_abbrev`.
    abbrev: Vec<u8>,
    /// `.debug_str_offsets`.
    str_offsets: Vec<u8>,
    /// `.debug_addr`.
    addresses: Vec<u8>,
}

/// What a unit states: its functions, its typedefs, and its variables with
/// their addresses and types.
type Stated = (
    Vec<(u64, String)>,
    Vec<(String, String)>,
    Vec<(String, Option<u64>, Option<String>)>,
);

impl Built {
    /// Reads the unit.
    fn read(&self) -> Stated {
        let strings = Strings {
            text: STR,
            lines: &[],
        };
        let indexes = IndexSections {
            str_offsets: &self.str_offsets,
            addresses: &self.addresses,
        };
        let mut text = Text::new(&strings, self.info.len());
        let debug = read_in(
            &self.info,
            &self.abbrev,
            &strings,
            indexes,
            X64_PUSHED,
            &mut text,
        );
        let functions = debug.subprograms.into_iter().map(|f| (f.low_pc, f.name));
        let globals = debug.globals.into_iter();
        (
            functions.collect(),
            debug.typedefs.into_iter().collect(),
            globals.map(|g| (g.name, g.addr, g.type_name)).collect(),
        )
    }
}

/// The function [`unit`] states.
fn scale() -> Vec<(u64, String)> {
    vec![(0x1000, "scale".to_owned())]
}

/// The typedef [`unit`] states.
fn width() -> Vec<(String, String)> {
    vec![("width_t".to_owned(), "unsigned int".to_owned())]
}

/// The variable [`unit`] states.
fn limit() -> Vec<(String, Option<u64>, Option<String>)> {
    vec![("limit".to_owned(), Some(0x2000), Some("width_t".to_owned()))]
}

/// Appends the low `n` bytes of a value.
fn put(out: &mut Vec<u8>, v: u64, n: usize) {
    out.extend_from_slice(&v.to_le_bytes()[..n]);
}

/// Puts the length before a unit or a unit's entries, in 64-bit DWARF when
/// `offset`, the bytes of a section offset, is 8.
fn measured(offset: usize, body: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    if offset == 8 {
        put(&mut out, 0xffff_ffff, 4);
    }
    put(&mut out, from_usize(body.len()), offset);
    out.extend_from_slice(body);
    out
}

/// Builds one unit's entries, `width` bytes each, under a header whose last
/// two bytes are `last`.
fn entries(offset: usize, last: [u8; 2], width: usize, values: &[u64]) -> Vec<u8> {
    let mut body = vec![5, 0, last[0], last[1]];
    for v in values {
        put(&mut body, *v, width);
    }
    measured(offset, &body)
}

/// Returns the bases of this unit's entries, after the other unit's one entry:
/// two headers and that entry.
///
/// # Arguments
///
/// * `offset` - Bytes of a section offset.
/// * `address` - Bytes of an address.
fn bases(offset: usize, address: usize) -> [(u8, u64); 2] {
    let headers = 4 * offset;
    [
        (0x72, from_usize(headers + offset)),
        (0x73, from_usize(headers + address)),
    ]
}

/// Builds the unit, its name before its bases.
///
/// Abbreviations: 1 the unit, 2 a base type, 3 a typedef, 4 a function, 5 a
/// variable.
///
/// # Arguments
///
/// * `offset` - Bytes of a section offset.
/// * `address` - Bytes of an address.
/// * `strx` - `DW_FORM_*` of the names, and the bytes of an index.
/// * `addrx` - The same of the function's address.
/// * `bases` - The base attributes of the root entry.
fn unit(
    offset: usize,
    address: usize,
    strx: (u8, usize),
    addrx: (u8, usize),
    bases: &[(u8, u64)],
) -> Built {
    let size = u8::try_from(address).expect("fits");
    let (name, wide) = strx;
    let (at, long) = addrx;
    let mut abbrev = vec![1, 0x11, 1, 0x03, name];
    abbrev.extend(bases.iter().flat_map(|(base, _)| [*base, 0x17]));
    abbrev.extend_from_slice(&[0, 0, 2, 0x24, 0, 0x03, name, 0x0b, 0x0b, 0x3e, 0x0b, 0, 0]);
    abbrev.extend_from_slice(&[3, 0x16, 0, 0x03, name, 0x49, 0x13, 0, 0]);
    abbrev.extend_from_slice(&[4, 0x2e, 0, 0x03, name, 0x11, at, 0, 0]);
    abbrev.extend_from_slice(&[5, 0x34, 0, 0x03, name, 0x49, 0x13, 0x02, 0x18, 0, 0, 0]);
    let mut body = vec![5, 0, 1, size];
    put(&mut body, 0, offset);
    let length = if offset == 8 { 12 } else { 4 };
    let here = |body: &[u8]| from_usize(length + body.len());
    body.push(1);
    put(&mut body, 4, wide);
    for (_, base) in bases {
        put(&mut body, *base, offset);
    }
    let base_type = here(&body);
    body.push(2);
    put(&mut body, 0, wide);
    body.extend_from_slice(&[4, 0x07]);
    let typedef = here(&body);
    body.push(3);
    put(&mut body, 2, wide);
    put(&mut body, base_type, 4);
    body.push(4);
    put(&mut body, 3, wide);
    put(&mut body, 1, long);
    body.push(5);
    put(&mut body, 1, wide);
    put(&mut body, typedef, 4);
    body.extend_from_slice(&[2, 0xa1, 0, 0]);
    let mut str_offsets = entries(offset, [0, 0], offset, &[0]);
    str_offsets.extend(entries(offset, [0, 0], offset, &NAMES));
    let mut addresses = entries(offset, [size, 0], address, &[0x9000]);
    addresses.extend(entries(offset, [size, 0], address, &ADDRESSES));
    Built {
        info: measured(offset, &body),
        abbrev,
        str_offsets,
        addresses,
    }
}

/// Builds the unit as 32-bit DWARF with one-byte indexes and these bases.
fn narrow(bases: &[(u8, u64)]) -> Built {
    unit(4, 8, (0x25, 1), (0x29, 1), bases)
}

/// Every form of an index resolves through the unit's bases, in 32-bit and in
/// 64-bit DWARF and for addresses of four and of eight bytes, though the unit's
/// own name stands before them.
///
/// Read as plain numbers, the indexes name nothing.
#[test]
fn every_index_form_resolves() {
    let forms = [
        ((0x1a, 1), (0x1b, 1)),
        ((0x25, 1), (0x29, 1)),
        ((0x26, 2), (0x2a, 2)),
        ((0x27, 3), (0x2b, 3)),
        ((0x28, 4), (0x2c, 4)),
    ];
    for (offset, address) in [(4, 4), (4, 8), (8, 4), (8, 8)] {
        for (strx, addrx) in forms {
            let bases = bases(offset, address);
            let stated = unit(offset, address, strx, addrx, &bases).read();
            let case = format!(
                "{offset}-byte offsets, {address}-byte addresses, forms {strx:x?} and {addrx:x?}"
            );
            assert_eq!(stated, (scale(), width(), limit()), "{case}");
        }
    }
}

/// An index of a unit without the base for it gives no value, never the entry
/// counted from the section's start.
///
/// Without the address base the names still resolve, and the function and the
/// variable have no address to stand at.
#[test]
fn an_index_without_its_base_gives_nothing() {
    let [strings, addresses] = bases(4, 8);
    assert_eq!(narrow(&[strings]).read(), (vec![], width(), vec![]));
    assert_eq!(narrow(&[addresses]).read(), (vec![], vec![], vec![]));
}

/// An address index that does not resolve is not taken for an address.
///
/// The name is inline, so a reader that takes the index for a number states
/// `f` at 1. Abbreviation 1 is a function with a `DW_FORM_addrx1`.
#[test]
fn an_address_index_is_not_an_address() {
    let built = Built {
        info: super::unit(b"\x01f\0\x01"),
        abbrev: vec![1, 0x2e, 0, 0x03, 0x08, 0x11, 0x29, 0, 0, 0],
        ..narrow(&bases(4, 8))
    };
    assert_eq!(built.read(), (vec![], vec![], vec![]));
}

/// A table of entries no byte or more than eight wide has none, so an index
/// into it is not an address of zero.
#[test]
fn an_entry_of_no_width_is_not_zero() {
    let table = [0x11; 16];
    for (width, entry) in [
        (0, None),
        (1, Some(0x11)),
        (8, Some(0x1111_1111_1111_1111)),
        (9, None),
    ] {
        assert_eq!(indexed(&table, 0, width), entry, "{width} bytes");
    }
}

/// A unit with no entries reads nothing of the unit after it.
///
/// The length of the next unit begins with 1, the code of the abbreviation its
/// root uses, so reading a root there would charge for its attributes.
#[test]
fn a_unit_without_entries_has_no_root() {
    let abbrev = [1, 0x2e, 0, 0x03, 0x08, 0x11, 0x01, 0, 0, 0];
    let mut dies = b"\x01f\0".to_vec();
    put(&mut dies, 0x1000, 8);
    dies.resize(0x101 - 8, 0);
    let next = super::unit(&dies);
    assert_eq!(next[0], 1);
    let strings = Strings {
        text: &[],
        lines: &[],
    };
    let left = [next.clone(), [super::unit(&[]), next].concat()].map(|info| {
        let mut text = Text::new(&strings, 0);
        let debug = read_in(
            &info,
            &abbrev,
            &strings,
            IndexSections {
                addresses: &[0; 8],
                ..IndexSections::default()
            },
            X64_PUSHED,
            &mut text,
        );
        assert_eq!(debug.subprograms.len(), 1);
        text.work_left
    });
    assert_eq!(left[0], left[1]);
}

/// An index past the unit's entries gives no value, though the next unit's
/// entries follow in the section.
///
/// The string offsets end before `scale`'s and the addresses before its
/// address. What follows is a header, whose length would read as the offset of
/// `cale` and as an address.
#[test]
fn an_index_past_the_unit_s_entries_gives_nothing() {
    let mut built = narrow(&bases(4, 8));
    built.str_offsets = [&[0][..], &NAMES[..3], &[0]]
        .map(|values| entries(4, [0, 0], 4, values))
        .concat();
    assert_eq!(built.read(), (vec![], width(), limit()));
    let mut built = narrow(&bases(4, 8));
    built.addresses = [&[0x9000][..], &ADDRESSES[..1], &[0x9000]]
        .map(|values| entries(4, [8, 0], 8, values))
        .concat();
    assert_eq!(built.read(), (vec![], width(), limit()));
}

/// A section that ends inside the unit's entries gives the whole ones before
/// the cut and nothing for the one it cuts.
#[test]
fn a_cut_table_gives_only_its_whole_entries() {
    let mut built = narrow(&bases(4, 8));
    built.str_offsets.truncate(20 + 3 * 4 + 2);
    assert_eq!(built.read(), (vec![], width(), limit()));
    let mut built = narrow(&bases(4, 8));
    built.addresses.truncate(24 + 8 + 2);
    assert_eq!(built.read(), (vec![], width(), limit()));
}

/// A string offset past `.debug_str` names nothing, and the entries around it
/// keep their names.
#[test]
fn an_indexed_offset_past_the_strings_names_nothing() {
    let mut built = narrow(&bases(4, 8));
    built.str_offsets[20 + 3 * 4..][..4].copy_from_slice(&999u32.to_le_bytes());
    assert_eq!(built.read(), (vec![], width(), limit()));
}

/// A base with no header before it that agrees with the unit finds no entries.
///
/// That is a base a linker has not filled in, one inside another unit's
/// entries, one past the section, one after a header of another version, and
/// one of addresses with another width.
#[test]
fn a_base_without_a_matching_header_finds_nothing() {
    let [strings, addresses] = bases(4, 8);
    for base in [0, 12, u64::from(u32::MAX)] {
        let stated = narrow(&[strings, (0x73, base)]).read();
        assert_eq!(stated, (vec![], width(), vec![]), "addresses at {base}");
        let stated = narrow(&[(0x72, base), addresses]).read();
        assert_eq!(stated, (vec![], vec![], vec![]), "strings at {base}");
    }
    let mut built = narrow(&bases(4, 8));
    built.addresses[22] = 4;
    assert_eq!(built.read(), (vec![], width(), vec![]));
    let mut built = narrow(&bases(4, 8));
    built.str_offsets[16] = 4;
    assert_eq!(built.read(), (vec![], vec![], vec![]));
}
