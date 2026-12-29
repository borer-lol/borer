//! What a walk that leaves entries out still says of a type's name.

use super::{Strings, X64_PUSHED, named, read_in, unit};
use crate::dwarf;

/// Abbreviations of types whose names are read or left out.
///
/// 1 is a typedef, 2 a base type with its encoding and size, 3 a pointer without
/// a target, 4 a base type and 5 a typedef whose name is `DW_FORM_strx1`, which
/// is not read, 6 a typedef with its name in `.debug_str`.
const GAPS: [u8; 53] = [
    0x01, 0x16, 0x00, 0x03, 0x08, 0x49, 0x13, 0x00, 0x00, 0x02, 0x24, 0x00, 0x03, 0x08, 0x3e, 0x0b,
    0x0b, 0x0b, 0x00, 0x00, 0x03, 0x0f, 0x00, 0x00, 0x00, 0x04, 0x24, 0x00, 0x03, 0x25, 0x3e, 0x0b,
    0x0b, 0x0b, 0x00, 0x00, 0x05, 0x16, 0x00, 0x03, 0x25, 0x00, 0x00, 0x06, 0x16, 0x00, 0x03, 0x0e,
    0x49, 0x13, 0x00, 0x00, 0x00,
];

/// Writes a base type, `pointers` pointers and typedefs of the base type, whose
/// entries are those of [`GAPS`].
fn typedefs_after(base: &str, scalar: [u8; 2], pointers: usize, names: &[&str]) -> Vec<u8> {
    let mut dies = vec![0x02];
    named(&mut dies, base);
    dies.extend_from_slice(&scalar);
    dies.extend(vec![0x03; pointers]);
    for name in names {
        dies.push(0x01);
        named(&mut dies, name);
        dies.extend_from_slice(&12u32.to_le_bytes());
    }
    dies
}

/// A typedef the heap had no room for leaves its name without a certain type,
/// whether another definition of it was read before or is read after.
///
/// The second unit's 100 pointers take the heap of a file of no bytes, so its
/// typedefs, both of 64 bits, are refused. The other names stay certain.
#[test]
fn a_typedef_refused_for_heap_leaves_its_name_uncertain() {
    use dwarf::Meaning::{Type, Unread, Unsettled};
    let strings = Strings {
        text: &[],
        lines: &[],
    };
    let narrow = ("unsigned int", [0x07, 4]);
    let wide = ("unsigned long", [0x07, 8]);
    let info = [
        unit(&typedefs_after(narrow.0, narrow.1, 0, &["early", "kept"])),
        unit(&typedefs_after(wide.0, wide.1, 100, &["early", "late"])),
        unit(&typedefs_after(narrow.0, narrow.1, 0, &["late", "other"])),
    ]
    .concat();
    let mut text = dwarf::Text::new(&strings, 0);
    let debug = dwarf::read_in(&info, &GAPS, &strings, X64_PUSHED, &mut text);
    assert!(debug.skipped > 0, "the heap is spent");
    for (name, meaning) in [
        ("early", Unsettled),
        ("late", Unread),
        ("kept", Type("unsigned int")),
        ("other", Type("unsigned int")),
        ("absent", Unread),
    ] {
        assert_eq!(debug.typedefs.meaning(name), meaning, "{name}");
    }
}

/// A base type whose name does not read may be a `long`, so no width of one is
/// certain, and a typedef of another type keeps its meaning.
#[test]
fn a_base_type_of_an_unread_name_leaves_long_uncertain() {
    use dwarf::Meaning::Type;
    let strings = Strings {
        text: &[],
        lines: &[],
    };
    for (base, long) in [("int", 32), ("long int", 64)] {
        let read = typedefs_after(base, [0x05, long / 8], 0, &["T"]);
        let unread = [&*read, &[0x04, 0x00, 0x05, 0x04]].concat();
        for (dies, expected) in [(&read, Some(long)), (&unread, None)] {
            let typedefs = read_in(&unit(dies), &GAPS, &strings).typedefs;
            assert_eq!(typedefs.long(32), expected, "{base}");
            assert_eq!(typedefs.meaning("T"), Type(base), "{base}");
        }
    }
}

/// A unit the section ends inside leaves every name uncertain, also where the
/// section ends between two entries.
#[test]
fn a_unit_longer_than_its_section_leaves_every_name_uncertain() {
    use dwarf::Meaning::{Type, Unread, Unsettled, Unstated};
    let strings = Strings {
        text: &[],
        lines: &[],
    };
    let whole = unit(&typedefs_after("long int", [0x05, 8], 0, &["T", "last"]));
    let last = b"\x01last\0\x0c\0\0\0".len();
    let cut = &whole[..whole.len() - last];
    for (info, known, absent, long) in [
        (&*whole, Type("long int"), Unstated, Some(64)),
        (cut, Unsettled, Unread, None),
    ] {
        let typedefs = read_in(info, &GAPS, &strings).typedefs;
        assert_eq!(typedefs.meaning("T"), known);
        assert_eq!(typedefs.meaning("absent"), absent);
        assert_eq!(typedefs.long(32), long);
    }
}

/// A typedef refused for heap that says what the known one does leaves its name
/// certain where the unit's map has its type.
///
/// It is uncertain where the map had no room either. The name may stand in
/// `.debug_str`.
#[test]
fn a_typedef_refused_for_heap_is_compared_with_the_known_one() {
    use dwarf::Meaning::{Type, Unsettled};
    let strings = Strings {
        text: b"T\0",
        lines: &[],
    };
    let base = ("unsigned int", [0x07, 4]);
    let first = unit(&typedefs_after(base.0, base.1, 0, &["T"]));
    let types_first = typedefs_after(base.0, base.1, 100, &["T"]);
    let mut types_last = vec![0x03; 100];
    types_last.extend(typedefs_after(base.0, base.1, 0, &[]));
    types_last.extend_from_slice(b"\x01T\0\x70\0\0\0");
    let mut stored = typedefs_after(base.0, base.1, 100, &[]);
    stored.extend_from_slice(b"\x06\0\0\0\0\x0c\0\0\0");
    for (again, meaning) in [
        (types_first, Type("unsigned int")),
        (stored, Type("unsigned int")),
        (types_last, Unsettled),
    ] {
        let info = [&*first, &unit(&again)].concat();
        let mut text = dwarf::Text::new(&strings, 0);
        let debug = dwarf::read_in(&info, &GAPS, &strings, X64_PUSHED, &mut text);
        assert!(debug.skipped > 0, "the heap is spent");
        assert_eq!(debug.typedefs.meaning("T"), meaning);
    }
}

/// A typedef whose name does not read leaves every name uncertain, and one whose
/// name is too long to be one leaves none so. A `long` is certain beside both, as
/// no typedef defines one.
///
/// The name is not read for its form, or as the string section ends inside it. It
/// is too long by one byte, in the entry and in the string section.
#[test]
fn a_typedef_of_no_name_leaves_names_uncertain_only_where_one_may_be_unread() {
    use dwarf::Meaning::{Type, Unread, Unsettled, Unstated};
    let long = "n".repeat(dwarf::STRING_MAX + 1);
    let mut in_place = vec![0x01];
    named(&mut in_place, &long);
    in_place.extend_from_slice(&12u32.to_le_bytes());
    let stored = b"\x06\0\0\0\0\x0c\0\0\0";
    let strings = |text| Strings { text, lines: &[] };
    let ended = format!("{long}\0");
    for (base, bits) in [("int", 32), ("long int", 64)] {
        let read = typedefs_after(base, [0x05, bits / 8], 0, &["T"]);
        for (after, text, unread) in [
            (&[0x05, 0x00][..], &b""[..], true),
            (&stored[..], &b"cut"[..], true),
            (&*in_place, &b""[..], false),
            (&stored[..], ended.as_bytes(), false),
        ] {
            let info = unit(&[&*read, after].concat());
            let typedefs = read_in(&info, &GAPS, &strings(text)).typedefs;
            let (known, absent) = if unread {
                (Unsettled, Unread)
            } else {
                (Type(base), Unstated)
            };
            assert_eq!(typedefs.meaning("T"), known, "{base}");
            assert_eq!(typedefs.meaning("absent"), absent, "{base}");
            assert_eq!(typedefs.long(32), Some(bits), "{base}");
        }
    }
}
