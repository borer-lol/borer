//! What the walk's budgets keep and leave out ([`crate::dwarf::budget`]).

use super::{X64_PUSHED, abbrev, named, read_in, unit};
use crate::dwarf::{self, IndexSections, Strings};

/// Only a string an entry is named by takes heap.
///
/// The smallest file's heap holds 58 of the 100 linker names, of 120 bytes
/// each, that stand before the function. Abbreviations: 1 a declaration with
/// nothing but a `DW_AT_linkage_name`, 2 a function.
#[test]
fn a_string_that_names_no_entry_takes_no_heap() {
    let abbrev = [
        0x01, 0x2e, 0x00, 0x6e, 0x0e, 0x00, 0x00, 0x02, 0x2e, 0x00, 0x03, 0x0e, 0x11, 0x01, 0x00,
        0x00, 0x00,
    ];
    let mut section = Vec::new();
    let mut dies = Vec::new();
    for k in 0..100u32 {
        dies.push(0x01);
        dies.extend_from_slice(&(k * 121).to_le_bytes());
        section.extend_from_slice(format!("{k:0120}\0").as_bytes());
    }
    dies.push(0x02);
    dies.extend_from_slice(&12_100u32.to_le_bytes());
    dies.extend_from_slice(&0x1000u64.to_le_bytes());
    section.extend_from_slice(b"kept\0");
    let strings = Strings {
        text: &section,
        lines: &[],
    };
    let mut text = dwarf::Text::new(&strings, 0);
    let debug = dwarf::read_in(
        &unit(&dies),
        &abbrev,
        &strings,
        IndexSections::default(),
        X64_PUSHED,
        &mut text,
    );
    let names: Vec<&str> = debug.subprograms.iter().map(|f| &*f.name).collect();
    assert_eq!(names, ["kept"]);
    assert_eq!(debug.skipped, 0);
}

/// The units of a debug build, whose names are all in `.debug_str`.
#[derive(Default)]
struct Built {
    /// `.debug_info` of the units that are whole.
    info: Vec<u8>,
    /// The entries of the unit being built, which begin with the `int`
    /// everything is.
    dies: Vec<u8>,
    /// `.debug_str`, each string once.
    section: Vec<u8>,
    /// Where each string is.
    offsets: std::collections::BTreeMap<String, u32>,
}

impl Built {
    /// Abbreviations: 1 a base type, 2 a function with children, 3 a parameter,
    /// 4 a local, 5 a struct with children, 6 a member, 7 a pointer.
    const ABBREV: [u8; 72] = [
        0x01, 0x24, 0x00, 0x03, 0x0e, 0x0b, 0x0b, 0x3e, 0x0b, 0x00, 0x00, 0x02, 0x2e, 0x01, 0x03,
        0x0e, 0x11, 0x01, 0x40, 0x18, 0x49, 0x13, 0x00, 0x00, 0x03, 0x05, 0x00, 0x03, 0x0e, 0x49,
        0x13, 0x00, 0x00, 0x04, 0x34, 0x00, 0x03, 0x0e, 0x49, 0x13, 0x02, 0x18, 0x00, 0x00, 0x05,
        0x13, 0x01, 0x03, 0x0e, 0x0b, 0x0b, 0x00, 0x00, 0x06, 0x0d, 0x00, 0x03, 0x0e, 0x49, 0x13,
        0x38, 0x0b, 0x00, 0x00, 0x07, 0x0f, 0x00, 0x49, 0x13, 0x00, 0x00, 0x00,
    ];

    /// Starts a unit with `int`, at offset 12, ending the one before.
    fn start(&mut self) {
        if !self.dies.is_empty() {
            self.info.extend(unit(&std::mem::take(&mut self.dies)));
        }
        self.entry(1, "int");
        self.dies.extend_from_slice(&[4, 0x05]);
    }

    /// Returns the offset in its unit of the next entry, as a reference states it.
    fn here(&self) -> [u8; 4] {
        u32::try_from(12 + self.dies.len())
            .expect("fits")
            .to_le_bytes()
    }

    /// Adds an entry's code and its name.
    fn entry(&mut self, code: u8, name: &str) {
        let end = u32::try_from(self.section.len()).expect("fits");
        let at = *self.offsets.entry(name.to_owned()).or_insert(end);
        if at == end {
            named(&mut self.section, name);
        }
        self.dies.push(code);
        self.dies.extend_from_slice(&at.to_le_bytes());
    }

    /// Adds functions that return an `int` and take and keep others.
    ///
    /// # Arguments
    ///
    /// * `count` - How many functions.
    /// * `parameters` - How many parameters each has.
    /// * `locals` - How many locals each has, at most six.
    fn functions(&mut self, count: u64, parameters: u8, locals: u8) {
        for k in 0..count {
            self.entry(2, &format!("fn{k:04}"));
            let address = 0x1000 + k * 16;
            self.dies.extend_from_slice(&address.to_le_bytes());
            self.dies.extend_from_slice(&[1, 0x9c, 12, 0, 0, 0]);
            for p in 0..parameters {
                self.entry(3, &format!("p{p}"));
                self.dies.extend_from_slice(&[12, 0, 0, 0]);
            }
            for l in 0..locals {
                self.entry(4, &format!("l{l}"));
                let location = [2, 0x91, 0x40 + l * 8];
                self.dies.extend_from_slice(&[12, 0, 0, 0]);
                self.dies.extend_from_slice(&location);
            }
            self.dies.push(0);
        }
    }

    /// Adds structs of five members each, every name its own.
    ///
    /// # Arguments
    ///
    /// * `numbers` - A number for each struct, in its names.
    fn structs(&mut self, numbers: std::ops::Range<usize>) {
        for k in numbers {
            self.entry(5, &format!("s{k:04}"));
            self.dies.push(20);
            for m in 0..5u8 {
                self.entry(6, &format!("m{k:04}_{m}"));
                self.dies.extend_from_slice(&[12, 0, 0, 0, m * 4]);
            }
            self.dies.push(0);
        }
    }

    /// Reads the units out of a file of `file_len` bytes.
    ///
    /// The last unit has a table of its own, where 60 abbreviations no entry
    /// uses stand before the others.
    fn read(mut self, file_len: usize) -> dwarf::Debug {
        let mut last = unit(&self.dies);
        last[8..12].copy_from_slice(&72u32.to_le_bytes());
        self.info.extend(last);
        let mut abbrev = Self::ABBREV.to_vec();
        abbrev.extend((8..68u8).flat_map(|code| [code, 0x34, 0, 0, 0]));
        abbrev.extend_from_slice(&Self::ABBREV);
        let strings = Strings {
            text: &self.section,
            lines: &[],
        };
        let mut text = dwarf::Text::new(&strings, file_len);
        dwarf::read_in(
            &self.info,
            &abbrev,
            &strings,
            IndexSections::default(),
            X64_PUSHED,
            &mut text,
        )
    }
}

/// Returns how many functions, parameters and locals a file names.
fn counts(debug: &dwarf::Debug) -> (usize, usize, usize) {
    let functions = &debug.subprograms;
    (
        functions.len(),
        functions.iter().map(|f| f.parameters.len()).sum(),
        functions.iter().map(|f| f.locals.len()).sum(),
    )
}

/// A file of debug information alone keeps every parameter and local of its
/// functions.
///
/// A function of two parameters and three locals takes 200 bytes of a file
/// `objcopy --only-keep-debug` wrote from an unoptimized x86-64 build.
#[test]
fn a_file_of_functions_keeps_their_parameters_and_locals() {
    let mut built = Built::default();
    built.start();
    built.functions(1000, 2, 3);
    let debug = built.read(200 * 1000);
    assert_eq!(counts(&debug), (1000, 2000, 3000));
    assert_eq!(debug.skipped, 0);
}

/// A program whose structs are half its file keeps them, and the functions
/// after them.
///
/// A struct of five members takes 126 bytes of entries and strings.
#[test]
fn a_file_half_of_structs_keeps_them_and_its_functions() {
    let mut built = Built::default();
    built.start();
    built.structs(0..1000);
    built.functions(500, 1, 0);
    let debug = built.read(2 * 126 * 1000);
    assert_eq!(counts(&debug), (500, 500, 0));
    let members = debug.types.values().map(|ty| {
        let crate::analysis::utypes::UserType::Struct(s) = ty else {
            panic!("{ty:?} is not a struct");
        };
        s.fields.len()
    });
    assert_eq!((debug.types.len(), members.sum::<usize>()), (1000, 5000));
    assert_eq!(debug.skipped, 0);
}

/// Structs that spend the heap give it to the functions of a later unit.
///
/// Ten units state 100 structs each, which take 776 KB. The heap is 360 KB, and
/// the functions take 225 of it.
#[test]
fn functions_take_the_heap_of_the_structs_before_them() {
    let mut built = Built::default();
    for first in (0..1000).step_by(100) {
        built.start();
        built.structs(first..first + 100);
    }
    built.start();
    built.functions(500, 1, 0);
    let debug = built.read(60_000);
    assert_eq!(counts(&debug), (500, 500, 0));
    assert!(!debug.types.is_empty() && debug.types.len() < 1000);
    assert!(debug.skipped > 0);
}

/// A function its unit ends inside lists no parameters, wherever the end is.
///
/// Before the end stands one parameter, then the zero that ends the function's
/// children, nothing, or half of the next entry's code. The unit after it is
/// read, and the walk says one was left.
#[test]
fn a_function_its_unit_ends_inside_lists_no_parameters() {
    let strings = Strings {
        text: &[],
        lines: &[],
    };
    let function = |name: &str, address: u64, end: &[u8]| {
        let mut dies = vec![0x01];
        named(&mut dies, name);
        dies.extend_from_slice(&address.to_le_bytes());
        dies.extend_from_slice(b"\x02x\0");
        dies.extend_from_slice(end);
        unit(&dies)
    };
    for (end, extent, listed) in [
        (&[0x00][..], dwarf::Extent::ReturnUnread, 1),
        (&[][..], dwarf::Extent::NameOnly, 0),
        (&[0x80][..], dwarf::Extent::NameOnly, 0),
    ] {
        let info = [function("f", 0x1000, end), function("g", 0x2000, &[0])].concat();
        let debug = read_in(&info, &abbrev(), &strings);
        let read: Vec<_> = debug
            .subprograms
            .iter()
            .map(|f| (f.name.as_str(), f.extent, f.parameters.len()))
            .collect();
        let expected = [("f", extent, listed), ("g", dwarf::Extent::ReturnUnread, 1)];
        assert_eq!(read, expected, "a unit that ends with {end:x?}");
        assert_eq!(debug.unparsed, listed == 0);
    }
}

/// A walk that stops for its text, or a unit left for its depth, says so.
///
/// The text has room for one of two names of two bytes, or the unit is one level
/// deeper than is read. Abbreviations: 1 a function, 2 a block with children.
#[test]
fn a_walk_that_stops_early_says_so() {
    let abbrev = [
        0x01, 0x2e, 0x00, 0x03, 0x08, 0x11, 0x01, 0x00, 0x00, 0x02, 0x0b, 0x01, 0x00, 0x00, 0x00,
    ];
    let functions = b"\x01fa\0\0\x10\0\0\0\0\0\0\x01fb\0\0\x20\0\0\0\0\0\0";
    let strings = Strings {
        text: &[],
        lines: &[],
    };
    for (dies, copy_left, unread) in [
        (functions.to_vec(), dwarf::TEXT_MAX, false),
        (functions.to_vec(), 3, true),
        (vec![0x02; dwarf::DIE_DEPTH_MAX], dwarf::TEXT_MAX, false),
        (vec![0x02; dwarf::DIE_DEPTH_MAX + 1], dwarf::TEXT_MAX, true),
    ] {
        let mut text = dwarf::Text::new(&strings, 0);
        text.copy_left = copy_left;
        let debug = dwarf::read_in(
            &unit(&dies),
            &abbrev,
            &strings,
            IndexSections::default(),
            X64_PUSHED,
            &mut text,
        );
        assert_eq!(debug.unread, unread, "{} entries", dies.len());
        assert_eq!(debug.note().is_some(), unread);
    }
}

/// The sizes the budgets charge, the same on every host, are not below what
/// this one takes.
#[test]
fn the_charged_sizes_cover_the_real_ones() {
    use crate::analysis::utypes::{TypeExpr, UserField};
    use dwarf::budget::{CHILDREN_SIZE, FIELD_SIZE, LOCAL_SIZE, SYMBOL_SIZE, TYPE_EXPR_SIZE};
    let sizes = [
        (TYPE_EXPR_SIZE, size_of::<TypeExpr>()),
        (FIELD_SIZE, size_of::<(u64, UserField)>()),
        (LOCAL_SIZE, size_of::<(i64, String)>()),
        (CHILDREN_SIZE, size_of::<dwarf::Children>()),
        (SYMBOL_SIZE, size_of::<crate::program::Symbol>()),
    ];
    for (charged, real) in sizes {
        assert!(charged >= real, "{sizes:?}");
    }
}

/// A variable refused for heap takes none of what the functions after it need.
///
/// At the start of a walk a quarter of the heap is the functions', which a
/// variable must leave with both its places, 326 bytes.
#[test]
fn a_refused_variable_takes_no_heap() {
    let mut text = dwarf::Text::new(
        &Strings {
            text: &[],
            lines: &[],
        },
        0,
    );
    text.paces(1, 1);
    let kept = (0..100).filter(|_| text.takes_global()).count();
    let left = text.heap_left;
    assert_eq!((kept, left), (26, 3172));
    assert!(!text.takes_global());
    assert_eq!(text.heap_left, left);
}

/// A type is kept with all its members or not at all.
///
/// The first struct's 200 members do not fit the heap of a file of no bytes,
/// where the second's one does once they are dropped. The unit ends inside the
/// third. Abbreviations: 1 a base type, 2 a struct with children, 3 a member.
#[test]
fn a_struct_with_a_member_unread_is_left_out() {
    let abbrev = [
        0x01, 0x24, 0x00, 0x03, 0x08, 0x0b, 0x0b, 0x3e, 0x0b, 0x00, 0x00, 0x02, 0x13, 0x01, 0x03,
        0x08, 0x0b, 0x0b, 0x00, 0x00, 0x03, 0x0d, 0x00, 0x03, 0x08, 0x49, 0x13, 0x38, 0x0b, 0x00,
        0x00, 0x00,
    ];
    let strings = Strings {
        text: &[],
        lines: &[],
    };
    let mut dies = b"\x01int\0\x04\x05".to_vec();
    for (name, members) in [("wide", 200u8), ("small", 1), ("open", 2)] {
        dies.push(0x02);
        named(&mut dies, name);
        dies.push(4);
        for m in 0..members {
            dies.push(0x03);
            named(&mut dies, &format!("m{m}"));
            dies.extend_from_slice(&[12, 0, 0, 0, m]);
        }
        dies.push(0x00);
    }
    dies.pop();
    let mut text = dwarf::Text::new(&strings, 0);
    let debug = dwarf::read_in(
        &unit(&dies),
        &abbrev,
        &strings,
        IndexSections::default(),
        X64_PUSHED,
        &mut text,
    );
    let names: Vec<&str> = debug.types.keys().map(String::as_str).collect();
    assert_eq!(names, ["small"]);
    assert_eq!(debug.skipped, 1);
}

/// A unit left before its end says so, and padding after the last does not.
///
/// The first function reads. After it stands an entry in a form not read
/// (`DW_FORM_GNU_strp_alt`), one of no abbreviation, a unit of an unknown
/// version, a unit without a table, or zeros. Abbreviations: 1 a function, 2 one
/// named in that form.
#[test]
fn a_unit_left_before_its_end_says_so() {
    let abbrev = [
        0x01, 0x2e, 0x00, 0x03, 0x08, 0x11, 0x01, 0x00, 0x00, 0x02, 0x2e, 0x00, 0x03, 0xa1, 0x3e,
        0x00, 0x00, 0x00,
    ];
    let strings = Strings {
        text: &[],
        lines: &[],
    };
    let function = b"\x01f\0\0\x10\0\0\0\0\0\0";
    let entries = |after: &[u8]| unit(&[&function[..], after].concat());
    let mut future = unit(&[0x01, 0]);
    future[4] = 1;
    let mut lost = unit(&[0x01, 0]);
    lost[8] = 0xff;
    let left = "debug info in a form not read left out";
    for (info, expected) in [
        (entries(&[0x02, 0, 0, 0, 0]), Some(left)),
        (entries(&[0x07]), Some(left)),
        ([entries(&[]), future].concat(), Some(left)),
        ([entries(&[]), lost].concat(), Some(left)),
        ([entries(&[]), vec![0; 32]].concat(), None),
    ] {
        let debug = read_in(&info, &abbrev, &strings);
        assert_eq!(debug.subprograms.len(), 1);
        let note = debug.note();
        let said = note.as_deref().and_then(|n| n.split_once(", so"));
        assert_eq!(said.map(|(what, _)| what), expected);
    }
}

/// A unit with more structs than the heap holds keeps those that fit, less what
/// the functions after them take, which still name a struct that does not.
///
/// A struct takes 701 bytes of the 360,000 while its unit is read, 85 of them
/// for its name, and 776 when it is kept. By that 509 are read, and 255 kept once
/// the 101 functions have taken 45,447, where 365 would be without them. The last
/// function returns and takes a pointer to the last struct, which has no room.
#[test]
fn a_unit_past_the_heap_keeps_the_structs_that_fit() {
    let mut built = Built::default();
    built.start();
    built.structs(0..2000);
    let last = built.here();
    built.structs(2000..2001);
    let pointer = built.here();
    built.dies.push(7);
    built.dies.extend_from_slice(&last);
    built.functions(100, 1, 0);
    built.entry(2, "own");
    built.dies.extend_from_slice(&0x8000u64.to_le_bytes());
    built.dies.extend_from_slice(&[1, 0x9c]);
    built.dies.extend_from_slice(&pointer);
    built.entry(3, "device");
    built.dies.extend_from_slice(&pointer);
    built.dies.push(0);
    let debug = built.read(60_000);
    assert_eq!(counts(&debug), (101, 101, 0));
    let own = &debug.subprograms[100];
    let spelled = Some("struct s2000 *");
    assert_eq!(own.extent, dwarf::Extent::Whole);
    assert_eq!(own.return_type.as_deref(), spelled);
    assert_eq!(own.parameters[0].type_name.as_deref(), spelled);
    let kept = debug.types.len();
    assert!((245..=265).contains(&kept), "{kept} structs");
    assert!(debug.skipped > 0);
}

/// A reference into the middle of an entry names no type, in a unit whose
/// entries were all taken and in one the walk leaves at an entry of no
/// abbreviation.
///
/// The bytes from the third of the only type on read as a type named `b`.
/// Abbreviations: 1 a base type, 2 a function with children, 3 a parameter
/// without a name.
#[test]
fn a_reference_into_an_entry_names_no_type() {
    let abbrev = [
        0x01, 0x24, 0x00, 0x03, 0x08, 0x0b, 0x0b, 0x3e, 0x0b, 0x00, 0x00, 0x02, 0x2e, 0x01, 0x03,
        0x08, 0x11, 0x01, 0x49, 0x13, 0x00, 0x00, 0x03, 0x05, 0x00, 0x49, 0x13, 0x00, 0x00, 0x00,
    ];
    let strings = Strings {
        text: &[],
        lines: &[],
    };
    let dies = [
        &b"\x01a\x01b\0\x04\x05"[..],
        b"\x02f\0\x00\x10\0\0\0\0\0\0\x0e\0\0\0",
        b"\x03\x0e\0\0\0\0",
    ]
    .concat();
    for (after, left) in [(&[][..], false), (&[0x07, 0, 0, 0][..], true)] {
        let debug = read_in(&unit(&[&*dies, after].concat()), &abbrev, &strings);
        let f = &debug.subprograms[0];
        assert_eq!(
            (f.extent, f.parameters.len()),
            (dwarf::Extent::ReturnUnread, 1)
        );
        assert_eq!((&f.return_type, &f.parameters[0].type_name), (&None, &None));
        assert_eq!(debug.note().is_some(), left);
    }
}

/// A type the walk had no room for is named by a reference to its start, and by
/// none into it. One past the entry the walk stops at is named by neither.
///
/// The heap is 11,648 bytes, the least of any file. The functions take 576, the
/// enum 4936 once it ends, and the pointers what is left, so the type after them
/// is refused. The enum's 95 values give back 4560, enough to read it. The bytes
/// from its third on read as a type named `b`. Abbreviations: 1 a base type, 2 a
/// function, 3 an enum with children, 4 a value, 5 a pointer to nothing.
#[test]
fn a_type_without_room_is_named_only_by_its_start() {
    let abbrev = [
        0x01, 0x24, 0x00, 0x03, 0x08, 0x0b, 0x0b, 0x3e, 0x0b, 0x00, 0x00, 0x02, 0x2e, 0x00, 0x03,
        0x08, 0x11, 0x01, 0x49, 0x13, 0x00, 0x00, 0x03, 0x04, 0x01, 0x03, 0x08, 0x0b, 0x0b, 0x00,
        0x00, 0x04, 0x28, 0x00, 0x03, 0x08, 0x1c, 0x0b, 0x00, 0x00, 0x05, 0x0f, 0x00, 0x00, 0x00,
        0x00,
    ];
    let strings = Strings {
        text: &[],
        lines: &[],
    };
    let mut types = b"\x03e\0\x04".to_vec();
    types.extend((0..95u8).flat_map(|value| [0x04, b'v', 0, value]));
    types.push(0x00);
    types.extend([0x05; 50]);
    let refused = 12 + 3 * 15 + types.len();
    types.extend_from_slice(b"\x01a\x01b\0\x04\x05\x07");
    let past = 12 + 3 * 15 + types.len();
    types.extend_from_slice(b"\x01int\0\x04\x05");
    let mut dies = Vec::new();
    for (name, at) in [(b'f', refused), (b'g', refused + 2), (b'h', past)] {
        dies.extend_from_slice(&[0x02, name, 0, name, 0x10, 0, 0, 0, 0, 0, 0]);
        dies.extend_from_slice(&u32::try_from(at).expect("fits").to_le_bytes());
    }
    dies.extend(types);
    let debug = read_in(&unit(&dies), &abbrev, &strings);
    let returned: Vec<_> = debug
        .subprograms
        .iter()
        .map(|f| (f.name.as_str(), f.return_type.as_deref()))
        .collect();
    assert_eq!(returned, [("f", Some("a\x01b")), ("g", None), ("h", None)]);
    assert!(debug.skipped > 0 && debug.unparsed);
}

/// A struct whose member's type had no room is kept with that member when there
/// is room at the unit's end, and left out whole when there is not.
///
/// The heap is 50,004 bytes. An enum of 200 values takes 9976 of them until the
/// unit ends and 6544 after, the 400 pointers take the rest, and the last of
/// them, which the struct has, is refused. One enum gives back 3288, too little
/// to read any type, and two give back enough. Abbreviations: 1 a base type, 2 an
/// enum with children, 3 a value, 4 a struct with children, 5 a member, 6 a
/// pointer.
#[test]
fn a_member_whose_type_had_no_room_is_read_again_or_its_struct_left_out() {
    use crate::analysis::utypes::{TypeExpr, UserType};
    let abbrev = [
        0x01, 0x24, 0x00, 0x03, 0x08, 0x0b, 0x0b, 0x3e, 0x0b, 0x00, 0x00, 0x02, 0x04, 0x01, 0x03,
        0x08, 0x0b, 0x0b, 0x00, 0x00, 0x03, 0x28, 0x00, 0x03, 0x08, 0x1c, 0x0b, 0x00, 0x00, 0x04,
        0x13, 0x01, 0x03, 0x08, 0x0b, 0x0b, 0x00, 0x00, 0x05, 0x0d, 0x00, 0x03, 0x08, 0x49, 0x13,
        0x38, 0x0b, 0x00, 0x00, 0x06, 0x0f, 0x00, 0x49, 0x13, 0x00, 0x00, 0x00,
    ];
    let strings = Strings {
        text: &[],
        lines: &[],
    };
    for (enums, kept) in [(1, false), (2, true)] {
        let mut dies = b"\x01int\0\x04\x05".to_vec();
        for e in 0..enums {
            dies.push(0x02);
            named(&mut dies, &format!("e{e}"));
            dies.push(4);
            for value in 0..200u8 {
                dies.push(0x03);
                named(&mut dies, &format!("v{e}_{value}"));
                dies.push(value);
            }
            dies.push(0x00);
        }
        dies.extend_from_slice(b"\x04s\0\x10\x05m\0\x0c\0\0\0\0\x05n\0");
        let last = u32::try_from(12 + dies.len() + 6 + 399 * 5).expect("fits");
        dies.extend_from_slice(&last.to_le_bytes());
        dies.extend_from_slice(&[8, 0x00]);
        dies.extend([0x06, 0x0c, 0, 0, 0].repeat(400));
        let mut text = dwarf::Text::new(&strings, 8334);
        let debug = dwarf::read_in(
            &unit(&dies),
            &abbrev,
            &strings,
            IndexSections::default(),
            X64_PUSHED,
            &mut text,
        );
        assert!(debug.skipped > 0);
        let fields = match debug.types.get("s") {
            Some(UserType::Struct(s)) => s.fields.values().map(|f| f.ty.clone()).collect(),
            _ => Vec::new(),
        };
        let stated = [TypeExpr::I32, TypeExpr::Ptr(Box::new(TypeExpr::I32))];
        assert_eq!(
            fields,
            if kept { &stated[..] } else { &[] },
            "{enums} enums"
        );
        assert_eq!(debug.types.len(), enums + usize::from(kept));
    }
}

/// A struct with a member whose type is in another unit is kept without that
/// member, in a unit that is not read to its end.
///
/// `b` names its type by an offset past the unit, `c` by a signature equal to the
/// offset of `int`. The entry after the struct has no abbreviation.
/// Abbreviations: 1 a base type, 2 a struct with children, 3 to 5 a member whose
/// type is a `DW_FORM_ref4`, a `DW_FORM_ref_addr` and a `DW_FORM_ref_sig8`.
#[test]
fn a_member_whose_type_is_in_another_unit_does_not_drop_its_struct() {
    use crate::analysis::utypes::{TypeExpr, UserType};
    let abbrev = [
        0x01, 0x24, 0x00, 0x03, 0x08, 0x0b, 0x0b, 0x3e, 0x0b, 0x00, 0x00, 0x02, 0x13, 0x01, 0x03,
        0x08, 0x0b, 0x0b, 0x00, 0x00, 0x03, 0x0d, 0x00, 0x03, 0x08, 0x49, 0x13, 0x38, 0x0b, 0x00,
        0x00, 0x04, 0x0d, 0x00, 0x03, 0x08, 0x49, 0x10, 0x38, 0x0b, 0x00, 0x00, 0x05, 0x0d, 0x00,
        0x03, 0x08, 0x49, 0x20, 0x38, 0x0b, 0x00, 0x00, 0x00,
    ];
    let strings = Strings {
        text: &[],
        lines: &[],
    };
    let dies = [
        &b"\x01int\0\x04\x05\x02s\0\x10"[..],
        b"\x03a\0\x0c\0\0\0\0",
        b"\x04b\0\0\x10\0\0\x04",
        b"\x05c\0\x0c\0\0\0\0\0\0\0\x08\0",
        b"\x07\0",
    ]
    .concat();
    let debug = read_in(&unit(&dies), &abbrev, &strings);
    let Some(UserType::Struct(s)) = debug.types.get("s") else {
        panic!("the struct is kept: {:?}", debug.types);
    };
    let fields: Vec<_> = s.fields.values().map(|f| (&*f.name, &f.ty)).collect();
    assert_eq!(fields, [("a", &TypeExpr::I32)]);
    assert_eq!(debug.skipped, 0);
    assert!(debug.unparsed);
}

/// A type that cannot be read again, as the work is spent, takes no heap of one
/// kept.
#[test]
fn a_walk_without_work_drops_no_type() {
    use crate::analysis::utypes::{TypeExpr, UserType};
    let strings = Strings {
        text: &[],
        lines: &[],
    };
    let mut text = dwarf::Text::new(&strings, 0);
    text.keep_type("byte".to_owned(), UserType::Alias(TypeExpr::U8));
    text.heap_left = 0;
    assert!(!text.works(usize::MAX));
    assert!(!text.frees_type());
    assert_eq!(text.types.len(), 1);
    text.stopped = false;
    assert!(!text.frees_type());
    assert!(text.types.is_empty());
}

/// A name an entry holds itself is charged for the text it becomes when that is
/// longer than its bytes: three for each that is no UTF-8.
#[test]
fn a_name_that_is_no_utf8_is_charged_for_its_text() {
    let strings = Strings {
        text: &[],
        lines: &[],
    };
    let mut text = dwarf::Text::new(&strings, 0);
    let (work, heap) = (text.work_left, text.heap_left);
    assert_eq!(text.own(&[b'n'; 4096]).map(|n| n.len()), Some(4096));
    assert_eq!((text.work_left, text.heap_left), (work, heap));
    assert_eq!(text.own(&[0xff; 100]).map(|n| n.len()), Some(300));
    assert_eq!((text.work_left, text.heap_left), (work - 300, heap - 300));
    assert_eq!(text.own(&[0xff; 4096]), None);
    assert_eq!((text.heap_left, text.skipped), (heap - 300, 1));
}

/// Structs a unit states again count once against the most a file may state.
#[test]
fn structs_stated_again_leave_room_for_a_new_one() {
    let mut built = Built::default();
    built.start();
    built.structs(0..4500);
    built.start();
    built.structs(0..4501);
    let debug = built.read(1 << 24);
    assert_eq!((debug.types.len(), debug.skipped), (4501, 0));
    assert_eq!(debug.note(), None);
}

/// Structs past the most a file may state are left out, and the walk says so.
#[test]
fn structs_past_the_most_of_a_file_are_said_to_be_left_out() {
    for (count, capped) in [(dwarf::TYPES_MAX, false), (dwarf::TYPES_MAX + 1, true)] {
        let mut built = Built::default();
        built.start();
        built.structs(0..count);
        let debug = built.read(1 << 24);
        assert_eq!((debug.types.len(), debug.skipped), (dwarf::TYPES_MAX, 0));
        assert_eq!((debug.capped, debug.unread), (capped, false));
        assert_eq!(debug.note().is_some(), capped);
    }
}

/// Members past the most of a struct, and variables past the most of a file, are
/// left out, and the walk says so.
///
/// Abbreviations: 1 a struct with children, 2 a member at offset 0, 3 a variable.
#[test]
fn members_and_variables_past_the_most_are_said_to_be_left_out() {
    use crate::analysis::utypes::FIELDS_MAX;
    let abbrev = [
        0x01, 0x13, 0x01, 0x03, 0x08, 0x0b, 0x0b, 0x00, 0x00, 0x02, 0x0d, 0x00, 0x03, 0x08, 0x38,
        0x0b, 0x00, 0x00, 0x03, 0x34, 0x00, 0x03, 0x08, 0x00, 0x00, 0x00,
    ];
    let strings = Strings {
        text: &[],
        lines: &[],
    };
    let said = "a debug info type or list longer than is read left out, so some types, \
                members and variables read as unknown";
    for (members, variables, capped) in [
        (FIELDS_MAX, dwarf::GLOBALS_MAX, false),
        (FIELDS_MAX + 1, 0, true),
        (0, dwarf::GLOBALS_MAX + 1, true),
    ] {
        let mut dies = b"\x01s\0\x04".to_vec();
        dies.extend(b"\x02m\0\0".repeat(members));
        dies.push(0x00);
        dies.extend(b"\x03v\0".repeat(variables));
        let mut text = dwarf::Text::new(&strings, 1 << 24);
        let debug = dwarf::read_in(
            &unit(&dies),
            &abbrev,
            &strings,
            IndexSections::default(),
            X64_PUSHED,
            &mut text,
        );
        assert_eq!((debug.capped, debug.skipped), (capped, 0));
        assert_eq!(debug.note().as_deref(), capped.then_some(said));
    }
}

/// An entry larger than the whole heap takes none of the types kept before it.
#[test]
fn an_entry_past_the_whole_heap_drops_no_type() {
    let strings = Strings {
        text: &[],
        lines: &[],
    };
    let mut text = dwarf::Text::new(&strings, 0);
    let whole = text.heap_left;
    let alias = crate::analysis::utypes::TypeExpr::U8;
    text.keep_type(
        "byte".to_owned(),
        crate::analysis::utypes::UserType::Alias(alias),
    );
    assert!(!text.holds(whole + 1));
    assert_eq!(text.types.len(), 1);
    assert!(text.holds(whole));
    assert!(text.types.is_empty());
}

/// A string refused while the heap is spent is read once it is back.
///
/// The first unit's pointers take the heap of a file of no bytes, so the name
/// its three typedefs share is refused each time. The next unit's function has
/// the same name. Abbreviations: 1 a pointer, 2 a typedef, 3 a function.
#[test]
fn a_string_refused_for_heap_is_read_later() {
    let abbrev = [
        0x01, 0x0f, 0x00, 0x00, 0x00, 0x02, 0x16, 0x00, 0x03, 0x0e, 0x00, 0x00, 0x03, 0x2e, 0x00,
        0x03, 0x0e, 0x11, 0x01, 0x00, 0x00, 0x00,
    ];
    let name = "n".repeat(100);
    let mut section = Vec::new();
    named(&mut section, &name);
    let strings = Strings {
        text: &section,
        lines: &[],
    };
    let mut text = dwarf::Text::new(&strings, 0);
    let mut read = |dies: &[u8]| {
        let debug = dwarf::read_in(
            &unit(dies),
            &abbrev,
            &strings,
            IndexSections::default(),
            X64_PUSHED,
            &mut text,
        );
        (debug.subprograms, text.interned.len())
    };
    let types = [vec![0x01; 100], [0x02, 0, 0, 0, 0].repeat(3)].concat();
    assert_eq!(read(&types), (vec![], 0));
    let (functions, strings_read) = read(&[0x03, 0, 0, 0, 0, 0, 0x10, 0, 0, 0, 0, 0, 0]);
    let names: Vec<&str> = functions.iter().map(|f| f.name.as_str()).collect();
    assert_eq!((names, strings_read), (vec![name.as_str()], 1));
}
