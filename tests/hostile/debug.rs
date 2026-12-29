//! DWARF that states more work or more heap than its size pays for.
//!
//! An attribute can take no byte in its entry, an expression can state any
//! length, and an entry can refer to a name or a type as long as it likes, so
//! a walk over `.debug_info` is linear in the file only where it is held to a
//! budget. Each file here once cost far more than its size.

use std::ops::RangeInclusive;
use std::path::PathBuf;

use borer_engine::num::from_usize;
use borer_engine::program::Program;

use super::{LOAD_HEAP_PER_BYTE, counting::counted, elfgen, measured, serial};

/// Bytes a load may allocate in all, freed ones too, per byte of the file.
const LOAD_ALLOCATED_PER_BYTE: usize = 64;

/// Wraps `dies` in the header of a DWARF 4 unit with 8-byte addresses.
///
/// # Arguments
///
/// * `dies` - The unit's entries, the first at offset 11.
///
/// # Panics
///
/// When the unit is longer than 32 bits state.
fn unit(dies: &[u8]) -> Vec<u8> {
    let length = u32::try_from(dies.len() + 7).expect("fits");
    [&length.to_le_bytes()[..], &[4, 0, 0, 0, 0, 0, 8], dies].concat()
}

/// Builds an ELF of 16 bytes of code and the debug sections given.
///
/// # Arguments
///
/// * `abbrev` - `.debug_abbrev`.
/// * `info` - `.debug_info`.
/// * `strings` - `.debug_str`.
fn debug_elf(abbrev: &[u8], info: Vec<u8>, strings: &[u8]) -> Vec<u8> {
    let section =
        |name, flags, va, bytes| elfgen::Sec::new(name, elfgen::PROGBITS, flags, va, bytes);
    let strings_at = 0x2000 + from_usize(abbrev.len());
    let info_at = strings_at + from_usize(strings.len());
    elfgen::build(
        elfgen::ET_EXEC,
        elfgen::EM_X86_64,
        0x1000,
        &[
            section(".text", elfgen::AX, 0x1000, vec![0xc3; 16]),
            section(".debug_abbrev", 0, 0x2000, abbrev.to_vec()),
            section(".debug_str", 0, strings_at, strings.to_vec()),
            section(".debug_info", 0, info_at, info),
        ],
    )
}

/// Loads a file and checks what the load allocated in all against its size.
///
/// # Arguments
///
/// * `bytes` - The file.
///
/// # Panics
///
/// When it does not load, or allocates more than
/// [`LOAD_ALLOCATED_PER_BYTE`].
fn load_counted(bytes: Vec<u8>) -> Program {
    let size = bytes.len();
    let (loaded, counts) = counted(|| Program::from_bytes(PathBuf::from("dwarf.elf"), bytes));
    assert!(
        counts.bytes <= LOAD_ALLOCATED_PER_BYTE * size,
        "a {size} byte file allocated {} bytes in all",
        counts.bytes
    );
    loaded.expect("the ELF loads")
}

/// Loads a file and checks the most heap the load held against its size.
///
/// # Arguments
///
/// * `bytes` - The file.
///
/// # Panics
///
/// When it does not load, or holds more than [`LOAD_HEAP_PER_BYTE`].
fn load_measured(bytes: Vec<u8>) -> Program {
    let size = bytes.len();
    let (loaded, extra) = measured(|| Program::from_bytes(PathBuf::from("dwarf.elf"), bytes));
    assert!(
        extra <= LOAD_HEAP_PER_BYTE * size,
        "a {size} byte file took {extra} bytes of heap"
    );
    loaded.expect("the ELF loads")
}

/// Returns whether the load says debug information was left out.
///
/// # Arguments
///
/// * `p` - The program loaded.
fn left_out(p: &Program) -> bool {
    p.headers.lenient.iter().any(|l| l.contains("debug info"))
}

/// Returns whether the load says debug information costs more than its work.
///
/// # Arguments
///
/// * `p` - The program loaded.
fn past_the_work(p: &Program) -> bool {
    let notes = &p.headers.lenient;
    notes.iter().any(|l| l.contains("past the work"))
}

/// An expression whose length runs to the section's end is not read past its
/// own unit.
///
/// Each 15-byte unit's root states a `DW_AT_frame_base` of all the bytes after
/// it, which copied half a gigabyte out of these 120 KB.
#[test]
fn an_expression_past_its_unit_is_not_copied() {
    let _one = serial();
    /// Units in the file.
    const UNITS: usize = 1 << 13;
    /// Bytes of one unit.
    const UNIT: usize = 15;
    let abbrev = [0x01, 0x2e, 0x00, 0x40, 0x18, 0x00, 0x00, 0x00];
    let mut info = Vec::new();
    for k in 1..=UNITS {
        let rest = u32::try_from((UNITS - k) * UNIT).expect("fits");
        let [low, middle, high, _] =
            ((rest & 0x7f) | (rest & 0x3f80) << 1 | (rest >> 14) << 16).to_le_bytes();
        info.extend(unit(&[0x01, low | 0x80, middle | 0x80, high]));
    }
    assert_eq!(info.len(), UNITS * UNIT);
    let p = load_counted(debug_elf(&abbrev, info, &[]));
    assert!(p.debug_functions.is_empty());
}

/// Abbreviations are held in no more heap than the bar allows, whether one
/// states a quarter of a million attributes or each unit has a table to itself.
///
/// An attribute takes two bytes of the file and took 24 of a list, and a table
/// of one abbreviation takes six and more than 500 of a map.
#[test]
fn dwarf_abbreviations_stay_within_the_heap_bar() {
    let _one = serial();
    /// Attributes of the one abbreviation.
    const ATTRIBUTES: usize = 1 << 18;
    /// Units, each with a table.
    const TABLES: u32 = 20_000;
    let function = b"\x02f\0\x00\x10\0\0\0\0\0\0";
    let named = [0x02, 0x2e, 0x00, 0x03, 0x08, 0x11, 0x01, 0x00, 0x00];
    let flags: Vec<u8> = [0x3f, 0x19].repeat(ATTRIBUTES);
    let long = [&[0x01, 0x2e, 0x00][..], &flags, &[0, 0], &named, &[0]].concat();
    let p = load_measured(debug_elf(&long, unit(function), &[]));
    assert_eq!(p.debug_functions.len(), 1);
    assert!(!left_out(&p), "{:?}", p.headers.lenient);

    let table = [0x01, 0x2e, 0x00, 0x00, 0x00, 0x00];
    let mut info = Vec::new();
    for k in 0..TABLES {
        let mut one = unit(&[0]);
        one[6..10].copy_from_slice(&(k * 6).to_le_bytes());
        info.extend(one);
    }
    let tables = table.repeat(usize::try_from(TABLES).expect("fits"));
    let p = load_measured(debug_elf(&tables, info, &[]));
    assert!(left_out(&p), "{:?}", p.headers.lenient);
}

/// Units that name no abbreviation table take no heap past the bar, whether they
/// have no entry or one.
///
/// A unit of nine bytes ends inside its header, whose offset of the table goes on
/// into the next unit. 60,000 offsets no table is at took 33 bytes each, beside
/// functions that spend the heap.
#[test]
fn units_without_a_table_stay_within_the_heap_bar() {
    let _one = serial();
    /// Units that name no table.
    const UNITS: u32 = 60_000;
    let abbrev = [0x01, 0x2e, 0x00, 0x03, 0x08, 0x11, 0x05, 0x00, 0x00, 0x00];
    let functions: Vec<u8> = (1..=25_000u16)
        .flat_map(|k| {
            let [low, high] = k.to_le_bytes();
            [0x01, b'f', 0, low, high]
        })
        .collect();
    let empty = (0..UNITS).flat_map(|k| {
        let [low, middle, high, _] = k.to_le_bytes();
        [5, 0, 0, 0, 4, 0, low, middle, high]
    });
    let single = (0..UNITS).flat_map(|k| {
        let mut one = unit(&[0x01]);
        one[6..10].copy_from_slice(&(0x0100_0000 + k).to_le_bytes());
        one
    });
    for units in [empty.collect::<Vec<u8>>(), single.collect()] {
        let info = [unit(&functions), units].concat();
        let p = load_measured(debug_elf(&abbrev, info, &[]));
        assert!(p.debug_functions.len() > 10_000);
        assert!(left_out(&p), "{:?}", p.headers.lenient);
    }
}

/// Attributes that take no byte of their entry are read again only as often as
/// the file's size pays for, in one unit or over many.
///
/// The abbreviation states 4096 `DW_FORM_flag_present`, and 131,072 entries of
/// one byte, or 32,768 units of one entry, use it: 537 and 134 million
/// attributes. The function before them is read, and the one after them is
/// not, which the load says.
#[test]
fn attributes_without_bytes_do_not_multiply_the_walk() {
    let _one = serial();
    /// Attributes of the abbreviation.
    const ATTRIBUTES: usize = 1 << 12;
    let flags: Vec<u8> = [0x3a, 0x19].repeat(ATTRIBUTES);
    let named = [0x02, 0x2e, 0x00, 0x03, 0x08, 0x11, 0x01, 0x00, 0x00];
    let abbrev = [&[0x01, 0x0b, 0x00][..], &flags, &[0, 0], &named, &[0]].concat();
    let before = b"\x02before\0\x00\x10\0\0\0\0\0\0";
    let after = b"\x02after\0\x08\x10\0\0\0\0\0\0";
    let one_unit = unit(&[&before[..], &[0x01].repeat(1 << 17), after].concat());
    let many_units = [unit(before), unit(&[0x01]).repeat(1 << 15), unit(after)].concat();
    for info in [one_unit, many_units] {
        let p = load_counted(debug_elf(&abbrev, info, &[]));
        let names: Vec<&str> = p.debug_functions.iter().map(|f| f.name.as_str()).collect();
        assert_eq!(names, ["before"]);
        assert!(left_out(&p), "{:?}", p.headers.lenient);
    }
}

/// A typedef whose type no C text can state is charged for the spelling it is
/// refused for.
///
/// The type is 15 `volatile` around a name of 4096 bytes that ends in `(`, so
/// each typedef the walk's heap has room for built 60 KB, 200 MB out of this
/// 86 KB file.
/// Abbreviations: 1 a base type, 2 a `volatile`, 3 a typedef.
#[test]
fn a_refused_typedef_is_charged_for_its_spelling() {
    let _one = serial();
    /// Links between a typedef and the base type.
    const LINKS: usize = 15;
    /// Typedefs in the unit.
    const TYPEDEFS: usize = 1 << 14;
    let abbrev = [
        0x01, 0x24, 0x00, 0x03, 0x08, 0x00, 0x00, 0x02, 0x35, 0x00, 0x49, 0x12, 0x00, 0x00, 0x03,
        0x16, 0x00, 0x03, 0x08, 0x49, 0x12, 0x00, 0x00, 0x00,
    ];
    let mut dies = [&[0x01][..], &[b'n'; 4095], b"(\0"].concat();
    let mut inner = 11u16;
    for _ in 0..LINKS {
        let here = u16::try_from(11 + dies.len()).expect("fits");
        dies.push(0x02);
        dies.extend(inner.to_le_bytes());
        inner = here;
    }
    let [low, high] = inner.to_le_bytes();
    dies.extend([0x03, b't', 0, low, high].repeat(TYPEDEFS));
    let p = load_counted(debug_elf(&abbrev, unit(&dies), &[]));
    assert!(left_out(&p), "{:?}", p.headers.lenient);
}

/// A typedef stated over and over is compared with the first one only as often
/// as the file's size pays for.
///
/// The first is a type of about 4,000 bytes of words and the 64,000 after it are
/// one of a few letters that is the same type: by its encoding and size, or by
/// its words. Splitting the first for each took a quarter of a gigabyte of text
/// out of this 450 KB file.
/// Abbreviations: 1 a base type with its encoding and size, 2 a typedef.
#[test]
fn a_repeated_typedef_is_charged_for_the_one_it_is_compared_with() {
    let _one = serial();
    /// Units in the file.
    const UNITS: usize = 64;
    /// Typedefs in each unit.
    const TYPEDEFS: usize = 1000;
    let abbrev = [
        0x01, 0x24, 0x00, 0x03, 0x08, 0x3e, 0x0b, 0x0b, 0x0b, 0x00, 0x00, 0x02, 0x16, 0x00, 0x03,
        0x08, 0x49, 0x11, 0x00, 0x00, 0x00,
    ];
    let base = |name: &str, size: u8| [&[0x01][..], name.as_bytes(), &[0, 0x07, size]].concat();
    let integers = format!("{}unsigned", "int ".repeat(1000));
    for (long, short, size) in [("n ".repeat(2047), "x", 8), (integers, "unsigned", 4)] {
        let short = base(short, size);
        let second = u8::try_from(11 + short.len()).expect("fits");
        let first = [&[0x02][..], b"TTTT\0", &[second]].concat();
        let repeats = [0x02, b'T', b'T', b'T', b'T', 0, 11].repeat(TYPEDEFS);
        let with_long = [&*short, &base(&long, 8), &first, &repeats].concat();
        let others = unit(&[&*short, &repeats].concat()).repeat(UNITS - 1);
        let info = [unit(&with_long), others].concat();
        let p = load_counted(debug_elf(&abbrev, info, &[]));
        assert!(past_the_work(&p), "{:?}", p.headers.lenient);
        assert_eq!(p.debug_typedefs.get("TTTT"), None);
    }
}

/// A string that does not end is searched only as often as the file's size
/// pays for.
///
/// The 131,072 entries between the two functions name one string of 4200 bytes
/// without a NUL, half a gigabyte to search. Abbreviations: 1 a block with a
/// name in `.debug_str`, 2 a function.
#[test]
fn a_string_without_an_end_does_not_multiply_the_walk() {
    let _one = serial();
    let abbrev = [
        0x01, 0x0b, 0x00, 0x03, 0x0e, 0x00, 0x00, 0x02, 0x2e, 0x00, 0x03, 0x08, 0x11, 0x01, 0x00,
        0x00, 0x00,
    ];
    let mut dies = b"\x02before\0\x00\x10\0\0\0\0\0\0".to_vec();
    dies.extend([0x01, 0, 0, 0, 0].repeat(1 << 17));
    dies.extend_from_slice(b"\x02after\0\x08\x10\0\0\0\0\0\0");
    let p = load_counted(debug_elf(&abbrev, unit(&dies), &[b's'; 4200]));
    let names: Vec<&str> = p.debug_functions.iter().map(|f| f.name.as_str()).collect();
    assert_eq!(names, ["before"]);
    assert!(left_out(&p), "{:?}", p.headers.lenient);
}

/// An entry that states its name over and over does not read it past the work
/// the file's size pays for.
///
/// Its abbreviation states 100,000 names, all one string of 4096 bytes that are
/// no UTF-8, which made 4 GB of text out of this 600 KB file. The function
/// before it is read. Abbreviations: 1 a member, 2 a function.
#[test]
fn an_entry_of_many_names_does_not_multiply_the_walk() {
    let _one = serial();
    /// Names the member states.
    const NAMES: usize = 100_000;
    let abbrev = [
        &[0x01, 0x0d, 0x00][..],
        &[0x03, 0x0e].repeat(NAMES),
        &[
            0, 0, 0x02, 0x2e, 0x00, 0x03, 0x08, 0x11, 0x01, 0x00, 0x00, 0x00,
        ],
    ]
    .concat();
    let mut dies = b"\x02before\0\x00\x10\0\0\0\0\0\0\x01".to_vec();
    dies.extend([0; 4].repeat(NAMES));
    let string = [&[0xff; 4096][..], &[0]].concat();
    let p = load_counted(debug_elf(&abbrev, unit(&dies), &string));
    let names: Vec<&str> = p.debug_functions.iter().map(|f| f.name.as_str()).collect();
    assert_eq!(names, ["before"]);
    assert!(left_out(&p), "{:?}", p.headers.lenient);
}

/// A type the heap refused is read again for a signature only as often as the
/// file's size pays for.
///
/// The enums spend the heap, so the type that follows them, whose name of 4096
/// bytes is no UTF-8, and most of the 15 pointers around it are refused. Each of
/// the function's 900 parameters needs them: 37 MB of text out of this 83 KB
/// file. Abbreviations: 1 an enum with children, 2 a value, 3 a base type, 4 a
/// pointer, 5 a function with children, 6 a parameter without a name.
#[test]
fn a_type_read_again_for_a_signature_does_not_multiply_the_walk() {
    let _one = serial();
    /// Enums before the type.
    const ENUMS: usize = 1200;
    /// Pointers around the type.
    const LINKS: usize = 15;
    /// Parameters of the function.
    const PARAMETERS: usize = 900;
    let abbrev = [
        0x01, 0x04, 0x01, 0x03, 0x08, 0x0b, 0x0b, 0x00, 0x00, 0x02, 0x28, 0x00, 0x03, 0x08, 0x1c,
        0x0b, 0x00, 0x00, 0x03, 0x24, 0x00, 0x03, 0x0e, 0x00, 0x00, 0x04, 0x0f, 0x00, 0x49, 0x13,
        0x00, 0x00, 0x05, 0x2e, 0x01, 0x03, 0x08, 0x11, 0x01, 0x00, 0x00, 0x06, 0x05, 0x00, 0x49,
        0x13, 0x00, 0x00, 0x00,
    ];
    let mut dies =
        b"\x01e\0\x04\x02a\0\0\x02b\0\x01\x02c\0\x02\x02d\0\x03\x02f\0\x04\0".repeat(ENUMS);
    let here = |dies: &[u8]| u32::try_from(11 + dies.len()).expect("fits").to_le_bytes();
    let mut inner = here(&dies);
    dies.extend([0x03, 0, 0, 0, 0]);
    for _ in 0..LINKS {
        let pointer = here(&dies);
        dies.push(0x04);
        dies.extend(inner);
        inner = pointer;
    }
    dies.extend_from_slice(b"\x05f\0\x00\x10\0\0\0\0\0\0");
    let [a, b, c, d] = inner;
    dies.extend([0x06, a, b, c, d].repeat(PARAMETERS));
    dies.push(0x00);
    let strings = [vec![0xff; 4096], vec![0; 36_000]].concat();
    let p = load_counted(debug_elf(&abbrev, unit(&dies), &strings));
    let read = p.debug_functions.iter().map(|f| f.parameters.len());
    assert_eq!(read.collect::<Vec<_>>(), [PARAMETERS]);
    let mut parameters = p.debug_functions.iter().flat_map(|f| &f.parameters);
    assert!(parameters.all(|parameter| parameter.type_name.is_none()));
    assert!(left_out(&p), "{:?}", p.headers.lenient);
}

/// A type read again is charged for every byte searched, whether or not its name
/// is one that is kept.
///
/// The type has a name of a million bytes, too long to take, so the walk passes it
/// and notes where it starts. An entry without an abbreviation ends the walk after
/// the function, so each of the function's 35,000 parameters reads the type again.
/// A name in the entry ends, and each search passes all of it: 35 GB out of this
/// 1.2 MB file. One in `.debug_str` runs to the end of the section, and each search
/// stops at 4096 bytes. Abbreviations: 1 a base type with its name in place, 2 a
/// function with children, 3 a parameter without a name, 4 a base type with its
/// name in `.debug_str`.
#[test]
fn a_name_past_the_longest_is_not_searched_for_each_parameter() {
    let _one = serial();
    /// Bytes of the type's name.
    const NAME: usize = 1_000_000;
    /// Parameters of the function.
    const PARAMETERS: usize = 35_000;
    let abbrev = [
        0x01, 0x24, 0x00, 0x03, 0x08, 0x00, 0x00, 0x02, 0x2e, 0x01, 0x03, 0x08, 0x11, 0x01, 0x00,
        0x00, 0x03, 0x05, 0x00, 0x49, 0x13, 0x00, 0x00, 0x04, 0x24, 0x00, 0x03, 0x0e, 0x00, 0x00,
        0x00,
    ];
    let name = vec![b'n'; NAME];
    let ended = [&[0x01][..], &name, &[0]].concat();
    let mut rest = b"\x02f\0\x00\x10\0\0\0\0\0\0".to_vec();
    rest.extend([0x03, 11, 0, 0, 0].repeat(PARAMETERS));
    rest.extend([0x00, 0x07, 0x00]);
    for (ty, strings) in [(ended, Vec::new()), (vec![0x04, 0, 0, 0, 0], name)] {
        let info = unit(&[ty, rest.clone()].concat());
        let p = load_counted(debug_elf(&abbrev, info, &strings));
        let read = p.debug_functions.iter().map(|f| f.parameters.len());
        assert_eq!(read.collect::<Vec<_>>(), [PARAMETERS]);
        let mut parameters = p.debug_functions.iter().flat_map(|f| &f.parameters);
        assert!(parameters.all(|parameter| parameter.type_name.is_none()));
        assert!(past_the_work(&p), "{:?}", p.headers.lenient);
    }
}

/// A type past the entry that ends the walk is not read for a parameter, so it
/// costs no work.
///
/// Its name of 5000 bytes, searched for each of 100 parameters, would spend the
/// work of this 14 KB file four times over. Abbreviations: 1 a base type, 2 a
/// function with children, 3 a parameter without a name.
#[test]
fn a_type_past_the_end_of_the_walk_is_not_read_again() {
    let _one = serial();
    /// Parameters of the function.
    const PARAMETERS: usize = 100;
    let abbrev = [
        0x01, 0x24, 0x00, 0x03, 0x08, 0x00, 0x00, 0x02, 0x2e, 0x01, 0x03, 0x08, 0x11, 0x01, 0x00,
        0x00, 0x03, 0x05, 0x00, 0x49, 0x13, 0x00, 0x00, 0x00,
    ];
    let mut dies = b"\x02f\0\x00\x10\0\0\0\0\0\0".to_vec();
    let ty = u32::try_from(11 + dies.len() + 5 * PARAMETERS + 2).expect("fits");
    let parameter = [&[0x03][..], &ty.to_le_bytes()].concat();
    dies.extend(parameter.repeat(PARAMETERS));
    dies.extend([0x00, 0x07, 0x01]);
    dies.extend([b'n'; 5000]);
    dies.push(0);
    let p = load_counted(debug_elf(&abbrev, unit(&dies), &[]));
    assert_eq!(p.debug_functions.len(), 1);
    let parameters = &p.debug_functions[0].parameters;
    assert_eq!(parameters.len(), PARAMETERS);
    assert!(parameters.iter().all(|p| p.type_name.is_none()));
    assert!(left_out(&p), "{:?}", p.headers.lenient);
    assert!(!past_the_work(&p), "{:?}", p.headers.lenient);
}

/// Entries inside other entries are held to the bar as functions and types
/// are, and the load says some were left out.
///
/// Each file is many small copies of one shape: a struct of one member, an
/// enum of five values, a function with one local, and a declared variable
/// whose type is 15 pointers deep. A map's first node alone takes 370 bytes or
/// more, and one such struct or function takes 14 of the file.
#[test]
fn dwarf_members_globals_and_locals_stay_within_the_heap_bar() {
    let _one = serial();
    /// Links of the pointer chain, each an entry of two bytes.
    const LINKS: u8 = 15;
    /// Structs kept.
    ///
    /// One takes 453 bytes while its unit is read, 29 of them for its name, so 6
    /// bytes of heap per byte of the file read 1598. Their 173 each in the map of
    /// types still stand when the rest pays for the kept ones, 776 each.
    const STRUCTS: RangeInclusive<usize> = 560..=600;
    /// Enums kept: all that are read, at 645 bytes each and 304 when kept.
    const ENUMS: RangeInclusive<usize> = 2190..=2290;
    let base = b"\x01i\0\x04\x07";
    let first = 11u8;
    let structs = (0..8000u32).flat_map(|k| {
        let name = format!("\x02s{k:04x}\0\x04");
        [name.as_bytes(), b"\x03m\0\0", &[first, 0]].concat()
    });
    let enums = (0..8000u32).flat_map(|k| {
        let name = format!("\x04e{k:04x}\0\x04");
        [
            name.as_bytes(),
            b"\x05a\0\0\x05b\0\x01\x05c\0\x02\x05d\0\x03\x05e\0\x04\0",
        ]
        .concat()
    });
    let functions = (1..20_000u16).flat_map(|k| {
        let [low, high] = k.to_le_bytes();
        [
            &[0x06, b'f', 0, low, high, 1, 0x9c][..],
            b"\x07l\0\x02\x91\x68\0",
        ]
        .concat()
    });
    let chain = first + 5;
    let pointers = (0..LINKS).flat_map(|k| {
        let to = if k == 0 { first } else { chain + 2 * (k - 1) };
        [0x08, to]
    });
    let last = chain + 2 * (LINKS - 1);
    let globals = pointers.chain([0x09, b'g', 0, last].repeat(30_000));
    let abbrev = [
        0x01, 0x24, 0x00, 0x03, 0x08, 0x0b, 0x0b, 0x3e, 0x0b, 0x00, 0x00, 0x02, 0x13, 0x01, 0x03,
        0x08, 0x0b, 0x0b, 0x00, 0x00, 0x03, 0x0d, 0x00, 0x03, 0x08, 0x38, 0x0b, 0x49, 0x11, 0x00,
        0x00, 0x04, 0x04, 0x01, 0x03, 0x08, 0x0b, 0x0b, 0x00, 0x00, 0x05, 0x28, 0x00, 0x03, 0x08,
        0x1c, 0x0b, 0x00, 0x00, 0x06, 0x2e, 0x01, 0x03, 0x08, 0x11, 0x05, 0x40, 0x18, 0x00, 0x00,
        0x07, 0x34, 0x00, 0x03, 0x08, 0x02, 0x18, 0x00, 0x00, 0x08, 0x0f, 0x00, 0x49, 0x11, 0x00,
        0x00, 0x09, 0x34, 0x00, 0x03, 0x08, 0x49, 0x11, 0x00, 0x00, 0x00,
    ];
    let shapes: [Vec<u8>; 4] = [
        structs.collect(),
        enums.collect(),
        functions.collect(),
        globals.collect(),
    ];
    let kept = shapes.map(|entries| {
        let dies = [&base[..], &entries].concat();
        let p = load_measured(debug_elf(&abbrev, unit(&dies), &[]));
        assert!(left_out(&p), "{:?}", p.headers.lenient);
        let locals = p.debug_functions.iter().filter(|f| !f.locals.is_empty());
        [p.debug_types.len(), locals.count(), p.debug_globals.len()]
    });
    let [structs, enums, functions, globals] = kept;
    assert!(
        STRUCTS.contains(&structs[0]) && ENUMS.contains(&enums[0]),
        "{structs:?} {enums:?}"
    );
    assert!(
        functions[1] > 0 && globals[2] > 0,
        "{functions:?} {globals:?}"
    );
}

/// The names a unit's types hold themselves are held to the bar beside those
/// the functions copy, and the load says some types were left out.
///
/// The parameters name a string of 4095 bytes in `.debug_str` until the names
/// have the two bytes per byte of the file they may take. The typedefs after them
/// have 20 letters each, which cost 40 bytes of heap beside the entry's 137. The
/// two together took 9.4 bytes per byte of the file. Abbreviations: 1 a function
/// with children, 2 a parameter, 3 a base type, 4 a typedef.
#[test]
fn names_types_hold_themselves_stay_within_the_heap_bar() {
    let _one = serial();
    /// Units of functions. Each may copy three quarters of what is left.
    const UNITS: u16 = 4;
    /// Functions in each, of two parameters.
    const FUNCTIONS: u16 = 60;
    let abbrev = [
        0x01, 0x2e, 0x01, 0x03, 0x08, 0x11, 0x05, 0x00, 0x00, 0x02, 0x05, 0x00, 0x03, 0x0e, 0x00,
        0x00, 0x03, 0x24, 0x00, 0x03, 0x08, 0x00, 0x00, 0x04, 0x16, 0x00, 0x03, 0x08, 0x49, 0x11,
        0x00, 0x00, 0x00,
    ];
    let functions = (0..UNITS).flat_map(|k| {
        let dies: Vec<u8> = (0..FUNCTIONS)
            .flat_map(|f| {
                let [low, high] = (0x1000 + k * FUNCTIONS + f).to_le_bytes();
                [
                    &[0x01, b'f', 0, low, high][..],
                    &[0x02, 0, 0, 0, 0].repeat(2),
                    &[0],
                ]
                .concat()
            })
            .collect();
        unit(&dies)
    });
    let typedefs =
        (0..20_000).flat_map(|k| [&[0x04][..], format!("t{k:019}\0").as_bytes(), &[11]].concat());
    let types: Vec<u8> = b"\x03int\0".iter().copied().chain(typedefs).collect();
    let info = functions.chain(unit(&types)).collect();
    let strings = [&[b'n'; 4095][..], &[0]].concat();
    let p = load_measured(debug_elf(&abbrev, info, &strings));
    assert!(left_out(&p), "{:?}", p.headers.lenient);
}
