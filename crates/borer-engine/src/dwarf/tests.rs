use super::Strings;
use crate::program::Arch;

/// Bytes an x86-64 call pushes, the target of a test that names none.
const X64_PUSHED: i64 = 8;

/// Runs [`super::read_in`] with a fresh [`super::Text`] budget for a test.
fn read_in(info: &[u8], abbrev: &[u8], strings: &Strings<'_>) -> super::Debug {
    super::read_in(
        info,
        abbrev,
        strings,
        X64_PUSHED,
        &mut super::Text::new(strings, info.len() + abbrev.len()),
    )
}

/// Builds an abbreviation table declaring a function and a parameter.
fn abbrev() -> Vec<u8> {
    vec![
        0x01, 0x2e, 0x01, 0x03, 0x08, 0x11, 0x01, 0x00, 0x00, 0x02, 0x05, 0x00, 0x03, 0x08, 0x00,
        0x00, 0x00,
    ]
}

/// Wraps `dies` in a DWARF 5 unit header.
fn unit(dies: &[u8]) -> Vec<u8> {
    let mut body: Vec<u8> = Vec::new();
    body.extend_from_slice(&5u16.to_le_bytes());
    body.push(0x01);
    body.push(8);
    body.extend_from_slice(&0u32.to_le_bytes());
    body.extend_from_slice(dies);
    let mut out = u32::try_from(body.len())
        .expect("fits")
        .to_le_bytes()
        .to_vec();
    out.extend_from_slice(&body);
    out
}

/// The header of every kind of DWARF 5 unit is read to its end, in 32-bit and
/// 64-bit DWARF, so the first entry reads.
///
/// Each kind stands with the bytes it adds after the abbreviation offset: 8 of a
/// signature or an identifier, and an offset for a type.
#[test]
fn a_unit_header_ends_where_its_kind_says() {
    let strings = Strings {
        text: &[],
        lines: &[],
    };
    for (kind, narrow, wide) in [
        (0x01, 0, 0),
        (0x02, 12, 16),
        (0x03, 0, 0),
        (0x04, 8, 8),
        (0x05, 8, 8),
        (0x06, 12, 16),
    ] {
        for (offset, added) in [(4, narrow), (8, wide)] {
            let mut body = vec![5, 0, kind, 8];
            body.resize(body.len() + offset, 0);
            body.resize(body.len() + added, 0xee);
            body.extend_from_slice(b"\x01f\0\0\x10\0\0\0\0\0\0\0");
            let length = u8::try_from(body.len()).expect("fits");
            let mut info = if offset == 8 { vec![0xff; 4] } else { vec![] };
            info.push(length);
            info.resize(info.len() + offset - 1, 0);
            info.extend(body);
            let found = read_in(&info, &abbrev(), &strings).subprograms;
            let named: Vec<_> = found.iter().map(|f| (f.low_pc, f.name.as_str())).collect();
            assert_eq!(named, [(0x1000, "f")], "kind {kind}, offsets of {offset}");
        }
    }
}

/// A named function with its parameters is read out of a unit.
#[test]
fn a_named_function_is_read() {
    let mut dies: Vec<u8> = Vec::new();
    dies.push(0x01);
    dies.extend_from_slice(b"main\0");
    dies.extend_from_slice(&0x0001_4000u64.to_le_bytes());
    dies.push(0x02);
    dies.extend_from_slice(b"argc\0");
    dies.push(0x02);
    dies.extend_from_slice(b"argv\0");
    dies.push(0x00);
    let info = unit(&dies);
    let strings = Strings {
        text: &[],
        lines: &[],
    };
    let found = read_in(&info, &abbrev(), &strings).subprograms;
    assert_eq!(found.len(), 1, "{found:?}");
    assert_eq!(found[0].low_pc, 0x0001_4000);
    assert_eq!(found[0].name, "main");
    let names: Vec<&str> = found[0]
        .parameters
        .iter()
        .map(|p| p.name.as_str())
        .collect();
    assert_eq!(names, vec!["argc", "argv"]);
}

/// A parameter with no name keeps its place, so the one after it is not
/// taken for the first: `int on(int, char *s)`.
///
/// Abbreviations 3 and 4 are a parameter with no name but a type and a
/// `char`-like base type; the type is the unit's first entry, at offset 12.
#[test]
fn an_unnamed_parameter_keeps_its_position() {
    let mut abbrev = abbrev();
    abbrev.pop();
    abbrev.extend_from_slice(&[
        0x03, 0x05, 0x00, 0x49, 0x13, 0x00, 0x00, 0x04, 0x24, 0x00, 0x03, 0x08, 0x00, 0x00, 0x00,
    ]);
    let mut dies = b"\x04int\0\x01on\0".to_vec();
    dies.extend_from_slice(&0x1000u64.to_le_bytes());
    dies.push(0x03);
    dies.extend_from_slice(&12u32.to_le_bytes());
    dies.extend_from_slice(b"\x02s\0\0");
    let strings = Strings {
        text: &[],
        lines: &[],
    };
    let found = read_in(&unit(&dies), &abbrev, &strings).subprograms;
    let [unnamed, s] = found[0].parameters.as_slice() else {
        panic!("two parameters: {:?}", found[0].parameters);
    };
    assert_eq!((unnamed.name.as_str(), s.name.as_str()), ("", "s"));
    assert_eq!(unnamed.type_name.as_deref(), Some("int"));
}

/// A function whose parameters do not all fit the name budget lists none, and
/// the walk goes on to the next function.
///
/// Of 400 bytes a quarter is kept for the types, so `f` has room for two of
/// its three 128-byte names, and `s` would fit after them.
#[test]
fn parameters_past_the_name_budget_leave_the_next_function_whole() {
    let mut dies = b"\x01f\0".to_vec();
    dies.extend_from_slice(&0x1000u64.to_le_bytes());
    let long = "p".repeat(128);
    dies.extend_from_slice(format!("\x02{long}\0").repeat(3).as_bytes());
    dies.extend_from_slice(b"\x02s\0\0\x01g\0");
    dies.extend_from_slice(&0x2000u64.to_le_bytes());
    dies.extend_from_slice(b"\x02x\0\0");
    let strings = Strings {
        text: &[],
        lines: &[],
    };
    let mut text = super::Text::new(&strings, 0);
    text.copy_left = 400;
    let debug = super::read_in(&unit(&dies), &abbrev(), &strings, X64_PUSHED, &mut text);
    let listed: Vec<(&str, Vec<&str>)> = debug
        .subprograms
        .iter()
        .map(|f| {
            let names = f.parameters.iter().map(|p| p.name.as_str()).collect();
            (f.name.as_str(), names)
        })
        .collect();
    assert_eq!(listed, [("f", vec![]), ("g", vec!["x"])]);
    assert_eq!(debug.skipped, 2);
}

/// A function whose parameters do not fit the name budget keeps a local
/// stated after them, and takes no parameter stated after that.
///
/// Of 400 bytes a quarter is kept for the types, so two of the three
/// 128-byte names fit, and `a` and `s` would each fit after them.
/// Abbreviation 4 is a named parameter.
#[test]
fn a_local_after_parameters_past_the_name_budget_is_kept() {
    let mut abbrev = locals_abbrev();
    abbrev.pop();
    abbrev.extend_from_slice(&[0x04, 0x05, 0x00, 0x03, 0x08, 0x00, 0x00, 0x00]);
    let mut dies = b"\x01f\0".to_vec();
    dies.extend_from_slice(&0x1000u64.to_le_bytes());
    dies.extend_from_slice(b"\x01\x9c");
    let long = "p".repeat(128);
    dies.extend_from_slice(format!("\x04{long}\0").repeat(3).as_bytes());
    variable(&mut dies, 0x02, "a", &[0x91, 0x68]);
    dies.extend_from_slice(b"\x04s\0\0");
    let strings = Strings {
        text: &[],
        lines: &[],
    };
    let mut text = super::Text::new(&strings, 0);
    text.copy_left = 400;
    let debug = super::read_in(&unit(&dies), &abbrev, &strings, X64_PUSHED, &mut text);
    let f = &debug.subprograms[0];
    assert!(f.parameters.is_empty(), "{:?}", f.parameters);
    assert_eq!(f.locals, [(-0x10, "a".to_owned())].into());
    assert_eq!(debug.skipped, 2);
}

/// The parameters of a call inlined into a function are the inlined
/// callee's, not the function's: `sgr_dbname` took none, and the
/// `__dest` of the `memcpy` inlined into it read as its parameter.
#[test]
fn an_inlined_call_s_parameters_are_not_the_function_s() {
    let mut abbrev = abbrev();
    abbrev.pop();
    abbrev.extend_from_slice(&[0x03, 0x1d, 0x01, 0x00, 0x00, 0x00]);
    let mut dies: Vec<u8> = Vec::new();
    dies.push(0x01);
    dies.extend_from_slice(b"f\0");
    dies.extend_from_slice(&0x1000u64.to_le_bytes());
    dies.push(0x02);
    dies.extend_from_slice(b"argc\0");
    dies.push(0x03);
    dies.push(0x02);
    dies.extend_from_slice(b"__dest\0");
    dies.push(0x00);
    dies.push(0x00);
    let info = unit(&dies);
    let strings = Strings {
        text: &[],
        lines: &[],
    };
    let found = read_in(&info, &abbrev, &strings).subprograms;
    assert_eq!(found.len(), 1, "{found:?}");
    let names: Vec<&str> = found[0]
        .parameters
        .iter()
        .map(|p| p.name.as_str())
        .collect();
    assert_eq!(names, vec!["argc"]);
}

/// A typedef reads as the C type it stands for, and one of an unnamed
/// structure as that structure under the typedef's own name.
#[test]
fn a_typedef_reads_as_what_it_stands_for() {
    let abbrev: Vec<u8> = vec![
        0x01, 0x16, 0x00, 0x03, 0x08, 0x49, 0x13, 0x00, 0x00, 0x02, 0x24, 0x00, 0x03, 0x08, 0x00,
        0x00, 0x03, 0x13, 0x00, 0x00, 0x00, 0x00,
    ];
    let mut dies: Vec<u8> = vec![0x01];
    dies.extend_from_slice(b"uLong\0");
    dies.extend_from_slice(&33u32.to_le_bytes());
    dies.push(0x01);
    dies.extend_from_slice(b"Bits\0");
    dies.extend_from_slice(&52u32.to_le_bytes());
    let base_at = 12 + dies.len();
    dies.push(0x02);
    dies.extend_from_slice(b"long unsigned int\0");
    let struct_at = 12 + dies.len();
    dies.push(0x03);
    assert_eq!(
        (base_at, struct_at),
        (33, 52),
        "the offsets the references assume"
    );
    let info = unit(&dies);
    let strings = Strings {
        text: &[],
        lines: &[],
    };
    let typedefs = read_in(&info, &abbrev, &strings).typedefs;
    let got: Vec<(&str, &str)> = typedefs
        .iter()
        .map(|(n, t)| (n.as_str(), t.as_str()))
        .collect();
    assert_eq!(
        got,
        vec![("Bits", "struct Bits"), ("uLong", "long unsigned int")]
    );
}

/// A name held in `.debug_str` is resolved through the offset.
#[test]
fn a_name_resolves_through_the_string_section() {
    let abbrev: Vec<u8> = vec![0x01, 0x2e, 0x00, 0x03, 0x0e, 0x11, 0x01, 0x00, 0x00, 0x00];
    let mut dies: Vec<u8> = vec![0x01];
    dies.extend_from_slice(&4u32.to_le_bytes());
    dies.extend_from_slice(&0x2000u64.to_le_bytes());
    let info = unit(&dies);
    let strings = Strings {
        text: b"one\0resolved\0",
        lines: &[],
    };
    let found = read_in(&info, &abbrev, &strings).subprograms;
    assert_eq!(found.len(), 1, "{found:?}");
    assert_eq!(found[0].name, "resolved");
}

/// Returns the functions of a second unit that declares `late` in its first
/// entry, at offset 12, and defines it at `0x2000` by a
/// `DW_AT_specification`.
///
/// Abbreviations: 1 a subprogram with a name only, 2 a definition with an
/// address and the reference.
///
/// # Arguments
///
/// * `form` - `DW_FORM_*` of the reference.
/// * `reference` - The reference's bytes.
fn late_definition(form: u8, reference: &[u8]) -> Vec<(u64, String)> {
    let abbrev: Vec<u8> = vec![
        0x01, 0x2e, 0x00, 0x03, 0x08, 0x00, 0x00, 0x02, 0x2e, 0x00, 0x11, 0x01, 0x47, form, 0x00,
        0x00, 0x00,
    ];
    let mut info = unit(b"\x01decoy\0");
    let mut dies = b"\x01late\0\x02".to_vec();
    dies.extend_from_slice(&0x2000u64.to_le_bytes());
    dies.extend_from_slice(reference);
    info.extend_from_slice(&unit(&dies));
    let strings = Strings {
        text: &[],
        lines: &[],
    };
    let found = read_in(&info, &abbrev, &strings).subprograms;
    found.into_iter().map(|f| (f.low_pc, f.name)).collect()
}

/// A definition in a unit after the first takes the name of the entry it
/// refers to by an offset in its own unit.
///
/// An entry of another unit gives no name, nor does one that only refers to
/// a named one in turn.
#[test]
fn a_definition_in_a_later_unit_takes_its_declaration_s_name() {
    let named = late_definition(0x13, &12u32.to_le_bytes());
    assert_eq!(named, [(0x2000, "late".to_owned())]);
}

/// A `DW_FORM_ref_addr` takes an address in DWARF 2 and an offset from
/// DWARF 3 on, so what follows it still reads.
///
/// The unit's first entry, at offset 11, declares `far`. Abbreviations: 1 a
/// subprogram with a name only, 2 a definition with a `DW_AT_specification`
/// and then an address, 3 a definition with its own name.
#[test]
fn a_section_reference_is_as_wide_as_its_version_says() {
    let abbrev: Vec<u8> = vec![
        0x01, 0x2e, 0x00, 0x03, 0x08, 0x00, 0x00, 0x02, 0x2e, 0x00, 0x47, 0x10, 0x11, 0x01, 0x00,
        0x00, 0x03, 0x2e, 0x00, 0x11, 0x01, 0x03, 0x08, 0x00, 0x00, 0x00,
    ];
    let strings = Strings {
        text: &[],
        lines: &[],
    };
    for (version, reference) in [
        (2u8, &[11, 0, 0, 0, 0, 0, 0, 0][..]),
        (3, &[11, 0, 0, 0][..]),
    ] {
        let mut body = vec![version, 0, 0, 0, 0, 0, 8];
        body.extend_from_slice(b"\x01far\0\x02");
        body.extend_from_slice(reference);
        body.extend_from_slice(&0x2000u64.to_le_bytes());
        body.push(0x03);
        body.extend_from_slice(&0x3000u64.to_le_bytes());
        body.extend_from_slice(b"near\0");
        let length = u32::try_from(body.len()).expect("fits");
        let info = [&length.to_le_bytes()[..], &body].concat();
        let found = read_in(&info, &abbrev, &strings).subprograms;
        let named: Vec<(u64, &str)> = found.iter().map(|f| (f.low_pc, f.name.as_str())).collect();
        assert_eq!(
            named,
            [(0x2000, "far"), (0x3000, "near")],
            "DWARF {version}"
        );
    }
}

/// A signature or an offset into a supplementary file names no entry of the
/// unit, though its value is the offset of one.
///
/// Forms: `0x1c` `DW_FORM_ref_sup4`, `0x20` `DW_FORM_ref_sig8`, `0x24`
/// `DW_FORM_ref_sup8`.
#[test]
fn a_reference_out_of_the_section_names_nothing() {
    assert!(late_definition(0x1c, &12u32.to_le_bytes()).is_empty());
    assert!(late_definition(0x20, &12u64.to_le_bytes()).is_empty());
    assert!(late_definition(0x24, &12u64.to_le_bytes()).is_empty());
}

/// A return type stated by an offset into a supplementary file is
/// unresolved, not the type at that offset of the unit.
///
/// Abbreviations: 1 a base type, 2 a subprogram whose `DW_AT_type` is a
/// `DW_FORM_ref_sup4`.
#[test]
fn a_type_out_of_the_section_is_unresolved() {
    let abbrev: Vec<u8> = vec![
        0x01, 0x24, 0x00, 0x03, 0x08, 0x00, 0x00, 0x02, 0x2e, 0x00, 0x03, 0x08, 0x11, 0x01, 0x49,
        0x1c, 0x00, 0x00, 0x00,
    ];
    let mut dies = b"\x01int\0\x02f\0".to_vec();
    dies.extend_from_slice(&0x1000u64.to_le_bytes());
    dies.extend_from_slice(&12u32.to_le_bytes());
    let strings = Strings {
        text: &[],
        lines: &[],
    };
    let found = read_in(&unit(&dies), &abbrev, &strings).subprograms;
    assert_eq!(found.len(), 1, "{found:?}");
    assert_eq!(found[0].return_type, None);
}

/// A type is read by following the chain of entries that build it.
///
/// A parameter points at a pointer, which points at a const, which points
/// at a base type, and only the whole chain says `const char *`.
#[test]
fn a_type_chain_reads_as_c_source() {
    let abbrev: Vec<u8> = vec![
        0x01, 0x2e, 0x01, 0x03, 0x08, 0x11, 0x01, 0x49, 0x13, 0x00, 0x00, 0x02, 0x05, 0x00, 0x03,
        0x08, 0x49, 0x13, 0x00, 0x00, 0x03, 0x0f, 0x00, 0x49, 0x13, 0x00, 0x00, 0x04, 0x26, 0x00,
        0x49, 0x13, 0x00, 0x00, 0x05, 0x24, 0x00, 0x03, 0x08, 0x00, 0x00, 0x00,
    ];
    let mut dies: Vec<u8> = Vec::new();
    dies.push(0x01);
    dies.extend_from_slice(b"f\0");
    dies.extend_from_slice(&0x1000u64.to_le_bytes());
    dies.extend_from_slice(&45u32.to_le_bytes());
    let param_at = 12 + dies.len();
    dies.push(0x02);
    dies.extend_from_slice(b"s\0");
    dies.extend_from_slice(&35u32.to_le_bytes());
    dies.push(0x00);
    let pointer_at = 12 + dies.len();
    dies.push(0x03);
    dies.extend_from_slice(&40u32.to_le_bytes());
    let const_at = 12 + dies.len();
    dies.push(0x04);
    dies.extend_from_slice(&45u32.to_le_bytes());
    let base_at = 12 + dies.len();
    dies.push(0x05);
    dies.extend_from_slice(b"char\0");
    assert_eq!(
        (param_at, pointer_at, const_at, base_at),
        (27, 35, 40, 45),
        "the offsets the references assume"
    );
    let info = unit(&dies);
    let strings = Strings {
        text: &[],
        lines: &[],
    };
    let found = read_in(&info, &abbrev, &strings).subprograms;
    assert_eq!(found.len(), 1, "{found:?}");
    assert_eq!(found[0].return_type.as_deref(), Some("char"));
    assert_eq!(found[0].parameters.len(), 1);
    assert_eq!(
        found[0].parameters[0].type_name.as_deref(),
        Some("const char *")
    );
}

/// Builds an abbreviation table declaring subprograms that state a
/// frame base, variables that state a location, and a lexical block.
fn locals_abbrev() -> Vec<u8> {
    vec![
        0x01, 0x2e, 0x01, 0x03, 0x08, 0x11, 0x01, 0x40, 0x09, 0x00, 0x00, 0x02, 0x34, 0x00, 0x03,
        0x08, 0x02, 0x09, 0x00, 0x00, 0x03, 0x0b, 0x01, 0x00, 0x00, 0x00,
    ]
}

/// Appends a variable's entry: code, name, then an exprloc.
fn variable(dies: &mut Vec<u8>, code: u8, name: &str, expr: &[u8]) {
    dies.push(code);
    dies.extend_from_slice(name.as_bytes());
    dies.push(0);
    dies.push(u8::try_from(expr.len()).expect("fits"));
    dies.extend_from_slice(expr);
}

/// A frame-relative variable lands on the slot its subprogram's frame
/// base states, whatever base the compiler chose.
///
/// The caller's frame base sits a word above the entry stack pointer,
/// the frame pointer's a word under it, so the same `DW_OP_fbreg`
/// offset names a different slot under each. A variable inside a
/// lexical block still lives in its function's frame, and a name the
/// text synthesizes for itself, a slot past the span a frame holds, the
/// return address's own slot, a location no whole `DW_OP_fbreg` states,
/// another local's slot, and a frame base this reader does not reduce
/// all leave the map without their name.
#[test]
fn fbreg_locals_land_by_their_frame_base() {
    let mut dies: Vec<u8> = Vec::new();
    dies.push(0x01);
    dies.extend_from_slice(b"cfa_fn\0");
    dies.extend_from_slice(&0x1000u64.to_le_bytes());
    dies.push(1);
    dies.extend_from_slice(&[0x9c]);
    variable(&mut dies, 0x02, "a", &[0x91, 0x68]);
    dies.push(0x03);
    variable(&mut dies, 0x02, "b", &[0x91, 0x70]);
    dies.push(0x00);
    variable(&mut dies, 0x02, "local_8", &[0x91, 0x60]);
    variable(&mut dies, 0x02, "at_zero", &[0x91, 0x78]);
    variable(&mut dies, 0x02, "far", &[0x91, 0x80, 0x80, 0x04]);
    variable(&mut dies, 0x02, "reg", &[0x50]);
    variable(&mut dies, 0x02, "empty", &[]);
    variable(&mut dies, 0x02, "again", &[0x91, 0x68]);
    dies.push(0x00);
    dies.push(0x01);
    dies.extend_from_slice(b"bp_fn\0");
    dies.extend_from_slice(&0x2000u64.to_le_bytes());
    dies.push(1);
    dies.extend_from_slice(&[0x56]);
    variable(&mut dies, 0x02, "c", &[0x91, 0x70]);
    dies.push(0x00);
    dies.push(0x01);
    dies.extend_from_slice(b"odd_fn\0");
    dies.extend_from_slice(&0x3000u64.to_le_bytes());
    dies.push(2);
    dies.extend_from_slice(&[0x77, 0x00]);
    variable(&mut dies, 0x02, "h", &[0x91, 0x70]);
    dies.push(0x00);
    let info = unit(&dies);
    let strings = Strings {
        text: &[],
        lines: &[],
    };
    let found = read_in(&info, &locals_abbrev(), &strings).subprograms;
    assert_eq!(found.len(), 3, "{found:?}");
    let locals = |name: &str| {
        found
            .iter()
            .find(|f| f.name == name)
            .unwrap_or_else(|| panic!("no {name}"))
            .locals
            .clone()
    };
    assert_eq!(
        locals("cfa_fn"),
        [(-0x10, "a".to_owned()), (-0x08, "b".to_owned())]
            .into_iter()
            .collect::<std::collections::BTreeMap<_, _>>()
    );
    assert_eq!(
        locals("bp_fn"),
        [(-0x18i64, "c".to_owned())].into_iter().collect()
    );
    assert!(locals("odd_fn").is_empty(), "an unread base names nothing");
}

/// A function of a later unit counts its locals from its own frame base.
///
/// The first unit's function counts from the caller's frame and the
/// second's from the frame pointer, so one offset is two slots.
#[test]
fn a_later_unit_s_locals_count_from_their_own_frame_base() {
    let mut info: Vec<u8> = Vec::new();
    for (name, low_pc, base) in [("first", 0x1000u64, 0x9c), ("second", 0x2000, 0x56)] {
        let mut dies = vec![0x01];
        dies.extend_from_slice(name.as_bytes());
        dies.push(0);
        dies.extend_from_slice(&low_pc.to_le_bytes());
        dies.extend_from_slice(&[1, base]);
        variable(&mut dies, 0x02, "v", &[0x91, 0x70]);
        dies.push(0x00);
        info.extend(unit(&dies));
    }
    let strings = Strings {
        text: &[],
        lines: &[],
    };
    let found = read_in(&info, &locals_abbrev(), &strings).subprograms;
    let slots: Vec<(&str, Vec<i64>)> = found
        .iter()
        .map(|f| (f.name.as_str(), f.locals.keys().copied().collect()))
        .collect();
    assert_eq!(slots, [("first", vec![-0x08]), ("second", vec![-0x18])]);
}

/// Returns the locals of a function that states `a` 8 bytes below its frame base
/// and `b` 16 below, by slot.
///
/// # Arguments
///
/// * `arch` - The architecture it is for.
/// * `base` - The `DW_OP_*` of its frame base.
fn frame_locals(arch: Arch, base: u8) -> Vec<(i64, String)> {
    let isa = arch.isa().expect("the architecture is known");
    let address = u8::try_from(isa.bits() / 8).expect("fits");
    let mut dies = b"\x01f\0".to_vec();
    dies.resize(dies.len() + usize::from(address), 0x10);
    dies.extend_from_slice(&[1, base]);
    variable(&mut dies, 0x02, "a", &[0x91, 0x78]);
    variable(&mut dies, 0x02, "b", &[0x91, 0x70]);
    dies.push(0x00);
    let mut info = unit(&dies);
    info[7] = address;
    let strings = Strings {
        text: &[],
        lines: &[],
    };
    let mut text = super::Text::new(&strings, info.len());
    let pushed = i64::from(isa.pushed_by_call());
    let debug = super::read_in(&info, &locals_abbrev(), &strings, pushed, &mut text);
    assert_eq!(debug.subprograms.len(), 1);
    debug.subprograms[0].locals.clone().into_iter().collect()
}

/// An x86-64 call pushes 8 bytes, so what lies 8 below the caller's frame is
/// the return address and no local. `rbp` is register 6.
#[test]
fn x86_64_locals_count_from_the_pushed_return_address() {
    let locals = |base| frame_locals(Arch::X86_64, base);
    assert_eq!(locals(0x9c), [(-0x08, "b".to_owned())]);
    assert_eq!(
        locals(0x56),
        [(-0x18, "b".to_owned()), (-0x10, "a".to_owned())]
    );
    assert!(locals(0x55).is_empty());
}

/// An x86 call pushes 4 bytes, and `ebp` is register 5.
#[test]
fn x86_locals_count_from_the_pushed_return_address() {
    let locals = |base| frame_locals(Arch::X86, base);
    assert_eq!(
        locals(0x9c),
        [(-0x0c, "b".to_owned()), (-0x04, "a".to_owned())]
    );
    assert_eq!(
        locals(0x55),
        [(-0x14, "b".to_owned()), (-0x0c, "a".to_owned())]
    );
    assert!(locals(0x56).is_empty());
}

/// An arm64 call pushes nothing, so the caller's frame ends where the stack
/// pointer is at entry. Registers 5 and 6 are no frame pointer there, and where
/// `x29` points in the frame is not stated.
#[test]
fn arm64_locals_count_from_the_entry_stack_pointer() {
    let locals = |base| frame_locals(Arch::Arm64, base);
    assert_eq!(
        locals(0x9c),
        [(-0x10, "b".to_owned()), (-0x08, "a".to_owned())]
    );
    for register in [0x55, 0x56, 0x6d] {
        assert!(locals(register).is_empty());
    }
}

/// An ARM32 call pushes nothing, and where `r11` points in the frame is not
/// stated.
#[test]
fn arm32_locals_count_from_the_entry_stack_pointer() {
    let locals = |base| frame_locals(Arch::Arm, base);
    assert_eq!(
        locals(0x9c),
        [(-0x10, "b".to_owned()), (-0x08, "a".to_owned())]
    );
    for register in [0x55, 0x56, 0x5b] {
        assert!(locals(register).is_empty());
    }
}

/// A RISC-V call pushes nothing at either width, and where `s0` points in the
/// frame is not stated.
#[test]
fn riscv_locals_count_from_the_entry_stack_pointer() {
    for arch in [Arch::RiscV64, Arch::RiscV32] {
        assert_eq!(
            frame_locals(arch, 0x9c),
            [(-0x10, "b".to_owned()), (-0x08, "a".to_owned())]
        );
        for register in [0x55, 0x56, 0x58] {
            assert!(frame_locals(arch, register).is_empty());
        }
    }
}

/// Builds an abbreviation table declaring the entries a stated type
/// walks: structures, members, base types, pointers, enumerations and
/// enumerators.
fn types_abbrev() -> Vec<u8> {
    vec![
        0x01, 0x13, 0x01, 0x03, 0x08, 0x0b, 0x0b, 0x00, 0x00, 0x02, 0x0d, 0x00, 0x03, 0x08, 0x38,
        0x0b, 0x49, 0x13, 0x00, 0x00, 0x03, 0x24, 0x00, 0x03, 0x08, 0x0b, 0x0b, 0x3e, 0x0b, 0x00,
        0x00, 0x04, 0x0f, 0x00, 0x49, 0x13, 0x00, 0x00, 0x05, 0x04, 0x01, 0x03, 0x08, 0x0b, 0x0b,
        0x00, 0x00, 0x06, 0x28, 0x00, 0x03, 0x08, 0x1c, 0x0b, 0x00, 0x00, 0x07, 0x13, 0x01, 0x0b,
        0x0b, 0x00, 0x00, 0x00,
    ]
}

/// Appends a `DW_FORM_string` name to the entries under construction.
fn named(dies: &mut Vec<u8>, name: &str) {
    dies.extend_from_slice(name.as_bytes());
    dies.push(0);
}

/// Appends an enum that mixes valid names with control words and keywords.
///
/// # Arguments
///
/// * `dies` - The entries in a test unit.
fn mixed_enum(dies: &mut Vec<u8>) {
    dies.push(0x05);
    named(dies, "E");
    dies.push(4);
    for (name, value) in [
        ("A", 0u8),
        ("if", 1),
        ("true", 2),
        ("B", 3u8),
        ("int", 4),
        ("retaddr", 5),
    ] {
        dies.push(0x06);
        named(dies, name);
        dies.push(value);
    }
    dies.push(0x00);
}

/// A struct's members and an enum's constants land as the types the
/// user-type language spells.
///
/// A member resolves through its whole chain - a base type by its
/// encoding, a pointer to what it points at, a named enum by its name -
/// while one that repeats another's offset, one whose reference points
/// at nothing, and one inside an anonymous struct contribute nothing,
/// because none states a field an agent could state back.
#[test]
fn struct_members_and_enum_constants_land_as_types() {
    use crate::analysis::utypes::{TypeExpr, UserStruct, UserType};
    use std::collections::BTreeMap;
    let mut dies: Vec<u8> = Vec::new();
    let die_at = |dies: &[u8]| u32::try_from(12 + dies.len()).expect("fits");
    let u32_at = die_at(&dies);
    dies.push(0x03);
    named(&mut dies, "unsigned int");
    dies.push(4);
    dies.push(0x07);
    let char_at = die_at(&dies);
    dies.push(0x03);
    named(&mut dies, "char");
    dies.push(1);
    dies.push(0x06);
    let ptr_at = die_at(&dies);
    dies.push(0x04);
    dies.extend_from_slice(&char_at.to_le_bytes());
    let enum_at = die_at(&dies);
    mixed_enum(&mut dies);
    dies.push(0x01);
    named(&mut dies, "Point");
    dies.push(16);
    for (name, off, ty) in [
        ("x", 0u8, u32_at),
        ("text", 8, ptr_at),
        ("kind", 12, enum_at),
        ("dup", 0, u32_at),
        ("lost", 20, u32_at + 1),
    ] {
        dies.push(0x02);
        named(&mut dies, name);
        dies.push(off);
        dies.extend_from_slice(&ty.to_le_bytes());
    }
    dies.push(0x07);
    dies.push(4);
    dies.push(0x02);
    named(&mut dies, "inner");
    dies.push(0);
    dies.extend_from_slice(&u32_at.to_le_bytes());
    dies.push(0x00);
    dies.push(0x00);
    let info = unit(&dies);
    let strings = Strings {
        text: &[],
        lines: &[],
    };
    let read = read_in(&info, &types_abbrev(), &strings);
    assert!(read.subprograms.is_empty());
    let e = read.types.get("E").expect("the enum is stated");
    assert_eq!(
        e,
        &UserType::Enum(crate::analysis::utypes::UserEnum {
            size: 4,
            values: vec![(0, "A".to_owned()), (3, "B".to_owned())],
        })
    );
    let point = read.types.get("Point").expect("the struct is stated");
    let UserStruct { size, fields } = match point {
        UserType::Struct(s) => s,
        other => panic!("Point is not a struct: {other:?}"),
    };
    assert_eq!(*size, 16);
    assert_eq!(
        fields,
        &BTreeMap::from([
            (
                0u64,
                crate::analysis::utypes::UserField {
                    name: "x".to_owned(),
                    ty: TypeExpr::U32,
                }
            ),
            (
                8,
                crate::analysis::utypes::UserField {
                    name: "text".to_owned(),
                    ty: TypeExpr::Ptr(Box::new(TypeExpr::Char)),
                }
            ),
            (
                12,
                crate::analysis::utypes::UserField {
                    name: "kind".to_owned(),
                    ty: TypeExpr::Named("E".to_owned()),
                }
            ),
        ])
    );
}

/// The variables of static storage land with their addresses and
/// types: a scalar, an array of its stated length, and a declaration of
/// one another unit defines, found by its name and ordered first.
#[test]
fn globals_land_with_their_addresses_and_types() {
    use super::Global;
    use crate::analysis::utypes::TypeExpr;
    let abbrev: Vec<u8> = vec![
        0x01, 0x24, 0x00, 0x03, 0x08, 0x0b, 0x0b, 0x3e, 0x0b, 0x00, 0x00, 0x02, 0x34, 0x00, 0x03,
        0x08, 0x49, 0x13, 0x02, 0x18, 0x00, 0x00, 0x03, 0x34, 0x00, 0x03, 0x08, 0x49, 0x13, 0x00,
        0x00, 0x04, 0x01, 0x01, 0x49, 0x13, 0x00, 0x00, 0x05, 0x21, 0x00, 0x2f, 0x0b, 0x00, 0x00,
        0x06, 0x0f, 0x00, 0x49, 0x13, 0x00, 0x00, 0x00,
    ];
    let mut dies: Vec<u8> = Vec::new();
    let die_at = |dies: &[u8]| u32::try_from(12 + dies.len()).expect("fits");
    let int_at = die_at(&dies);
    dies.push(0x01);
    named(&mut dies, "int");
    dies.extend_from_slice(&[4, 0x05]);
    let char_at = die_at(&dies);
    dies.push(0x01);
    named(&mut dies, "char");
    dies.extend_from_slice(&[1, 0x06]);
    let ptr_at = die_at(&dies);
    dies.push(0x06);
    dies.extend_from_slice(&char_at.to_le_bytes());
    let array_at = die_at(&dies);
    dies.push(0x04);
    dies.extend_from_slice(&int_at.to_le_bytes());
    dies.extend_from_slice(&[0x05, 9, 0x00]);
    for (name, ty, addr) in [("count", int_at, 0x4010u64), ("table", array_at, 0x4020)] {
        dies.push(0x02);
        named(&mut dies, name);
        dies.extend_from_slice(&ty.to_le_bytes());
        dies.extend_from_slice(&[9, 0x03]);
        dies.extend_from_slice(&addr.to_le_bytes());
    }
    dies.push(0x03);
    named(&mut dies, "optarg");
    dies.extend_from_slice(&ptr_at.to_le_bytes());
    let info = unit(&dies);
    let strings = Strings {
        text: &[],
        lines: &[],
    };
    let globals = read_in(&info, &abbrev, &strings).globals;
    assert_eq!(
        globals,
        vec![
            Global {
                name: "optarg".to_owned(),
                addr: None,
                type_name: Some("char *".to_owned()),
                ty: Some(TypeExpr::Ptr(Box::new(TypeExpr::Char))),
            },
            Global {
                name: "count".to_owned(),
                addr: Some(0x4010),
                type_name: Some("int".to_owned()),
                ty: Some(TypeExpr::I32),
            },
            Global {
                name: "table".to_owned(),
                addr: Some(0x4020),
                type_name: Some("int[]".to_owned()),
                ty: Some(TypeExpr::Array(Box::new(TypeExpr::I32), 10)),
            },
        ]
    );
}

/// A typedef of a struct lands as an alias of it, so a pointer to the
/// typedef (`ARRAY *`) reaches the struct's fields.
#[test]
fn a_typedef_of_a_struct_is_its_alias() {
    use crate::analysis::utypes::{TypeExpr, UserType};
    let abbrev: Vec<u8> = vec![
        0x01, 0x13, 0x01, 0x03, 0x08, 0x0b, 0x0b, 0x00, 0x00, 0x02, 0x0d, 0x00, 0x03, 0x08, 0x38,
        0x0b, 0x49, 0x13, 0x00, 0x00, 0x03, 0x24, 0x00, 0x03, 0x08, 0x0b, 0x0b, 0x3e, 0x0b, 0x00,
        0x00, 0x04, 0x16, 0x00, 0x03, 0x08, 0x49, 0x13, 0x00, 0x00, 0x00,
    ];
    let mut dies: Vec<u8> = Vec::new();
    let die_at = |dies: &[u8]| u32::try_from(12 + dies.len()).expect("fits");
    let int_at = die_at(&dies);
    dies.push(0x03);
    named(&mut dies, "int");
    dies.extend_from_slice(&[4, 0x05]);
    let struct_at = die_at(&dies);
    dies.push(0x01);
    named(&mut dies, "array");
    dies.push(8);
    dies.push(0x02);
    named(&mut dies, "num");
    dies.push(0);
    dies.extend_from_slice(&int_at.to_le_bytes());
    dies.push(0x00);
    dies.push(0x04);
    named(&mut dies, "ARRAY");
    dies.extend_from_slice(&struct_at.to_le_bytes());
    let info = unit(&dies);
    let strings = Strings {
        text: &[],
        lines: &[],
    };
    let types = read_in(&info, &abbrev, &strings).types;
    assert_eq!(
        types.get("ARRAY"),
        Some(&UserType::Alias(TypeExpr::Named("array".to_owned())))
    );
    assert!(matches!(types.get("array"), Some(UserType::Struct(_))));
}

/// An enum a value names twice is refused whole, and one whose width
/// the language does not spell lands not at all.
#[test]
fn enums_the_language_cannot_state_land_nowhere() {
    let mut dies: Vec<u8> = Vec::new();
    for (name, size) in [("Twice", 4u8), ("Narrow", 1u8)] {
        dies.push(0x05);
        named(&mut dies, name);
        dies.push(size);
        for (member, value) in [("A", 0u8), ("Also", 0u8)] {
            dies.push(0x06);
            named(&mut dies, member);
            dies.push(value);
        }
        dies.push(0x00);
    }
    let info = unit(&dies);
    let strings = Strings {
        text: &[],
        lines: &[],
    };
    let read = read_in(&info, &types_abbrev(), &strings);
    assert!(read.types.is_empty(), "{:?}", read.types.keys());
}

/// Arbitrary bytes are read without panicking, and name nothing.
///
/// A reader of a rebuilt or damaged image is handed whatever the file
/// holds, so every path out of it has to be a `None`, not a panic.
#[test]
fn arbitrary_bytes_name_nothing() {
    let strings = Strings {
        text: &[],
        lines: &[],
    };
    assert!(read_in(&[], &[], &strings).subprograms.is_empty());
    let noise: Vec<u8> = (0..4096u32).map(|k| (k * 31 % 253) as u8).collect();
    let _ = read_in(&noise, &noise, &strings);
    let truncated = unit(&[0x01]);
    let _ = read_in(&truncated, &abbrev(), &strings);
    for cut in 0..truncated.len() {
        let _ = read_in(&truncated[..cut], &abbrev(), &strings);
    }
}

/// A name longer than [`super::STRING_MAX`] names nothing, inline or
/// out of the string section, and a section with no NUL is not read
/// past the cap.
#[test]
fn a_name_past_the_string_cap_names_nothing() {
    let long = "n".repeat(super::STRING_MAX + 1);
    let mut dies: Vec<u8> = vec![0x01];
    dies.extend_from_slice(long.as_bytes());
    dies.push(0);
    dies.extend_from_slice(&0x1000u64.to_le_bytes());
    dies.push(0x00);
    dies.push(0x01);
    dies.extend_from_slice(b"kept\0");
    dies.extend_from_slice(&0x2000u64.to_le_bytes());
    dies.push(0x00);
    let strings = Strings {
        text: &[],
        lines: &[],
    };
    let found = read_in(&unit(&dies), &abbrev(), &strings).subprograms;
    let names: Vec<&str> = found.iter().map(|f| f.name.as_str()).collect();
    assert_eq!(names, vec!["kept"]);
    let abbrev: Vec<u8> = vec![0x01, 0x2e, 0x00, 0x03, 0x0e, 0x11, 0x01, 0x00, 0x00, 0x00];
    let mut section = long.into_bytes();
    section.push(0);
    let mut dies: Vec<u8> = vec![0x01];
    dies.extend_from_slice(&0u32.to_le_bytes());
    dies.extend_from_slice(&0x2000u64.to_le_bytes());
    let strings = Strings {
        text: &section,
        lines: &[],
    };
    assert!(
        read_in(&unit(&dies), &abbrev, &strings)
            .subprograms
            .is_empty()
    );
}

/// Entries that all name one long string stop at the copy budget.
///
/// The file is 64 times the entries, so the cap on its functions is not what
/// stops them.
///
/// The string is not copied once per entry past it, and offsets into
/// the middle of one string read no more than the budget for distinct
/// strings allows.
#[test]
fn one_long_name_named_everywhere_stops_at_the_budget() {
    let abbrev: Vec<u8> = vec![0x01, 0x2e, 0x00, 0x03, 0x0e, 0x11, 0x01, 0x00, 0x00, 0x00];
    let name_len = super::STRING_MAX;
    let mut section = vec![b'n'; name_len];
    section.push(0);
    let entries = super::TEXT_MAX / name_len + 16;
    let mut info = Vec::new();
    let mut dies: Vec<u8> = Vec::new();
    for k in 0..entries {
        if dies.len() > 1 << 20 {
            info.extend_from_slice(&unit(&dies));
            dies.clear();
        }
        dies.push(0x01);
        dies.extend_from_slice(&0u32.to_le_bytes());
        dies.extend_from_slice(&u64::try_from(k).expect("fits").to_le_bytes());
    }
    info.extend_from_slice(&unit(&dies));
    let strings = Strings {
        text: &section,
        lines: &[],
    };
    let mut text = super::Text::new(&strings, info.len() * 64);
    let found = super::read_in(&info, &abbrev, &strings, X64_PUSHED, &mut text).subprograms;
    assert!(!found.is_empty());
    assert!(
        found.len() <= super::TEXT_MAX / name_len,
        "{} entries copied a {name_len}-byte name",
        found.len()
    );
    let mut dies: Vec<u8> = Vec::new();
    for k in 0..name_len {
        dies.push(0x01);
        dies.extend_from_slice(&u32::try_from(k).expect("fits").to_le_bytes());
        dies.extend_from_slice(&u64::try_from(k).expect("fits").to_le_bytes());
    }
    let mut text = super::Text::new(&strings, 0);
    let budget = text.intern_left;
    let mut read = 0usize;
    for k in 0..name_len {
        read += text
            .at(&strings, false, k, super::TAG_SUBPROGRAM)
            .map_or(0, |s| s.len());
    }
    assert!(read <= budget, "{read} bytes read past {budget}");
    let tails = read_in(&unit(&dies), &abbrev, &strings).subprograms;
    assert!(tails.len() < name_len, "{} tails read", tails.len());
}

/// Units that share one large abbreviation table parse it once, and
/// units pointing into its middle stop parsing at the budget, so the
/// walk costs the table's size, not units times the table.
#[test]
fn a_shared_abbreviation_table_is_parsed_once() {
    let entries = 1usize << 14;
    let mut abbrev: Vec<u8> = Vec::new();
    for code in 1..=entries {
        let mut n = code;
        loop {
            let byte = u8::try_from(n & 0x7f).expect("seven bits");
            n >>= 7;
            if n == 0 {
                abbrev.push(byte);
                break;
            }
            abbrev.push(byte | 0x80);
        }
        abbrev.extend_from_slice(&[0x2e, 0x00, 0x03, 0x08, 0x11, 0x01, 0x00, 0x00]);
    }
    abbrev.push(0);
    let strings = Strings {
        text: &[],
        lines: &[],
    };
    let mut text = super::Text::new(&strings, 16 * abbrev.len());
    let mut tables = super::Abbrevs::new(&abbrev);
    let first = tables.at(0, &mut text).expect("the table parses");
    assert_eq!(first.len(), entries);
    let left = tables.left;
    for _ in 0..1000 {
        assert!(tables.at(0, &mut text).is_some());
    }
    assert_eq!(tables.left, left, "a second unit parses nothing again");
    let mut parsed = 0usize;
    for offset in (1..abbrev.len()).step_by(3) {
        parsed += tables.at(offset, &mut text).map_or(0, |t| t.len());
    }
    assert!(
        parsed <= 2 * entries,
        "{parsed} abbreviations parsed from tails of one table"
    );
    let mut info = Vec::new();
    let die: Vec<u8> = {
        let mut d = vec![0x01];
        d.extend_from_slice(b"f\0");
        d.extend_from_slice(&0x1000u64.to_le_bytes());
        d
    };
    for _ in 0..4000 {
        info.extend_from_slice(&unit(&die));
    }
    let found = read_in(&info, &abbrev, &strings).subprograms;
    assert_eq!(found.len(), 1, "every unit names f at one address");
}

/// An entry its unit ends inside is not finished with the next unit's bytes.
///
/// The first unit ends after two letters of a function's name, and the bytes
/// after it would end the name and state an address.
#[test]
fn an_entry_cut_by_its_unit_s_end_names_nothing() {
    let mut whole = b"\x01kept\0".to_vec();
    whole.extend_from_slice(&0x2000u64.to_le_bytes());
    whole.push(0x00);
    let strings = Strings {
        text: &[],
        lines: &[],
    };
    let info = [unit(b"\x01ab"), unit(&whole)].concat();
    let found = read_in(&info, &abbrev(), &strings).subprograms;
    let names: Vec<&str> = found.iter().map(|f| f.name.as_str()).collect();
    assert_eq!(names, ["kept"]);
}

/// A unit whose stated length runs to the top of the offset space
/// names nothing and ends the walk, rather than adding its offset to
/// the minimum-unit bound and overflowing.
#[test]
fn a_huge_stated_length_ends_the_walk() {
    let mut info = Vec::new();
    info.extend_from_slice(&u32::MAX.to_le_bytes());
    info.extend_from_slice(&(u64::MAX - 12).to_le_bytes());
    info.extend_from_slice(&5u16.to_le_bytes());
    info.push(0x01);
    info.push(8);
    info.extend_from_slice(&[0; 8]);
    let strings = Strings {
        text: &[],
        lines: &[],
    };
    assert!(read_in(&info, &abbrev(), &strings).subprograms.is_empty());
}

/// A slot at [`super::FRAME_SPAN`] is refused and one inside it is held.
///
/// That is the edge [`crate::analysis::protos::VarKey::parse_saved`] keeps
/// for a stated slot, so no debug-named slot is one an agent cannot rename.
#[test]
fn a_slot_at_the_frame_span_is_refused() {
    assert_eq!(super::slot_held(super::FRAME_SPAN), None);
    assert_eq!(super::slot_held(-super::FRAME_SPAN), None);
    assert_eq!(
        super::slot_held(super::FRAME_SPAN - 1),
        Some(super::FRAME_SPAN - 1)
    );
}

/// Reads a unit of `int`, [`DENSE_POINTERS`] pointers to it, and a global
/// `last` typed by the last pointer, out of a file `scale` times its size.
///
/// # Arguments
///
/// * `scale` - How many times the unit's size the file is.
///
/// # Returns
///
/// What the unit states, and the unit's size.
fn dense_unit(scale: usize) -> (super::Debug, usize) {
    let abbrev: Vec<u8> = vec![
        0x01, 0x24, 0x00, 0x03, 0x08, 0x0b, 0x0b, 0x3e, 0x0b, 0x00, 0x00, 0x02, 0x0f, 0x00, 0x0b,
        0x0b, 0x49, 0x13, 0x00, 0x00, 0x03, 0x34, 0x00, 0x03, 0x08, 0x49, 0x13, 0x02, 0x18, 0x00,
        0x00, 0x00,
    ];
    let mut dies: Vec<u8> = vec![0x01];
    named(&mut dies, "int");
    dies.extend_from_slice(&[4, 0x05]);
    let mut last = 0u32;
    for _ in 0..DENSE_POINTERS {
        last = u32::try_from(12 + dies.len()).expect("fits");
        dies.extend_from_slice(&[0x02, 8]);
        dies.extend_from_slice(&12u32.to_le_bytes());
    }
    dies.push(0x03);
    named(&mut dies, "last");
    dies.extend_from_slice(&last.to_le_bytes());
    dies.extend_from_slice(&[9, 0x03]);
    dies.extend_from_slice(&0x4000u64.to_le_bytes());
    let info = unit(&dies);
    let strings = Strings {
        text: &[],
        lines: &[],
    };
    let mut text = super::Text::new(&strings, info.len() * scale);
    (
        super::read_in(&info, &abbrev, &strings, X64_PUSHED, &mut text),
        info.len(),
    )
}

/// Pointer types in [`dense_unit`]: one per 6 bytes, four times what one
/// map entry per 24 bytes of the unit would hold.
const DENSE_POINTERS: usize = 4000;

/// A type-dense unit that is a small part of its file keeps every type.
///
/// A header-heavy compile unit of a real binary is such a unit. The cap on a
/// unit's map follows the file's size, not the unit's, so the global typed
/// by the last of its pointers still reads as `int *`.
#[test]
fn a_dense_unit_in_a_larger_file_keeps_its_types() {
    let (debug, _) = dense_unit(64);
    let last = debug.globals.iter().find(|g| g.name == "last");
    assert_eq!(
        last.and_then(|g| g.type_name.as_deref()),
        Some("int *"),
        "{:?}",
        debug.globals
    );
    assert_eq!(debug.skipped, 0);
    assert_eq!(debug.note(), None);
}

/// A function past the file's cap is left out with its parameters and its
/// locals, and none of them lands on another function or as a global.
///
/// The file is too small for more than the 32 functions every file may
/// state. Abbreviations: 1 a subprogram with children, 2 a parameter, 3 a
/// variable with no location. Each function's one parameter has its
/// function's name, and each function's variable is called `gone`.
#[test]
fn a_function_past_the_file_s_cap_leaves_nothing_behind() {
    let abbrev: Vec<u8> = vec![
        0x01, 0x2e, 0x01, 0x03, 0x08, 0x11, 0x01, 0x00, 0x00, 0x02, 0x05, 0x00, 0x03, 0x08, 0x00,
        0x00, 0x03, 0x34, 0x00, 0x03, 0x08, 0x00, 0x00, 0x00,
    ];
    let mut dies: Vec<u8> = Vec::new();
    for k in 0..40u64 {
        let name = format!("f{k}");
        dies.push(0x01);
        named(&mut dies, &name);
        dies.extend_from_slice(&(0x1000 + k).to_le_bytes());
        dies.push(0x02);
        named(&mut dies, &name);
        dies.push(0x03);
        named(&mut dies, "gone");
        dies.push(0x00);
    }
    let strings = Strings {
        text: &[],
        lines: &[],
    };
    let debug = read_in(&unit(&dies), &abbrev, &strings);
    assert_eq!(debug.subprograms.len(), 32);
    for f in &debug.subprograms {
        let parameters: Vec<&str> = f.parameters.iter().map(|p| p.name.as_str()).collect();
        assert_eq!(parameters, [f.name.as_str()]);
    }
    assert!(debug.globals.is_empty(), "{:?}", debug.globals);
    assert_eq!(debug.skipped, 8);
}

/// A unit that states more types than its file's size allows one unit to
/// hold says so: the entries past the cap are counted, and the note names
/// what reads as unknown because of them.
#[test]
fn a_unit_past_the_file_s_cap_says_what_it_left_out() {
    let (debug, unit_len) = dense_unit(1);
    let cap = unit_len / 24;
    assert!(
        debug.skipped >= DENSE_POINTERS - cap,
        "{} skipped",
        debug.skipped
    );
    let note = debug.note().expect("the cap tripped");
    assert!(
        note.starts_with(&format!(
            "{} debug info entries past the memory a file of this size may take",
            debug.skipped
        )),
        "{note}"
    );
    let last = debug.globals.iter().find(|g| g.name == "last");
    assert_eq!(last.and_then(|g| g.type_name.as_deref()), None);
}

/// Entries that are no type take none of the heap a unit's types may hold.
///
/// The file may hold 88 types, and between `int` and the pointer to it stand
/// 100 entries of each such tag. Abbreviations: 1 a base type, 2 a pointer, 3
/// a variable, then one with no attribute for each tag: an imported
/// declaration and module, a template's type and value parameter, and a call
/// site and its parameter in both spellings.
#[test]
fn entries_that_are_no_type_take_none_of_the_types_heap() {
    let mut abbrev: Vec<u8> = vec![
        0x01, 0x24, 0x00, 0x03, 0x08, 0x00, 0x00, 0x02, 0x0f, 0x00, 0x49, 0x13, 0x00, 0x00, 0x03,
        0x34, 0x00, 0x03, 0x08, 0x49, 0x13, 0x00, 0x00,
    ];
    for (code, tag) in (4u8..).zip([
        &[0x08][..],
        &[0x3a],
        &[0x2f],
        &[0x30],
        &[0x48],
        &[0x49],
        &[0x89, 0x82, 0x01],
        &[0x8a, 0x82, 0x01],
    ]) {
        abbrev.push(code);
        abbrev.extend_from_slice(tag);
        abbrev.extend_from_slice(&[0x00, 0x00, 0x00]);
    }
    abbrev.push(0x00);
    let mut dies = b"\x01int\0".to_vec();
    dies.extend([4, 5, 6, 7, 8, 9, 10, 11].repeat(100));
    let pointer = u32::try_from(12 + dies.len()).expect("fits");
    dies.extend_from_slice(&[0x02, 12, 0, 0, 0, 0x03]);
    named(&mut dies, "last");
    dies.extend_from_slice(&pointer.to_le_bytes());
    let strings = Strings {
        text: &[],
        lines: &[],
    };
    let mut text = super::Text::new(&strings, 0);
    let debug = super::read_in(&unit(&dies), &abbrev, &strings, X64_PUSHED, &mut text);
    assert_eq!(debug.skipped, 0);
    assert_eq!(debug.globals[0].type_name.as_deref(), Some("int *"));
}

/// Parameters a unit drops leave their heap to the units after it.
///
/// The smallest file's heap holds one function and 60 parameters, or 66
/// functions. The first unit's function has too many parameters, or is a
/// declaration with nearly as many as fit; the second unit names 40.
/// Abbreviations: 1 a subprogram with children, 2 a parameter, 3 a
/// declaration with children.
#[test]
fn dropped_parameters_leave_their_heap_to_later_units() {
    let mut abbrev = abbrev();
    abbrev.pop();
    abbrev.extend_from_slice(&[0x03, 0x2e, 0x01, 0x03, 0x08, 0x3c, 0x19, 0x00, 0x00, 0x00]);
    let mut defined = b"\x01f\0".to_vec();
    defined.extend_from_slice(&0x1000u64.to_le_bytes());
    for (function, count, kept) in [(defined, 70, 41), (b"\x03f\0".to_vec(), 58, 40)] {
        let mut first = function;
        first.extend(b"\x02p\0".repeat(count));
        first.push(0x00);
        let mut second: Vec<u8> = Vec::new();
        for k in 0..40u64 {
            second.extend_from_slice(b"\x01g\0");
            second.extend_from_slice(&(0x2000 + k * 16).to_le_bytes());
            second.push(0x00);
        }
        let strings = Strings {
            text: &[],
            lines: &[],
        };
        let info = [unit(&first), unit(&second)].concat();
        let mut text = super::Text::new(&strings, 0);
        let debug = super::read_in(&info, &abbrev, &strings, X64_PUSHED, &mut text);
        assert_eq!(debug.subprograms.len(), kept);
    }
}

/// A local's name is held to the length every other name of the text is.
#[test]
fn a_local_s_name_is_as_long_as_an_identifier_may_be() {
    let longest = "n".repeat(crate::text::OUTSIDE_MAX);
    assert!(super::local_name_ok(&longest));
    assert!(!super::local_name_ok(&format!("{longest}n")));
}

/// A chain of types is charged for the name it ends in, whatever names its
/// links state, and one that costs more than is left is not spelled.
///
/// Entry 1 is a `volatile` named `v` around entry 2, a `const` around entry 3,
/// whose name is 84 bytes: three links of 100 bytes.
#[test]
fn a_type_past_the_work_budget_is_not_spelled() {
    let node = |tag, name: Option<&str>, inner| super::TypeNode {
        tag,
        name: name.map(std::sync::Arc::from),
        inner,
        scalar: None,
    };
    let base = "b".repeat(84);
    let nodes = std::collections::BTreeMap::from([
        (1, node(super::TAG_VOLATILE, Some("v"), Some(2))),
        (2, node(super::TAG_CONST, None, Some(3))),
        (3, node(super::TAG_TYPEDEF, Some(&base), None)),
    ]);
    let strings = Strings {
        text: &[],
        lines: &[],
    };
    let mut text = super::Text::new(&strings, 0);
    text.work_left = 599;
    let spelled = super::spell(&nodes, Some(1), &mut text);
    assert_eq!(spelled, Some(format!("volatile const {base}")));
    assert_eq!(text.work_left, 299);
    assert_eq!(super::spell(&nodes, Some(1), &mut text), None);
    assert!(text.spent());
}

/// A function the walk stops inside for its work lists no parameters, and the
/// one read before it stays whole.
///
/// Of the 16 bytes of work, 8 read `g` and its parameter, 5 read `f` and 3 its
/// first parameter.
#[test]
fn a_function_the_walk_stops_inside_lists_no_parameters() {
    let mut dies = b"\x01g\0".to_vec();
    dies.extend_from_slice(&0x1000u64.to_le_bytes());
    dies.extend_from_slice(b"\x02x\0\0\x01f\0");
    dies.extend_from_slice(&0x2000u64.to_le_bytes());
    dies.extend_from_slice(b"\x02p\0\x02q\0\0");
    let strings = Strings {
        text: &[],
        lines: &[],
    };
    let mut text = super::Text::new(&strings, 0);
    text.work_left = 16;
    let debug = super::read_in(&unit(&dies), &abbrev(), &strings, X64_PUSHED, &mut text);
    let listed: Vec<(&str, super::Extent, usize)> = debug
        .subprograms
        .iter()
        .map(|f| (f.name.as_str(), f.extent, f.parameters.len()))
        .collect();
    assert_eq!(
        listed,
        [
            ("g", super::Extent::Whole, 1),
            ("f", super::Extent::NameOnly, 0)
        ]
    );
    let note = debug.note().expect("the walk stopped");
    assert!(note.starts_with("debug info past the work"), "{note}");
}

/// A function whose parameters do not all fit the walk's heap lists none, and
/// says so, rather than the ones read first.
///
/// The smallest file's heap holds 59 beside the function and the type it
/// returns. Abbreviations: 1 a base type, 2 a
/// subprogram with children that returns it, 3 a parameter.
#[test]
fn parameters_past_the_file_s_cap_are_all_left_out() {
    let abbrev: Vec<u8> = vec![
        0x01, 0x24, 0x00, 0x03, 0x08, 0x00, 0x00, 0x02, 0x2e, 0x01, 0x03, 0x08, 0x11, 0x01, 0x49,
        0x13, 0x00, 0x00, 0x03, 0x05, 0x00, 0x03, 0x08, 0x00, 0x00, 0x00,
    ];
    for (count, extent, listed, skipped) in [
        (50, super::Extent::Whole, 50, 0),
        (70, super::Extent::NameOnly, 0, 11),
    ] {
        let mut dies = b"\x01int\0\x02f\0".to_vec();
        dies.extend_from_slice(&0x1000u64.to_le_bytes());
        dies.extend_from_slice(&12u32.to_le_bytes());
        dies.extend(b"\x03p\0".repeat(count));
        dies.push(0x00);
        let strings = Strings {
            text: &[],
            lines: &[],
        };
        let debug = read_in(&unit(&dies), &abbrev, &strings);
        assert_eq!(debug.subprograms.len(), 1);
        let f = &debug.subprograms[0];
        assert_eq!((f.extent, f.parameters.len()), (extent, listed));
        assert_eq!(f.return_type.as_deref(), Some("int"));
        assert_eq!(debug.skipped, skipped);
    }
}

/// Only a string an entry is named by takes heap.
///
/// The smallest file's heap holds 64 of the 100 linker names, of 120 bytes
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
    let mut text = super::Text::new(&strings, 0);
    let debug = super::read_in(&unit(&dies), &abbrev, &strings, X64_PUSHED, &mut text);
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
    fn read(mut self, file_len: usize) -> super::Debug {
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
        let mut text = super::Text::new(&strings, file_len);
        super::read_in(&self.info, &abbrev, &strings, X64_PUSHED, &mut text)
    }
}

/// Returns how many functions, parameters and locals a file names.
fn counts(debug: &super::Debug) -> (usize, usize, usize) {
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
/// the functions take 245 of it.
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
        (&[0x00][..], super::Extent::Whole, 1),
        (&[][..], super::Extent::NameOnly, 0),
        (&[0x80][..], super::Extent::NameOnly, 0),
    ] {
        let info = [function("f", 0x1000, end), function("g", 0x2000, &[0])].concat();
        let debug = read_in(&info, &abbrev(), &strings);
        let read: Vec<_> = debug
            .subprograms
            .iter()
            .map(|f| (f.name.as_str(), f.extent, f.parameters.len()))
            .collect();
        let expected = [("f", extent, listed), ("g", super::Extent::Whole, 1)];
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
        (functions.to_vec(), super::TEXT_MAX, false),
        (functions.to_vec(), 3, true),
        (vec![0x02; super::DIE_DEPTH_MAX], super::TEXT_MAX, false),
        (vec![0x02; super::DIE_DEPTH_MAX + 1], super::TEXT_MAX, true),
    ] {
        let mut text = super::Text::new(&strings, 0);
        text.copy_left = copy_left;
        let debug = super::read_in(&unit(&dies), &abbrev, &strings, X64_PUSHED, &mut text);
        assert_eq!(debug.unread, unread, "{} entries", dies.len());
        assert_eq!(debug.note().is_some(), unread);
    }
}

/// The sizes the budgets charge, the same on every host, are not below what
/// this one takes.
#[test]
fn the_charged_sizes_cover_the_real_ones() {
    use super::budget::{CHILDREN_SIZE, FIELD_SIZE, LOCAL_SIZE, TYPE_EXPR_SIZE};
    use crate::analysis::utypes::{TypeExpr, UserField};
    let sizes = [
        (TYPE_EXPR_SIZE, size_of::<TypeExpr>()),
        (FIELD_SIZE, size_of::<(u64, UserField)>()),
        (LOCAL_SIZE, size_of::<(i64, String)>()),
        (CHILDREN_SIZE, size_of::<super::Children>()),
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
    let mut text = super::Text::new(
        &Strings {
            text: &[],
            lines: &[],
        },
        0,
    );
    text.paces(1, 1);
    let kept = (0..100).filter(|_| text.takes_global()).count();
    let left = text.heap_left;
    assert_eq!((kept, left), (29, 3346));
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
    let mut text = super::Text::new(&strings, 0);
    let debug = super::read_in(&unit(&dies), &abbrev, &strings, X64_PUSHED, &mut text);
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
/// for its name, and 776 when it is kept. By that 510 are read, and 245 kept once
/// the 101 functions have taken 49,083, where 365 would be without them. The last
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
    assert_eq!(own.extent, super::Extent::Whole);
    assert_eq!(own.return_type.as_deref(), spelled);
    assert_eq!(own.parameters[0].type_name.as_deref(), spelled);
    let kept = debug.types.len();
    assert!((235..=255).contains(&kept), "{kept} structs");
    assert!(debug.skipped > 0);
}

/// Structs past the most a file may state are left out, and the walk says so.
#[test]
fn structs_past_the_most_of_a_file_are_said_to_be_left_out() {
    for (count, unread) in [(super::TYPES_MAX, false), (super::TYPES_MAX + 1, true)] {
        let mut built = Built::default();
        built.start();
        built.structs(0..count);
        let debug = built.read(1 << 24);
        assert_eq!((debug.types.len(), debug.skipped), (super::TYPES_MAX, 0));
        assert_eq!(debug.unread, unread);
        assert_eq!(debug.note().is_some(), unread);
    }
}

/// An entry larger than the whole heap takes none of the types kept before it.
#[test]
fn an_entry_past_the_whole_heap_drops_no_type() {
    let strings = Strings {
        text: &[],
        lines: &[],
    };
    let mut text = super::Text::new(&strings, 0);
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
    let mut text = super::Text::new(&strings, 0);
    let mut read = |dies: &[u8]| {
        let debug = super::read_in(&unit(dies), &abbrev, &strings, X64_PUSHED, &mut text);
        (debug.subprograms, text.interned.len())
    };
    let types = [vec![0x01; 100], [0x02, 0, 0, 0, 0].repeat(3)].concat();
    assert_eq!(read(&types), (vec![], 0));
    let (functions, strings_read) = read(&[0x03, 0, 0, 0, 0, 0, 0x10, 0, 0, 0, 0, 0, 0]);
    let names: Vec<&str> = functions.iter().map(|f| f.name.as_str()).collect();
    assert_eq!((names, strings_read), (vec![name.as_str()], 1));
}
