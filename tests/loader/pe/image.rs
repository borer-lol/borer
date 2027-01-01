//! Loading a file into a program: its headers, the sections it maps, the
//! bytes no section holds and the PDB beside it.

#![expect(clippy::disallowed_methods, reason = "the tests read their own files")]
#![expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]

use borer_engine::hexdump;

/// A `/NN` section name that stayed unresolved is called out, not passed off
/// as a name.
///
/// PE names over eight bytes are a COFF string-table offset. A rebuilt image
/// can carry the sections while the table is gone, and `/19` then reads like
/// a real section rather than the offset it is; on one such binary nine
/// DWARF sections showed up that way.
#[test]
fn unresolved_section_names_are_noted() {
    let h = borer_engine::headers::Headers {
        unresolved_section_names: 9,
        ..borer_engine::headers::Headers::default()
    };
    let out = h.render(&[]);
    assert!(out.contains("9 section names unresolved"), "{out}");
    assert_eq!(borer_engine::headers::Headers::default().render(&[]), "");
}

/// The test binary itself is a real PE and parses end to end.
///
/// Its entry maps into a section, the exception table yields function
/// ranges, the header facts name the mitigations and the PDB, and the
/// summary renders them. It loads without the companion PDB, because the
/// assertion that the exception table's count is the range count states
/// that one source exactly; an applied PDB's procedure extents join the
/// ranges on top of it.
#[cfg(windows)]
#[test]
fn parses_own_pe() {
    use borer_engine::program::{BinaryFormat, Program};
    let exe = std::env::current_exe().unwrap();
    let p = Program::load_with(&exe, false).unwrap();
    assert_eq!(p.format, BinaryFormat::Pe);
    assert!(!p.sections.is_empty());
    let entry = p.entry.expect("PE must have an entry point");
    assert!(
        p.va_to_offset(entry).is_some(),
        "entry {entry:#x} must map into a section; sections: {}",
        p.section_list()
    );
    assert!(!p.function_ranges.is_empty(), "no .pdata function ranges");
    assert!(
        p.function_ranges.windows(2).all(|w| w[0] < w[1]),
        "ranges not sorted"
    );
    assert_eq!(p.headers.kind, Some("exe"));
    assert_eq!(p.headers.subsystem, Some("console"));
    assert!(p.headers.mitigations.contains(&"dep"), "{:?}", p.headers);
    assert!(p.headers.mitigations.contains(&"aslr"), "{:?}", p.headers);
    assert!(
        p.headers
            .debug_id
            .as_deref()
            .is_some_and(|d| d.contains(".pdb")),
        "{:?}",
        p.headers.debug_id
    );
    assert_eq!(p.headers.unwind_functions, p.function_ranges.len());
    let s = p.summary();
    assert!(s.contains("format:  PE"));
    assert!(s.contains("entry"));
    assert!(s.contains("mitigations: "), "{s}");
    assert!(s.contains("libraries ("), "{s}");
}

/// A copy of the test binary renamed together with its PDB finds the
/// PDB by the binary's own name and is named by it.
///
/// The copy's record has one letter of its file name changed, so
/// neither the recorded path nor the recorded name beside the copy is
/// a file; its GUID and age are the PDB's.
///
/// A build without a PDB on disk (a release profile) has nothing to
/// rename, and nothing is asserted.
///
/// # Panics
///
/// When the renamed PDB is not applied, or the temporary copies cannot
/// be made.
#[test]
fn a_renamed_copy_finds_its_pdb_by_its_own_name() {
    use borer_engine::pdb::{Outcome, resolved};
    use borer_engine::program::Program;
    let exe = std::env::current_exe().expect("the test binary has a path");
    let Ok(program) = Program::load(&exe) else {
        return;
    };
    let (Some(record), Some(Outcome::Applied { .. })) =
        (program.pdb_record.as_ref(), program.pdb.as_ref())
    else {
        return;
    };
    let pdb = resolved(&exe, record, None).expect("an applied PDB resolves");
    let dir = std::env::temp_dir().join(format!("borer-pdb-stem-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("the temporary directory is made");
    let (copy, renamed) = (dir.join("cm.exe"), dir.join("cm.pdb"));
    let mut bytes = std::fs::read(&exe).expect("the test binary is readable");
    let path = record.path.as_bytes();
    let at = bytes
        .windows(path.len())
        .position(|w| w == path)
        .expect("the image holds its record's path");
    let first = at + record.path.rfind(['/', '\\']).map_or(0, |i| i + 1);
    let byte = bytes.get_mut(first).expect("the file name is in the image");
    *byte = if *byte == b'x' { b'y' } else { b'x' };
    std::fs::write(&copy, &bytes).expect("the renamed copy is written");
    if std::fs::hard_link(&pdb, &renamed).is_err() {
        std::fs::copy(&pdb, &renamed).expect("the PDB is copied");
    }
    let loaded = Program::load(&copy);
    std::fs::remove_dir_all(&dir).expect("the temporary directory is removed");
    let loaded = loaded.expect("the renamed copy loads");
    assert!(
        matches!(loaded.pdb, Some(Outcome::Applied { named, .. }) if named > 0),
        "the renamed PDB was not applied: {:?}",
        loaded.pdb
    );
}

/// The mapped headers are readable, because they are mapped.
///
/// A PE's headers sit at the image base, one to one with the start of the
/// file, and they are not a section. Every reader that goes through the
/// section table therefore refused the one address a binary is most often
/// opened at - its `MZ` - while the live reader answered it, so the same
/// question had two answers depending on which side of the tool asked.
#[test]
fn the_mapped_headers_are_readable_at_the_image_base() {
    let p = pe_with_headers();
    assert_eq!(p.read_va(0x400000, 2), Some(&b"MZ"[..]));
    assert_eq!(
        p.read_va_upto(0x400000, 4096).map(<[u8]>::len),
        Some(0x400),
        "a bounded read of the headers stops where they end"
    );
}

/// A read that would leave the headers is refused, as a read leaving a
/// section is: the bytes after them belong to whatever the file put there.
#[test]
fn a_read_past_the_headers_is_refused() {
    let p = pe_with_headers();
    assert!(
        p.read_va(0x4003f0, 0x20).is_none(),
        "read ran past the headers"
    );
    assert!(
        p.read_va(0x300000, 1).is_none(),
        "read below the image base"
    );
    assert!(
        p.read_va(0x400400, 1).is_none(),
        "the gap between the headers and the first section is not mapped"
    );
}

/// A first section with no file bytes does not end the headers.
///
/// FSG 2.0 writes an empty target section whose table row says file offset
/// 0 and enters its stub inside the headers; the headers still run to the
/// first section that holds file bytes, so the entry reads.
#[test]
fn an_empty_first_section_does_not_end_the_headers() {
    use borer_engine::program::{Arch, BinaryFormat, Program, Section};
    let mut bytes = vec![0u8; 0x400];
    bytes[0x154] = 0x87;
    bytes.extend_from_slice(&[0x90; 16]);
    let mut p = Program::raw(
        bytes,
        Arch::X86,
        0x400000,
        Some(0x400154),
        vec![
            Section::mapped("", 0x401000, 0, 0, true, true),
            Section::mapped("", 0x437000, 0x400, 16, true, true),
        ],
    );
    p.format = BinaryFormat::Pe;
    assert_eq!(p.read_va(0x400154, 1), Some(&[0x87][..]));
    assert!(p.in_headers(0x400154));
    assert!(p.read_va(0x400400, 1).is_none());
    assert!(
        p.read_va_upto(0x400400, 16).is_none(),
        "the headers' end reads as no bytes, not an empty slice"
    );
}

/// Behind an empty first section the headers end at the lowest file offset
/// any section holds, not at the lowest-addressed section's: section bytes
/// never read as headers.
#[test]
fn the_headers_end_at_the_lowest_file_offset() {
    use borer_engine::program::{Arch, BinaryFormat, Program, Section};
    let mut bytes = vec![0u8; 0x400];
    bytes.extend_from_slice(&[0x41; 0x800]);
    let mut p = Program::raw(
        bytes,
        Arch::X86,
        0x400000,
        None,
        vec![
            Section::mapped("", 0x401000, 0, 0, true, true),
            Section::mapped("a", 0x402000, 0x800, 0x400, false, true),
            Section::mapped("b", 0x403000, 0x400, 0x400, false, true),
        ],
    );
    p.format = BinaryFormat::Pe;
    assert!(p.read_va(0x4003ff, 1).is_some());
    assert!(
        p.read_va(0x400400, 1).is_none(),
        "section b's bytes read as headers"
    );
    assert!(!p.in_headers(0x400600));
}

/// A PE whose headers are mapped at the base, the layout a linker writes.
fn pe_with_headers() -> borer_engine::program::Program {
    use borer_engine::program::{Arch, BinaryFormat, Program, Section};
    let mut bytes = vec![0u8; 0x400];
    bytes[0] = b'M';
    bytes[1] = b'Z';
    bytes.extend_from_slice(&[0x90; 16]);
    let mut p = Program::raw(
        bytes,
        Arch::X86_64,
        0x400000,
        Some(0x401000),
        vec![Section::mapped(".text", 0x401000, 0x400, 16, false, true)],
    );
    p.path = std::path::PathBuf::from("hdr.exe");
    p.format = BinaryFormat::Pe;
    p
}

/// A PE section a truncated file cuts is missing for the raw bytes it
/// states and lost, and zero-filled past them.
///
/// `.text` states 0x1000 raw bytes at 0x200 and 0x4000 in memory; the
/// file ends 0x100 bytes into its raw data.
#[test]
fn a_cut_pe_section_is_zero_filled_past_its_stated_raw_size() {
    use borer_engine::program::Program;
    let mut bytes = crate::pe_image::tiny_pe();
    let row = 0x80 + 24 + 0xf0;
    bytes[row + 8..row + 12].copy_from_slice(&0x4000u32.to_le_bytes());
    bytes[row + 16..row + 20].copy_from_slice(&0x1000u32.to_le_bytes());
    bytes[0x80 + 24 + 56..0x80 + 24 + 60].copy_from_slice(&0x6000u32.to_le_bytes());
    bytes.truncate(0x300);
    let p = Program::from_bytes(std::path::PathBuf::from("cut.exe"), bytes).expect("parses");
    assert!(p.headers.truncated.is_some(), "{:?}", p.sections);
    let base = 0x1_4000_0000u64;
    let tail = p.no_bytes_at(base + 0x4000);
    assert!(tail.contains("(the loader zero-fills the rest)"), "{tail}");
    let lost = p.no_bytes_at(base + 0x1800);
    assert!(lost.contains("cut short"), "{lost}");
}

/// An address in a section the file holds no bytes for is named as in it.
///
/// Every read and the function lookup say the section and that the loader
/// zero-fills it; never "not mapped", "outside the image" or an `off:`
/// hint. A section's zero-filled tail is said as such, and an address no
/// section declares is still not mapped.
#[test]
fn a_section_without_file_bytes_is_named_not_unmapped() {
    use borer_engine::analysis::{Analysis, no_function_at};
    use borer_engine::memory::{Kind, read_values};
    use borer_engine::program::{Arch, BinaryFormat, Program, Section};
    let mut bytes = vec![0u8; 0x400];
    bytes.extend_from_slice(&[0x90; 16]);
    let mut text = Section::mapped(".text", 0x401000, 0x400, 16, false, true);
    text.vsize = 0x100;
    let mut themida = Section::mapped(".themida", 0x402000, 0, 0x1000, true, true);
    themida.file_size = 0;
    let data = Section::mapped(".data", 0x404000, 0x400, 8, true, false);
    let sections = vec![text, themida, data];
    let mut p = Program::raw(bytes, Arch::X86_64, 0x400000, None, sections);
    p.format = BinaryFormat::Pe;
    let a = Analysis::compute(&p);
    let inside =
        "address 0x402010 is in .themida, which holds no file bytes (the loader zero-fills it)";
    assert_eq!(p.no_bytes_at(0x402010), inside);
    assert_eq!(
        hexdump::hex_rows(&p, 0x402010, 64).spell(&p).unwrap_err(),
        inside
    );
    assert_eq!(read_values(&p, 0x402010, Kind::U8, 1).unwrap_err(), inside);
    let ty = borer_engine::analysis::utypes::parse_type("u32").expect("a type");
    let typed = borer_engine::analysis::render::typed_tsv(
        &p,
        Some(&a),
        &borer_engine::analysis::Overlay::default(),
        0x402010,
        &ty,
    );
    assert_eq!(typed.unwrap_err(), inside);
    let none = no_function_at(&p, &a, 0x402010);
    assert_eq!(
        none,
        "no discovered function contains 0x402010: it is in .themida, which holds no file bytes (the loader zero-fills it)"
    );
    assert_eq!(
        p.no_bytes_at(0x401020),
        "address 0x401020 is in .text past its 0x10 file bytes (the loader zero-fills the rest)"
    );
    let outside = p.no_bytes_at(0x900000);
    assert!(
        outside.starts_with("address 0x900000 is not mapped to file bytes; sections: .text("),
        "{outside}"
    );
    assert_eq!(read_values(&p, 0x900000, Kind::U8, 1).unwrap_err(), outside);
    assert!(
        no_function_at(&p, &a, 0x900000)
            .ends_with(": it is outside the image (0x401000..0x404008)"),
        "{}",
        no_function_at(&p, &a, 0x900000)
    );
    let gap = no_function_at(&p, &a, 0x403000);
    assert_eq!(
        gap,
        "no discovered function contains 0x403000: it is in no section, between the image's sections (0x401000..0x404008)"
    );
    assert!(p.no_bytes_at(0x403000).contains("not mapped"));
}

/// Bytes no section maps are read by file offset.
///
/// A whole file with no sections and a PE's headers alike. A read by
/// address there is refused with the offset form that reads it, which
/// `off:` and `off=` spell.
#[test]
fn bytes_no_section_maps_are_read_by_offset() {
    use borer_engine::analysis::parse_off;
    use borer_engine::memory::{Kind, read_values, read_values_at_offset};
    use borer_engine::program::{Arch, Program};
    let mut bytes = b"QklFMQ\0".to_vec();
    bytes.extend_from_slice(&0x1122_3344u32.to_le_bytes());
    let raw = Program::raw(bytes, Arch::Unknown, 0, None, Vec::new());
    assert_eq!(raw.unmapped(), [(0, raw.bytes.as_slice())]);

    let v = read_values_at_offset(&raw, 0, Kind::CStr, 1).unwrap();
    assert_eq!((v[0].at, v[0].text.as_str()), (0, "\"QklFMQ\" (len 6)"));
    let v = read_values_at_offset(&raw, 7, Kind::U32, 2).unwrap();
    assert_eq!(v.len(), 1, "the second value runs past the end of the file");
    assert_eq!((v[0].at, v[0].text.as_str()), (7, "0x11223344"));
    let err = read_values_at_offset(&raw, 11, Kind::U8, 1).unwrap_err();
    assert!(err.starts_with("file offset 0xb is past the end"), "{err}");

    let err = read_values(&raw, 0, Kind::U8, 1).unwrap_err();
    assert!(
        err.contains("sections: none; the file's bytes are read by file offset, as off:0x0"),
        "{err}"
    );
    let dump = hexdump::file_hexdump(&raw, 0, 64).unwrap();
    assert!(
        dump.starts_with(
            "# off 0x0..0xb, rows by file offset; no section maps it
"
        ),
        "{dump}"
    );
    assert!(dump.contains("|QklFMQ."), "{dump}");

    let pe = pe_with_headers();
    assert_eq!(pe.unmapped().len(), 1, "the headers, before .text");
    assert_eq!(pe.unmapped()[0].0, 0);
    let v = read_values_at_offset(&pe, 0, Kind::U16, 1).unwrap();
    assert_eq!(v[0].text, "0x5a4d");
    assert!(
        hexdump::file_hexdump(&pe, 0x400, 4)
            .unwrap()
            .contains("it loads at 0x401000")
    );

    assert_eq!(parse_off("off:0x30"), Some(0x30));
    assert_eq!(parse_off("off=48"), Some(48));
    assert_eq!(parse_off("0x30"), None);
}

/// A PE whose exception directory points nowhere still loads.
///
/// A protector rewrites the data directories so a strict parse of the
/// exception table fails on a file that still runs. The loader retries such a
/// PE permissively; here the test binary's own exception-table RVA is set out
/// of range, the strict goblin parse is confirmed to reject it, and the
/// permissive path is confirmed to load it with its sections and entry.
#[cfg(windows)]
#[test]
fn a_pe_with_a_broken_exception_directory_still_loads() {
    use borer_engine::program::{BinaryFormat, Program};
    let exe = std::env::current_exe().unwrap();
    let mut bytes = std::fs::read(&exe).unwrap();
    let e_lfanew = u32::from_le_bytes(bytes[0x3c..0x40].try_into().unwrap()) as usize;
    assert_eq!(&bytes[e_lfanew..e_lfanew + 4], b"PE\0\0", "not a PE");
    let opt = e_lfanew + 24;
    let magic = u16::from_le_bytes(bytes[opt..opt + 2].try_into().unwrap());
    assert_eq!(magic, 0x20b, "expected PE32+");
    let exception_dir = opt + 112 + 3 * 8;
    bytes[exception_dir..exception_dir + 4].copy_from_slice(&0x7fff_ffffu32.to_le_bytes());
    assert!(
        goblin::Object::parse(&bytes).is_err(),
        "strict parse should reject the broken directory"
    );
    let p = Program::from_bytes(exe, bytes).expect("permissive load");
    assert_eq!(p.format, BinaryFormat::Pe);
    assert!(!p.sections.is_empty(), "no sections after permissive load");
    assert!(p.entry.is_some(), "no entry after permissive load");
}

/// `read_regular` sizes its buffer to the file's stated length up front, so
/// reading through `Take` does not double the allocation past the file's end.
///
/// # Panics
///
/// When the returned vector's capacity differs from its length.
#[test]
fn read_regular_allocates_exact_capacity_for_the_stated_size() {
    let file = std::env::temp_dir().join(format!("borer_exact_cap_{}.bin", std::process::id()));
    std::fs::write(&file, vec![0xa5u8; 100_001]).expect("the fixture is writable");
    let read = borer_engine::program::read_regular(&file, u64::MAX);
    std::fs::remove_file(&file).expect("the fixture is removed");
    let bytes = read.expect("the regular file reads");
    assert_eq!(bytes.len(), 100_001);
    assert_eq!(bytes.capacity(), bytes.len());
}

/// A program past the load's size limit is refused as a
/// [`borer_engine::program::TooLarge`] that states the limit as a number
/// and names no server option, so each caller says how to lift its own.
///
/// # Panics
///
/// When the oversized file loads, or the refusal is not a `TooLarge` or
/// names a `BORER_` variable.
#[test]
fn a_program_past_the_limit_is_refused_in_engine_words() {
    let file = std::env::temp_dir().join(format!("borer_too_large_{}.bin", std::process::id()));
    std::fs::write(&file, [0x90u8; 32]).expect("the fixture is writable");
    let loaded = borer_engine::program::Program::load_with_symsrv_max(&file, false, None, 16);
    std::fs::remove_file(&file).expect("the fixture is removed");
    let refused = loaded.expect_err("past the limit");
    assert!(
        refused.is::<borer_engine::program::TooLarge>(),
        "{refused:#}"
    );
    let said = format!("{refused:#}");
    assert!(said.contains("past the 16-byte limit"), "{said}");
    assert!(
        !said.contains("BORER_") && !said.contains("regions"),
        "{said}"
    );
}

/// A PE section is read from its file offset rounded down to 0x200, as Windows maps
/// it, by borer's readers and the parser's alike.
///
/// Both rows state their bytes 0x10 past where they lie, and a note says so. An offset
/// below 0x200 reads the file from its start, headers included. An image aligned below
/// a page is mapped whole and firmware reads the offset it is given, so there the
/// offsets stand as stated.
#[test]
fn a_pe_section_is_read_from_its_sector() {
    use crate::pegen::{self, CODE, DATA, IMAGE_BASE, OPTIONAL, PE_AT, Sec, put16, put32};
    use borer_engine::program::Program;
    /// Offset of `SecurityCookie` in the load configuration.
    const COOKIE_AT: usize = 0x58;
    /// The load configuration's directory slot.
    const LOAD_CONFIG_DIR: usize = 10;
    let mut text = vec![0x90u8; 0x200];
    text[0] = 0xc3;
    let mut rdata = vec![0u8; 0x200];
    put32(&mut rdata, COOKIE_AT, 0x4000_2080);
    let mut bytes = pegen::pe(
        &[
            Sec::sound(".text", 0x1000, text, CODE),
            Sec::sound(".rdata", 0x2000, rdata, DATA),
        ],
        &[(LOAD_CONFIG_DIR, 0x2000, 0x70)],
    );
    let optional = PE_AT + 24;
    for (row, off) in [(0, 0x410), (1, 0x610)] {
        put32(&mut bytes, optional + OPTIONAL + 40 * row + 20, off);
    }
    let load =
        |bytes: &[u8]| Program::from_bytes("sector.exe".into(), bytes.to_vec()).expect("loads");
    let offsets = |p: &Program| p.sections.iter().map(|s| s.file_off.0).collect::<Vec<_>>();
    let p = load(&bytes);
    assert_eq!(offsets(&p), [0x400, 0x600]);
    assert_eq!(p.read_va(IMAGE_BASE + 0x1000, 2), Some(&[0xc3, 0x90][..]));
    assert_eq!(p.headers.security_cookie, Some(0x4000_2080));
    let noted = |p: &Program| {
        let mut notes = p.headers.lenient.iter();
        notes.any(|n| {
            n.starts_with("2 section(s) state a file offset")
                && n.ends_with("the first states 0x410 and is read at 0x400")
        })
    };
    assert!(noted(&p), "{:?}", p.headers.lenient);

    let mut low = bytes.clone();
    put32(&mut low, optional + OPTIONAL + 20, 0x10);
    let p = load(&low);
    assert_eq!(offsets(&p), [0, 0x600]);
    assert_eq!(p.read_va(IMAGE_BASE + 0x1000, 2), Some(&b"MZ"[..]));

    for subsystem in 10..=13 {
        let mut firmware = bytes.clone();
        put16(&mut firmware, optional + 68, subsystem);
        let p = load(&firmware);
        assert_eq!(offsets(&p), [0x410, 0x610], "subsystem {subsystem}");
        assert!(!noted(&p), "subsystem {subsystem}");
    }
    put32(&mut bytes, optional + 32, 0x200);
    assert_eq!(offsets(&load(&bytes)), [0x410, 0x610]);
}

/// The string offsets of a DWARF 5 unit are found by their header when the
/// section names are gone, though a names index before them opens as they do.
///
/// The unit is a compiler's own ([`crate::dwarf5_unit`]). Its address table
/// opens as a range or location list does, so nothing says which section it
/// is, and the function and the variable are left out rather than misplaced.
#[test]
fn string_offsets_without_a_section_name_are_read() {
    use crate::dwarf5_unit::{ABBREV, ADDR, INFO, STR, STR_OFFSETS, TEXT};
    use crate::pegen::{self, CODE, DATA, Sec};
    let debug = |name, rva, bytes: &[u8]| Sec::sound(name, rva, bytes.to_vec(), DATA);
    let header = [0xbcu32, 5, 1, 0, 0, 5, 5, 0x21, 8];
    let header: Vec<u8> = header.iter().flat_map(|w| w.to_le_bytes()).collect();
    let names = [&*header, b"LLVM0700", &[0; 148]].concat();
    let bytes = pegen::pe(
        &[
            Sec::sound(".text", 0x1000, TEXT.to_vec(), CODE),
            debug("/77", 0x2000, &names),
            debug("/4", 0x3000, &ABBREV),
            debug("/18", 0x4000, &INFO),
            debug("/30", 0x5000, &STR_OFFSETS),
            debug("/49", 0x6000, STR),
            debug("/60", 0x7000, &ADDR),
        ],
        &[],
    );
    let p = borer_engine::program::Program::from_bytes("scale.exe".into(), bytes).expect("loads");
    assert_eq!(
        p.debug_typedefs,
        [("width_t".to_owned(), "unsigned int".to_owned())].into()
    );
    assert!(p.debug_functions.is_empty(), "{:?}", p.debug_functions);
    assert!(p.debug_globals.is_empty(), "{:?}", p.debug_globals);
}

/// A table of string offsets is not taken for the strings when the file has no
/// section of those.
///
/// The DWARF 4 function's name is at offset 8 of `.debug_str`, where the table's
/// first entry spells `leak`, as the strings do that name it in the second file.
#[test]
fn string_offsets_are_not_read_as_strings() {
    use crate::pegen::{self, CODE, DATA, Sec};
    let abbrev = vec![1, 0x2e, 0, 0x03, 0x0e, 0x11, 0x01, 0, 0, 0];
    let info = [
        20, 0, 0, 0, 4, 0, 0, 0, 0, 0, 8, 1, 8, 0, 0, 0, 0, 0x10, 0, 0x40, 1, 0, 0, 0,
    ];
    for (table, expected) in [
        (&b"\x0c\0\0\0\x05\0\0\0leak\0\0\0\0"[..], &[][..]),
        (b"padding\0leak\0", &["leak"]),
    ] {
        let bytes = pegen::pe(
            &[
                Sec::sound(".text", 0x1000, vec![0xc3; 16], CODE),
                Sec::sound("/4", 0x2000, abbrev.clone(), DATA),
                Sec::sound("/18", 0x3000, info.to_vec(), DATA),
                Sec::sound("/30", 0x4000, table.to_vec(), DATA),
            ],
            &[],
        );
        let p =
            borer_engine::program::Program::from_bytes("leak.exe".into(), bytes).expect("loads");
        let names: Vec<&str> = p.debug_functions.iter().map(|f| f.name.as_str()).collect();
        assert_eq!(names, expected);
    }
}
