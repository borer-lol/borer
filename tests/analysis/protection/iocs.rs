//! `borer://iocs` over hand-built images.
//!
//! The indicators read out of planted strings with their provenance, the
//! negatives a matcher must reject, and the caveats triage states about
//! what it could not see.

#![expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]

use borer_engine::analysis::render::iocs_tsv;
use borer_engine::analysis::{Analysis, Overlay};
use borer_engine::ioc::{Kind, classify};
use borer_engine::num::{from_usize, lo32};
use borer_engine::program::{Arch, Program, Section, Symbol, SymbolKind};

/// A raw x64 image whose read-only data holds planted strings: real
/// indicators of several kinds, and negatives a matcher must reject.
fn planted() -> Program {
    const STRINGS: &[&str] = &[
        "http://evil.example.com/gate.php",
        "connect c2.badhost.ru now",
        "45.33.12.9",
        "HKEY_CURRENT_USER\\Software\\Demo\\Run",
        "\\\\.\\pipe\\demo_channel",
        "admin@mail.example.org",
        "demo version 1.2.3.4 build",
        "see http:// for details",
        "lib/core/src/main.rs",
        "System.Net.Sockets.Socket",
        "127.0.0.1",
    ];
    let mut bytes = vec![0u8; 0x3000];
    let mut at = 0x2000usize;
    for s in STRINGS {
        bytes[at..at + s.len()].copy_from_slice(s.as_bytes());
        at += s.len() + 1;
    }
    let b64 = "aHR0cHM6Ly9iNjQuZXhhbXBsZS5uZXQveA==";
    bytes[at..at + b64.len()].copy_from_slice(b64.as_bytes());
    bytes[0x1000] = 0xc3; // ASM: ret
    Program::raw(
        bytes,
        Arch::X86_64,
        0,
        Some(0x1000),
        vec![
            Section::mapped(".text", 0x1000, 0x1000, 0x1000, false, true),
            Section::mapped(".rdata", 0x2000, 0x2000, 0x1000, false, false),
        ],
    )
}

/// Each planted indicator is listed with its kind, and the base64 one is
/// decoded, each row carrying its source and the string's address.
#[test]
fn planted_indicators_are_classified_with_provenance() {
    let p = planted();
    let a = Analysis::compute(&p);
    let o = Overlay::default();
    let out = iocs_tsv(&p, &a, &o, "").expect("iocs");
    for value in [
        "http://evil.example.com/gate.php",
        "c2.badhost.ru",
        "45.33.12.9",
        "HKEY_CURRENT_USER\\Software\\Demo\\Run",
        "\\\\.\\pipe\\demo_channel",
        "admin@mail.example.org",
    ] {
        assert!(out.contains(value), "missing {value}: {out}");
    }
    assert!(out.contains("https://b64.example.net/x"), "base64: {out}");
    assert!(out.contains("decoded-b64"), "{out}");
    assert!(
        out.lines()
            .any(|l| l.contains("url") && l.contains("static")),
        "{out}"
    );
}

/// The negatives are not indicators, and the loopback address is kept but
/// marked benign.
#[test]
fn negatives_are_rejected_and_the_common_marked_benign() {
    let p = planted();
    let a = Analysis::compute(&p);
    let o = Overlay::default();
    let out = iocs_tsv(&p, &a, &o, "").expect("iocs");
    assert!(!out.contains("1.2.3.4"), "a version is an address: {out}");
    assert!(!out.contains("main.rs"), "a source path is a domain: {out}");
    assert!(
        !out.contains("System.Net.Sockets"),
        "a scoped name is a domain: {out}"
    );
    assert!(out.contains("127.0.0.1"), "the loopback is dropped: {out}");
    assert!(
        out.lines()
            .any(|l| l.contains("127.0.0.1") && l.contains("benign-common")),
        "the loopback is not benign: {out}"
    );
    assert!(classify("demo version 1.2.3.4 build").is_empty());
    assert!(classify("see http:// for details").is_empty());
}

/// A string a function builds on its stack is an indicator tagged `stack`,
/// at the store that starts it.
#[test]
fn a_stack_built_string_is_tagged_stack() {
    // ASM: a function writing "evil.ru\0" one dword at a time onto the
    // stack: `mov dword [rsp-8], "evil"; mov dword [rsp-4], ".ru\0"; ret`.
    let code: &[u8] = &[
        0xc7, 0x44, 0x24, 0xf8, 0x65, 0x76, 0x69, 0x6c, // ASM: mov dword [rsp-8],0x6c697665
        0xc7, 0x44, 0x24, 0xfc, 0x2e, 0x72, 0x75, 0x00, // ASM: mov dword [rsp-4],0x0075722e
        0xc3, // ASM: ret
    ];
    let mut bytes = vec![0xccu8; 0x2000];
    bytes[0x1000..0x1000 + code.len()].copy_from_slice(code);
    let mut p = Program::raw(
        bytes,
        Arch::X86_64,
        0,
        Some(0x1000),
        vec![Section::mapped(
            ".text", 0x1000, 0x1000, 0x1000, false, true,
        )],
    );
    p.function_ranges = vec![(0x1000, 0x1011)];
    let a = Analysis::compute(&p);
    let o = Overlay::default();
    let out = iocs_tsv(&p, &a, &o, "domain").expect("iocs");
    assert!(
        out.lines()
            .any(|l| l.contains("evil.ru") && l.contains("stack")),
        "{out}"
    );
}

/// A kind filter keeps only its kind, and the listing is deterministic.
#[test]
fn a_filter_narrows_and_the_listing_is_deterministic() {
    let p = planted();
    let a = Analysis::compute(&p);
    let o = Overlay::default();
    let urls = iocs_tsv(&p, &a, &o, "url").expect("iocs");
    assert!(urls.contains("http://evil.example.com/gate.php"), "{urls}");
    assert!(!urls.contains("45.33.12.9"), "{urls}");
    let first = iocs_tsv(&p, &a, &o, "").expect("iocs");
    let second = iocs_tsv(&p, &a, &o, "").expect("iocs");
    assert_eq!(first, second);
    let mut plain_bytes = vec![0xccu8; 0x1000];
    plain_bytes[0] = 0xc3; // ASM: ret
    let plain = Program::raw(
        plain_bytes,
        Arch::X86_64,
        0,
        Some(0x1000),
        vec![Section::mapped(
            ".text", 0x1000, 0x1000, 0x1000, false, true,
        )],
    );
    let pa = Analysis::compute(&plain);
    let plain_out = iocs_tsv(&plain, &pa, &o, "").expect("iocs");
    assert!(plain_out.starts_with("# 0 indicators"), "{plain_out}");
}

/// The classifier reads each kind from the text that spells it (a unit
/// check that does not need an image).
#[test]
fn the_classifier_reads_each_kind() {
    let kind = |text: &str| classify(text).first().map(|i| i.kind);
    assert_eq!(kind("http://host.example.com/a"), Some(Kind::Url));
    assert_eq!(kind("sub.example.io"), Some(Kind::Domain));
    assert_eq!(kind("203.0.113.7"), Some(Kind::Ipv4));
    assert_eq!(kind("HKLM\\Software\\X"), Some(Kind::Registry));
    assert_eq!(kind("\\\\.\\pipe\\x"), Some(Kind::Pipe));
    assert_eq!(kind("C:\\Windows\\x.exe"), Some(Kind::Path));
}

/// An indicator is as sure as where its bytes sit.
///
/// A URL a function references counts, while one in data nothing
/// references, or in bytes appended past the image, reads low with its
/// region named and is counted apart, so planted URLs do not raise the
/// indicators the listing calls ones to act on.
#[test]
fn an_indicator_no_code_references_reads_low_and_apart() {
    use crate::elfgen::{self, A, AX, EM_X86_64, ET_EXEC, PROGBITS, Sec};
    let mut rodata = b"http://gate.badhost.ru/a.php\0".to_vec();
    rodata.extend_from_slice(b"http://idle.badhost.ru/b.php\0");
    rodata.extend_from_slice(b"GET /a HTTP/1.1\r\nhttp://line.badhost.ru/c.php\r\n\0");
    rodata.resize(0x70, 0);
    for unit in "GET /w\r\nhttp://wide.badhost.ru/d.php\r\n\0".encode_utf16() {
        rodata.extend_from_slice(&unit.to_le_bytes());
    }
    rodata.resize(0xc0, 0);
    rodata.extend_from_slice(b"AAAAAAAA");
    for unit in "\r\nhttp://tail.badhost.ru/e.php\0".encode_utf16() {
        rodata.extend_from_slice(&unit.to_le_bytes());
    }
    let code = vec![
        0x48, 0x8d, 0x3d, 0xf9, 0x0f, 0x00, 0x00, // ASM: lea rdi,[rip+0xff9]
        0x48, 0x8d, 0x35, 0x2c, 0x10, 0x00, 0x00, // ASM: lea rsi,[rip+0x102c]
        0x48, 0x8d, 0x15, 0x5b, 0x10, 0x00, 0x00, // ASM: lea rdx,[rip+0x105b]
        0x48, 0x8d, 0x0d, 0xa4, 0x10, 0x00, 0x00, // ASM: lea rcx,[rip+0x10a4]
        0xc3, // ASM: ret
    ];
    let mut bytes = elfgen::build(
        ET_EXEC,
        EM_X86_64,
        0x1000,
        &[
            Sec::new(".text", PROGBITS, AX, 0x1000, code),
            Sec::new(".rodata", PROGBITS, A, 0x2000, rodata),
        ],
    );
    let appended = bytes.len() + 1;
    bytes.extend_from_slice(b"\0http://decoy.badhost.ru/c.php\0");
    let p = Program::from_bytes(std::path::PathBuf::from("iocs.elf"), bytes).expect("loads");
    let a = Analysis::compute(&p);
    let out = iocs_tsv(&p, &a, &Overlay::default(), "url").expect("iocs");
    assert!(
        out.lines()
            .next()
            .is_some_and(|l| l.ends_with(": 3 url (+3 no code references)")),
        "{out}"
    );
    let row = |host: &str| -> Vec<String> {
        out.lines()
            .find(|l| l.contains(host))
            .map_or_default(|l| l.split_whitespace().map(str::to_owned).collect())
    };
    let gate = row("gate.badhost.ru");
    assert_eq!(
        gate[..5],
        ["url", "high", "static", "0x2000", "referenced"],
        "{out}"
    );
    assert_ne!(gate[5], "-", "{out}");
    for (host, site) in [("line.badhost.ru", "0x204b"), ("wide.badhost.ru", "0x2080")] {
        let line = row(host);
        assert_eq!(
            line[..6],
            [
                "url",
                "high",
                "static",
                site,
                "referenced",
                gate[5].as_str()
            ],
            "a URL on a later line of a literal its function references: {out}"
        );
    }
    let idle = row("idle.badhost.ru");
    assert_eq!(
        idle[..5],
        ["url", "low", "static", "0x201d", "unreferenced"],
        "{out}"
    );
    let tail = row("tail.badhost.ru");
    assert_eq!(
        tail[..5],
        ["url", "low", "static", "0x20cc", "unreferenced"],
        "a wide run is no line of the narrow string before it: {out}"
    );
    let decoy = row("decoy.badhost.ru");
    let site = format!("off={appended:#x}");
    assert_eq!(
        decoy[..5],
        ["url", "low", "static", site.as_str(), "appended"],
        "{out}"
    );
}
/// The walk back to a literal's start stays inside the run's section.
///
/// A URL whose section opens with a line break right after printable code
/// bytes is still the referenced literal it is, not code, and a run in
/// bytes no section maps is its own start, never a line of the referenced
/// string the image ends with.
#[test]
fn a_literal_walk_stays_inside_its_section() {
    let mut bytes = vec![
        0x48, 0x8d, 0x3d, 0xf9, 0x0f, 0x00, 0x00, // ASM: lea rdi,[rip+0xff9]
        0x48, 0x8d, 0x35, 0x10, 0x10, 0x00, 0x00, // ASM: lea rsi,[rip+0x1010]
        0xc3, // ASM: ret
    ];
    bytes.resize(0x18, 0);
    bytes.extend_from_slice(b"AAAAAAAA\nhttp://edge.badhost.ru/f.php\0BBBBBBBB");
    bytes.extend_from_slice(b"\nhttp://trail.badhost.ru/g.php\0");
    let sections = vec![
        Section::mapped(".text", 0x1000, 0, 0x20, false, true),
        Section::mapped(".data", 0x2000, 0x20, 0x26, false, false),
    ];
    let p = Program::raw(bytes, Arch::X86_64, 0x1000, Some(0x1000), sections);
    let a = Analysis::compute(&p);
    let out = iocs_tsv(&p, &a, &Overlay::default(), "url").expect("iocs");
    assert!(
        out.lines()
            .next()
            .is_some_and(|l| l.ends_with(": 1 url (+1 no code references)")),
        "{out}"
    );
    let row = |host: &str| -> Vec<String> {
        out.lines()
            .find(|l| l.contains(host))
            .map_or_default(|l| l.split_whitespace().map(str::to_owned).collect())
    };
    assert_eq!(
        row("edge.badhost.ru")[..5],
        ["url", "high", "static", "0x2001", "referenced"],
        "{out}"
    );
    assert_eq!(
        row("trail.badhost.ru")[..5],
        ["url", "low", "static", "off=0x47", "unmapped"],
        "{out}"
    );
}

/// A branchy caller of a naming API, over 4096 blocks, is not decompiled
/// for its arguments, and the listing says it was left and why.
#[test]
fn a_caller_too_large_to_decompile_is_counted_unread() {
    const SLOT: u64 = 0x1_2800;
    let mut code = [0x85u8, 0xc0, 0x74, 0x02, 0xff, 0xc1, 0xff, 0xc0].repeat(2049); // ASM: test eax, eax; je +2; inc ecx; inc eax
    let at = 0x1000 + u64::try_from(code.len()).expect("small");
    code.extend([0xff, 0x15]); // ASM: call [rip+disp]
    code.extend(u32::try_from(SLOT - (at + 6)).expect("near").to_le_bytes());
    code.push(0xc3); // ASM: ret
    let end = 0x1000 + u64::try_from(code.len()).expect("small");
    let mut bytes = vec![0xccu8; 0x1_3000];
    bytes[0x1000..0x1000 + code.len()].copy_from_slice(&code);
    let mut p = Program::raw(
        bytes,
        Arch::X86_64,
        0,
        Some(0x1000),
        vec![
            Section::mapped(".text", 0x1000, 0x1000, 0x1_1000, false, true),
            Section::mapped(".rdata", 0x1_2000, 0x1_2000, 0x1000, false, false),
        ],
    );
    p.symbols = vec![Symbol {
        name: "KERNEL32.dll!CreateFileW".to_owned(),
        addr: SLOT,
        kind: SymbolKind::Import,
    }];
    p.function_ranges = vec![(0x1000, end)];
    let a = Analysis::compute(&p);
    let out = iocs_tsv(&p, &a, &Overlay::default(), "").expect("iocs");
    assert!(
        out.contains(
            "\n# naming API callers: 0 of 1 caller read (1 caller over 32768 instructions or 4096 blocks)\n"
        ),
        "{out}"
    );
    assert_eq!(a.derived.held("plain_text"), 0, "{out}");
}

/// `lea rcx, [rip+disp]` without its displacement: a first argument.
const LEA_FIRST: [u8; 3] = [0x48, 0x8d, 0x0d];

/// `lea r8, [rip+disp]` without its displacement: a third argument.
const LEA_THIRD: [u8; 3] = [0x4c, 0x8d, 0x05];

/// Returns an image of functions `0x40` apart from `0x1000`, each passing
/// wide texts to imports.
///
/// # Arguments
///
/// * `imports` - Each import's symbol name and the `lea` that loads the
///   argument it is passed.
/// * `callers` - Each function's calls, at most two: the import's index and
///   the text passed. At most 192 functions and 224 texts fit.
fn naming_callers(imports: &[(&str, [u8; 3])], callers: &[Vec<(usize, String)>]) -> Program {
    const TEXTS: usize = 0x4000;
    const SLOTS: usize = 0x7800;
    let mut bytes = vec![0u8; 0x8000];
    bytes[0x1000..TEXTS].fill(0xcc);
    let mut ranges = Vec::new();
    let mut text_at = TEXTS;
    for (i, calls) in callers.iter().enumerate() {
        let start = 0x1000 + i * 0x40;
        let mut code = vec![0x48u8, 0x83, 0xec, 0x28]; // ASM: sub rsp, 0x28
        for (import, text) in calls {
            let text: Vec<u8> = text.encode_utf16().flat_map(u16::to_le_bytes).collect();
            bytes[text_at..text_at + text.len()].copy_from_slice(&text);
            for (opcode, target) in [
                (&imports[*import].1[..], text_at),
                (&[0xff, 0x15][..], SLOTS + import * 8), // ASM: call [rip+disp]
            ] {
                code.extend(opcode);
                let next = start + code.len() + 4;
                code.extend(lo32(from_usize(target - next)).to_le_bytes());
            }
            text_at += 0x40;
        }
        code.extend([0x48, 0x83, 0xc4, 0x28, 0xc3]); // ASM: add rsp, 0x28; ret
        let end = start + code.len();
        bytes[start..end].copy_from_slice(&code);
        ranges.push((from_usize(start), from_usize(end)));
    }
    let mut p = Program::raw(
        bytes,
        Arch::X86_64,
        0,
        Some(0x1000),
        vec![
            Section::mapped(".text", 0x1000, 0x1000, 0x3000, false, true),
            Section::mapped(".rdata", 0x4000, 0x4000, 0x4000, false, false),
        ],
    );
    p.symbols = imports
        .iter()
        .enumerate()
        .map(|(i, (name, _))| Symbol {
            name: (*name).to_owned(),
            addr: from_usize(SLOTS + i * 8),
            kind: SymbolKind::Import,
        })
        .collect();
    p.function_ranges = ranges;
    p
}

/// Returns an image of `callers` functions, the `i`th passing
/// `C:\demo\create_<i>.txt` to `CreateFileW` and `C:\demo\delete_<i>.txt`
/// to `DeleteFileW`, `<i>` in three digits.
///
/// # Arguments
///
/// * `callers` - How many functions.
fn two_api_callers(callers: usize) -> Program {
    let calls: Vec<_> = (0..callers)
        .map(|i| {
            vec![
                (0, format!("C:\\demo\\create_{i:03}.txt")),
                (1, format!("C:\\demo\\delete_{i:03}.txt")),
            ]
        })
        .collect();
    naming_callers(
        &[
            ("KERNEL32.dll!CreateFileW", LEA_FIRST),
            ("KERNEL32.dll!DeleteFileW", LEA_FIRST),
        ],
        &calls,
    )
}

/// Returns the values `out` lists from the call argument `source`, in
/// listing order.
///
/// # Arguments
///
/// * `out` - The listing.
/// * `source` - The source as a row writes it, `call:<api>,a<N>`.
fn passed_values<'a>(out: &'a str, source: &str) -> Vec<&'a str> {
    out.lines()
        .filter(|l| l.split_whitespace().nth(2) == Some(source))
        .filter_map(|l| l.split_whitespace().last())
        .collect()
}

/// A function calling two naming APIs is one caller: 51 such functions are
/// under the bound of 100, so both paths of each are listed, each under the
/// API it is passed to, and no caller is said to be left.
#[test]
fn a_caller_of_two_naming_apis_counts_once() {
    let p = two_api_callers(51);
    let a = Analysis::compute(&p);
    let o = Overlay::default();
    for (verb, source) in [
        ("create", "call:CreateFileW,a1"),
        ("delete", "call:DeleteFileW,a1"),
    ] {
        let out = iocs_tsv(&p, &a, &o, &format!("{verb}_")).expect("iocs");
        let expected: Vec<String> = (0..51)
            .map(|i| format!("C:\\demo\\{verb}_{i:03}.txt"))
            .collect();
        assert_eq!(passed_values(&out, source), expected, "{out}");
        assert!(!out.contains("# naming API callers:"), "{out}");
    }
}

/// Past 100 distinct callers the rest are left and counted as functions,
/// and a caller read has the arguments of every naming API it calls listed.
#[test]
fn callers_past_the_first_hundred_are_counted_as_functions() {
    let p = two_api_callers(101);
    let a = Analysis::compute(&p);
    let o = Overlay::default();
    let last_read = iocs_tsv(&p, &a, &o, "_099").expect("iocs");
    assert!(
        last_read.contains(
            "\n# naming API callers: 100 of 101 callers read (1 caller past the first 100)\n"
        ),
        "{last_read}"
    );
    assert_eq!(
        passed_values(&last_read, "call:CreateFileW,a1"),
        ["C:\\demo\\create_099.txt"],
        "{last_read}"
    );
    assert_eq!(
        passed_values(&last_read, "call:DeleteFileW,a1"),
        ["C:\\demo\\delete_099.txt"],
        "{last_read}"
    );
    let left = iocs_tsv(&p, &a, &o, "_100").expect("iocs");
    assert!(left.contains("C:\\demo\\create_100.txt"), "{left}");
    assert!(!left.contains("call:"), "{left}");
}

/// The bound is spent in the order of the API table, not by address: past
/// 150 `CreateFileW` callers, the one `CreateMutexW` caller above them is
/// still read, with the 99 lowest of the others.
#[test]
fn the_callers_of_an_earlier_api_are_read_first() {
    let mut calls: Vec<_> = (0..150)
        .map(|i| vec![(0, format!("C:\\demo\\create_{i:03}.txt"))])
        .collect();
    calls.push(vec![(1, "demo_single_instance".to_owned())]);
    let p = naming_callers(
        &[
            ("KERNEL32.dll!CreateFileW", LEA_FIRST),
            ("KERNEL32.dll!CreateMutexW", LEA_THIRD),
        ],
        &calls,
    );
    let a = Analysis::compute(&p);
    let o = Overlay::default();
    let mutexes = iocs_tsv(&p, &a, &o, "mutex").expect("iocs");
    assert_eq!(
        passed_values(&mutexes, "call:CreateMutexW,a3"),
        ["demo_single_instance"],
        "{mutexes}"
    );
    assert!(
        mutexes.contains(
            "\n# naming API callers: 100 of 151 callers read (51 callers past the first 100)\n"
        ),
        "{mutexes}"
    );
    let last_read = iocs_tsv(&p, &a, &o, "_098").expect("iocs");
    assert_eq!(
        passed_values(&last_read, "call:CreateFileW,a1"),
        ["C:\\demo\\create_098.txt"],
        "{last_read}"
    );
    let left = iocs_tsv(&p, &a, &o, "_099").expect("iocs");
    assert!(left.contains("C:\\demo\\create_099.txt"), "{left}");
    assert!(!left.contains("call:"), "{left}");
}

/// An API imported from two libraries has two slots, and the callers of
/// both are read.
#[test]
fn an_api_imported_twice_is_read_through_both_slots() {
    let p = naming_callers(
        &[
            ("KERNEL32.dll!CreateFileW", LEA_FIRST),
            ("api-ms-win-core-file-l1-1-0.dll!CreateFileW", LEA_FIRST),
        ],
        &[
            vec![(0, "C:\\demo\\first.txt".to_owned())],
            vec![(1, "C:\\demo\\second.txt".to_owned())],
        ],
    );
    let a = Analysis::compute(&p);
    let out = iocs_tsv(&p, &a, &Overlay::default(), "path").expect("iocs");
    assert_eq!(
        passed_values(&out, "call:CreateFileW,a1"),
        ["C:\\demo\\first.txt", "C:\\demo\\second.txt"],
        "{out}"
    );
}
