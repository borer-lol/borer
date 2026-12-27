//! Protection, capabilities, checks and anti-analysis reports.

use super::*;
use borer_engine::num::{from_usize, lo32};

mod capabilities;
mod decoded;
mod iocs;
mod packers;
mod syscalls;
mod tells;
mod triage;
mod unpack;

/// The protection profile says whether reading the text is worth anything.
///
/// A packer leaves a name in its sections, a body that is all entropy, an
/// import table too thin to run, and megabytes of executable bytes with
/// almost no code in them. The fixture has none of that and says so.
#[test]
fn the_protection_profile_tells_packed_from_plain() {
    let p = fixture();
    let a = Analysis::compute(&p);
    let plain = borer_engine::analysis::render::protection_tsv(&p, &a);
    assert!(plain.starts_with("# plain"), "{plain}");

    let mut bytes = vec![0xccu8; 0x1000];
    let mut seed: u64 = 0x2545_f491_4f6c_dd1d;
    bytes.extend((0..0x40000).map(|_| {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        u8::try_from(seed >> 56).unwrap_or(0)
    }));
    let packed = Program::raw(
        bytes,
        Arch::X86_64,
        0,
        Some(0x1000),
        vec![Section::mapped(
            ".vmp0", 0x1000, 0x1000, 0x40000, true, true,
        )],
    );
    let pa = Analysis::compute(&packed);
    let text = borer_engine::analysis::render::protection_tsv(&packed, &pa);
    assert!(text.starts_with("# protected: VMProtect"), "{text}");
    assert!(text.contains("entropy 7.2 or above"), "{text}");
    assert!(text.contains("writable and executable"), "{text}");
}

/// A synchronization wrapper that compares rwlock state bits is never a
/// check, and its `is_unlocked` assertion says no phrase.
///
/// `FX` in the fixture image references an `is_unlocked` assertion and
/// compares against `0x40000000` and `0xc0000000`, the futex rwlock reader
/// and writer bits: a std wrapper every Rust binary carries, which once
/// stood as the only check a crackme listed.
#[test]
fn a_sync_bitmask_compare_is_not_a_check() {
    let p = fixture();
    let a = Analysis::compute(&p);
    let text = borer_engine::analysis::render::license_checks_tsv(&p, &a, &Overlay::default());
    assert!(text.starts_with("# 0 functions judge"), "{text}");
    assert!(!text.contains("(unlock)"), "{text}");
    assert!(!text.contains("0x40000000"), "{text}");
    assert!(!text.contains("0xc0000000"), "{text}");
}

/// A check no phrase names is found by what it reads and what it tests.
///
/// `KC` in the fixture image calls `scanf` into the buffer its parameter
/// points at and compares a byte of what it read against the value the
/// call parsed: the shape of `check(key(name), serial)` with the keygen
/// math on one side and the input on the other, and not a string in it.
#[test]
fn an_unnamed_check_is_found_by_what_it_reads_and_tests() {
    let p = fixture();
    let a = Analysis::compute(&p);
    let text = borer_engine::analysis::render::license_checks_tsv(&p, &a, &Overlay::default());
    assert!(
        text.starts_with(
            "# 0 functions judge a key, serial or license; 1 more test what they read"
        ),
        "{text}"
    );
    assert!(
        text.contains(
            "# 1 read input and test what they compute against it: sub_5c40 (a value it parsed)"
        ),
        "{text}"
    );
}

/// The capability map groups imports into what they let the program do.
///
/// The first question about an unknown binary is what it can do, and the
/// imports answer most of it. A program importing `WriteProcessMemory`
/// injects; one importing `SendMessageA` does not thereby talk on the
/// network, which the exact-match socket verbs ensure.
#[test]
fn the_capability_map_groups_imports() {
    let mut p = fixture();
    p.symbols = [
        "KERNEL32.dll!WriteProcessMemory",
        "USER32.dll!SendMessageA",
        "WS2_32.dll!connect",
    ]
    .iter()
    .map(|n| Symbol {
        name: (*n).to_owned(),
        addr: 0,
        kind: SymbolKind::Import,
    })
    .collect();
    let text = borer_engine::analysis::render::capability_map_tsv(&p, None);
    assert!(text.contains("process injection"), "{text}");
    assert!(text.contains("WriteProcessMemory"), "{text}");
    assert!(text.contains("networking"), "{text}");
    assert!(text.contains("connect"), "{text}");
    assert!(
        !text.contains("SendMessageA"),
        "a window message read as networking: {text}"
    );
}

/// What every program that checks its own elevation or paints a window
/// imports names no injection and no screen capture.
///
/// Notepad imports `OpenProcessToken` (reading its own token) and `GetDC`
/// (painting); the map listed them as process injection and screen
/// capture, since `openprocess` is a prefix of the token call.
///
/// # Panics
///
/// When either import lands in either capability, or `OpenProcess` stops
/// counting as injection.
#[test]
fn the_capability_map_does_not_read_token_or_paint_calls_as_attacks() {
    let mut p = fixture();
    let imports = |names: &[&str]| -> Vec<Symbol> {
        names
            .iter()
            .map(|n| Symbol {
                name: format!("KERNEL32.dll!{n}"),
                addr: 0,
                kind: SymbolKind::Import,
            })
            .collect()
    };
    p.symbols = imports(&["OpenProcessToken", "GetDC"]);
    let text = borer_engine::analysis::render::capability_map_tsv(&p, None);
    assert!(!text.contains("process injection"), "{text}");
    assert!(!text.contains("screen capture"), "{text}");
    p.symbols = imports(&["OpenProcess"]);
    let text = borer_engine::analysis::render::capability_map_tsv(&p, None);
    assert!(text.contains("process injection"), "{text}");
}

/// The anti-analysis report finds the stealthy instruction tells.
///
/// A routine of `cpuid; rdtsc; sidt; in; int3` carries three strong tells a
/// compiler never emits (the descriptor-table read, the port `in`, the
/// trap), so the verdict calls it out; `cpuid` and one `rdtsc` alone would not.
#[test]
fn the_anti_analysis_report_finds_the_tells() {
    let mut bytes = vec![0xc3u8; 0x1000];
    let code = [
        0x0fu8, 0xa2, 0x0f, 0x31, 0x0f, 0x01, 0x0c, 0x24, 0xed, 0xcc, 0xc3,
    ];
    bytes[0x40..0x40 + code.len()].copy_from_slice(&code);
    let mut p = Program::raw(
        bytes,
        Arch::X86_64,
        0,
        Some(0x1040),
        vec![Section::mapped(".text", 0x1000, 0, 0x1000, false, true)],
    );
    p.function_ranges = vec![(0x1040, 0x104b)];
    let a = Analysis::compute(&p);
    let o = Overlay::default();
    let text = borer_engine::analysis::render::anti_analysis_tsv(&p, &a, &o);
    assert!(
        text.starts_with("# anti-analysis:"),
        "verdict wrong: {text}"
    );
    assert!(text.contains("descriptor-table"), "{text}");
    assert!(text.contains("port read"), "{text}");
    assert!(text.contains("debugger trap"), "{text}");
    let plain = borer_engine::analysis::render::anti_analysis_tsv(
        &fixture(),
        &Analysis::compute(&fixture()),
        &o,
    );
    assert!(
        !plain.starts_with("# anti-analysis:"),
        "plain flagged: {plain}"
    );
}

/// The traps a compiler emits and the imports every C runtime carries do
/// not make a program one that resists being watched.
///
/// MSVC follows a call that does not return with `nop; int3`, and its
/// runtime imports `IsDebuggerPresent`; notepad, msvcrt and sqlite were
/// each called anti-analysis for exactly that. A real trap (an `int3` the
/// code runs into) still counts, beside an import only an anti-debugger
/// uses. Three `in al, dx` are one technique, not three: msvcrt's `_inp`
/// reads a port because that is what it is for.
///
/// # Panics
///
/// When the compiler's trap is counted or the runtime import tips the
/// verdict, or a real trap beside a telling import does not.
#[test]
fn compiler_traps_and_runtime_imports_are_not_anti_analysis() {
    let build = |code: &[u8], import: &str| {
        let mut bytes = vec![0xc3u8; 0x2000];
        bytes[0x40..0x40 + code.len()].copy_from_slice(code);
        let mut p = Program::raw(
            bytes,
            Arch::X86_64,
            0,
            Some(0x1040),
            vec![
                Section::mapped(".text", 0x1000, 0, 0x1000, false, true),
                Section::mapped(".rdata", 0x2000, 0x1000, 0x1000, false, false),
            ],
        );
        p.function_ranges = vec![(0x1040, 0x1040 + from_usize(code.len()))];
        p.symbols.push(Symbol {
            name: format!("KERNEL32.dll!{import}"),
            addr: 0x2000,
            kind: SymbolKind::Import,
        });
        let a = Analysis::compute(&p);
        borer_engine::analysis::render::anti_analysis_tsv(&p, &a, &Overlay::default())
    };
    let trap_after_call = [
        0x85u8, 0xc0, 0x74, 0x07, 0xe8, 0xb7, 0x00, 0x00, 0x00, 0x90, 0xcc, 0xc3,
    ];
    let quiet = build(&trap_after_call, "IsDebuggerPresent");
    assert!(!quiet.starts_with("# anti-analysis:"), "{quiet}");
    assert!(!quiet.contains("debugger trap"), "{quiet}");
    let real_trap = [0x31u8, 0xc0, 0xcc, 0xc3];
    let runtime = build(&real_trap, "IsDebuggerPresent");
    assert!(!runtime.starts_with("# anti-analysis:"), "{runtime}");
    assert!(runtime.contains("debugger trap"), "{runtime}");
    let telling = build(&real_trap, "CheckRemoteDebuggerPresent");
    assert!(telling.starts_with("# anti-analysis:"), "{telling}");
    let port_reads = [0xecu8, 0xec, 0xec, 0xc3];
    let one_technique = build(&port_reads, "IsDebuggerPresent");
    assert!(
        !one_technique.starts_with("# anti-analysis:"),
        "{one_technique}"
    );
}

/// The check finder pins the serial routine and the value it wants.
///
/// A function that references "incorrect serial" and compares the input to
/// `0xdeadbeef` is exactly a crackme's check; the finder lists it under the
/// phrase with that constant, which is the value to forge or the branch to
/// patch.
#[test]
fn the_check_finder_pins_a_serial_routine() {
    let mut bytes = vec![0xccu8; 0x3000];
    let code = [
        0x48u8, 0x8d, 0x0d, 0xb9, 0x0f, 0x00, 0x00, 0x3d, 0xef, 0xbe, 0xad, 0xde, 0x75, 0x01, 0xc3,
        0xc3,
    ];
    bytes[0x1040..0x1040 + code.len()].copy_from_slice(&code);
    bytes[0x2000..0x2011].copy_from_slice(b"incorrect serial\0");
    let mut p = Program::raw(
        bytes,
        Arch::X86_64,
        0,
        Some(0x1040),
        vec![
            Section::mapped(".text", 0x1000, 0x1000, 0x1000, false, true),
            Section::mapped(".rdata", 0x2000, 0x2000, 0x1000, false, false),
        ],
    );
    p.function_ranges = vec![(0x1040, 0x1050)];
    let a = Analysis::compute(&p);
    let o = Overlay::default();
    let text = borer_engine::analysis::render::license_checks_tsv(&p, &a, &o);
    assert!(
        text.contains("serial"),
        "the serial routine is not found: {text}"
    );
    assert!(
        text.contains("0xdeadbeef"),
        "the tested constant is not shown: {text}"
    );
    let plain = borer_engine::analysis::render::license_checks_tsv(
        &fixture(),
        &Analysis::compute(&fixture()),
        &o,
    );
    assert!(
        plain.starts_with("# 0 ") || !plain.contains("0xdeadbeef"),
        "{plain}"
    );
}

/// Returns an image whose functions call `GetProcAddress` through one slot.
///
/// Each function and each datum is placed at its address, `.text` spans
/// everything from `0x1000` below the slot's page and `.rdata` that page;
/// the first function is the entry.
///
/// # Arguments
///
/// * `functions` - Each function's entry and body.
/// * `data` - Bytes placed in `.rdata`, each at its address.
/// * `slot` - The import slot, page-aligned plus `0x800`.
fn resolver_image(functions: &[(usize, Vec<u8>)], data: &[(usize, &[u8])], slot: usize) -> Program {
    resolver_image_on(Arch::X86_64, functions, data, slot)
}

/// Returns [`resolver_image`] for `arch`.
///
/// # Arguments
///
/// * `arch` - The machine the functions run on.
/// * `functions` - Each function's entry and body.
/// * `data` - Bytes placed in `.rdata`, each at its address.
/// * `slot` - The import slot, page-aligned plus `0x800`.
fn resolver_image_on(
    arch: Arch,
    functions: &[(usize, Vec<u8>)],
    data: &[(usize, &[u8])],
    slot: usize,
) -> Program {
    let page = slot - 0x800;
    let mut bytes = vec![0xccu8; page + 0x1000];
    for (at, body) in functions
        .iter()
        .map(|(at, b)| (at, b.as_slice()))
        .chain(data.iter().map(|(at, d)| (at, *d)))
    {
        bytes[*at..*at + body.len()].copy_from_slice(body);
    }
    let (page, slot) = (from_usize(page), from_usize(slot));
    let mut p = Program::raw(
        bytes,
        arch,
        0,
        functions.first().map(|(at, _)| from_usize(*at)),
        vec![
            Section::mapped(".text", 0x1000, 0x1000, page - 0x1000, false, true),
            Section::mapped(".rdata", page, page, 0x1000, false, false),
        ],
    );
    p.symbols = vec![Symbol {
        name: "KERNEL32.dll!GetProcAddress".to_owned(),
        addr: slot,
        kind: SymbolKind::Import,
    }];
    p.function_ranges = functions
        .iter()
        .map(|(at, body)| (from_usize(*at), from_usize(*at + body.len())))
        .collect();
    p
}

/// Returns a function at `0x1040` calling `GetProcAddress(0, 0x2000)`
/// through the slot at `0x2800`.
fn lookup_at_1040() -> Vec<u8> {
    vec![
        0x31u8, 0xc9, // ASM: xor ecx, ecx
        0x48, 0x8d, 0x15, 0xb7, 0x0f, 0x00, 0x00, // ASM: lea rdx, [rip+0xfb7] (0x2000)
        0xff, 0x15, 0xb1, 0x17, 0x00, 0x00, // ASM: call [rip+0x17b1] (0x2800)
        0xc3, // ASM: ret
    ]
}

/// Dynamic-import recovery names an API resolved through `GetProcAddress`.
///
/// A function that calls `GetProcAddress(h, "WriteProcessMemory")` imports
/// that API without it appearing in the table; the recovery decompiles the
/// caller and lists the resolved name.
#[test]
fn dynamic_imports_name_a_resolved_api() {
    let p = resolver_image(
        &[(0x1040, lookup_at_1040())],
        &[(0x2000, b"WriteProcessMemory\0".as_slice())],
        0x2800,
    );
    let a = Analysis::compute(&p);
    let o = Overlay::default();
    let text = borer_engine::analysis::render::dynamic_imports_tsv(&p, &a, &o);
    assert!(
        text.contains("WriteProcessMemory"),
        "the resolved API is not recovered: {text}"
    );
}

/// A resolver called through a `jmp [slot]` thunk names what it resolves,
/// as one called through the slot does, and the thunk is no caller.
#[test]
fn dynamic_imports_name_a_resolver_called_through_a_thunk() {
    let through = vec![
        0x31u8, 0xc9, // ASM: xor ecx, ecx
        0x48, 0x8d, 0x15, 0xb7, 0x0f, 0x00, 0x00, // ASM: lea rdx, [rip+0xfb7] (0x2020)
        0xe8, 0x12, 0x00, 0x00, 0x00, // ASM: call 0x1080
        0xc3, // ASM: ret
    ];
    let thunk = vec![0xffu8, 0x25, 0x7a, 0x17, 0x00, 0x00]; // ASM: jmp [rip+0x177a] (0x2800)
    let p = resolver_image(
        &[
            (0x1040, lookup_at_1040()),
            (0x1060, through),
            (0x1080, thunk),
        ],
        &[
            (0x2000, b"WriteProcessMemory\0".as_slice()),
            (0x2020, b"VirtualAllocEx\0".as_slice()),
        ],
        0x2800,
    );
    let a = Analysis::compute(&p);
    let o = Overlay::default();
    assert_eq!(
        borer_engine::analysis::render::dynamic_imports_tsv(&p, &a, &o),
        "# 2 functions resolved at runtime, 0 libraries loaded, from 2 callers\n\
         # resolved functions:\n  VirtualAllocEx\n  WriteProcessMemory\n"
    );
}

/// A name the overlay gives the string a resolver is passed still reads as
/// that string: the reader takes the argument's value, not its text.
#[test]
fn a_named_resolver_argument_still_names_its_api() {
    let p = resolver_image(
        &[(0x1040, lookup_at_1040())],
        &[(0x2000, b"WriteProcessMemory\0".as_slice())],
        0x2800,
    );
    let a = Analysis::compute(&p);
    let mut o = Overlay::default();
    o.names.insert(0x2000, "api_name".to_owned());
    assert_eq!(
        borer_engine::analysis::render::dynamic_imports_tsv(&p, &a, &o),
        "# 1 function resolved at runtime, 0 libraries loaded, from 1 caller\n\
         # resolved functions:\n  WriteProcessMemory\n"
    );
}

/// An encrypted name the overlay names lists no function: its bytes end
/// in no terminator within a name's reach, so the lookup is counted as one
/// the decompiler cannot read.
#[test]
fn an_encrypted_name_is_no_function() {
    let p = resolver_image(
        &[(0x1040, lookup_at_1040())],
        &[(0x2000, [0x4bu8, 0x7a, 0x91, 0x00].as_slice())],
        0x2800,
    );
    let a = Analysis::compute(&p);
    let mut o = Overlay::default();
    o.names.insert(0x2000, "enc".to_owned());
    assert_eq!(
        borer_engine::analysis::render::dynamic_imports_tsv(&p, &a, &o),
        "# 0 functions resolved at runtime, 0 libraries loaded, from 1 caller\n"
    );
    let triage = borer_engine::analysis::render::triage_tsv(&p, &a, &o);
    assert!(
        triage.contains("\n# blind spot: 1 of 1 function lookup (GetProcAddress) passes a name"),
        "{triage}"
    );
}

/// `LdrGetProcedureAddress` reads its name from the `ANSI_STRING` it is
/// passed, and its unreadable lookups are named after it, not after
/// `GetProcAddress`.
///
/// One caller passes a static `ANSI_STRING` for `WriteProcessMemory`, the
/// other one whose length is no name's.
#[test]
fn a_counted_name_is_read_from_its_buffer() {
    let unreadable = vec![
        0x31u8, 0xc9, // ASM: xor ecx, ecx
        0x48, 0x8d, 0x15, 0xd7, 0x0f, 0x00, 0x00, // ASM: lea rdx, [rip+0xfd7] (0x2040)
        0xff, 0x15, 0x91, 0x17, 0x00, 0x00, // ASM: call [rip+0x1791] (0x2800)
        0xc3, // ASM: ret
    ];
    let mut counted = vec![18u8, 0, 19, 0, 0, 0, 0, 0];
    counted.extend(0x2020u64.to_le_bytes());
    let p = ldr_lookup_image(
        &[(0x1040, lookup_at_1040()), (0x1060, unreadable)],
        &[
            (0x2000, counted.as_slice()),
            (0x2020, b"WriteProcessMemory\0".as_slice()),
        ],
    );
    let (imports, triage) = imports_and_triage(&p);
    assert_eq!(
        imports,
        "# 1 function resolved at runtime, 0 libraries loaded, from 2 callers\n\
         # resolved functions:\n  WriteProcessMemory\n"
    );
    assert!(
        triage.contains(
            "\n# blind spot: 1 of 2 function lookups (LdrGetProcedureAddress) passes a name"
        ),
        "{triage}"
    );
    assert!(!triage.contains("(GetProcAddress)"), "{triage}");
}

/// A slot two resolvers share, as import descriptors sharing a table give,
/// is read as each: the name is found though the resolver named first
/// takes a counted string.
#[test]
fn a_slot_shared_by_two_resolvers_is_read_as_each() {
    let mut p = resolver_image(
        &[(0x1040, lookup_at_1040())],
        &[(0x2000, b"WriteProcessMemory\0".as_slice())],
        0x2800,
    );
    p.symbols = [
        "ntdll.dll!LdrGetProcedureAddress",
        "KERNEL32.dll!GetProcAddress",
    ]
    .map(|name| Symbol {
        name: name.to_owned(),
        addr: 0x2800,
        kind: SymbolKind::Import,
    })
    .to_vec();
    let a = Analysis::compute(&p);
    assert_eq!(
        borer_engine::analysis::render::dynamic_imports_tsv(&p, &a, &Overlay::default()),
        "# 1 function resolved at runtime, 0 libraries loaded, from 1 caller\n\
         # resolved functions:\n  WriteProcessMemory\n"
    );
}

/// A library load reads its name from its first argument.
///
/// `LoadLibraryExW` takes the library's name first and its flags last: a
/// call passing a wide name kept in a code section, which the text prints
/// as its address, and the flags `0x800` reads the name, not the flags.
#[test]
fn a_library_load_reads_its_first_argument() {
    let code = vec![
        0x48u8, 0x8d, 0x0d, 0x39, 0x00, 0x00, 0x00, // ASM: lea rcx, [rip+0x39] (0x1080)
        0x31, 0xd2, // ASM: xor edx, edx
        0x41, 0xb8, 0x00, 0x08, 0x00, 0x00, // ASM: mov r8d, 0x800
        0xff, 0x15, 0xab, 0x17, 0x00, 0x00, // ASM: call [rip+0x17ab] (0x2800)
        0xc3, // ASM: ret
    ];
    let name: Vec<u8> = "kernel32.dll\0"
        .encode_utf16()
        .flat_map(u16::to_le_bytes)
        .collect();
    let mut p = resolver_image(&[(0x1040, code)], &[(0x1080, name.as_slice())], 0x2800);
    p.symbols = vec![Symbol {
        name: "KERNEL32.dll!LoadLibraryExW".to_owned(),
        addr: 0x2800,
        kind: SymbolKind::Import,
    }];
    let a = Analysis::compute(&p);
    assert_eq!(
        borer_engine::analysis::render::dynamic_imports_tsv(&p, &a, &Overlay::default()),
        "# 0 functions resolved at runtime, 1 library loaded, from 1 caller\n\
         # loaded libraries:\n  kernel32.dll\n"
    );
}

/// Returns the dynamic imports of one `ntdll.dll!LdrLoadDll` caller at
/// `0x1040` passing the `UNICODE_STRING` at `0x2000` as its third argument,
/// with `name` in UTF-16 at `0x2020`.
///
/// The structure's buffer pointer is `buffer_at` bytes wide and followed by
/// four `0xcc` bytes, so a pointer read wider than the machine's is no
/// address.
///
/// # Arguments
///
/// * `arch` - The machine the caller runs on.
/// * `code` - The caller's body.
/// * `buffer_at` - Where the structure keeps its buffer pointer: the
///   pointer size.
/// * `length` - The byte length the structure states.
/// * `buffer` - The buffer pointer it holds.
/// * `name` - The text at `0x2020`, its terminator included if any.
fn library_by_counted_name(
    arch: Arch,
    code: Vec<u8>,
    buffer_at: usize,
    length: u16,
    buffer: u64,
    name: &str,
) -> String {
    let mut counted = vec![0u8; buffer_at];
    counted[..2].copy_from_slice(&length.to_le_bytes());
    counted[2..4].copy_from_slice(&22u16.to_le_bytes());
    counted.extend(&buffer.to_le_bytes()[..buffer_at]);
    counted.extend([0xcc; 4]);
    let name: Vec<u8> = name.encode_utf16().flat_map(u16::to_le_bytes).collect();
    let mut p = resolver_image_on(
        arch,
        &[(0x1040, code)],
        &[(0x2000, counted.as_slice()), (0x2020, name.as_slice())],
        0x2800,
    );
    p.symbols = vec![Symbol {
        name: "ntdll.dll!LdrLoadDll".to_owned(),
        addr: 0x2800,
        kind: SymbolKind::Import,
    }];
    let a = Analysis::compute(&p);
    borer_engine::analysis::render::dynamic_imports_tsv(&p, &a, &Overlay::default())
}

/// The name [`library_by_counted_name`] places to be read.
const USER32: &str = "user32.dll\0";

/// What [`library_by_counted_name`] answers when [`USER32`] is read.
const USER32_LOADED: &str = "# 0 functions resolved at runtime, 1 library loaded, from 1 caller\n\
                             # loaded libraries:\n  user32.dll\n";

/// Returns an x64 caller at `0x1040` of `LdrLoadDll(0, 0, &0x2000, 0)`
/// through the slot at `0x2800`.
fn load_dll_x64() -> Vec<u8> {
    let mut code = vec![0x31u8, 0xc9, 0x31, 0xd2, 0x4c, 0x8d, 0x05]; // ASM: xor ecx, ecx; xor edx, edx; lea r8, [rip+disp]
    code.extend(lo32(from_usize(0x2000 - (0x1040 + 11))).to_le_bytes());
    code.extend([0x45, 0x31, 0xc9, 0xff, 0x15]); // ASM: xor r9d, r9d; call [rip+disp]
    code.extend(lo32(from_usize(0x2800 - (0x1040 + 20))).to_le_bytes());
    code.push(0xc3); // ASM: ret
    code
}

/// `LdrLoadDll` reads the library's name from the `UNICODE_STRING` it is
/// passed third, its buffer pointer eight bytes in on x64.
#[test]
fn a_counted_library_name_is_read_on_x64() {
    assert_eq!(
        library_by_counted_name(Arch::X86_64, load_dll_x64(), 8, 20, 0x2020, USER32),
        USER32_LOADED
    );
}

/// A `UNICODE_STRING` whose length is odd or zero, or whose buffer lies in
/// no section, names no library.
#[test]
fn a_counted_name_out_of_shape_names_no_library() {
    for (length, buffer) in [(21, 0x2020), (0, 0x2020), (20, 0x9000)] {
        assert_eq!(
            library_by_counted_name(Arch::X86_64, load_dll_x64(), 8, length, buffer, USER32),
            "# 0 functions resolved at runtime, 0 libraries loaded, from 1 caller\n",
            "length {length}, buffer {buffer:#x}"
        );
    }
}

/// A `UNICODE_STRING` stating 257 characters names no library, though its
/// buffer holds 257 printable ones with no terminator; stating 256 of
/// them, it names one.
#[test]
fn a_counted_name_past_256_characters_names_no_library() {
    let long = "a".repeat(257);
    let read =
        |length| library_by_counted_name(Arch::X86_64, load_dll_x64(), 8, length, 0x2020, &long);
    assert_eq!(
        read(0x202),
        "# 0 functions resolved at runtime, 0 libraries loaded, from 1 caller\n"
    );
    assert_eq!(
        read(0x200),
        format!(
            "# 0 functions resolved at runtime, 1 library loaded, from 1 caller\n\
             # loaded libraries:\n  {}\n",
            "a".repeat(256)
        )
    );
}

/// `LdrGetProcedureAddress` passed a null name and the ordinal 5 looks the
/// function up by ordinal: no name goes unread.
#[test]
fn an_ordinal_lookup_by_ldr_get_procedure_address_is_read() {
    let mut code = vec![0x31u8, 0xc9, 0x31, 0xd2]; // ASM: xor ecx, ecx; xor edx, edx
    code.extend([0x41, 0xb8, 0x05, 0x00, 0x00, 0x00]); // ASM: mov r8d, 5
    code.extend([0x45, 0x31, 0xc9, 0xff, 0x15]); // ASM: xor r9d, r9d; call [rip+disp]
    code.extend(lo32(from_usize(0x2800 - (0x1040 + 19))).to_le_bytes());
    code.push(0xc3); // ASM: ret
    let (imports, triage) = imports_and_triage(&ldr_lookup_image(&[(0x1040, code)], &[]));
    assert_eq!(
        imports,
        "# 0 functions resolved at runtime, 0 libraries loaded, from 1 caller\n"
    );
    assert!(!triage.contains("function lookup"), "{triage}");
}

/// Returns [`resolver_image`] with `ntdll.dll!LdrGetProcedureAddress`
/// imported at the slot `0x2800`.
///
/// # Arguments
///
/// * `functions` - Each function's entry and body.
/// * `data` - Bytes placed in `.rdata`, each at its address.
fn ldr_lookup_image(functions: &[(usize, Vec<u8>)], data: &[(usize, &[u8])]) -> Program {
    let mut p = resolver_image(functions, data, 0x2800);
    p.symbols = vec![Symbol {
        name: "ntdll.dll!LdrGetProcedureAddress".to_owned(),
        addr: 0x2800,
        kind: SymbolKind::Import,
    }];
    p
}

/// Returns the dynamic imports answer and the triage of `p` under an empty
/// overlay.
fn imports_and_triage(p: &Program) -> (String, String) {
    let a = Analysis::compute(p);
    let o = Overlay::default();
    (
        borer_engine::analysis::render::dynamic_imports_tsv(p, &a, &o),
        borer_engine::analysis::render::triage_tsv(p, &a, &o),
    )
}

/// On 32-bit x86 the `UNICODE_STRING`'s buffer pointer is four bytes in.
#[test]
fn a_counted_library_name_is_read_on_x86() {
    let code = vec![
        0x6a, 0x00, // ASM: push 0
        0x68, 0x00, 0x20, 0x00, 0x00, // ASM: push 0x2000
        0x6a, 0x00, // ASM: push 0
        0x6a, 0x00, // ASM: push 0
        0xff, 0x15, 0x00, 0x28, 0x00, 0x00, // ASM: call [0x2800]
        0xc3, // ASM: ret
    ];
    assert_eq!(
        library_by_counted_name(Arch::X86, code, 4, 20, 0x2020, USER32),
        USER32_LOADED
    );
}

/// A call at a slot `GetProcAddress` shares with `LoadLibraryA` that reads
/// no name is no function lookup, since it may be the load, but is counted
/// as one call whose name goes unread.
#[test]
fn an_unread_load_at_a_shared_slot_is_no_function_lookup() {
    let triage = unread_at_shared_slot(
        call_slot(0x1040, 0x2800),
        ["KERNEL32.dll!LoadLibraryA", "KERNEL32.dll!GetProcAddress"],
    );
    assert!(
        triage.contains(
            "\n# blind spot: 1 resolver call at a slot a library load shares with a lookup passes \
             no name the decompiler reads"
        ),
        "{triage}"
    );
}

/// Two calls at a slot a library load shares with a lookup that read no
/// name are counted together, the blind spot's verbs agreeing with two.
#[test]
fn two_unread_calls_at_a_shared_slot_agree_in_number() {
    let code = vec![
        0xff, 0x15, 0xba, 0x17, 0x00, 0x00, // ASM: call [rip+0x17ba] (0x2800)
        0xff, 0x15, 0xb4, 0x17, 0x00, 0x00, // ASM: call [rip+0x17b4] (0x2800)
        0xc3, // ASM: ret
    ];
    let triage = unread_at_shared_slot(
        code,
        ["KERNEL32.dll!LoadLibraryA", "KERNEL32.dll!GetProcAddress"],
    );
    assert!(
        triage.contains(
            "\n# blind spot: 2 resolver calls at a slot a library load shares with a lookup pass \
             no name the decompiler reads, only a computed, hashed or decrypted one, or an \
             ordinal a load's flags can mimic: what they resolve stays unseen\n"
        ),
        "{triage}"
    );
}

/// An ordinal lookup at a slot a load shares is not told as a computed
/// name: the blind spot says an ordinal there may be a load's flags.
///
/// `GetProcAddress(h, 5)` at a slot it shares with `LoadLibraryA`.
#[test]
fn an_ordinal_at_a_shared_slot_is_told_as_one() {
    let code = vec![
        0xba, 0x05, 0x00, 0x00, 0x00, // ASM: mov edx, 5
        0xff, 0x15, 0xb5, 0x17, 0x00, 0x00, // ASM: call [rip+0x17b5] (0x2800)
        0xc3, // ASM: ret
    ];
    let triage = unread_at_shared_slot(
        code,
        ["KERNEL32.dll!LoadLibraryA", "KERNEL32.dll!GetProcAddress"],
    );
    assert!(
        triage.contains("or an ordinal a load's flags can mimic: what it resolves stays unseen\n"),
        "{triage}"
    );
}

/// A load with flags at a slot it shares with an ordinal lookup is no
/// ordinal lookup, but one call whose name goes unread.
///
/// `LoadLibraryExW(name, NULL, flags)` reads, as `LdrGetProcedureAddress`,
/// as a null name beside a nonzero ordinal, and it may be the load.
#[test]
fn a_load_with_flags_at_a_shared_slot_is_no_ordinal_lookup() {
    let code = vec![
        0x31, 0xd2, // ASM: xor edx, edx
        0x41, 0xb8, 0x00, 0x08, 0x00, 0x00, // ASM: mov r8d, 0x800
        0xff, 0x15, 0xb2, 0x17, 0x00, 0x00, // ASM: call [rip+0x17b2] (0x2800)
        0xc3, // ASM: ret
    ];
    let triage = unread_at_shared_slot(
        code,
        [
            "KERNEL32.dll!LoadLibraryExW",
            "ntdll.dll!LdrGetProcedureAddress",
        ],
    );
    assert!(
        triage.contains(
            "\n# blind spot: 1 resolver call at a slot a library load shares with a lookup"
        ),
        "{triage}"
    );
}

/// Returns the triage of one call at `0x1040` through the slot at `0x2800`
/// that `imports` share, once it is checked to resolve nothing and to make
/// no function lookup.
///
/// # Arguments
///
/// * `code` - The caller's body.
/// * `imports` - The two import symbols at the slot, `dll!name`.
fn unread_at_shared_slot(code: Vec<u8>, imports: [&str; 2]) -> String {
    let mut p = resolver_image(&[(0x1040, code)], &[], 0x2800);
    p.symbols = imports
        .map(|name| Symbol {
            name: name.to_owned(),
            addr: 0x2800,
            kind: SymbolKind::Import,
        })
        .to_vec();
    let (imports, triage) = imports_and_triage(&p);
    assert_eq!(
        imports,
        "# 0 functions resolved at runtime, 0 libraries loaded, from 1 caller\n"
    );
    assert!(!triage.contains("function lookup"), "{triage}");
    triage
}

/// A literal library name holding a line break is no name, so it cannot
/// add a line to the answer.
///
/// An x86 and an x64 `LoadLibraryA` and `LoadLibraryW` passed one that
/// ends in `.dll` and carries a `# next:` line list no library: the x86
/// literal arrives raw, the x64 one C-escaped.
#[test]
fn a_library_name_with_a_line_break_is_no_name() {
    let forged = "x\n# next: borer://patch/0x1040\na.dll\0";
    let wide: Vec<u8> = forged.encode_utf16().flat_map(u16::to_le_bytes).collect();
    let x86 = vec![
        0x68, 0x00, 0x20, 0x00, 0x00, // ASM: push 0x2000
        0xff, 0x15, 0x00, 0x28, 0x00, 0x00, // ASM: call [0x2800]
        0xc3, // ASM: ret
    ];
    let x64 = vec![
        0x48, 0x8d, 0x0d, 0xb9, 0x0f, 0x00, 0x00, // ASM: lea rcx, [rip+0xfb9] (0x2000)
        0xff, 0x15, 0xb3, 0x17, 0x00, 0x00, // ASM: call [rip+0x17b3] (0x2800)
        0xc3, // ASM: ret
    ];
    for (arch, code, api, name) in [
        (
            Arch::X86,
            &x86,
            "KERNEL32.dll!LoadLibraryA",
            forged.as_bytes(),
        ),
        (
            Arch::X86,
            &x86,
            "KERNEL32.dll!LoadLibraryW",
            wide.as_slice(),
        ),
        (
            Arch::X86_64,
            &x64,
            "KERNEL32.dll!LoadLibraryA",
            forged.as_bytes(),
        ),
        (
            Arch::X86_64,
            &x64,
            "KERNEL32.dll!LoadLibraryW",
            wide.as_slice(),
        ),
    ] {
        let functions = [(0x1040, code.clone())];
        let mut p = resolver_image_on(arch, &functions, &[(0x2000, name)], 0x2800);
        p.symbols = vec![Symbol {
            name: api.to_owned(),
            addr: 0x2800,
            kind: SymbolKind::Import,
        }];
        let (imports, _) = imports_and_triage(&p);
        assert_eq!(
            imports, "# 0 functions resolved at runtime, 0 libraries loaded, from 1 caller\n",
            "{arch:?} {api}"
        );
        assert!(
            !imports.lines().any(|l| l.starts_with("# next:")),
            "{arch:?} {api}"
        );
    }
}

/// The name a capped caller passes ([`named_call`]), readable were it read.
const CAPPED_NAME: &[u8] = b"VirtualAllocEx\0";

/// Returns the triage's dynamic-imports line of [`resolver_image`] with
/// [`CAPPED_NAME`] at the start of the slot's page.
///
/// # Arguments
///
/// * `functions` - Each function's entry and body.
/// * `slot` - The import slot, page-aligned plus `0x800`.
fn resolver_line(functions: &[(usize, Vec<u8>)], slot: usize) -> String {
    let p = resolver_image(functions, &[(slot - 0x800, CAPPED_NAME)], slot);
    let a = Analysis::compute(&p);
    let triage = borer_engine::analysis::render::triage_tsv(&p, &a, &Overlay::default());
    triage
        .lines()
        .find(|l| l.starts_with("# dynamic imports:"))
        .unwrap_or_default()
        .to_owned()
}

/// Returns `call [rip+disp]` reaching `slot` from `at`, then `ret`.
///
/// # Arguments
///
/// * `at` - Where the call is placed, below `slot`.
/// * `slot` - The slot it calls through.
fn call_slot(at: usize, slot: usize) -> Vec<u8> {
    let disp = lo32(from_usize(slot - (at + 6)));
    let mut code = vec![0xff, 0x15]; // ASM: call [rip+disp]
    code.extend(disp.to_le_bytes());
    code.push(0xc3); // ASM: ret
    code
}

/// Returns `lea rdx, [CAPPED_NAME]` and a call through `slot` from `at`,
/// the name at the start of the slot's page.
///
/// # Arguments
///
/// * `at` - Where the code is placed, below `slot`.
/// * `slot` - The slot it calls through.
fn named_call(at: usize, slot: usize) -> Vec<u8> {
    let disp = lo32(from_usize(slot - 0x800 - (at + 7)));
    let mut code = vec![0x48, 0x8d, 0x15]; // ASM: lea rdx, [rip+disp]
    code.extend(disp.to_le_bytes());
    code.extend(call_slot(at + 7, slot));
    code
}

/// Past the first 256 resolver callers the rest go unread, and
/// the triage's line says how many: the last caller's readable name is not
/// listed.
#[test]
fn resolver_callers_past_the_cap_are_counted_unread() {
    let mut callers: Vec<(usize, Vec<u8>)> = (0..256)
        .map(|i| 0x1000 + i * 0x10)
        .map(|at| (at, call_slot(at, 0x3800)))
        .collect();
    callers.push((0x2000, named_call(0x2000, 0x3800)));
    assert_eq!(
        resolver_line(&callers, 0x3800),
        "# dynamic imports: 0 functions resolved at runtime, 0 libraries loaded, from 257 callers; \
         256 of 257 callers read (1 caller past the first 256)"
    );
}

/// Returns a straight-line resolver caller at `at`: `count` times `inc eax`,
/// then a call through `slot` passing [`CAPPED_NAME`] ([`named_call`]).
///
/// # Arguments
///
/// * `at` - Where the caller is placed, below `slot`.
/// * `count` - How many `inc eax` it runs first.
/// * `slot` - The slot it calls through.
fn long_caller(at: usize, count: usize, slot: usize) -> (usize, Vec<u8>) {
    let mut body = [0xffu8, 0xc0].repeat(count); // ASM: inc eax
    body.extend(named_call(at + body.len(), slot));
    (at, body)
}

/// The slot [`over_budget_caller`] calls through.
const LONG_SLOT: usize = 0x1_2800;

/// Returns one straight-line resolver caller at `0x1000` of 32,771
/// instructions, calling through [`LONG_SLOT`].
fn over_budget_caller() -> Vec<(usize, Vec<u8>)> {
    vec![long_caller(0x1000, 32_768, LONG_SLOT)]
}

/// A straight-line resolver caller of more than 32,768 instructions goes
/// unread, and the triage's line says so: its readable name is not listed.
#[test]
fn a_resolver_caller_over_the_instruction_budget_is_counted_unread() {
    assert_eq!(
        resolver_line(&over_budget_caller(), LONG_SLOT),
        "# dynamic imports: 0 functions resolved at runtime, 0 libraries loaded, from 1 caller; 0 \
         of 1 caller read (1 caller over 32768 instructions or 4096 blocks)"
    );
}

/// A branchy resolver caller of more than 4096 blocks goes unread though it
/// holds few instructions: none of the triage's reads decompiles it, and
/// its readable name is not listed.
#[test]
fn a_resolver_caller_over_the_block_budget_is_counted_unread() {
    let mut body = [0x85u8, 0xc0, 0x74, 0x02, 0xff, 0xc1, 0xff, 0xc0].repeat(2049); // ASM: test eax, eax; je +2; inc ecx; inc eax
    body.extend(named_call(0x1000 + body.len(), LONG_SLOT));
    let p = resolver_image(
        &[(0x1000, body)],
        &[(LONG_SLOT - 0x800, CAPPED_NAME)],
        LONG_SLOT,
    );
    let a = Analysis::compute(&p);
    let o = Overlay::default();
    let triage = borer_engine::analysis::render::triage_tsv(&p, &a, &o);
    assert!(
        triage.contains(
            "\n# dynamic imports: 0 functions resolved at runtime, 0 libraries loaded, from 1 \
             caller; 0 of 1 caller read (1 caller over 32768 instructions or 4096 blocks)\n"
        ),
        "{triage}"
    );
    assert_eq!(a.derived.held("plain_text"), 0);
}

/// Callers that hold more than 262,144 instructions together are read up
/// to that total, and the triage's line counts the rest; the name the read
/// ones pass is listed.
#[test]
fn resolver_callers_past_the_total_budget_are_counted_unread() {
    let callers: Vec<(usize, Vec<u8>)> = (0..9)
        .map(|i| long_caller(0x1000 + i * 0x1_0000, 30_000, 0xa_0800))
        .collect();
    assert_eq!(
        resolver_line(&callers, 0xa_0800),
        "# dynamic imports: 1 function resolved at runtime, 0 libraries loaded, from 9 callers; 8 \
         of 9 callers read (1 caller past 262144 instructions or 131072 blocks in all)"
    );
}

/// The triage reads its dynamic-imports count and its blind spots from one
/// memoized read.
///
/// A caller over the instruction budget is decompiled by neither, and a blind spot
/// says it went unread; the dynamic imports then answer from the same read.
#[test]
fn the_triage_reads_the_resolver_callers_once() {
    let p = resolver_image(&over_budget_caller(), &[], LONG_SLOT);
    let a = Analysis::compute(&p);
    let o = Overlay::default();
    let triage = borer_engine::analysis::render::triage_tsv(&p, &a, &o);
    assert!(
        triage.contains("\n# blind spot: resolvers: 0 of 1 caller read (1 caller over 32768 instructions or 4096 blocks), so the imports"),
        "{triage}"
    );
    assert_eq!(a.derived.held("plain_text"), 0);
    let imports = borer_engine::analysis::render::dynamic_imports_tsv(&p, &a, &o);
    assert!(
        imports.contains("1 caller over 32768 instructions or 4096 blocks"),
        "{imports}"
    );
    assert_eq!(a.derived.held("dynamic_imports"), 1);
}

/// The slot `scanf` is imported at in [`input_image`], in the page of
/// [`LONG_SLOT`].
const INPUT_SLOT: usize = 0x1_2808;

/// Returns [`over_budget_caller`]'s image with a call to `scanf` added at
/// the caller's end, and `small` beside it.
///
/// # Arguments
///
/// * `small` - More functions, each an entry past `0x1_1100` and a body.
fn input_image(small: Vec<(usize, Vec<u8>)>) -> Program {
    let mut functions = over_budget_caller();
    for (at, body) in &mut functions {
        body.pop();
        body.extend(call_slot(*at + body.len(), INPUT_SLOT));
    }
    functions.extend(small);
    let mut p = resolver_image(&functions, &[(0x1_2100, b"%d\0")], LONG_SLOT);
    p.symbols.push(Symbol {
        name: "ucrtbase.dll!scanf".to_owned(),
        addr: from_usize(INPUT_SLOT),
        kind: SymbolKind::Import,
    });
    p
}

/// A caller of an input API over the instruction budget is decompiled by
/// none of the triage's reads, and the checks line and listing say it went
/// unread.
#[test]
fn an_input_reader_over_the_budget_is_counted_unread() {
    let p = input_image(Vec::new());
    let a = Analysis::compute(&p);
    let o = Overlay::default();
    let triage = borer_engine::analysis::render::triage_tsv(&p, &a, &o);
    let said = "0 functions judge a key, serial or license; input APIs: 0 of 1 caller read (1 \
                caller over 32768 instructions or 4096 blocks)\n";
    assert!(triage.contains(&format!("\n# checks: {said}")), "{triage}");
    assert_eq!(a.derived.held("plain_text"), 0);
    let checks = borer_engine::analysis::render::license_checks_tsv(&p, &a, &o);
    assert!(checks.starts_with(&format!("# {said}")), "{checks}");
}

/// Returns the fixture's `KC` at `at`, which compares a byte it read
/// against what `scanf` returned, reaching `scanf` by `call`.
///
/// # Arguments
///
/// * `at` - Where the function is placed, below `0x1_2100`.
/// * `call` - The call instruction, placed 14 bytes in.
fn input_reader(at: usize, call: &[u8]) -> (usize, Vec<u8>) {
    let format = lo32(from_usize(0x1_2100 - (at + 11)));
    let mut code = vec![
        0x53, // ASM: push rbx
        0x48, 0x8b, 0xd9, // ASM: mov rbx, rcx
        0x48, 0x8d, 0x0d, // ASM: lea rcx, [rip+format]
    ];
    code.extend(format.to_le_bytes());
    code.extend([0x48, 0x8b, 0xd3]); // ASM: mov rdx, rbx
    code.extend(call);
    code.extend([
        0x0f, 0xb6, 0x0b, // ASM: movzx ecx, byte [rbx]
        0x3b, 0xc8, // ASM: cmp ecx, eax
        0x0f, 0x94, 0xc0, // ASM: sete al
        0x0f, 0xb6, 0xc0, // ASM: movzx eax, al
        0x5b, // ASM: pop rbx
        0xc3, // ASM: ret
    ]);
    (at, code)
}

/// An ordinary input reader past one over the budget is still read and
/// reported.
#[test]
fn a_small_input_reader_beside_one_over_the_budget_is_reported() {
    let call = [0xff, 0x15, 0xf4, 0x16, 0x00, 0x00]; // ASM: call [rip+0x16f4] (0x12808)
    let p = input_image(vec![input_reader(0x1_1100, &call)]);
    let a = Analysis::compute(&p);
    let text = borer_engine::analysis::render::license_checks_tsv(&p, &a, &Overlay::default());
    assert!(
        text.starts_with(
            "# 0 functions judge a key, serial or license; 1 more test what they read; input \
             APIs: 1 of 2 callers read (1 caller over 32768 instructions or 4096 blocks)\n"
        ),
        "{text}"
    );
    assert!(
        text.contains(
            "# 1 read input and test what they compute against it: sub_11100 (a value it parsed)"
        ),
        "{text}"
    );
}

/// The functions calling an input API through its unnamed import thunk are
/// its callers, and the thunk is none.
///
/// Beside the over-budget caller of the slot, two readers call the thunk:
/// three callers, two of them read. Counting the thunk and missing its
/// callers would say one of two.
#[test]
fn the_callers_of_an_input_thunk_are_counted_and_the_thunk_is_not() {
    let thunk = vec![0xff, 0x25, 0x02, 0x15, 0x00, 0x00]; // ASM: jmp [rip+0x1502] (0x12808)
    let first = [0xe8, 0xed, 0x01, 0x00, 0x00]; // ASM: call 0x11300
    let second = [0xe8, 0xed, 0x00, 0x00, 0x00]; // ASM: call 0x11300
    let p = input_image(vec![
        input_reader(0x1_1100, &first),
        input_reader(0x1_1200, &second),
        (0x1_1300, thunk),
    ]);
    let a = Analysis::compute(&p);
    let text = borer_engine::analysis::render::license_checks_tsv(&p, &a, &Overlay::default());
    assert!(
        text.starts_with(
            "# 0 functions judge a key, serial or license; 2 more test what they read; input \
             APIs: 2 of 3 callers read (1 caller over 32768 instructions or 4096 blocks)\n"
        ),
        "{text}"
    );
}

/// A flattened function's cases are counted in the program's own
/// instruction set.
///
/// Each dispatcher has seven cases, all coming back to it. A 32-bit x86
/// case is `inc eax; dec eax; inc ecx; jmp head`: read as x86-64 its three
/// one-byte instructions are prefixes of the jump, and it counted one. An
/// A32 case is `add r1, r1, #1; mov r0, r0; b head`.
#[test]
fn a_flattened_case_is_counted_in_the_programs_instruction_set() {
    use borer_engine::analysis::{Analysis, Overlay, render::flattening_tsv};
    use borer_engine::program::Arch;
    const TEXT: u32 = 0x40_1000;
    let mut x86 = vec![
        0x8b, 0x4c, 0x24, 0x04, // ASM: mov ecx, [esp + 4]
        0x83, 0xf9, 0x06, // ASM: cmp ecx, 6
        0x77, 0x07, // ASM: ja 0x401010
        0xff, 0x24, 0x8d, 0x00, 0x20, 0x40, 0x00, // ASM: jmp [ecx*4 + 0x402000]
        0xc3, // ASM: ret
    ];
    let mut table = Vec::new();
    for k in 0..7u8 {
        x86.resize(0x18 + 8 * usize::from(k), 0xcc);
        table.extend_from_slice(&(TEXT + 0x18 + 8 * u32::from(k)).to_le_bytes());
        // ASM: inc eax; dec eax; inc ecx; jmp 0x401004
        x86.extend_from_slice(&[0x40, 0x48, 0x41, 0xeb, 0xe7 - 8 * k]);
    }
    let mut arm = vec![
        0xe351_0006, // ASM: cmp r1, #6
        0x979f_f101, // ASM: ldrls pc, [pc, r1, lsl #2]
        0xe12f_ff1e, // ASM: bx lr
    ];
    arm.extend((0..7).map(|k| TEXT + 0x28 + 12 * k));
    for k in 0..7 {
        arm.push(0xe281_1001); // ASM: add r1, r1, #1
        arm.push(0xe1a0_0000); // ASM: mov r0, r0
        arm.push(0xeaff_fff2 - 3 * k); // ASM: b 0x401000
    }
    let arm: Vec<u8> = arm.iter().flat_map(|w| w.to_le_bytes()).collect();
    for (arch, code, data, count) in [
        (Arch::X86, &x86, &table, "4"),
        (Arch::Arm, &arm, &Vec::new(), "3"),
    ] {
        let p = raw::image(arch, code, data);
        let a = Analysis::compute(&p);
        let out = flattening_tsv(&p, &a, &Overlay::default(), "0x401000").expect("a dispatcher");
        let counts: Vec<&str> = out
            .lines()
            .filter(|l| !l.starts_with('#'))
            .filter_map(|l| l.split_whitespace().nth(2))
            .collect();
        assert_eq!(counts, [count; 7], "{arch:?}: {out}");
    }
}
