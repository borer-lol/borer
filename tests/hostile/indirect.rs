//! A census of unresolved calls over many functions and classes keeps
//! each site's candidates to its cap and counts the rest.
//!
//! Many sites sharing a function, a slot's stores or a trampoline take
//! bounded time, and many through import slots take a time that does not
//! grow with the file's other symbols.

use std::sync::Arc;
use std::time::Duration;

use borer_engine::analysis::decompile::export::{Library, export};
use borer_engine::analysis::decompile::{answer_header, decompile};
use borer_engine::analysis::render::{
    CANDIDATES_MAX, Census, Form, INCOMPLETE_NOTE, UNREAD_TABLE_NOTE, census, certify_tsv,
    cfg_mermaid, disasm_function, function_detail, function_summary,
};
use borer_engine::analysis::vtables::ClassInfo;
use borer_engine::analysis::{Analysis, Overlay};
use borer_engine::headers::ExceptionHandler;
use borer_engine::program::{Arch, Program, Section, Symbol, SymbolKind};
use borer_engine::unwind::funclets;

use super::{assert_scales, measured, serial};

/// Functions the image's entry calls, each a lone `ret`.
const FUNCTIONS: usize = 100_000;

/// Classes, each holding one of the functions in slot 0.
const CLASSES: usize = 10_000;

/// Most bytes building the census may take beyond the analysis, per byte
/// of the file.
///
/// It holds what each function's branch sites land on, one function
/// at a time (the count of unresolved calls read it so before), and the
/// classes holding one slot, by name. A hundred thousand calls in one
/// function measured 16 bytes per file byte (2026-11-19).
const CENSUS_HEAP_PER_BYTE: usize = 20;

/// Ten thousand classes holding a function in slot 0 give a call through
/// slot 0 ten thousand candidates, of which it keeps [`CANDIDATES_MAX`]
/// and counts the rest, within [`CENSUS_HEAP_PER_BYTE`].
#[test]
fn a_slot_every_class_fills_keeps_its_candidates_to_the_cap() {
    let _held = serial();
    let stubs = 0x1000 + FUNCTIONS * 5 + 0x10;
    let mut code = Vec::with_capacity(stubs - 0x1000 + FUNCTIONS);
    for k in 0..FUNCTIONS {
        let next = 0x1000 + (k + 1) * 5;
        let rel = i32::try_from(stubs + k - next).expect("a near call");
        code.push(0xe8); // ASM: call stub_k
        code.extend(rel.to_le_bytes());
    }
    code.extend([0x48, 0x8b, 0x01]); // ASM: mov rax,[rcx]
    code.extend([0xff, 0x10]); // ASM: call [rax]
    code.push(0xc3); // ASM: ret
    code.resize(stubs - 0x1000, 0xcc);
    code.resize(stubs - 0x1000 + FUNCTIONS, 0xc3);
    let bytes = code.len();
    let len = u64::try_from(bytes).expect("fits");
    let text = Section::mapped(".text", 0x1000, 0, len, false, true);
    let p = Program::raw(code, Arch::X86_64, 0, Some(0x1000), vec![text]);
    let mut a = Analysis::compute(&p);
    let stub = |k: usize| u64::try_from(stubs + k * (FUNCTIONS / CLASSES)).expect("fits");
    for k in 0..CLASSES {
        a.classes.by_name.insert(
            format!("C{k:05}"),
            ClassInfo {
                name: format!("C{k:05}"),
                vtable: None,
                slots: vec![stub(k)],
                bases: borer_engine::analysis::vtables::Bases::default(),
                ctors: Vec::new(),
                creators: Vec::new(),
            },
        );
    }
    let (found, heap) = measured(|| census(&p, &a));
    let call = u64::try_from(0x1000 + FUNCTIONS * 5 + 3).expect("fits");
    let site = found
        .sites
        .iter()
        .find(|s| s.at == call)
        .expect("the call is listed");
    assert_eq!(site.form, Form::VtableSlot { slot: 0 });
    assert_eq!(site.candidates_total, CLASSES);
    assert_eq!(site.candidates.len(), CANDIDATES_MAX);
    assert!(
        found
            .sites
            .iter()
            .all(|s| s.candidates.len() <= CANDIDATES_MAX)
    );
    assert!(
        heap <= bytes * CENSUS_HEAP_PER_BYTE,
        "the census took {heap} bytes for {bytes} bytes of file"
    );
}

/// Longest a census of a hostile image may take, in seconds.
const CENSUS_SECS: u64 = 10;

/// Returns a census of an image and how long building it took.
///
/// # Arguments
///
/// * `p` - The image.
/// * `a` - Its analysis.
fn timed(p: &Program, a: &Analysis) -> (Arc<Census>, Duration) {
    #[expect(
        clippy::disallowed_methods,
        reason = "the test bounds the time a hostile image takes"
    )]
    let started = std::time::Instant::now();
    let found = census(p, a);
    (found, started.elapsed())
}

/// Returns an x86-64 image with `code` at 0x1000 and `data` zeroed,
/// writable bytes right after it, page aligned.
///
/// # Arguments
///
/// * `code` - The bytes of `.text`.
/// * `data` - How many bytes of `.data`.
fn image(mut code: Vec<u8>, data: usize) -> Program {
    let text = code.len().next_multiple_of(0x1000);
    code.resize(text + data, 0);
    let len = u64::try_from(text).expect("fits");
    let size = u64::try_from(data).expect("fits");
    let sections = vec![
        Section::mapped(".text", 0x1000, 0, len, false, true),
        Section::mapped(".data", 0x1000 + len, len, size, true, false),
    ];
    Program::raw(code, Arch::X86_64, 0, Some(0x1000), sections)
}

/// Returns the displacement from `next` to `to`, as a near call or a
/// rip-relative operand spells it.
///
/// # Arguments
///
/// * `next` - The address after the instruction.
/// * `to` - The address it names.
fn rel(next: usize, to: usize) -> [u8; 4] {
    let d = i64::try_from(to).expect("fits") - i64::try_from(next).expect("fits");
    i32::try_from(d).expect("a near address").to_le_bytes()
}

/// Calls through slots filled at run time, all in one function, are
/// each a row, read in time.
///
/// Each site's function has as many sites, and each slot's store sits in
/// one long block before them.
#[test]
fn many_calls_through_stored_slots_in_one_function_take_bounded_time() {
    const CALLS: usize = 40_000;
    let _held = serial();
    let data = 0x1000 + (CALLS * 13 + 1).next_multiple_of(0x1000);
    let mut code = Vec::with_capacity(CALLS * 13 + 1);
    for k in 0..CALLS {
        code.extend([0x48, 0x89, 0x05]); // ASM: mov [rip+slot_k],rax
        code.extend(rel(0x1000 + code.len() + 4, data + k * 8));
    }
    for k in 0..CALLS {
        code.extend([0xff, 0x15]); // ASM: call [rip+slot_k]
        code.extend(rel(0x1000 + code.len() + 4, data + k * 8));
    }
    code.push(0xc3); // ASM: ret
    let p = image(code, CALLS * 8);
    let a = Analysis::compute(&p);
    let (found, took) = timed(&p, &a);
    assert_eq!(found.sites.len(), CALLS);
    assert!(
        found
            .sites
            .iter()
            .all(|s| matches!(s.form, Form::Global { .. })),
        "{:?}",
        found.sites.first()
    );
    assert!(
        took < Duration::from_secs(CENSUS_SECS),
        "a census of {CALLS} calls took {took:?}"
    );
}

/// Calls into one long trampoline: every call is a row, read in time,
/// though the trampoline's block is tens of thousands of instructions.
#[test]
fn many_calls_into_one_long_trampoline_take_bounded_time() {
    const CALLS: usize = 20_000;
    const STEPS: usize = 70_000;
    let _held = serial();
    let tramp = (CALLS * 5 + 1).next_multiple_of(0x10);
    let mut code = Vec::with_capacity(tramp + STEPS * 3 + 2);
    for _ in 0..CALLS {
        code.push(0xe8); // ASM: call tramp
        code.extend(rel(0x1000 + code.len() + 4, 0x1000 + tramp));
    }
    code.push(0xc3); // ASM: ret
    code.resize(tramp, 0xcc);
    for _ in 0..STEPS {
        code.extend([0x83, 0xc1, 0x01]); // ASM: add ecx,1
    }
    code.extend([0xff, 0xe0]); // ASM: jmp rax
    let p = image(code, 0x10);
    let a = Analysis::compute(&p);
    let (found, took) = timed(&p, &a);
    assert_eq!(found.sites.len(), CALLS);
    assert!(
        took < Duration::from_secs(CENSUS_SECS),
        "a census of {CALLS} calls into a trampoline of {STEPS} steps took {took:?}"
    );
}

/// A direct call whose reference the per-target cap dropped is no row:
/// it names its target, it is only not listed.
#[test]
fn a_direct_call_past_the_reference_cap_is_no_row() {
    const CALLS: usize = 65_537;
    let _held = serial();
    let callee = (CALLS * 5 + 1).next_multiple_of(0x10);
    let mut code = Vec::with_capacity(callee + 1);
    for _ in 0..CALLS {
        code.push(0xe8); // ASM: call callee
        code.extend(rel(0x1000 + code.len() + 4, 0x1000 + callee));
    }
    code.push(0xc3); // ASM: ret
    code.resize(callee, 0xcc);
    code.push(0xc3); // ASM: ret
    let p = image(code, 0x10);
    let a = Analysis::compute(&p);
    let found = census(&p, &a);
    assert_eq!(found.sites, Vec::new());
}

/// Calls through one vtable slot that eight classes fill share one
/// candidate list.
///
/// Each call ends its own block, and the census stays within
/// [`CENSUS_HEAP_PER_BYTE`] however many sites call through the slot. The
/// bound covers this input's six-byte sites: each site costs the census a
/// fixed row and block entry beside the shared list, so the cost is linear
/// in sites, and two-byte sites (`call rax`) cost about three times as much
/// per file byte (about 44).
#[test]
fn many_calls_through_one_slot_share_its_candidates() {
    const CALLS: usize = 100_000;
    const HOLDERS: usize = 8;
    let _held = serial();
    let stubs = (HOLDERS * 5 + CALLS * 6 + 1).next_multiple_of(0x10);
    let mut code = Vec::with_capacity(stubs + HOLDERS);
    for k in 0..HOLDERS {
        code.push(0xe8); // ASM: call stub_k
        code.extend(rel(0x1000 + code.len() + 4, 0x1000 + stubs + k));
    }
    for _ in 0..CALLS {
        code.extend([0x48, 0x8b, 0x01]); // ASM: mov rax,[rcx]
        code.extend([0xff, 0x50, 0x08]); // ASM: call [rax+8]
    }
    code.push(0xc3); // ASM: ret
    code.resize(stubs, 0xcc);
    code.resize(stubs + HOLDERS, 0xc3);
    let bytes = code.len();
    let p = image(code, 0x10);
    let mut a = Analysis::compute(&p);
    for k in 0..HOLDERS {
        let stub = u64::try_from(0x1000 + stubs + k).expect("fits");
        a.classes.by_name.insert(
            format!("C{k}"),
            ClassInfo {
                name: format!("C{k}"),
                slots: vec![0, stub],
                ..ClassInfo::default()
            },
        );
    }
    let (found, heap) = measured(|| census(&p, &a));
    assert_eq!(found.sites.len(), CALLS);
    assert!(
        found
            .sites
            .iter()
            .all(|s| s.candidates_total == HOLDERS && s.candidates.len() == HOLDERS)
    );
    assert!(
        heap <= bytes * CENSUS_HEAP_PER_BYTE,
        "the census took {heap} bytes for {bytes} bytes of file"
    );
}

/// Returns `n` local symbols, each at an address of its own that no section
/// maps.
///
/// # Arguments
///
/// * `n` - How many.
fn locals(n: usize) -> Vec<Symbol> {
    (0..n)
        .map(|k| Symbol {
            name: format!("l{k}"),
            addr: 0x1000_0000 + 8 * u64::try_from(k).expect("fits"),
            kind: SymbolKind::Local,
        })
        .collect()
}

/// 32-bit functions shaped like handler thunks load in a time that does not
/// grow with the functions times the symbols.
///
/// Each loads a constant and jumps through a slot no import fills, so every
/// one asked for the import there and walked all the symbols.
#[test]
fn thunks_through_unknown_slots_take_no_longer_with_more_symbols() {
    const THUNKS: usize = 8_000;
    const SIZE: usize = 16;
    let _held = serial();
    let mut code = Vec::with_capacity(THUNKS * SIZE);
    for k in 1..=THUNKS {
        code.extend([0xb8, 0x00, 0x10, 0x00, 0x00]); // ASM: mov eax, 0x1000
        code.extend([0xff, 0x25, 0x00, 0x00, 0x00, 0x20]); // ASM: jmp [0x20000000]
        code.resize(k * SIZE, 0xcc);
    }
    let len = u64::try_from(code.len()).expect("fits");
    let text = Section::mapped(".text", 0x1000, 0, len, false, true);
    let mut p = Program::raw(code, Arch::X86, 0, Some(0x1000), vec![text]);
    p.function_ranges = (0x1000..0x1000 + len)
        .step_by(SIZE)
        .map(|at| (at, at + 11))
        .collect();
    assert_scales("symbols", 20_000, 16, 2, |n| {
        let mut p = p.clone();
        p.symbols = locals(n);
        let (a, took) = super::timed(|| Analysis::compute(&p));
        assert_eq!(a.functions.len(), THUNKS);
        took
    });
}

/// A function of many calls through import slots decompiles in a time that
/// does not grow with the symbols listed before the imports.
///
/// Every lookup of a slot walked the symbols from the first. Two functions
/// make the same calls, and decompiling the first fills what the analysis
/// keeps for the whole program, so only the second's own work is timed.
#[test]
fn calls_through_import_slots_take_no_longer_with_more_symbols() {
    const CALLS: usize = 300;
    const FUNCTION: usize = CALLS * 6 + 1;
    let _held = serial();
    let second = FUNCTION.next_multiple_of(0x10);
    let data = 0x1000 + (second + FUNCTION).next_multiple_of(0x1000);
    let mut code = Vec::with_capacity(second + FUNCTION);
    for start in [0, second] {
        code.resize(start, 0xcc);
        for k in 0..CALLS {
            code.extend([0xff, 0x15]); // ASM: call [rip+slot_k]
            code.extend(rel(0x1000 + code.len() + 4, data + k * 8));
        }
        code.push(0xc3); // ASM: ret
    }
    let entries = [0x1000, 0x1000 + second].map(|at| u64::try_from(at).expect("fits"));
    let size = u64::try_from(FUNCTION).expect("fits");
    assert_scales("symbols", 40_000, 8, 2, |n| {
        let mut p = image(code.clone(), CALLS * 8);
        p.function_ranges = entries.map(|at| (at, at + size)).to_vec();
        p.symbols = locals(n);
        p.symbols.extend((0..CALLS).map(|k| Symbol {
            name: format!("api_{k}"),
            addr: u64::try_from(data + k * 8).expect("fits"),
            kind: SymbolKind::Import,
        }));
        let a = Analysis::compute(&p);
        let text = |entry| decompile(&p, &a, &Overlay::default(), entry).expect("decompiles");
        let filling = text(entries[0]);
        assert!(filling.contains("api_299("), "{filling}");
        let (alone, took) = super::timed(|| text(entries[1]));
        assert!(alone.contains("api_299("), "{alone}");
        took
    });
}

/// Appends `v` as an unsigned LEB128 number.
///
/// # Arguments
///
/// * `out` - Where the bytes go.
/// * `v` - The number.
fn uleb(out: &mut Vec<u8>, mut v: usize) {
    while v >= 0x80 {
        out.push(u8::try_from(v & 0x7f).expect("seven bits") | 0x80);
        v >>= 7;
    }
    out.push(u8::try_from(v).expect("seven bits"));
}

/// Where [`sharing`] maps its `.eh_frame`.
const EH: u32 = 0x10_0000;

/// Builds an image of `functions` functions of sixteen bytes from 0x1000,
/// all naming one exception table.
///
/// The `.eh_frame` at [`EH`] holds a `zRL` CIE, an FDE of 21 bytes for each
/// function and, on the next 64-byte boundary, the table.
///
/// # Arguments
///
/// * `functions` - The functions.
/// * `table` - The table's bytes.
fn sharing(functions: u32, table: &[u8]) -> Program {
    let mut eh = Vec::new();
    eh.extend(16u32.to_le_bytes());
    eh.extend(0u32.to_le_bytes());
    eh.extend(b"\x01zRL\0\x01\x78\x10\x02\x0b\x0b\0");
    let at = (24 + functions * 21).next_multiple_of(0x40);
    for k in 0..functions {
        for word in [17, 24 + k * 21, 0x1000 + k * 0x10, 0x10] {
            eh.extend(word.to_le_bytes());
        }
        eh.push(4);
        eh.extend((EH + at).to_le_bytes());
    }
    eh.resize(usize::try_from(at).expect("fits"), 0);
    eh.extend(table);
    let code = u64::from(functions) * 0x10;
    let mut bytes = vec![0xc3; usize::try_from(code).expect("fits")]; // ASM: ret
    let size = u64::try_from(eh.len()).expect("fits");
    bytes.extend(eh);
    let sections = vec![
        Section::mapped(".text", 0x1000, 0, code, false, true),
        Section::mapped(".eh_frame", u64::from(EH), code, size, false, false),
    ];
    Program::raw(bytes, Arch::X86_64, 0, Some(0x1000), sections)
}

/// Builds an image of one function whose exception table holds `sites` call
/// sites, each catching the type imported at `slot`.
///
/// The table has no landing-pad base, an indirect `sdata4` type table,
/// `uleb` call sites, one action and one type entry.
///
/// # Arguments
///
/// * `sites` - The call sites.
/// * `slot` - The import's slot.
fn catching(sites: usize, slot: u32) -> Program {
    let mut rows = vec![0x01];
    uleb(&mut rows, sites * 4);
    rows.extend([0, 1, 0, 1].repeat(sites));
    rows.extend([1, 0]);
    rows.extend(slot.to_le_bytes());
    let mut table = vec![0xff, 0x8b];
    uleb(&mut table, rows.len());
    table.extend(rows);
    sharing(1, &table)
}

/// Call sites that catch an imported type are read in a time the file's
/// other symbols do not multiply.
///
/// Each site's type entry walked the symbols from the first to the import
/// at its slot, so eight times the sites took eight times as long.
#[test]
fn many_sites_catching_an_imported_type_take_bounded_time() {
    const SLOT: u32 = 0x5000_0000;
    let _held = serial();
    assert_scales("catching sites", 2_000, 8, 2, |sites| {
        let mut p = catching(sites, SLOT);
        p.symbols = locals(100_000);
        p.symbols.push(Symbol {
            name: "_ZTI5Error".to_owned(),
            addr: u64::from(SLOT),
            kind: SymbolKind::Import,
        });
        let (a, took) = super::timed(|| Analysis::compute(&p));
        let found = &a.throw_sites[&0x1000];
        assert_eq!(found.len(), sites);
        assert!(found.iter().all(|s| s.catches == ["Error"]));
        took
    });
}

/// Functions that all name one exception table keep no more call sites of it
/// than the file has room for.
///
/// Each keeps its own, and six thousand of 21 bytes naming a table of 64 KB
/// kept nine gigabytes.
#[test]
fn functions_sharing_an_exception_table_stay_within_a_bound() {
    const SITES: usize = 16_384;
    let _held = serial();
    let mut table = vec![0xff, 0xff, 0x01];
    uleb(&mut table, SITES * 4);
    table.extend([0, 1, 0, 0].repeat(SITES));
    let p = sharing(6_000, &table);
    let (a, heap) = measured(|| Analysis::compute(&p));
    let kept: Vec<usize> = a.throw_sites.values().map(Vec::len).collect();
    assert_eq!(kept, [SITES; 4]);
    assert!(heap < 64 << 20, "{heap} bytes");
}

/// Builds an image of `ret`s from 0x1000 to 0x4000, the last of which are
/// `__C_specific_handler`, and scope tables from 0x100000.
///
/// # Arguments
///
/// * `scopes` - The tables' bytes.
fn scoped(scopes: &[u8]) -> Program {
    let mut bytes = vec![0xc3; 0x3000]; // ASM: ret
    bytes.extend(scopes);
    let size = u64::try_from(scopes.len()).expect("fits");
    let sections = vec![
        Section::mapped(".text", 0x1000, 0, 0x3000, false, true),
        Section::mapped(".xdata", 0x10_0000, 0x3000, size, false, false),
    ];
    let mut p = Program::raw(bytes, Arch::X86_64, 0, Some(0x1000), sections);
    p.symbols.push(Symbol {
        name: "__C_specific_handler".to_owned(),
        addr: 0x3000,
        kind: SymbolKind::Local,
    });
    p
}

/// Functions that all name one scope table keep no more funclets of it than
/// the file has room for.
///
/// Ten thousand handlers of one table of 4,096 scopes named forty million.
#[test]
fn functions_sharing_a_scope_table_stay_within_a_bound() {
    const SCOPES: usize = 4_096;
    let _held = serial();
    let mut scopes = 4_096u32.to_le_bytes().to_vec();
    for word in [0x1000u32, 0x1010, 0x2000, 0].repeat(SCOPES) {
        scopes.extend(word.to_le_bytes());
    }
    let mut p = scoped(&scopes);
    p.headers.exception_handlers = (0..10_000)
        .map(|k| ExceptionHandler {
            function: 0x1000 + k,
            handler: 0x3000,
            data: 0x10_0000,
        })
        .collect();
    let (found, heap) = measured(|| funclets(&p));
    assert_eq!(found.len(), 1);
    assert_eq!(found[0].parent, 0x1000);
    assert!(heap < 64 << 20, "{heap} bytes");
}

/// Puts a function that only its handler lets go on at 0x1000 plus `at`, and
/// one that calls it and goes on after it.
///
/// The first is `ud2`, with the image's `ret`s after it for its table to name.
/// The second is made the entry, which is what finds both.
///
/// # Arguments
///
/// * `p` - The image, whose code starts the file.
/// * `at` - Where the first goes; the second goes sixteen bytes on.
fn throwing(p: &mut Program, at: usize) {
    p.bytes[at..at + 2].copy_from_slice(&[0x0f, 0x0b]); // ASM: ud2
    p.bytes[at + 0x10..at + 0x15].copy_from_slice(&[0xe8, 0xeb, 0xff, 0xff, 0xff]); // ASM: call -0x15
    p.bytes[at + 0x15..at + 0x1a].copy_from_slice(&[0xb8, 1, 0, 0, 0]); // ASM: mov eax, 1
    p.entry = Some(0x1010 + u64::try_from(at).expect("fits"));
}

/// Checks that the function [`throwing`] puts at `at` is not taken for one
/// that never returns, and that what was not read is told.
///
/// # Arguments
///
/// * `p` - The image.
/// * `at` - Where it is.
/// * `unread` - Whether its exception table was left unread.
fn goes_on(p: &Program, at: u64, unread: bool) {
    let (thrower, caller) = (0x1000 + at, 0x1010 + at);
    let a = Analysis::compute(p);
    assert_eq!(a.incomplete, unread);
    assert_eq!(a.unread_tables.contains(&thrower), unread);
    assert!(!a.noreturn.contains(&thrower), "{:?}", a.noreturn);
    let instructions = a.function(caller).map(|f| f.instr_count);
    assert_eq!(instructions, Some(3), "call, mov, ret");
    let header = answer_header(p, &a, &Overlay::default(), thrower, None).unwrap_or_default();
    assert_eq!(header.contains(UNREAD_TABLE_NOTE), unread, "{header}");
}

/// A function whose call-site table there was no room left to read may still
/// catch what it throws, so its callers go on after the call.
///
/// Every table names a landing pad ten bytes into its function. With a few
/// sites each is read, and with 16,384 the first four fill the room.
#[test]
fn a_function_whose_call_sites_were_not_read_may_return() {
    let _held = serial();
    for (sites, unread) in [(4, false), (16_384, true)] {
        let mut table = vec![0xff, 0xff, 0x01];
        uleb(&mut table, sites * 4);
        table.extend([0, 2, 10, 0].repeat(sites));
        let mut p = sharing(6, &table);
        throwing(&mut p, 0x40);
        goes_on(&p, 0x40, unread);
    }
}

/// An arm64 function whose call-site table there was no room left to read is
/// not one that never returns, though another function's start follows a call
/// of it.
///
/// The function at 0x1040 is `brk` with its landing pad on the `ret` eight
/// bytes in. The one at 0x1050 ends in a call of it, and the one at 0x1060
/// goes on after such a call.
#[test]
fn an_arm64_function_whose_call_sites_were_not_read_may_return() {
    let _held = serial();
    for (sites, unread) in [(4, false), (16_384, true)] {
        let mut table = vec![0xff, 0xff, 0x01];
        uleb(&mut table, sites * 4);
        table.extend([0, 4, 8, 0].repeat(sites));
        let mut p = sharing(7, &table);
        p.arch = Arch::Arm64;
        let mut words = [0xd65f_03c0u32; 7 * 4]; // ASM: ret
        words[16] = 0xd420_0020; // ASM: brk #1
        words[20..23].fill(0xd503_201f); // ASM: nop
        words[23] = 0x97ff_fff9; // ASM: bl 0x1040
        words[24] = 0x97ff_fff8; // ASM: bl 0x1040
        words[25] = 0x5280_0020; // ASM: mov w0, #1
        for (at, word) in p.bytes.as_chunks_mut::<4>().0.iter_mut().zip(words) {
            *at = word.to_le_bytes();
        }
        p.symbols = [0x1050, 0x1060]
            .map(|addr| Symbol {
                name: format!("caller_{addr:x}"),
                addr,
                kind: SymbolKind::Local,
            })
            .to_vec();
        let a = Analysis::compute(&p);
        assert_eq!(a.incomplete, unread);
        assert_eq!(a.unread_tables.contains(&0x1040), unread);
        let instructions = a.function(0x1060).map(|f| f.instr_count);
        assert_eq!(instructions, Some(3), "bl, mov, ret");
    }
}

/// Builds the image of [`throwing`] at 0x1040 whose `__except` resumes it, with
/// functions before it that share one table of 4,096 scopes.
///
/// The one scope guards the `ud2` and goes on eight bytes into the function.
/// Sixteen functions before it fill the room there is to read tables.
///
/// # Arguments
///
/// * `before` - The functions before it.
fn excepting(before: u64) -> Program {
    let mut scopes = 4_096u32.to_le_bytes().to_vec();
    for word in [0x1000u32, 0x1010, 0x2000, 0].repeat(4_096) {
        scopes.extend(word.to_le_bytes());
    }
    let own = u32::try_from(scopes.len()).expect("fits");
    for word in [1u32, 0x1040, 0x1042, 1, 0x1048] {
        scopes.extend(word.to_le_bytes());
    }
    let mut p = scoped(&scopes);
    throwing(&mut p, 0x40);
    let handler = |function, data: u32| ExceptionHandler {
        function,
        handler: 0x3000,
        data: 0x10_0000 + u64::from(data),
    };
    p.headers.exception_handlers = (0..before)
        .map(|k| handler(0x1100 + k, 0))
        .chain([handler(0x1040, own)])
        .collect();
    p
}

/// A function whose scope table there was no room left to read may still
/// have an `__except`, so its callers go on after the call.
#[test]
fn a_function_whose_scopes_were_not_read_may_return() {
    let _held = serial();
    for (before, unread) in [(0, false), (16, true)] {
        goes_on(&excepting(before), 0x40, unread);
    }
}

/// A function whose table states more than is read of one may still catch, so
/// its callers go on after the call.
///
/// One table holds 16,385 call sites, one states 4,097 scopes and one 4,097
/// states. Bytes that no name says are a table do not count as one.
#[test]
fn a_function_whose_table_is_over_its_cap_may_return() {
    const SITES: usize = 16_385;
    let _held = serial();
    let mut table = vec![0xff, 0xff, 0x01];
    uleb(&mut table, SITES * 4);
    table.extend([0, 2, 10, 0].repeat(SITES));
    let mut p = sharing(6, &table);
    throwing(&mut p, 0x20);
    goes_on(&p, 0x20, true);

    let states = [0x10_0004, 0x1993_0522, 4_097, 0x10_0020, 0, 0, 0, 0, 0, 0];
    for (words, name) in [
        (
            vec![4_097u32, 0x1040, 0x1042, 1, 0x1048],
            "__C_specific_handler",
        ),
        (states.to_vec(), "__CxxFrameHandler3"),
    ] {
        let bytes: Vec<u8> = words.into_iter().flat_map(u32::to_le_bytes).collect();
        let mut p = scoped(&bytes);
        throwing(&mut p, 0x40);
        name.clone_into(&mut p.symbols[0].name);
        p.headers.exception_handlers = vec![ExceptionHandler {
            function: 0x1040,
            handler: 0x3000,
            data: 0x10_0000,
        }];
        goes_on(&p, 0x40, true);
    }
    let mut p = scoped(&4_097u32.to_le_bytes());
    p.symbols.clear();
    p.headers.exception_handlers = vec![ExceptionHandler {
        function: 0x1040,
        handler: 0x3000,
        data: 0x10_0000,
    }];
    let a = Analysis::compute(&p);
    assert!(a.unread_tables.is_empty(), "{:x?}", a.unread_tables);
}

/// Handler thunks of 32-bit code that all name one `FuncInfo` read no more of
/// it together than the file has room for, and the functions past that are told.
///
/// Each of 2,000 functions pushes a thunk of its own. The record states 4,096
/// states, or 512 try blocks of 63 catches, and each thunk read them again.
#[test]
fn thunks_sharing_a_func_info_read_it_within_a_bound() {
    const THUNKS: u32 = 2_000;
    const CODE: u32 = 0x1000;
    const HANDLER: u32 = CODE;
    const FUNCLET: u32 = CODE + 0x10;
    const FIRST: u32 = CODE + 0x20;
    const PARENTS: u32 = FIRST + THUNKS * 0x10;
    const INFO: u32 = 0x10_0000;
    let _held = serial();
    for (states, blocks, whole) in [(4_096u32, 0u32, 16), (0, 512, 2)] {
        let map = INFO + 0x20;
        let tries = map + states * 8;
        let catches = tries + blocks * 20;
        let mut info = vec![0x1993_0522, states, map, blocks, tries, 0, 0, 0];
        info.extend([u32::MAX, FUNCLET].repeat(usize::try_from(states).expect("fits")));
        info.extend([0, 0, 0, 63, catches].repeat(usize::try_from(blocks).expect("fits")));
        info.extend([0, 0, 0, FUNCLET].repeat(63));
        let mut bytes = vec![0xc3; 0x20]; // ASM: ret
        for k in 0..THUNKS {
            let after = FIRST + k * 0x10 + 10;
            bytes.push(0xb8); // ASM: mov eax, INFO
            bytes.extend(INFO.to_le_bytes());
            bytes.push(0xe9); // ASM: jmp HANDLER
            bytes.extend(HANDLER.wrapping_sub(after).to_le_bytes());
            bytes.extend([0xcc; 6]); // ASM: int3
        }
        for k in 0..THUNKS {
            bytes.push(0x68); // ASM: push thunk
            bytes.extend((FIRST + k * 0x10).to_le_bytes());
            bytes.extend([0x58, 0xc3, 0xcc]); // ASM: pop eax; ret; int3
        }
        let code = u64::try_from(bytes.len()).expect("fits");
        let size = u64::try_from(info.len() * 4).expect("fits");
        bytes.extend(info.into_iter().flat_map(u32::to_le_bytes));
        let sections = vec![
            Section::mapped(".text", CODE.into(), 0, code, false, true),
            Section::mapped(".rdata", INFO.into(), code, size, false, false),
        ];
        let mut p = Program::raw(bytes, Arch::X86, 0, Some(PARENTS.into()), sections);
        let named = |name: String, addr: u32| Symbol {
            name,
            addr: addr.into(),
            kind: SymbolKind::Local,
        };
        p.symbols = vec![
            named("__CxxFrameHandler3".to_owned(), HANDLER),
            named("undo".to_owned(), FUNCLET),
        ];
        for k in 0..THUNKS {
            p.symbols
                .push(named(format!("thunk_{k}"), FIRST + k * 0x10));
            p.symbols
                .push(named(format!("parent_{k}"), PARENTS + k * 8));
        }
        let a = Analysis::compute(&p);
        let first = u64::from(PARENTS);
        let last = first + u64::from(THUNKS - 1) * 8;
        assert!(a.incomplete);
        assert_eq!(a.unread_tables.len(), 2_000 - whole);
        assert!(!a.unread_tables.contains(&first) && a.unread_tables.contains(&last));
        let undo = a.function(FUNCLET.into()).and_then(|f| f.funclet);
        assert_eq!(undo.map(|f| f.parent), Some(first));
    }
}

/// A function with a handler the loader kept no record of may still catch, so
/// its callers go on after the call.
///
/// Its unwind info is of version 3 and names a handler, then continues an
/// entry the table does not hold, then one it does.
#[test]
fn a_function_whose_handler_was_not_kept_may_return() {
    let _held = serial();
    for (head, unread) in [(0x0b, true), (0x23, false)] {
        let words = [0x1040u32, 0x1050, 0x10_000c, head];
        let bytes: Vec<u8> = words.into_iter().flat_map(u32::to_le_bytes).collect();
        let mut p = scoped(&bytes);
        throwing(&mut p, 0x40);
        p.headers.exception_table = Some((0x10_0000, 12));
        goes_on(&p, 0x40, unread);
    }
    let head = [0x1000u32, 0x1010, 0x10_0018];
    let own = [0x1040, 0x1050, 0x10_001c];
    let words = head.into_iter().chain(own).chain([1, 0x21]).chain(head);
    let bytes: Vec<u8> = words.flat_map(u32::to_le_bytes).collect();
    let mut p = scoped(&bytes);
    throwing(&mut p, 0x40);
    p.headers.exception_table = Some((0x10_0000, 24));
    let a = Analysis::compute(&p);
    assert!(a.unread_tables.is_empty(), "{:x?}", a.unread_tables);
    assert!(a.noreturn.contains(&0x1040), "{:x?}", a.noreturn);
}

/// An exception table is read on where its first section ends, past an entry
/// no section holds too, and a chained entry whose unwind info is cut off
/// after its first byte counts as unread.
#[test]
fn an_exception_table_is_read_across_sections() {
    const TABLE: u32 = 0x10_0000;
    let _held = serial();
    for (gap, info) in [
        (0, &[0x0b, 0, 0, 0][..]),
        (12, &[0x0b, 0, 0, 0]),
        (0, &[0x21]),
    ] {
        let second = TABLE + 12 + gap;
        let words = |words: [u32; 3]| words.into_iter().flat_map(u32::to_le_bytes);
        let first: Vec<u8> = words([0x1000, 0x1010, 0x3000]).collect();
        let mut rest: Vec<u8> = words([0x1040, 0x1050, second + 12]).collect();
        rest.extend(info);
        let before = scoped(&first);
        let (mut bytes, mut sections) = (before.bytes.clone(), before.sections.clone());
        let at = u64::try_from(bytes.len()).expect("fits");
        let size = u64::try_from(rest.len()).expect("fits");
        sections.push(Section::mapped(
            ".more",
            second.into(),
            at,
            size,
            false,
            false,
        ));
        bytes.extend(rest);
        let mut p = Program::raw(bytes, Arch::X86_64, 0, Some(0x1000), sections);
        p.symbols.clone_from(&before.symbols);
        throwing(&mut p, 0x40);
        p.headers.exception_table = Some((TABLE.into(), u64::from(24 + gap)));
        goes_on(&p, 0x40, true);
    }
}

/// An exception table that states more than the file holds is read as far as
/// the file has room, however many sections map the same bytes after it.
///
/// Two thousand sections of 200 KB side by side gave 33 million entries.
#[test]
fn an_exception_table_longer_than_the_file_is_read_once() {
    const ENTRIES: usize = 16_384;
    const TABLE: u64 = 0x10_0000;
    let _held = serial();
    let mut bytes = vec![0; 12];
    bytes[0] = 0x09;
    for word in [0x1000u32, 0x1010, 0x10_0000].repeat(ENTRIES) {
        bytes.extend(word.to_le_bytes());
    }
    let size = u64::try_from(bytes.len()).expect("fits");
    let sections = (0..2_000)
        .map(|k| Section::mapped(".pdata", TABLE + size * k, 0, size, false, false))
        .collect();
    let mut p = Program::raw(bytes, Arch::X86_64, 0, None, sections);
    p.headers.exception_table = Some((TABLE, u32::MAX.into()));
    let (a, heap) = measured(|| Analysis::compute(&p));
    assert_eq!(a.unread_tables.iter().collect::<Vec<_>>(), [&0x1000]);
    assert!(heap < 64 << 20, "{heap} bytes");
}

/// Every function the compact unwind table of a Mach-O file names has its
/// call sites read, the last of 16,385 too.
///
/// It throws and catches, and the reading stopped at the one before it.
#[test]
fn a_long_compact_unwind_table_is_read_to_its_end() {
    const PAIRS: u32 = 16_385;
    const INFO: u32 = 0x10_0000;
    const FIRST: u32 = 52;
    let _held = serial();
    let last = FIRST + PAIRS * 8;
    let mut words = vec![1, 0, 0, 0, 0, 28, 2, 0, 0, FIRST, 0, 0, last];
    words.extend((1..PAIRS).flat_map(|k| [0x1100 + k % 0x1000, 0]));
    words.extend([0x1040, INFO + last]);
    let mut info: Vec<u8> = words.into_iter().flat_map(u32::to_le_bytes).collect();
    info.extend([0xff, 0xff, 0x01, 4, 0, 2, 10, 0]);
    let mut p = scoped(&info);
    p.sections[1].name = "__TEXT,__unwind_info".to_owned();
    throwing(&mut p, 0x40);
    goes_on(&p, 0x40, false);
    assert_eq!(Analysis::compute(&p).throw_sites[&0x1040].len(), 1);
}

/// Where the second function of [`long_functions`] starts.
const LONG: u64 = 0x1010;

/// Builds an image of a short function and a straight one of a given length for
/// each architecture, x86-64 first.
///
/// # Arguments
///
/// * `instructions` - The instructions of the second function, its return
///   included.
///
/// # Panics
///
/// When the code is longer than 64 bits state.
fn long_functions(instructions: usize) -> [Program; 4] {
    let mut x86 = vec![0xb8, 1, 0, 0, 0, 0xc3]; // ASM: mov eax, 1; ret
    x86.resize(0x10 + instructions - 1, 0x90); // ASM: nop
    x86.push(0xc3); // ASM: ret
    let words = |ret: u32, filler: u32| {
        let mut code = vec![ret; 4];
        code.resize(4 + instructions - 1, filler);
        code.push(ret);
        code.into_iter().flat_map(u32::to_le_bytes).collect()
    };
    [
        (Arch::X86_64, x86),
        (Arch::Arm64, words(0xd65f_03c0, 0xaa00_03e0)), // ASM: ret; mov x0, x0
        (Arch::Arm, words(0xe12f_ff1e, 0xe1a0_0000)),   // ASM: bx lr; mov r0, r0
        (Arch::RiscV64, words(0x0000_8067, 0x0005_0513)), // ASM: ret; mv a0, a0
    ]
    .map(|(arch, code)| {
        let size = u64::try_from(code.len()).expect("fits");
        let text = Section::mapped(".text", 0x1000, 0, size, false, true);
        let mut p = Program::raw(code, arch, 0, Some(0x1000), vec![text]);
        p.symbols = [0x1000, LONG]
            .map(|addr| Symbol {
                name: format!("at_{addr:x}"),
                addr,
                kind: SymbolKind::Export,
            })
            .into();
        p
    })
}

/// A function as long as one walk goes is read whole and nothing is said of it,
/// and one of an instruction more is cut, on every architecture.
#[test]
fn a_function_that_just_fits_the_walk_cap_is_not_cut() {
    let _held = serial();
    for (instructions, cut) in [(1_048_576, false), (1_048_577, true)] {
        for p in long_functions(instructions) {
            let a = Analysis::compute(&p);
            assert_eq!(a.cut_walks.contains(&LONG), cut, "{:?}", p.arch);
            assert_eq!(a.incomplete, cut, "{:?}", p.arch);
            let f = a.function(LONG).expect("a function");
            assert_eq!(f.instr_count, 1_048_576, "{:?}", p.arch);
        }
    }
}

/// A function whose first walk was whole keeps it when the budget cuts the second
/// one, which a function found inside it asks for.
///
/// Ten sections map one run of 100,000 `nop`s, so the code is short and the budget
/// of all walks is the least one, 2,000,000 instructions.
#[test]
fn a_whole_first_walk_outlives_a_cut_second_one() {
    const NOPS: u64 = 100_000;
    const TAIL: u64 = 0x1006 + 10 * NOPS;
    let _held = serial();
    let mut code = vec![0x0f, 0x84]; // ASM: je TAIL + 1
    code.extend(1_000_001u32.to_le_bytes());
    code.resize(100_006, 0x90); // ASM: nop
    code.extend([
        0xc3, // ASM: ret
        0xb8, 1, 0, 0, 0, 0xc3, // ASM: mov eax, 1; ret
        0xe8, 0xf5, 0xff, 0xff, 0xff, 0xc3, // ASM: call TAIL + 1; ret
    ]);
    let mut sections = vec![Section::mapped(".head", 0x1000, 0, 6, false, true)];
    sections
        .extend((0..10).map(|k| Section::mapped(".nops", 0x1006 + k * NOPS, 6, NOPS, false, true)));
    sections.push(Section::mapped(".tail", TAIL, 6 + NOPS, 13, false, true));
    let mut p = Program::raw(code, Arch::X86_64, 0, Some(0x1000), sections);
    p.symbols.push(Symbol {
        name: "caller".to_owned(),
        addr: TAIL + 7,
        kind: SymbolKind::Export,
    });
    let a = Analysis::compute(&p);
    assert!(a.incomplete, "the budget ran out");
    assert!(a.function(TAIL + 1).is_some(), "the function found inside");
    assert_eq!(
        a.function(0x1000).map(|f| f.instr_count),
        Some(1_000_004),
        "je, the nops, ret, mov, ret"
    );
    assert!(!a.cut_walks.contains(&0x1000));
}

/// A function cut short may still return past the cut, though another function's
/// start follows a call of it, so its other callers go on after theirs.
///
/// The function at 0x1000 ends in such a call. The one behind it calls, loads a 1
/// and returns.
#[test]
fn a_call_of_a_cut_function_goes_on() {
    let _held = serial();
    let [mut x86, mut arm64, ..] = long_functions(1_100_000);
    x86.bytes[..16].copy_from_slice(&[
        0xe8, 0x0b, 0, 0, 0, // ASM: call 0x1010
        0xe8, 0x06, 0, 0, 0, // ASM: call 0x1010
        0xb8, 1, 0, 0, 0,    // ASM: mov eax, 1
        0xc3, // ASM: ret
    ]);
    let words = [
        0x9400_0004u32, // ASM: bl 0x1010
        0x9400_0003,    // ASM: bl 0x1010
        0x5280_0020,    // ASM: mov w0, #1
        0xd65f_03c0,    // ASM: ret
    ];
    arm64.bytes[..16].copy_from_slice(&words.map(u32::to_le_bytes).concat());
    x86.function_ranges = vec![(0x1000, 0x1005), (0x1005, LONG)];
    for (mut p, caller) in [(x86, 0x1005), (arm64, 0x1004)] {
        p.symbols.push(Symbol {
            name: "caller".to_owned(),
            addr: caller,
            kind: SymbolKind::Export,
        });
        let a = Analysis::compute(&p);
        assert!(a.cut_walks.contains(&LONG), "{:?}", p.arch);
        assert!(!a.noreturn.contains(&LONG), "{:?}", p.arch);
        let instructions = a.function(caller).map(|f| f.instr_count);
        assert_eq!(instructions, Some(3), "{:?}", p.arch);
    }
}

/// The summary, the detail, the control-flow graph and the listing of a function
/// that was cut short say so in their own comments, and those of one that fits do not.
///
/// The function before it is told of the lists that may be short alone.
#[test]
fn every_answer_about_a_cut_function_says_so() {
    let _held = serial();
    let o = Overlay::default();
    for cut in [false, true] {
        let [p, ..] = long_functions(if cut { 1_100_000 } else { 100 });
        let a = Analysis::compute(&p);
        let answers = |entry| {
            [
                ("#", function_summary(&p, &a, &o, entry)),
                ("#", function_detail(&p, &a, &o, entry, 0)),
                ("%%", cfg_mermaid(&p, &a, &o, entry, 0)),
                ("//", disasm_function(&p, &a, &o, entry, 10, false)),
            ]
            .map(|(mark, text)| (mark, text.expect("a function")))
        };
        for (mark, text) in answers(LONG) {
            let note = format!("\n{mark} warning: this function was cut short at 1048576 ");
            assert_eq!(text.contains(&note), cut, "{text}");
        }
        for (mark, text) in answers(0x1000) {
            let short = format!("\n{mark}{}\n", INCOMPLETE_NOTE.trim_start_matches('#'));
            assert_eq!(text.contains(&short), cut, "{text}");
            assert!(!text.contains("cut short"), "{text}");
        }
    }
}

/// A function longer than one walk goes is told as cut short on every
/// architecture, and the function before it is not.
///
/// What is said of it names the cap, and no grade vouches for its text.
#[test]
fn a_function_cut_at_the_walk_cap_is_told() {
    const NOTE: &str = "warning: this function was cut short at 1048576 instructions";
    let _held = serial();
    for p in long_functions(1_100_000) {
        let arch = p.arch;
        let (a, o) = (Analysis::compute(&p), Overlay::default());
        assert_eq!(a.cut_walks.iter().collect::<Vec<_>>(), [&LONG], "{arch:?}");
        assert!(a.incomplete, "{arch:?}");
        if arch != Arch::X86_64 {
            continue;
        }
        let header = |entry| answer_header(&p, &a, &o, entry, None).unwrap_or_default();
        assert!(header(LONG).contains(NOTE), "{}", header(LONG));
        assert!(!header(0x1000).contains(NOTE), "{}", header(0x1000));
        let one = certify_tsv(&p, &a, &o, "0x1010,count=2").expect("an answer");
        assert!(one.contains(NOTE), "{one}");
        assert!(!one.contains("\ngrade\tagrees"), "{one}");
        let page = certify_tsv(&p, &a, &o, "*at_1010,count=2").expect("a page");
        assert!(page.contains("it was cut short"), "{page}");
    }
}

/// What is said of a function whose exception table was not read tells so:
/// no grade vouches for its text, and the summary and the C export name it.
///
/// It is `mov eax, 1; ret`, whose text agrees with the binary on every input.
#[test]
fn a_function_with_an_unread_table_is_never_graded_as_agreeing() {
    let _held = serial();
    let o = Overlay::default();
    let warned = UNREAD_TABLE_NOTE.trim_start_matches('/');
    for unread in [false, true] {
        let mut p = scoped(&4_097u32.to_le_bytes());
        p.bytes[0x40..0x46].copy_from_slice(&[0xb8, 1, 0, 0, 0, 0xc3]); // ASM: mov eax, 1; ret
        p.entry = Some(0x1040);
        if unread {
            p.headers.exception_handlers = vec![ExceptionHandler {
                function: 0x1040,
                handler: 0x3000,
                data: 0x10_0000,
            }];
        }
        let a = Analysis::compute(&p);
        let grade = if unread { "unchecked" } else { "agrees" };
        let one = certify_tsv(&p, &a, &o, "0x1040,count=2").expect("an answer");
        assert!(one.contains(&format!("\ngrade\t{grade}\t")), "{one}");
        assert_eq!(one.contains(warned), unread, "{one}");
        let page = certify_tsv(&p, &a, &o, "*,count=2").expect("a page");
        assert!(page.contains(&format!("\t0x1040\t{grade}\t")), "{page}");
        assert_eq!(
            page.contains("\tits exception table was not read"),
            unread,
            "{page}"
        );
        let summary = function_summary(&p, &a, &o, 0x1040).expect("a function");
        let told = usize::from(unread);
        assert_eq!(summary.matches(warned).count(), told, "{summary}");
        assert!(!summary.contains("throws:"), "{summary}");
        let mut text = String::new();
        export(&p, &a, &o, Library::Include, None, &mut |part| {
            text.push_str(part);
            Ok(())
        })
        .expect("nothing fails");
        assert_eq!(text.contains(UNREAD_TABLE_NOTE), unread, "{text}");
    }
}

/// A declared start after one call of a function whose scope table was not
/// read ends that caller alone, not the function's other callers.
#[test]
fn a_start_after_a_call_does_not_end_the_callers_of_an_unread_function() {
    let _held = serial();
    for (before, unread) in [(0, false), (16, true)] {
        let mut p = excepting(before);
        p.bytes[0x60..0x65].copy_from_slice(&[0xe8, 0xdb, 0xff, 0xff, 0xff]); // ASM: call 0x1040
        p.function_ranges = vec![(0x1060, 0x1065), (0x1065, 0x1066)];
        assert!(Analysis::compute(&p).function(0x1060).is_some());
        goes_on(&p, 0x40, unread);
    }
}
