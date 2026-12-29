//! The dynamic-imports read stays small on an import table that names one
//! resolver slot thousands of times, and the reads that gather callers stop
//! at a total.

use std::num::NonZeroUsize;

use borer_engine::analysis::render::{calls_tsv, decoded_tsv, dynamic_imports_tsv};
use borer_engine::analysis::{Analysis, Overlay};
use borer_engine::num::{from_usize, lo32};
use borer_engine::program::{Arch, Program, Section, Symbol, SymbolKind};
use borer_engine::progress::Workers;

use super::{comparable, serial};

/// The dynamic imports of 2,000 resolver symbols at one slot peak under
/// 1 `MiB` when its 6 callers are read on the calling thread, below the
/// count the read spreads over the cores.
///
/// The read keeps one entry for the slot and its thunks, not a copy per
/// symbol, and matches each call to its slot once. The heap counter is
/// process-wide, and the serial lock keeps other tests' heap out of it.
#[test]
fn duplicate_resolver_symbols_at_one_slot_stay_small() {
    let _serial = serial();
    let (text, peak) = read_shared_slot(6);
    assert_eq!(
        text,
        "# 1 function resolved at runtime, 0 libraries loaded, from 6 callers\n\
         # resolved functions:\n  WriteProcessMemory\n"
    );
    assert!(peak < 1 << 20, "the read peaked at {peak} bytes");
}

/// The three functions the images of [`callers_of`] call.
const CALLEES: [usize; 3] = [0x1000, 0x1010, 0x1020];

/// Returns an image of `count` callers at 0x2000 on, 0x30 bytes apart, each
/// calling some of [`CALLEES`] with a text at 0x5000.
///
/// # Arguments
///
/// * `count` - How many callers, at most 200.
/// * `text` - The text, at most 4,095 bytes; empty for calls that pass none.
/// * `calls` - The functions the caller of an index calls.
fn callers_of(count: usize, text: &str, calls: impl Fn(usize) -> Vec<usize>) -> Program {
    let mut bytes = vec![0xcc; 0x5000];
    let mut ranges = Vec::new();
    let mut put = |at: usize, code: &[u8]| {
        bytes[at - 0x1000..at - 0x1000 + code.len()].copy_from_slice(code);
        ranges.push((from_usize(at), from_usize(at + code.len())));
    };
    for callee in CALLEES {
        put(callee, &[0x8d, 0x41, 0x07, 0xc3]); // ASM: lea eax, [rcx+7]; ret
    }
    for k in 0..count {
        let at = 0x2000 + 0x30 * k;
        let mut code = Vec::new();
        for callee in calls(k) {
            if !text.is_empty() {
                let next = at + code.len() + 7;
                code.extend([0x48, 0x8d, 0x0d]); // ASM: lea rcx, [rip+disp]
                code.extend(lo32(from_usize(0x5000 - next)).to_le_bytes());
            }
            let next = at + code.len() + 5;
            code.push(0xe8); // ASM: call the callee
            code.extend(lo32(from_usize(callee).wrapping_sub(from_usize(next))).to_le_bytes());
        }
        code.push(0xc3); // ASM: ret
        put(at, &code);
    }
    bytes[0x4000..0x4000 + text.len()].copy_from_slice(text.as_bytes());
    bytes[0x4000 + text.len()] = 0;
    let sections = vec![
        Section::mapped(".text", 0x1000, 0, 0x4000, false, true),
        Section::mapped(".rdata", 0x5000, 0x4000, 0x1000, false, false),
    ];
    let mut p = Program::raw(bytes, Arch::X86_64, 0, Some(0x2000), sections);
    p.function_ranges = ranges;
    p
}

/// Returns [`callers_of`] passing no text, analyzed, with every caller
/// stated to hold 32,000 instructions.
///
/// # Arguments
///
/// * `count` - How many callers, at most 200.
/// * `calls` - The functions the caller of an index calls.
fn large_callers(count: usize, calls: impl Fn(usize) -> Vec<usize>) -> (Program, Analysis) {
    let p = callers_of(count, "", calls);
    let mut a = Analysis::compute(&p);
    for f in a.functions.iter_mut().filter(|f| f.entry >= 0x2000) {
        f.instr_count = 32_000;
    }
    (p, a)
}

/// The reads that decompile a callee's callers stop at 2,097,152
/// instructions, summed over every distinct caller, and say how many they
/// left.
///
/// A total of 65 callers of 32,000 fit. The calls of one function are read
/// from 65 of its 70 callers, and so are those of three decoder candidates
/// the same 70 functions call. Called by the same 30, all are read: a
/// caller counted again per candidate would leave 25 of the third. Only the
/// callers of each callee were counted, so 24 candidates of 200 large
/// callers each decompiled all 4,800.
///
/// Three candidates with 30 callers of their own each fit alone, and the
/// third is left with the 5 callers the first two leave room for: a total
/// begun again per candidate would read all 90.
#[test]
fn gathered_callers_stop_at_a_total() {
    let _serial = serial();
    let o = Overlay::default();
    let past = "past 2097152 instructions or 524288 blocks in all)";
    let (p, a) = large_callers(70, |_| CALLEES.to_vec());
    let calls = calls_tsv(&p, &a, &o, "0x1000").unwrap();
    let said = format!("# 65 of 70 callers read (5 callers {past}\n");
    assert!(calls.contains(&said), "{calls}");
    let decoded = decoded_tsv(&p, &a, &o, "").unwrap();
    let said = format!("; 65 of 70 callers read (5 callers {past}");
    assert!(decoded.contains(&said), "{decoded}");
    let (p, a) = large_callers(30, |_| CALLEES.to_vec());
    let decoded = decoded_tsv(&p, &a, &o, "").unwrap();
    assert!(!decoded.contains("callers read"), "{decoded}");
    let (p, a) = large_callers(90, |k| vec![CALLEES[k % CALLEES.len()]]);
    let calls = calls_tsv(&p, &a, &o, "0x1020").unwrap();
    assert!(calls.contains(": 30 sites in 30 functions\n"), "{calls}");
    let decoded = decoded_tsv(&p, &a, &o, "").unwrap();
    let said = format!("; 65 of 90 callers read (25 callers {past}");
    assert!(decoded.contains(&said), "{decoded}");
}

/// A caller of three decoder candidates is decompiled once for all three,
/// while the memo keeps no text.
///
/// The calls of one function read the same 30 callers once, so they build
/// what one reading of them takes; a reading per candidate builds three
/// times that.
#[test]
fn a_caller_of_several_candidates_is_decompiled_once() {
    let _serial = serial();
    let o = Overlay::default();
    let built = |read: &dyn Fn(&Program, &Analysis) -> String| {
        let (p, a) = large_callers(30, |_| CALLEES.to_vec());
        a.derived.set_budget(0);
        let before = a.derived.builds();
        let text = read(&p, &a);
        (a.derived.builds() - before, text)
    };
    let (once, calls) = built(&|p, a| calls_tsv(p, a, &o, "0x1000").unwrap());
    assert!(calls.contains(": 30 sites in 30 functions\n"), "{calls}");
    let (all, decoded) = built(&|p, a| decoded_tsv(p, a, &o, "").unwrap());
    assert!(once >= 30 && all < 2 * once, "{all} and {once}: {decoded}");
}

/// The decoder read keeps no argument's text of the calls it gathers.
///
/// Its three candidates are called 600 times with one text. At the 120
/// characters a literal prints, the read may peak 64 `KiB` above what it
/// does at 8, which covers the text of the one caller being decompiled. The
/// 600 calls kept with their text and string would hold 134 `KB` more.
#[test]
fn the_decoder_read_keeps_no_argument_text() {
    let _serial = serial();
    let o = Overlay::default();
    let read = |len: usize| {
        let analyzed = || {
            let p = callers_of(200, &"decoy ab".repeat(len / 8), |_| CALLEES.to_vec());
            let a = Analysis::compute(&p);
            a.derived.set_budget(0);
            (p, a)
        };
        let run = |(p, a): &(Program, Analysis)| decoded_tsv(p, a, &o, "").unwrap();
        let one = Workers(NonZeroUsize::MIN);
        let (_, text, peak) = one.within(|| comparable(analyzed, run));
        assert!(!text.contains("callers read"), "{text}");
        peak
    };
    let (short, long) = (read(8), read(120));
    assert!(long < short + (64 << 10), "{long} bytes, {short} at 8");
}

/// Heap two workers may hold beyond one, in bytes: the second worker's
/// decompile of one small caller at a time, measured at about 11 `KiB`
/// over a 77 `KiB` serial peak.
const SECOND_WORKER_BYTES: usize = 32 << 10;

/// Two workers reading 16 callers peak at most [`SECOND_WORKER_BYTES`]
/// above one.
///
/// The process-wide heap counter counts the workers' heap with the calling
/// thread's, so a copy per worker of what the read shares would show.
///
/// A one-core host runs both reads inline, and they peak alike.
#[test]
fn the_parallel_resolver_read_stays_small() {
    let _serial = serial();
    let one = Workers(NonZeroUsize::MIN);
    let (serial_text, serial_peak) = one.within(|| read_shared_slot(16));
    let two = Workers(NonZeroUsize::MIN.saturating_add(1));
    let (text, peak) = two.within(|| read_shared_slot(16));
    assert_eq!(
        text,
        "# 1 function resolved at runtime, 0 libraries loaded, from 16 callers\n\
         # resolved functions:\n  WriteProcessMemory\n"
    );
    assert_eq!(text, serial_text);
    assert!(
        peak <= serial_peak + SECOND_WORKER_BYTES,
        "two workers peaked at {peak} bytes, one at {serial_peak}"
    );
}

/// Returns the dynamic imports of [`shared_slot`]'s image, with the heap
/// the read peaked at.
///
/// # Arguments
///
/// * `count` - How many callers, at most 256.
fn read_shared_slot(count: usize) -> (String, usize) {
    let analyzed = || {
        let p = shared_slot(count);
        let a = Analysis::compute(&p);
        (p, a)
    };
    let o = Overlay::default();
    let (_, text, peak) = comparable(analyzed, |(p, a)| dynamic_imports_tsv(p, a, &o));
    (text, peak)
}

/// Returns an image naming one resolver slot 2,000 times.
///
/// The image holds 2,000 `GetProcAddress` symbols at one slot, as import
/// descriptors sharing their tables give, 1,024 `jmp [slot]` thunks, and
/// `count` callers passing one name, half through the slot and half
/// through a thunk.
///
/// # Arguments
///
/// * `count` - How many callers, at most 256.
fn shared_slot(count: usize) -> Program {
    let slot: usize = 0x4800;
    let mut bytes = vec![0xccu8; 0x5000];
    let thunks: Vec<usize> = (0..1024).map(|i| 0x1000 + i * 8).collect();
    for &at in &thunks {
        bytes[at..at + 2].copy_from_slice(&[0xff, 0x25]); // ASM: jmp [rip+disp]
        bytes[at + 2..at + 6].copy_from_slice(&lo32(from_usize(slot - (at + 6))).to_le_bytes());
    }
    let name: usize = 0x4100;
    bytes[name..name + 19].copy_from_slice(b"WriteProcessMemory\0");
    let callers: Vec<usize> = (0..count).map(|i| 0x3000 + i * 0x10).collect();
    for (i, &at) in callers.iter().enumerate() {
        let mut code = vec![0x31, 0xc9, 0x48, 0x8d, 0x15]; // ASM: xor ecx, ecx; lea rdx, [rip+disp]
        code.extend(lo32(from_usize(name - (at + 9))).to_le_bytes());
        if i % 2 == 0 {
            code.extend([0xff, 0x15]); // ASM: call [rip+disp]
            code.extend(lo32(from_usize(slot - (at + 15))).to_le_bytes());
        } else {
            code.push(0xe8); // ASM: call rel32
            code.extend(
                lo32(from_usize(thunks[i]).wrapping_sub(from_usize(at + 14))).to_le_bytes(),
            );
        }
        code.push(0xc3); // ASM: ret
        bytes[at..at + code.len()].copy_from_slice(&code);
    }
    let mut p = Program::raw(
        bytes,
        Arch::X86_64,
        0,
        Some(0x1000),
        vec![
            Section::mapped(".text", 0x1000, 0x1000, 0x3000, false, true),
            Section::mapped(".rdata", 0x4000, 0x4000, 0x1000, false, false),
        ],
    );
    p.symbols = (0..2000)
        .map(|_| Symbol {
            name: "KERNEL32.dll!GetProcAddress".to_owned(),
            addr: from_usize(slot),
            kind: SymbolKind::Import,
        })
        .collect();
    p.function_ranges = thunks
        .iter()
        .map(|&at| (from_usize(at), from_usize(at + 6)))
        .chain(
            callers
                .iter()
                .map(|&at| (from_usize(at), from_usize(at + 0x10))),
        )
        .collect();
    p
}
