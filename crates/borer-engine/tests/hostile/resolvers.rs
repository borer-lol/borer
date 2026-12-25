//! The dynamic-imports read stays small on an import table that names one
//! resolver slot thousands of times.

use std::num::NonZeroUsize;

use borer_engine::analysis::render::dynamic_imports_tsv;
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
