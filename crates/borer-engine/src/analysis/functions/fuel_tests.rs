//! Tests of discovery's instruction budget across walker lanes.
//!
//! What is found when the budget runs out inside a wave may not depend on
//! how many lanes walk it; a raised cancel flag stops the walks as a
//! spent budget does; and a lane's walker keeps no more scratch than
//! [`VISITED_KEPT`] entries between walks, few decoders open, and
//! reads overlapping sections as every other lane does.

use std::num::NonZeroUsize;

use super::room::{Room, block_records, code_bytes};
use super::sets::AddrSet;
use super::walk::{CANCEL_STEPS, Known, VISITED_KEPT, Worker, walk_capped};
use super::{
    Analysis, BlockTerm, Cursors, GUESS_WALK_MAX, Lanes, OPEN_CURSORS_MAX, WALK_MAX, decode_at,
    decode_block, discover,
};
use crate::analysis::reads::Handle;
use crate::cancel::Cancel;
use crate::fxmap::{FxHashMap, FxHashSet};
use crate::isa::x86::Mnemonic;
use crate::num::from_usize;
use crate::program::{Arch, Program, Section, Symbol, SymbolKind};
use crate::progress::Workers;

/// Builds an entry that calls `leaves` leaves, each one `jmp` into a
/// shared run of `nops` `nop`s ending in a `ret`, so every leaf's walk
/// decodes the run again and costs `nops + 2` instructions.
///
/// The entry sits at `0x1000`, the leaves right after its `ret`, five
/// bytes each, and the run after the last leaf.
///
/// # Arguments
///
/// * `leaves` - How many leaves the entry calls.
/// * `nops` - How long the shared run is.
///
/// # Panics
///
/// When the image is too large to map.
fn sled(leaves: u32, nops: usize) -> Program {
    let (first, run) = (0x1000 + 5 * leaves + 1, 0x1000 + 10 * leaves + 1);
    let to = |opcode: u8, at: u32, target: u32| {
        let rel = target.wrapping_sub(at + 5).to_le_bytes();
        [opcode, rel[0], rel[1], rel[2], rel[3]]
    };
    let calls = (0..leaves).flat_map(|i| to(0xe8, 0x1000 + 5 * i, first + 5 * i)); // ASM: call leaf
    let jumps = (0..leaves).flat_map(|i| to(0xe9, first + 5 * i, run)); // ASM: jmp run
    let mut bytes = vec![0u8; 0x1000];
    bytes.extend(calls.chain([0xc3]).chain(jumps)); // ASM: ret after the calls
    bytes.resize(bytes.len() + nops, 0x90); // ASM: nop
    bytes.push(0xc3); // ASM: ret
    let size = u64::try_from(bytes.len() - 0x1000).expect("a small image");
    let text = Section::mapped(".text", 0x1000, 0x1000, size, false, true);
    Program::raw(bytes, Arch::X86_64, 0, Some(0x1000), vec![text])
}

/// Functions that share one long run stop being kept once they hold more
/// than the code can say unshared, and the analysis says it is incomplete.
///
/// Each of 200 functions jumps into one run of 20,000 conditional branches,
/// every one to the instruction after it. 84 KB of code allow 1,048,576
/// records. On arm and RISC-V one is an instruction, here a block with two
/// successors at most, and the walks start at the last function.
///
/// # Panics
///
/// When more is kept, or the cut is not told.
#[test]
fn functions_sharing_a_run_stop_at_the_room_there_is() {
    const LEAVES: u32 = 200;
    const LAST: u64 = 0x1000 + 4 * 199;
    let arm64: fn(u32) -> u32 = |off| 0x1400_0000 | (off / 4); // ASM: b run
    let arm: fn(u32) -> u32 = |off| 0xea00_0000 | ((off / 4).wrapping_sub(2) & 0xff_ffff); // ASM: b run
    let riscv: fn(u32) -> u32 = |off| (off << 20) | 0x6f; // ASM: j run
    for (arch, jump, next, ret, first) in [
        (Arch::Arm64, arm64, 0x5400_0020, 0xd65f_03c0, 0x1000), // ASM: b.eq next; ret
        (Arch::Arm, arm, 0x0aff_ffff, 0xe12f_ff1e, LAST),       // ASM: beq next; bx lr
        (Arch::RiscV64, riscv, 0x0005_0263, 0x0000_8067, LAST), // ASM: beqz a0, next; ret
    ] {
        let bytes: Vec<u8> = (0..LEAVES)
            .map(|k| jump(4 * (LEAVES - k)))
            .chain(std::iter::repeat_n(next, 20_000))
            .chain([ret])
            .flat_map(u32::to_le_bytes)
            .collect();
        let size = u64::try_from(bytes.len()).expect("a small image");
        let text = Section::mapped(".text", 0x1000, 0, size, false, true);
        let mut p = Program::raw(bytes, arch, 0, Some(0x1000), vec![text]);
        p.symbols = (0..u64::from(LEAVES))
            .map(|k| Symbol {
                name: format!("leaf_{k}"),
                addr: 0x1000 + 4 * k,
                kind: SymbolKind::Export,
            })
            .collect();
        let a = Analysis::compute(&p);
        let kept: usize = a.functions.iter().map(block_records).sum();
        assert!(a.incomplete, "{arch:?}");
        assert!(a.function(first).is_some(), "{arch:?}");
        assert!(kept <= 3 << 20, "{arch:?}: {kept}");
    }
}

/// A function whose walk was cut before its `ret` is not taken for one that
/// never returns, so the code after a call of it stays.
///
/// The first function ends in the call, right before the second. The second
/// goes on after its own.
///
/// # Panics
///
/// When the second function ends at its call, or the cut one is listed.
#[test]
fn a_cut_function_is_not_said_never_to_return() {
    const SECOND: u64 = 0x1008;
    const LONG: u64 = 0x1018;
    let filler = usize::try_from(WALK_MAX).expect("fits");
    let mut x86 = vec![0x0f, 0x1f, 0]; // ASM: nop
    x86.extend([0xe8, 0x10, 0, 0, 0]); // ASM: call long
    x86.extend([0xe8, 0x0b, 0, 0, 0]); // ASM: call long
    x86.extend([0xb8, 1, 0, 0, 0, 0xc3]); // ASM: mov eax, 1; ret
    x86.resize(0x18, 0xcc); // ASM: int3
    x86.resize(0x18 + filler, 0x90); // ASM: nop
    x86.push(0xc3); // ASM: ret
    let mut arm64 = vec![
        0x9100_0400, // ASM: add x0, x0, #1
        0x9400_0005, // ASM: bl long
        0x9400_0004, // ASM: bl long
        0x5280_0020, // ASM: mov w0, #1
        0xd65f_03c0, // ASM: ret
        0xd65f_03c0, // ASM: ret
    ];
    arm64.resize(6 + filler, 0x9100_0400); // ASM: add x0, x0, #1
    arm64.push(0xd65f_03c0_u32); // ASM: ret
    let arm64 = arm64.into_iter().flat_map(u32::to_le_bytes).collect();
    for (arch, code) in [(Arch::X86_64, x86), (Arch::Arm64, arm64)] {
        let size = from_usize(code.len());
        let text = Section::mapped(".text", 0x1000, 0, size, false, true);
        let mut p = Program::raw(code, arch, 0, Some(0x1000), vec![text]);
        p.symbols = [0x1000, SECOND, LONG]
            .map(|addr| Symbol {
                name: format!("at_{addr:x}"),
                addr,
                kind: SymbolKind::Export,
            })
            .into();
        let a = Analysis::compute(&p);
        assert!(a.cut_walks.iter().eq([&LONG]), "{arch:?}");
        let second = a.function(SECOND).expect("a declared function");
        assert_eq!(second.instr_count, 3, "{arch:?}");
        assert!(!a.noreturn.contains(&LONG), "{arch:?}");
    }
}

/// The room tells which functions were not read whole: one cut at its cap
/// until a later walk of it is whole, one it refused, the one the walks ended
/// in, and after that every one they had not reached.
///
/// # Panics
///
/// When a function read whole is told so, or another is not.
#[test]
fn the_room_tells_what_was_not_read_whole() {
    let p = sled(1, 1);
    let mut room = Room::of(&p);
    assert!(room.keep(1, 10, false) && room.keep(2, 10, true));
    assert_eq!([1, 2, 3].map(|e| room.read_short(e)), [false, true, false]);
    assert!(room.keep(2, 10, false) && !room.read_short(2));
    assert!(!room.keep(3, usize::MAX, false));
    assert_eq!([1, 3, 4].map(|e| room.read_short(e)), [false, true, true]);
    let mut spent = Room::of(&p);
    assert!(spent.keep(1, 10, false) && spent.keep(2, 10, false));
    spent.end(2);
    spent.end(1);
    assert_eq!([1, 2, 3].map(|e| spent.read_short(e)), [false, true, true]);
}

/// A walk made again past its first cap is whole, wherever it stands among
/// the ones made again with it.
///
/// Seven arm64 functions of one block, six of them past the 1,024
/// instructions a walk decodes at first.
///
/// # Panics
///
/// When a function is missing or cut.
#[test]
fn walks_past_the_first_cap_are_whole() {
    let lengths = [5_000, 1_024, 9, 1_025, 6_000, 7_000, 8_000];
    let (mut code, mut symbols) = (Vec::new(), Vec::new());
    for len in lengths {
        let at = 0x1000 + 4 * u64::try_from(code.len()).expect("a small image");
        symbols.push(Symbol {
            name: format!("run_{len}"),
            addr: at,
            kind: SymbolKind::Export,
        });
        code.extend(std::iter::repeat_n(0x9100_0400_u32, len)); // ASM: add x0, x0, #1
        code.push(0xd65f_03c0); // ASM: ret
    }
    let bytes: Vec<u8> = code.into_iter().flat_map(u32::to_le_bytes).collect();
    let size = u64::try_from(bytes.len()).expect("a small image");
    let text = Section::mapped(".text", 0x1000, 0, size, false, true);
    let mut p = Program::raw(bytes, Arch::Arm64, 0, Some(0x1000), vec![text]);
    p.symbols = symbols;
    let a = Analysis::compute(&p);
    assert!(!a.incomplete);
    let counts = a.functions.iter().map(|f| f.instr_count - 1);
    assert!(counts.eq(lengths), "{:?}", a.functions.len());
}

/// Functions of one instruction stop being kept too: each holds more than
/// its one block.
///
/// Two sections map 60,000 `ret`s, each declared a function. The code allows
/// 1,048,576 records, and a function counts for nine.
///
/// # Panics
///
/// When more functions are kept, or the cut is not told.
#[test]
fn tiny_functions_stop_at_the_room_there_is() {
    let sections = vec![
        Section::mapped(".a", 0x1_0000, 0, 60_000, false, true),
        Section::mapped(".b", 0x2_0000, 0, 60_000, false, true),
    ];
    let mut p = Program::raw(vec![0xc3; 60_000], Arch::X86_64, 0, None, sections); // ASM: ret
    p.function_ranges = [0x1_0000, 0x2_0000]
        .into_iter()
        .flat_map(|at| (at..at + 60_000).map(|va| (va, va + 1)))
        .collect();
    let a = Analysis::compute(&p);
    assert!(a.incomplete);
    assert_eq!(a.functions.len(), 116_508);
}

/// A lane hands back a guess that ran too long, holding nothing, and walks
/// the next one of its stripe on the budget it had.
///
/// # Panics
///
/// When a guess is missing, or holds what its walk found.
#[test]
fn a_lane_hands_back_an_overlong_guess_empty() {
    let p = sled(3, 100_000);
    let batch = [0x1010, 0x1015, 0x101a];
    let guessed = batch.into_iter().collect();
    with_known(&p, |known| {
        let known = Known {
            guessed: &guessed,
            ..*known
        };
        Handle::scope(|here| {
            std::thread::scope(|scope| {
                let lanes = Lanes::start(scope, 2, here, &p, 64, &known);
                let sent = lanes.send(&batch, 2, GUESS_WALK_MAX);
                let walks = lanes.recv(batch.len(), 2, &sent);
                assert_eq!(walks.iter().flatten().count(), 3);
                for (walked, spent) in walks.iter().flatten() {
                    assert!(walked.overlong && *spent == GUESS_WALK_MAX);
                    assert!(walked.recs.is_empty() && walked.func.blocks.is_empty());
                }
                lanes.stop();
            });
        });
    });
}

/// A guess of few instructions whose switches hold more cases than a guess may
/// hold instructions is walked whole.
///
/// Twenty 32-bit switches dispatch through one table of 4,096 cases.
///
/// # Panics
///
/// When the walk is cut, or a table is left out.
#[test]
fn a_guess_with_many_cases_is_not_overlong() {
    let unit = [
        0x3d, 0xff, 0x0f, 0x00, 0x00, // ASM: cmp eax, 4095
        0x77, 0x07, // ASM: ja next
        0xff, 0x24, 0x85, 0x00, 0x20, 0x00, 0x00, // ASM: jmp [eax*4+0x2000]
    ];
    let mut bytes = vec![0x55]; // ASM: push ebp
    bytes.extend(unit.repeat(20));
    bytes.resize(0x1000, 0xc3); // ASM: ret
    bytes.extend(0x1200u32.to_le_bytes().repeat(4_096));
    let sections = vec![
        Section::mapped(".text", 0x1000, 0, 0x1000, false, true),
        Section::mapped(".rodata", 0x2000, 0x1000, 0x4000, false, false),
    ];
    let p = Program::raw(bytes, Arch::X86, 0, Some(0x1000), sections);
    let guessed = [0x1000].into_iter().collect();
    with_known(&p, |known| {
        let known = Known {
            guessed: &guessed,
            ..*known
        };
        let walked = walk_capped(&mut Worker::new(&p, 32, u64::MAX), 0x1000, &known);
        assert!(!walked.overlong);
        assert_eq!((walked.recs.len(), walked.tables.len()), (63, 20));
    });
}

/// A lane hands back a function known to start where it does whole up to its
/// cap, marked, and charges it to the budget.
///
/// # Panics
///
/// When a walk is missing, unmarked or empty, or goes past the cap.
#[test]
fn a_lane_hands_back_an_overlong_function_cut_at_its_cap() {
    let p = sled(2, 300_000);
    with_known(&p, |known| {
        Handle::scope(|here| {
            std::thread::scope(|scope| {
                let lanes = Lanes::start(scope, 2, here, &p, 64, known);
                let sent = lanes.send(&[0x100b, 0x1010], 2, 2 * WALK_MAX);
                let walks = lanes.recv(2, 2, &sent);
                assert_eq!(walks.iter().flatten().count(), 2);
                for (walked, spent) in walks.iter().flatten() {
                    assert!(walked.overlong);
                    assert_eq!(
                        (*spent, from_usize(walked.recs.len())),
                        (WALK_MAX, WALK_MAX)
                    );
                }
                lanes.stop();
            });
        });
    });
}

/// Sections that map one stretch of the file count its bytes once.
///
/// # Panics
///
/// When a byte is counted twice, or one outside code is.
#[test]
fn code_mapped_twice_is_counted_once() {
    let sections = vec![
        Section::mapped(".a", 0x1000, 0, 0x100, false, true),
        Section::mapped(".b", 0x2000, 0, 0x100, false, true),
        Section::mapped(".c", 0x3000, 0x80, 0x100, false, true),
        Section::mapped(".d", 0x4000, 0x200, 0x1000, false, true),
        Section::mapped(".data", 0x6000, 0x180, 0x40, true, false),
    ];
    let p = Program::raw(vec![0xc3; 0x300], Arch::X86_64, 0, None, sections); // ASM: ret
    assert_eq!(code_bytes(&p), 0x180 + 0x100);
}

/// Discovery finds the same functions, cut at the same instruction, on one
/// lane and on many, when the budget runs out inside a wave.
///
/// The budget is two million instructions. With 128 leaves of 40,002 it
/// runs out in the wave's first batch; with 300 of 30,002 in its second,
/// which the lanes walk while the first is committed. One walker takes the
/// leaves in order from the one budget, so the last leaf it reaches is cut
/// short and the leaves after it are never walked. Every lane once walked
/// its share of a batch from the whole budget left, so eight lanes found
/// eight leaves cut short and more whole ones than one walker did.
///
/// # Panics
///
/// When the budget does not run out, or a lane count finds other
/// functions than one walker.
#[test]
fn spent_fuel_cuts_the_same_walks_at_any_lane_count() {
    for (leaves, nops) in [(128, 40_000), (300, 30_000)] {
        let p = sled(leaves, nops);
        let found = |lanes: usize| {
            let a = discover(&p, 64, lanes);
            let sizes: Vec<(u64, usize)> = a
                .functions
                .iter()
                .map(|f| (f.entry, f.instr_count))
                .collect();
            let all = format!("{:?}", (&a.functions, &a.xrefs));
            (a.incomplete, sizes, all)
        };
        let one = found(1);
        assert!(one.0, "{leaves} leaves fit the budget");
        for lanes in [2, 8, 64] {
            let many = found(lanes);
            assert_eq!((many.0, &many.1), (one.0, &one.1), "{lanes} lanes");
            assert!(many.2 == one.2, "{leaves} leaves on {lanes} lanes");
        }
    }
}

/// Discovery of arm64 code finds the same functions, cut at the same
/// instruction, on one core and on many, when the budget runs out inside a
/// batch.
///
/// The budget is two million instructions. Each of 128 exports is a jump into
/// one run of 40,000 instructions, and the walks past the budget are not kept.
///
/// # Panics
///
/// When the budget does not run out, or a core count finds other functions
/// than one core.
#[test]
fn spent_fuel_cuts_the_same_arm64_walks_at_any_core_count() {
    const LEAVES: u32 = 128;
    let bytes: Vec<u8> = (0..LEAVES)
        .map(|k| 0x1400_0000 | (LEAVES - k)) // ASM: b run
        .chain(std::iter::repeat_n(0x9100_0400, 40_000)) // ASM: add x0, x0, #1
        .chain([0xd65f_03c0]) // ASM: ret
        .flat_map(u32::to_le_bytes)
        .collect();
    let size = u64::try_from(bytes.len()).expect("a small image");
    let text = Section::mapped(".text", 0x1000, 0, size, false, true);
    let mut p = Program::raw(bytes, Arch::Arm64, 0, Some(0x1000), vec![text]);
    p.symbols = (0..u64::from(LEAVES))
        .map(|k| Symbol {
            name: format!("leaf_{k}"),
            addr: 0x1000 + 4 * k,
            kind: SymbolKind::Export,
        })
        .collect();
    let found = |cores: usize| {
        let cores = NonZeroUsize::new(cores).expect("a core");
        let a = Workers(cores).within(|| Analysis::compute(&p));
        (a.incomplete, format!("{:?}", (&a.functions, &a.xrefs)))
    };
    let one = found(1);
    assert!(one.0, "the leaves fit the budget");
    for cores in [2, 8] {
        assert!(found(cores) == one, "{cores} cores");
    }
}

/// Discovery under a raised cancel flag takes no walk and says it is
/// incomplete, on one lane and on many, where the same image under no
/// flag finds the entry and every leaf.
///
/// # Panics
///
/// When a walk runs past the raised flag, or the unraised run misses a
/// function.
#[test]
fn a_raised_flag_stops_discovery_before_its_first_walk() {
    let p = sled(300, 4);
    let whole = discover(&p, 64, 1);
    assert_eq!((whole.functions.len(), whole.incomplete), (301, false));
    let flag = Cancel::new();
    flag.raise();
    for lanes in [1, 8] {
        let cut = flag.within(|| discover(&p, 64, lanes));
        assert_eq!(
            (cut.functions.len(), cut.incomplete),
            (0, true),
            "{lanes} lanes"
        );
    }
}

/// An analysis cut by a raised flag is handed back as none.
///
/// Never as the partial one, while [`crate::analysis::Analysis::compute`]
/// under the same flag runs whole; and under a flag never raised the
/// analysis is the one `compute` makes.
///
/// # Panics
///
/// When a cut analysis is handed back, or one run differs from another.
#[test]
fn a_cut_analysis_is_none_and_an_uncut_one_is_unchanged() {
    let p = sled(300, 4);
    let flag = Cancel::new();
    let shown = |a: &Analysis| format!("{:?}", (&a.functions, &a.xrefs));
    let whole = shown(&Analysis::compute(&p));
    let uncut = flag.within(|| Analysis::try_compute_with(&p, std::sync::Arc::default()));
    assert_eq!(uncut.as_ref().map(shown), Some(whole.clone()));
    flag.raise();
    assert!(
        flag.within(|| Analysis::try_compute_with(&p, std::sync::Arc::default()))
            .is_none()
    );
    assert_eq!(shown(&flag.within(|| Analysis::compute(&p))), whole);
}

/// Runs `test` with what a walk reads when no start, exit or guess is known.
///
/// # Arguments
///
/// * `p` - The image.
/// * `test` - The test.
fn with_known(p: &Program, test: impl FnOnce(&Known<'_>)) {
    let (starts, noreturn) = (AddrSet::new(p), AddrSet::new(p));
    let (none, roots) = (FxHashSet::default(), FxHashMap::default());
    test(&Known {
        starts: &starts,
        noreturn: &noreturn,
        noreturn_slots: &none,
        status_exits: &none,
        extra_roots: &roots,
        reloc_sites: None,
        guessed: &none,
    });
}

/// A walk under a raised flag ends within [`CANCEL_STEPS`] instructions and
/// spends its budget, and a lane hands in none of the walks it cuts.
///
/// The lanes' budget covers both leaves, which they walk whole under no flag.
///
/// # Panics
///
/// When a walk runs on, or a lane hands in one cut short.
#[test]
fn a_raised_flag_ends_a_walk_under_way() {
    let p = sled(2, 100_000);
    let budget = 10 * CANCEL_STEPS + 100;
    let flag = Cancel::new();
    with_known(&p, |known| {
        let on_lanes = || {
            Handle::scope(|here| {
                std::thread::scope(|scope| {
                    let lanes = Lanes::start(scope, 2, here, &p, 64, known);
                    let sent = lanes.send(&[0x100b, 0x1010], 2, 100 * budget);
                    let walks = lanes.recv(2, 2, &sent);
                    lanes.stop();
                    walks
                        .iter()
                        .map(|w| w.as_ref().map(|(_, spent)| *spent))
                        .collect::<Vec<_>>()
                })
            })
        };
        assert_eq!(flag.within(on_lanes), [Some(100_002), Some(100_002)]);
        flag.raise();
        assert_eq!(flag.within(on_lanes), [None, None]);
        flag.within(|| {
            let mut worker = Worker::new(&p, 64, budget);
            let walked = walk_capped(&mut worker, 0x100b, known);
            assert_eq!((walked.func.instr_count, worker.fuel), (100, 0));
        });
    });
}

/// A walker that walked a function of 100,002 instructions keeps its
/// scratch set empty and shrunk to [`VISITED_KEPT`] entries, not the
/// capacity the walk grew it to.
///
/// # Panics
///
/// When the leaf is not walked whole or the set keeps its grown capacity.
#[test]
fn a_walker_shrinks_its_scratch_set_after_a_long_walk() {
    let p = sled(1, 100_000);
    with_known(&p, |known| {
        let mut worker = Worker::new(&p, 64, u64::MAX);
        walk_capped(&mut worker, 0x1006, known);
        assert_eq!(u64::MAX - worker.fuel, 100_002);
        assert!(worker.visited.is_empty());
        let kept = worker.visited.capacity();
        assert!(kept < 2 * VISITED_KEPT, "kept {kept} entries of capacity");
    });
}

/// A walker keeps at most [`OPEN_CURSORS_MAX`] decoders open however many
/// sections it reads, and one it closed reads the same once opened again.
///
/// Section `k` of 20 holds `mov al, k; ret`.
///
/// # Panics
///
/// When a decode reads another section's bytes, or more decoders stay open.
#[test]
fn a_walker_closes_decoders_past_the_cap_and_reads_the_same() {
    let sections = (0..20)
        .map(|k| Section::mapped(".code", 0x1000 + 0x10 * k, 3 * k, 3, false, true))
        .collect();
    let bytes = (0..20).flat_map(|k| [0xb0, k, 0xc3]).collect(); // ASM: mov al, k; ret
    let p = Program::raw(bytes, Arch::X86_64, 0, Some(0x1000), sections);
    let mut cursors = Cursors::new(&p, 64);
    for k in (0..20u8).chain([0, 19, 0, 7, 19]) {
        let va = 0x1000 + 0x10 * u64::from(k);
        let read = cursors.decode(va).expect("the section is code");
        assert_eq!((read.ip(), read.immediate8()), (va, k));
        let offsets = cursors.constant_offsets(&read).expect("decoded last");
        assert_eq!(offsets.immediate_offset(), 1, "{va:#x}");
        assert!(cursors.open.len() <= OPEN_CURSORS_MAX);
        assert!(cursors.decode(va + 3).is_none());
    }
}

/// Where two code sections overlap, every lane count reads the bytes of the
/// one [`Program::section_at`] gives, whichever a walker met first.
///
/// `.a` is all `ret` and lies inside `.b`, pairs of `nop; ret`. The first and
/// the last function lie in `.b` alone and 62 where both do, so a lane that
/// walked one of the two before the others read `.b` for them too.
///
/// # Panics
///
/// When a lane count finds what one lane does not, or a function reads other
/// bytes than [`decode_block`] or [`decode_at`].
#[test]
fn overlapping_code_reads_the_same_on_any_lane_count() {
    let mut bytes = vec![0xc3; 0x2000]; // ASM: ret
    bytes.extend([0x90, 0xc3].repeat(0x1c00)); // ASM: nop; ret
    let sections = vec![
        Section::mapped(".a", 0x1000, 0, 0x2000, false, true),
        Section::mapped(".b", 0x0800, 0x2000, 0x3800, false, true),
    ];
    let mut p = Program::raw(bytes, Arch::X86_64, 0, None, sections);
    p.symbols = [0x0800, 0x3800]
        .into_iter()
        .chain((0..62).map(|k| 0x2000 + 16 * k))
        .map(|addr| Symbol {
            name: format!("f_{addr:x}"),
            addr,
            kind: SymbolKind::Export,
        })
        .collect();
    let one = discover(&p, 64, 1);
    for f in &one.functions {
        let read: usize = f.blocks.iter().map(|b| decode_block(&p, 64, b).len()).sum();
        assert_eq!(f.instr_count, read, "{:#x}", f.entry);
    }
    let shared = one
        .functions
        .iter()
        .filter(|f| (0x1000..0x3000).contains(&f.entry));
    let rets = shared.map(|f| (decode_at(&p, 64, f.entry), f.instr_count));
    let rets: Vec<_> = rets.map(|(i, n)| (i.map(|i| i.mnemonic()), n)).collect();
    assert!(rets.len() >= 62, "{} functions", rets.len());
    assert!(
        rets.iter().all(|r| *r == (Some(Mnemonic::Ret), 1)),
        "{rets:?}"
    );
    let shown = |a: &Analysis| format!("{:?}", (&a.functions, &a.xrefs));
    for lanes in [2, 16] {
        assert!(
            shown(&discover(&p, 64, lanes)) == shown(&one),
            "{lanes} lanes"
        );
    }
}

/// Of two sections that start at one address, the longer answers past the
/// end of the one declared first, whichever a walker reads first.
///
/// # Panics
///
/// When a decode differs from one made afresh, or reads the wrong section.
#[test]
fn a_longer_section_at_the_same_start_answers_past_the_first() {
    let bytes = vec![0x90, 0x90, 0xc3, 0xc3, 0xc3, 0xc3]; // ASM: nop; nop, then ret four times
    let sections = vec![
        Section::mapped(".first", 0x1000, 0, 2, false, true),
        Section::mapped(".second", 0x1000, 2, 4, false, true),
    ];
    let p = Program::raw(bytes, Arch::X86_64, 0, Some(0x1000), sections);
    for order in [[0x1000, 0x1001, 0x1003], [0x1003, 0x1001, 0x1000]] {
        let mut cursors = Cursors::new(&p, 64);
        for va in order {
            let read = cursors.decode(va).expect("both sections are code");
            assert_eq!(Some(read), decode_at(&p, 64, va), "{va:#x}");
            assert_eq!(read.mnemonic() == Mnemonic::Nop, va < 0x1002, "{va:#x}");
        }
        assert!(cursors.decode(0x1004).is_none());
    }
}

/// A block ends where another section takes over, so what reads a block's
/// bytes reads what the walk read.
///
/// `.inner`, declared first, holds `0x1040..0x1048` inside `.outer`, and
/// loads `0x2000` where `.outer` loads `0x2008`. The walk falls into it from
/// 64 `nop`s of `.outer`.
///
/// # Panics
///
/// When the block does not end at `0x1040`, or a reader loads `0x2008`.
#[test]
fn a_block_ends_where_another_section_takes_over() {
    let mut bytes = vec![0x48, 0x8d, 0x05, 0xb9, 0x0f, 0, 0, 0xc3]; // ASM: lea rax, [0x2000]; ret
    bytes.resize(0x48, 0x90); // ASM: nop
    bytes.extend([0x48, 0x8d, 0x05, 0xc1, 0x0f, 0, 0, 0xc3]); // ASM: lea rax, [0x2008]; ret
    bytes.resize(0x118, 0xcc); // ASM: int3
    let sections = vec![
        Section::mapped(".inner", 0x1040, 0, 8, false, true),
        Section::mapped(".outer", 0x1000, 8, 0x100, false, true),
        Section::mapped(".data", 0x2000, 0x108, 0x10, true, false),
    ];
    let p = Program::raw(bytes, Arch::X86_64, 0, Some(0x1000), sections);
    let a = discover(&p, 64, 1);
    let f = a.functions.first().expect("the entry is a function");
    let cut: Vec<_> = f
        .blocks
        .iter()
        .map(|b| (b.start, b.end, b.term, b.successors.to_vec()))
        .collect();
    assert_eq!(
        cut,
        [
            (0x1000, 0x1040, BlockTerm::Fall, vec![0x1040]),
            (0x1040, 0x1048, BlockTerm::Ret, vec![]),
        ]
    );
    assert_eq!(a.xrefs.get(&0x2000).map(Vec::len), Some(1));
    assert!(!a.xrefs.contains_key(&0x2008));
    let loads: Vec<u64> = f
        .blocks
        .iter()
        .flat_map(|b| decode_block(&p, 64, b))
        .filter(|i| i.mnemonic() == Mnemonic::Lea)
        .map(|i| i.memory_displacement64())
        .collect();
    assert_eq!(loads, [0x2000]);
}
