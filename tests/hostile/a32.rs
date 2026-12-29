//! ARM32 code shaped to make function discovery do more than linear work.

use std::path::PathBuf;

use borer_engine::analysis::decompile::decompile;
use borer_engine::analysis::{Analysis, Overlay};
use borer_engine::program::{Arch, Program};

use super::heap::{assert_scales, comparable, measured, serial, timed};
use super::shapes::{ENTRY, image};

/// Where `.text` is mapped.
const TEXT_VA: u64 = 0x8000;
/// The file offset of `.text`: past the file header and one program
/// header.
const TEXT_AT: usize = 0x60;

/// Seconds an analysis here may take before the test fails; a fixed one
/// takes a few, the quadratic ones it stands for took hours.
const BOUND_SECS: u64 = 120;

/// Most heap the longer of two runs of flag setters may take beyond the
/// shorter, in bytes.
///
/// A run whose flags double at each step holds some 200,000 nodes at its
/// longer size, twice over, and a node takes tens of bytes.
const FLAGS_HEAP_SPARE: usize = 4 << 20;

/// Returns a stripped 32-bit little-endian `EM_ARM` executable holding
/// `code` as `.text`, entered in Thumb at byte `entry` of it.
///
/// # Arguments
///
/// * `code` - The bytes of `.text`.
/// * `entry` - The entry's offset into `code`.
fn thumb_image(code: &[u8], entry: usize) -> Vec<u8> {
    let names = b"\0.text\0.shstrtab\0";
    let names_at = TEXT_AT + code.len();
    let headers_at = (names_at + names.len()).next_multiple_of(4);
    let mut b = vec![0u8; headers_at + 3 * 40];
    let mut le = |at: usize, v: u64, n: usize| b[at..at + n].copy_from_slice(&v.to_le_bytes()[..n]);
    let wide = |v: usize| u64::try_from(v).expect("fits");
    for (at, v, n) in [
        (0, 0x0001_0101_464c_457f, 8),
        (16, 2, 2),
        (18, 40, 2),
        (20, 1, 4),
        (24, (TEXT_VA + wide(entry)) | 1, 4),
        (28, 52, 4),
        (32, wide(headers_at), 4),
        (36, 0x0500_0400, 4),
        (40, 52, 2),
        (42, 32, 2),
        (44, 1, 2),
        (46, 40, 2),
        (48, 3, 2),
        (50, 2, 2),
        (52, 1, 4),
        (56, wide(TEXT_AT), 4),
        (60, TEXT_VA, 4),
        (64, TEXT_VA, 4),
        (68, wide(code.len()), 4),
        (72, wide(code.len()), 4),
        (76, 5, 4),
        (80, 4, 4),
    ] {
        le(at, v, n);
    }
    let text = [
        1,
        1,
        6,
        TEXT_VA,
        wide(TEXT_AT),
        wide(code.len()),
        0,
        0,
        2,
        0,
    ];
    let shstr = [7, 3, 0, 0, wide(names_at), wide(names.len()), 0, 0, 1, 0];
    for (k, row) in [text, shstr].iter().enumerate() {
        for (j, v) in row.iter().enumerate() {
            le(headers_at + 40 * (k + 1) + 4 * j, *v, 4);
        }
    }
    b[TEXT_AT..names_at].copy_from_slice(code);
    b[names_at..names_at + names.len()].copy_from_slice(names);
    b
}

/// A chain of a hundred thousand jumps, each to the next instruction, past
/// a called function, does not make tail-call promotion quadratic.
///
/// Every jump of the chain targets code that follows the end of other code
/// and lies past another start, so each is a candidate tail call. Weighing
/// one rebuilt the walk's predecessors and followed everything the target
/// reaches; over every target of the chain that was some ten billion steps
/// and the load hung. The candidates per round are capped and their work
/// is charged to the discovery's fuel, so the analysis returns, finding no
/// more functions than the rounds can promote.
#[test]
fn a_chain_of_jumps_past_a_start_stays_bounded() {
    let _serial = serial();
    /// Jumps in the chain.
    const JUMPS: usize = 1 << 17;
    let mut halves: Vec<u16> = vec![
        0xf000, 0xf801, // ASM: bl 0x6
        0xe000, // ASM: b 0x8
        0x4770, // ASM: bx lr
    ];
    halves.extend(std::iter::repeat_n(0xe7ff, JUMPS));
    halves.push(0x4770);
    let (entry, count) = analyze_bounded("chain.elf", &halves, 0);
    assert!(entry, "the entry is a function");
    assert!(count <= 2 + 4 * 1024, "{count} functions");
}

/// Analyzes a Thumb image on a thread of its own and waits at most
/// [`BOUND_SECS`] for it.
///
/// A quadratic discovery then fails the test instead of hanging it. The
/// thread frees the analysis before it answers, so no heap it held is
/// freed while a later test measures its own.
///
/// # Arguments
///
/// * `name` - The file name.
/// * `halves` - The halfwords of `.text`.
/// * `entry` - The entry's offset into `.text`, in bytes.
///
/// # Returns
///
/// Whether the entry is a function, and how many functions were found.
///
/// # Panics
///
/// When the analysis takes longer than [`BOUND_SECS`].
fn analyze_bounded(name: &str, halves: &[u16], entry: usize) -> (bool, usize) {
    let code: Vec<u8> = halves.iter().flat_map(|h| h.to_le_bytes()).collect();
    let p = Program::from_bytes(PathBuf::from(name), thumb_image(&code, entry)).expect("parses");
    let at = TEXT_VA + u64::try_from(entry).expect("fits");
    let (send, done) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let a = Analysis::compute(&p);
        let found = (a.function(at).is_some(), a.functions.len());
        drop(a);
        drop(p);
        send.send(found).expect("the test waits");
    });
    done.recv_timeout(std::time::Duration::from_secs(BOUND_SECS))
        .expect("the analysis ends within the bound")
}

/// Returns the two halfwords of a Thumb `b.w` (`link` false) or `bl`
/// (`link` true) at `from` to `to`, both offsets into `.text`.
///
/// # Arguments
///
/// * `from` - The instruction's offset.
/// * `to` - The target's offset.
/// * `link` - Whether it is a `bl`.
fn branch(from: usize, to: usize, link: bool) -> [u16; 2] {
    let wide = |v: usize| i64::try_from(v).expect("fits");
    let off = wide(to) - wide(from) - 4;
    let bit = |n: u32| u16::try_from((off >> n) & 1).expect("one bit");
    let s = bit(24);
    let j1 = (bit(23) ^ s) ^ 1;
    let j2 = (bit(22) ^ s) ^ 1;
    let imm10 = u16::try_from((off >> 12) & 0x3ff).expect("ten bits");
    let imm11 = u16::try_from((off >> 1) & 0x7ff).expect("eleven bits");
    let base = if link { 0xd000 } else { 0x9000 };
    [
        0xf000 | (s << 10) | imm10,
        base | (j1 << 13) | (j2 << 11) | imm11,
    ]
}

/// A hundred thousand functions that each tail-call one body do not make
/// weighing that body quadratic.
///
/// The body is held by every caller's walk, and telling which of them run
/// through another's entry compared every holder with every other: ten
/// billion lookups for one target, between two checks of the fuel. A body
/// held by more walks than a cap allows is not weighed at all.
#[test]
fn many_walks_holding_one_tail_stay_bounded() {
    let _serial = serial();
    /// Functions tail-calling the body.
    const CALLERS: usize = 100_000;
    let mut halves: Vec<u16> = vec![
        0x4770, // ASM: bx lr
        0xb000, // ASM: add sp, #0
        0x4770, // ASM: bx lr
        0xb508, // ASM: push {r3, lr}
    ];
    let entry = 6;
    let first = entry + 2 + 4 * (CALLERS + 1) + 2;
    halves.extend(branch(entry + 2, 0, true));
    for k in 0..CALLERS {
        halves.extend(branch(entry + 6 + 4 * k, first + 4 * k, true));
    }
    halves.push(0xbd08);
    for k in 0..CALLERS {
        halves.extend(branch(first + 4 * k, 2, false));
    }
    let (found, count) = analyze_bounded("holders.elf", &halves, entry);
    assert!(found, "the entry is a function");
    assert!(count >= CALLERS, "{count} functions");
}

/// Functions that each jump back over every guessed function do not make looking
/// for guesses inside them quadratic.
///
/// Each caller's walk holds itself and the body at the start of the code, and each
/// guess between the two was looked up in it.
#[test]
fn many_walks_spanning_many_guesses_stay_linear() {
    let _serial = serial();
    assert_scales("spanned guesses", 8_000, 8, 24, |count| {
        let mut halves: Vec<u16> = vec![
            0x4770, // ASM: bx lr
            0xb000, // ASM: add sp, #0
            0x4770, // ASM: bx lr
        ];
        for _ in 0..count {
            halves.extend([
                0xb500, // ASM: push {lr}
                0xbd00, // ASM: pop {pc}
            ]);
        }
        let entry = 2 * halves.len();
        let first = entry + 2 + 4 * (count + 1) + 2;
        halves.push(0xb508); // ASM: push {r3, lr}
        halves.extend(branch(entry + 2, 0, true));
        for k in 0..count {
            halves.extend(branch(entry + 6 + 4 * k, first + 4 * k, true));
        }
        halves.push(0xbd08); // ASM: pop {r3, pc}
        for k in 0..count {
            halves.extend(branch(first + 4 * k, 2, false));
        }
        let ((found, functions), took) = timed(|| analyze_bounded("spans.elf", &halves, entry));
        assert!(found, "the entry is a function");
        assert!(functions > 2 * count, "{functions} functions");
        took
    });
}

/// A walk dense in jump tables does not look each table up by scanning
/// them all.
///
/// Eighty-seven thousand bounded `tbb` dispatches fill one walk to its cap
/// behind a jump that a `pop` gives back the frame for; reading the
/// walk's stack depth and edges scanned every table at every instruction,
/// some twenty billion steps.
#[test]
fn a_walk_dense_in_jump_tables_stays_bounded() {
    let _serial = serial();
    /// Dispatch blocks behind the jump.
    const BLOCKS: usize = 87_000;
    let mut halves: Vec<u16> = vec![0x4770]; // ASM: bx lr
    for _ in 0..BLOCKS {
        halves.extend([
            0x2801, // ASM: cmp r0, #1
            0xd802, // ASM: bhi.n (the next block)
            0xe8df, 0xf000, // ASM: tbb [pc, r0]
            0x0101, // ASM: .byte 1, 1
        ]);
    }
    halves.push(0x4770);
    let entry = 2 * halves.len();
    halves.extend([
        0xb410, // ASM: push {r4}
        0xbc10, // ASM: pop {r4}
    ]);
    halves.extend(branch(entry + 4, 2, false));
    let (found, _) = analyze_bounded("tables.elf", &halves, entry);
    assert!(found, "the entry is a function");
}

/// A sled of calls into the jumper's own code does not make telling
/// whether a jump steps over a start quadratic.
///
/// Fifty thousand units each call the `pop {pc}` the walk then falls into
/// and branch on to the next unit: every call target is a start the walk
/// runs through, and every branch target a candidate tail call past them.
/// Each candidate asked about every start between the entry and itself,
/// over a billion steps before the fuel was charged.
#[test]
fn a_sled_of_calls_into_the_jumper_stays_bounded() {
    let _serial = serial();
    /// Units in the sled.
    const UNITS: usize = 50_000;
    let mut halves: Vec<u16> = Vec::with_capacity(5 * UNITS + 1);
    for k in 0..UNITS {
        let at = 10 * k;
        halves.extend(branch(at, at + 6, true));
        halves.extend([
            0xbf08, // ASM: it eq
            0xbd00, // ASM: popeq {pc}
            0xd0ff, // ASM: beq (the next unit)
        ]);
    }
    halves.push(0x4770);
    let (found, _) = analyze_bounded("sled.elf", &halves, 0);
    assert!(found, "the entry is a function");
}

/// Most heap the analysis of [`many_holders_spanning_many_starts_stay_small`]'s
/// image may take: what its functions need, not one set of starts per walk.
const SPAN_HEAP: usize = 8 << 20;

/// Many walks that share a tail target across a span of starts do not each
/// keep a set of those starts.
///
/// Five hundred and twelve wrappers jump to eight bodies past a thousand
/// starts, sixty-four to each. Weighing a shared target built, for every
/// holder, the set of starts its span steps over and kept it to the end of
/// the round, though only a target one walk holds reads it: half a million
/// entries for a ten kilobyte file.
#[test]
fn many_holders_spanning_many_starts_stay_small() {
    let _serial = serial();
    /// Wrappers, a multiple of [`TARGETS`].
    const WRAPPERS: usize = 512;
    /// Starts the wrappers' spans cross.
    const MIDDLE: usize = 1000;
    /// Bodies the wrappers jump to.
    const TARGETS: usize = 8;
    let calls = WRAPPERS + MIDDLE;
    let wrappers = 2 + 4 * calls + 2;
    let middle = wrappers + 4 * WRAPPERS;
    let targets = middle + 2 * MIDDLE;
    let mut halves: Vec<u16> = vec![0xb508]; // ASM: push {r3, lr}
    for k in 0..calls {
        let to = if k < WRAPPERS {
            wrappers + 4 * k
        } else {
            middle + 2 * (k - WRAPPERS)
        };
        halves.extend(branch(2 + 4 * k, to, true));
    }
    halves.push(0xbd08); // ASM: pop {r3, pc}
    for k in 0..WRAPPERS {
        let t = targets + 4 * (k / (WRAPPERS / TARGETS));
        halves.extend(branch(wrappers + 4 * k, t, false));
    }
    halves.extend(std::iter::repeat_n(0x4770, MIDDLE)); // ASM: bx lr
    for _ in 0..TARGETS {
        halves.extend([
            0xb500, // ASM: push {lr}
            0xbd00, // ASM: pop {pc}
        ]);
    }
    let code: Vec<u8> = halves.iter().flat_map(|h| h.to_le_bytes()).collect();
    let p = Program::from_bytes(PathBuf::from("span.elf"), thumb_image(&code, 0)).expect("parses");
    let (a, extra) = measured(|| Analysis::compute(&p));
    println!("span: {} byte file, {extra} bytes of heap", code.len());
    assert!(
        a.functions.len() > WRAPPERS,
        "{} functions",
        a.functions.len()
    );
    assert!(
        extra <= SPAN_HEAP,
        "the analysis took {extra} bytes of heap"
    );
}

/// Requires the longer of two A32 functions to decompile, and to take no
/// more heap than the shorter and [`FLAGS_HEAP_SPARE`].
///
/// # Arguments
///
/// * `sizes` - The two sizes, the shorter first.
/// * `build` - The function's words of a size.
///
/// # Panics
///
/// When one gives no text or the longer takes more.
fn assert_flags_stay_small(sizes: [u32; 2], build: impl Fn(u32) -> Vec<u32>) {
    let [short, long] = sizes.map(|size| {
        let analyzed = || {
            let code = build(size).iter().flat_map(|w| w.to_le_bytes()).collect();
            let p = image(code, Arch::Arm);
            let a = Analysis::compute(&p);
            (p, a)
        };
        let (_, text, heap) = comparable(analyzed, |(p, a)| {
            decompile(p, a, &Overlay::default(), ENTRY)
        });
        assert!(text.is_some_and(|t| !t.is_empty()), "size {size}");
        heap
    });
    assert!(
        long <= short + FLAGS_HEAP_SPARE,
        "{sizes:?} took {short} and {long} bytes"
    );
}

/// A run of compares, each under the condition the one before it leaves,
/// takes heap that grows with the run.
///
/// Each held the flags before it twice, in its condition and in the side
/// that keeps them, so 40 of them asked for terabytes.
#[test]
fn a_run_of_conditional_compares_stays_small() {
    let _serial = serial();
    assert_flags_stay_small([8, 16], |compares| {
        let mut code = vec![0xe350_0001]; // ASM: cmp r0, #1
        code.extend((2..=compares).map(|k| 0x1350_0000 | k)); // ASM: cmpne r0, #k
        code.push(0x03a0_0007); // ASM: moveq r0, #7
        code.push(0xe12f_ff1e); // ASM: bx lr
        code
    });
}

/// A run of additions that each take the carry and set the flags takes heap
/// that grows with the run.
///
/// Each held the flags before it in its carry, and in its zero, sign and
/// overflow through the sum.
#[test]
fn a_run_of_additions_with_carry_stays_small() {
    let _serial = serial();
    assert_flags_stay_small([3, 6], |additions| {
        let mut code = vec![0xe090_2001]; // ASM: adds r2, r0, r1
        code.extend((0..additions).map(|k| {
            // ASM: adcs r2, r0, r1 / adcs r3, r0, r1
            0xe0b0_2001 | ((k % 2) << 12)
        }));
        code.push(0x23a0_0007); // ASM: movhs r0, #7
        code.push(0xe12f_ff1e); // ASM: bx lr
        code
    });
}
