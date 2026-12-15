//! Functions built to make the decompiler's dataflow and jump passes take
//! the cube or the square of their size: each decompiles in time that
//! grows with its size as the work it holds does.

use std::time::Duration;

use borer_engine::analysis::decompile::decompile;
use borer_engine::analysis::{Analysis, Overlay};
use borer_engine::num::from_usize;
use borer_engine::program::{Arch, Program, Section};

/// Where each function's code is mapped and entered.
const ENTRY: u64 = 0x40_1000;

/// Decompiles the function `code` holds at [`ENTRY`] and says how long the
/// decompile took, discovery left out.
///
/// # Arguments
///
/// * `code` - The function's bytes.
/// * `arch` - The machine they run on.
fn decompile_time(code: Vec<u8>, arch: Arch) -> Duration {
    let size = from_usize(code.len());
    let text = Section::mapped(".text", ENTRY, 0, size, false, true);
    let p = Program::raw(code, arch, 0x40_0000, Some(ENTRY), vec![text]);
    let a = Analysis::compute(&p);
    #[expect(
        clippy::disallowed_methods,
        reason = "the test bounds the time a hostile function takes"
    )]
    let started = std::time::Instant::now();
    let text = decompile(&p, &a, &Overlay::default(), ENTRY);
    let took = started.elapsed();
    assert!(text.is_some_and(|t| !t.is_empty()));
    took
}

/// Checks that `times` as many rungs take at most 32 times as long, with
/// 100 ms to spare for a loaded machine.
///
/// # Arguments
///
/// * `what` - The input's name, for the message.
/// * `rungs` - Rungs of the smaller function.
/// * `times` - How many times as many the larger one holds.
/// * `build` - The function of a number of rungs, and its machine.
fn assert_scales(what: &str, rungs: usize, times: usize, build: impl Fn(usize) -> (Vec<u8>, Arch)) {
    let timed = |n: usize| {
        let (code, arch) = build(n);
        decompile_time(code, arch)
    };
    let short = timed(rungs);
    let long = timed(times * rungs);
    assert!(
        long <= short * 32 + Duration::from_millis(100),
        "{what}: {} rungs took {long:?}, {rungs} took {short:?}",
        times * rungs
    );
}

/// Returns `v` as the 32-bit little-endian field an instruction holds.
///
/// # Arguments
///
/// * `v` - A displacement or immediate that fits 32 bits.
fn le32(v: i64) -> [u8; 4] {
    i32::try_from(v)
        .expect("the field fits 32 bits")
        .to_le_bytes()
}

/// Returns `sub rsp, frame` and `add rsp, frame; ret` for a frame of
/// `frame` bytes.
///
/// # Arguments
///
/// * `frame` - The frame's size in bytes.
fn frame_of(frame: i64) -> (Vec<u8>, Vec<u8>) {
    let mut open = vec![0x48, 0x81, 0xec]; // ASM: sub rsp, frame
    open.extend(le32(frame));
    let mut close = vec![0x48, 0x81, 0xc4]; // ASM: add rsp, frame
    close.extend(le32(frame));
    close.push(0xc3); // ASM: ret
    (open, close)
}

/// Returns `n` as an `i64`.
///
/// # Arguments
///
/// * `n` - A count of rungs.
fn wide(n: usize) -> i64 {
    i64::try_from(n).expect("a count of rungs fits")
}

/// Blocks that each store a constant to a fresh slot and may leave for
/// one shared exit decompile in time that grows with the square of their
/// number.
///
/// Every block knows the constants stored before it, so the facts held
/// at the block entries grow with the square of the blocks. Forgetting
/// what a merge redefines scanned every fact for every fact forgotten,
/// the cube. Four times the rungs took 64 times as long; the square takes
/// 16, under the bound of 32.
#[test]
fn a_ladder_of_known_stores_decompiles_in_square_time() {
    let _serial = super::serial();
    assert_scales("known stores", 64, 4, |rungs| {
        let rungs = wide(rungs);
        let (mut code, close) = frame_of(0x20 + 8 * rungs + 8);
        let leave = 7 + 24 * rungs;
        for k in 0..rungs {
            code.extend([0xc7, 0x84, 0x24]); // ASM: mov dword [rsp+0x20+8k], 0x1000000+k
            code.extend(le32(0x20 + 8 * k));
            code.extend(le32(0x0100_0000 + k));
            code.extend([0x83, 0xb9]); // ASM: cmp dword [rcx+4k], 0
            code.extend(le32(4 * k));
            code.push(0);
            code.extend([0x0f, 0x84]); // ASM: je the exit
            code.extend(le32(leave - (wide(code.len()) + 4)));
        }
        code.extend(close);
        (code, Arch::X86_64)
    });
}

/// One block of stores to fresh slots, each followed by a load through a
/// computed frame address, decompiles in linear time.
///
/// Each load kept a set of every frame byte written before it, and each
/// was then checked against every slot: 4,000 rungs held 1.4 GB. Eight
/// times the rungs took 64 times as long.
#[test]
fn stores_each_read_through_a_computed_address_decompile_in_linear_time() {
    let _serial = super::serial();
    assert_scales("computed loads", 300, 8, |rungs| {
        let rungs = wide(rungs);
        let (mut code, close) = frame_of(0x20 + 8 * rungs + 8);
        for k in 0..rungs {
            code.extend([0x48, 0x89, 0x94, 0x24]); // ASM: mov [rsp+0x20+8k], rdx
            code.extend(le32(0x20 + 8 * k));
            code.extend([0x03, 0x44, 0x8c, 0x20]); // ASM: add eax, [rsp+rcx*4+0x20]
        }
        code.extend(close);
        (code, Arch::X86_64)
    });
}

/// Stores to fresh slots, each followed by a call that takes a slot's
/// address, decompile in linear time.
///
/// Each call kept the set of slots written before it, and the liveness
/// checked every slot against it for every call: 10,000 calls held 1.2 GB.
/// Eight times the calls took 64 times as long.
#[test]
fn stores_each_before_a_call_taking_an_address_decompile_in_linear_time() {
    let _serial = super::serial();
    assert_scales("calls", 300, 8, |rungs| {
        let rungs = wide(rungs);
        let (mut code, close) = frame_of(0x20 + 16 * rungs + 8);
        let callee = 7 + 18 * rungs + 8;
        for k in 0..rungs {
            code.extend([0x0f, 0x11, 0x84, 0x24]); // ASM: movups [rsp+0x20+16k], xmm0
            code.extend(le32(0x20 + 16 * k));
            code.extend([0x48, 0x8d, 0x4c, 0x24, 0x20]); // ASM: lea rcx, [rsp+0x20]
            code.push(0xe8); // ASM: call the callee
            code.extend(le32(callee - (wide(code.len()) + 4)));
        }
        code.extend(close);
        code.extend([0x8b, 0x01, 0xc3]); // ASM: mov eax, [rcx]; ret
        (code, Arch::X86_64)
    });
}

/// A 32-bit chain of jumps, each to the one before, decompiles in linear
/// time.
///
/// The text is a run of nested blocks closed by `goto`s. Each `goto`
/// looked back over the text for the opener of every brace it falls
/// through, each endless loop walked to its end for every loop around it,
/// and each unreachable run to its end past the label that keeps it.
/// Eight times the jumps took 64 times as long.
#[test]
fn a_chain_of_jumps_back_decompiles_in_linear_time() {
    let _serial = super::serial();
    assert_scales("jump chain", 200, 8, |rungs| {
        let mut code = vec![0x8b, 0x01]; // ASM: mov eax, [ecx]
        let mut last = wide(code.len());
        for _ in 0..rungs {
            let start = wide(code.len());
            code.push(0x48); // ASM: dec eax
            code.extend([0x0f, 0x85]); // ASM: jnz the rung before
            code.extend(le32(last - (wide(code.len()) + 4)));
            last = start;
        }
        code.push(0xc3); // ASM: ret
        (code, Arch::X86)
    });
}
