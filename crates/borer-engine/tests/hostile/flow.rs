//! Functions built to make the decompiler's dataflow and jump passes take
//! the cube or the square of their size: each decompiles in time that
//! grows with its size as the work it holds does.

use std::time::Duration;

use borer_engine::analysis::decompile::decompile;
use borer_engine::analysis::{Analysis, Overlay};
use borer_engine::num::from_usize;
use borer_engine::program::{Arch, Program, Section};

use super::{assert_scales, timed};

/// Where each function's code is mapped and entered.
const ENTRY: u64 = 0x40_1000;

/// Returns the time to decompile, at [`ENTRY`] and discovery left out,
/// the function `build` makes of a number of rungs.
///
/// # Arguments
///
/// * `build` - The function's bytes of a number of rungs, and its machine.
///
/// # Panics
///
/// The time panics when the decompile gives no text.
fn decompiled(build: impl Fn(usize) -> (Vec<u8>, Arch)) -> impl Fn(usize) -> Duration {
    move |rungs| {
        let (code, arch) = build(rungs);
        let size = from_usize(code.len());
        let text = Section::mapped(".text", ENTRY, 0, size, false, true);
        let p = Program::raw(code, arch, 0x40_0000, Some(ENTRY), vec![text]);
        let a = Analysis::compute(&p);
        let (text, took) = timed(|| decompile(&p, &a, &Overlay::default(), ENTRY));
        assert!(text.is_some_and(|t| !t.is_empty()));
        took
    }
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
    assert_scales(
        "known stores",
        64,
        4,
        decompiled(|rungs| {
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
        }),
    );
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
    assert_scales(
        "computed loads",
        300,
        8,
        decompiled(|rungs| {
            let rungs = wide(rungs);
            let (mut code, close) = frame_of(0x20 + 8 * rungs + 8);
            for k in 0..rungs {
                code.extend([0x48, 0x89, 0x94, 0x24]); // ASM: mov [rsp+0x20+8k], rdx
                code.extend(le32(0x20 + 8 * k));
                code.extend([0x03, 0x44, 0x8c, 0x20]); // ASM: add eax, [rsp+rcx*4+0x20]
            }
            code.extend(close);
            (code, Arch::X86_64)
        }),
    );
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
    assert_scales(
        "calls",
        300,
        8,
        decompiled(|rungs| {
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
        }),
    );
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
    assert_scales(
        "jump chain",
        200,
        8,
        decompiled(|rungs| {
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
        }),
    );
}

/// Blocks that each fall into the next and may jump back to the one before,
/// the first of them reading many slots, settle their slot liveness in
/// linear time.
///
/// The slots the first block reads are live in every block after it, each
/// handing them on through its jump back. A sweep over the blocks from the
/// last laid out to the first moved them one block per sweep, so the
/// sweeps took the square of the blocks. A worklist meets a block again
/// only when a block it may jump to changed.
#[test]
fn blocks_each_jumping_to_the_one_before_settle_slots_in_linear_time() {
    /// Slots the first block reads.
    const READS: i64 = 1024;
    let _serial = super::serial();
    assert_scales(
        "backward jumps",
        300,
        8,
        decompiled(|rungs| {
            let (mut code, close) = frame_of(0x20 + 8 * READS + 8);
            let mut last = wide(code.len());
            for k in 0..READS {
                code.extend([0x8b, 0x94, 0x24]); // ASM: mov edx, [rsp+0x20+8k]
                code.extend(le32(0x20 + 8 * k));
            }
            for _ in 0..rungs {
                let start = wide(code.len());
                code.extend([0xff, 0xc8]); // ASM: dec eax
                code.extend([0x0f, 0x85]); // ASM: jnz the block before
                code.extend(le32(last - (wide(code.len()) + 4)));
                last = start;
            }
            code.extend(close);
            (code, Arch::X86_64)
        }),
    );
}
