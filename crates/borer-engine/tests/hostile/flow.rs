//! Functions built to take a pass the cube or the square of their size.
//!
//! Each decompiles, or loads, in time that grows with its size as the work
//! it holds does.

use std::collections::BTreeMap;
use std::time::Duration;

use borer_engine::analysis::decompile::decompile;
use borer_engine::analysis::decompile::view::view_of;
use borer_engine::analysis::{Analysis, Overlay};
use borer_engine::dwarf::{Extent, Parameter, Subprogram};
use borer_engine::num::from_usize;
use borer_engine::program::{Arch, BinaryFormat, Program, Section};
use borer_engine::view::Ref;

use super::{assert_scales, measured, timed};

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
        let (text, took) = decompiled_in(&mapped(code, arch));
        assert!(text.is_some_and(|t| !t.is_empty()));
        took
    }
}

/// Returns an image of one function's code, mapped and entered at
/// [`ENTRY`].
///
/// # Arguments
///
/// * `code` - The function's bytes.
/// * `arch` - Its machine.
fn mapped(code: Vec<u8>, arch: Arch) -> Program {
    let size = from_usize(code.len());
    let text = Section::mapped(".text", ENTRY, 0, size, false, true);
    Program::raw(code, arch, 0x40_0000, Some(ENTRY), vec![text])
}

/// Returns the text of the function at [`ENTRY`] and the time its
/// decompile takes, discovery left out.
///
/// # Arguments
///
/// * `p` - The image.
fn decompiled_in(p: &Program) -> (Option<String>, Duration) {
    let a = Analysis::compute(p);
    timed(|| decompile(p, &a, &Overlay::default(), ENTRY))
}

/// A function whose debug record lists many parameters and names none
/// decompiles in linear time, each under the name of its place.
///
/// Naming one compared its placeholder with every parameter's name, the
/// square of the list. Four times the list may take eight times as long.
#[test]
fn many_unnamed_parameters_decompile_in_linear_time() {
    let _serial = super::serial();
    assert_scales("unnamed parameters", 10_000, 4, 8, |count| {
        let mut p = mapped(vec![0xc3], Arch::X86_64); // ASM: ret
        let unnamed = Parameter {
            name: String::new(),
            type_name: Some("int".to_owned()),
        };
        p.debug_functions.push(Subprogram {
            low_pc: ENTRY,
            name: "f".to_owned(),
            extent: Extent::Whole,
            parameters: vec![unnamed; count],
            return_type: None,
            locals: BTreeMap::new(),
        });
        let (text, took) = decompiled_in(&p);
        let last = format!(", int a{count})\n");
        assert!(text.is_some_and(|t| t.contains("(int a1, int a2, ") && t.contains(&last)));
        took
    });
}

/// The view of a function whose debug record names many parameters reads
/// in linear time, each name linked.
///
/// Resolving one name scanned every parameter, the square of the list.
/// Four times the list may take eight times as long.
#[test]
fn a_view_of_many_named_parameters_reads_in_linear_time() {
    let _serial = super::serial();
    assert_scales("named parameters", 10_000, 4, 8, |count| {
        let mut p = mapped(vec![0xc3], Arch::X86_64); // ASM: ret
        let parameters = (0..count).map(|i| Parameter {
            name: format!("p{i}"),
            type_name: Some("int".to_owned()),
        });
        p.debug_functions.push(Subprogram {
            low_pc: ENTRY,
            name: "f".to_owned(),
            extent: Extent::Whole,
            parameters: parameters.collect(),
            return_type: None,
            locals: BTreeMap::new(),
        });
        let (a, o) = (Analysis::compute(&p), Overlay::default());
        let text = decompile(&p, &a, &o, ENTRY).expect("decompiles");
        let (view, took) = timed(|| view_of(&p, &a, &o, ENTRY, &text));
        let view = view.expect("a view");
        let linked = (0..view.lines())
            .flat_map(|i| view.tokens(i))
            .filter(|(_, _, link)| matches!(link, Some(Ref::Variable { .. })))
            .count();
        assert_eq!(linked, count);
        took
    });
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
        32,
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

/// Returns an x64 function whose frame holds a slot per rung above 0x20
/// bytes of its own, the bytes `fill` writes between its opening and its
/// return.
///
/// # Arguments
///
/// * `rungs` - The slots.
/// * `fill` - Writes the function's body.
fn slots_and_computed_loads(rungs: usize, fill: impl FnOnce(&mut Vec<u8>)) -> (Vec<u8>, Arch) {
    let (mut code, close) = frame_of(0x20 + 8 * wide(rungs) + 8);
    fill(&mut code);
    code.extend(close);
    (code, Arch::X86_64)
}

/// Writes a store of `rdx` to slot `k` of [`slots_and_computed_loads`].
///
/// # Arguments
///
/// * `code` - The function's bytes so far.
/// * `k` - The slot.
fn store_rdx(code: &mut Vec<u8>, k: i64) {
    code.extend([0x48, 0x89, 0x94, 0x24]); // ASM: mov [rsp+0x20+8k], rdx
    code.extend(le32(0x20 + 8 * k));
}

/// Writes a load through a computed address that may reach any slot of
/// [`slots_and_computed_loads`].
///
/// # Arguments
///
/// * `code` - The function's bytes so far.
fn computed_load(code: &mut Vec<u8>) {
    code.extend([0x03, 0x44, 0x8c, 0x20]); // ASM: add eax, [rsp+rcx*4+0x20]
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
        32,
        decompiled(|rungs| {
            slots_and_computed_loads(rungs, |code| {
                for k in 0..wide(rungs) {
                    store_rdx(code, k);
                    computed_load(code);
                }
            })
        }),
    );
}

/// Stores to fresh slots, then as many loads through a computed frame
/// address, each of which may read every slot, decompile in linear time.
///
/// The first load writes the stores out. Every later load went over each
/// slot stored in the frame again, written out or not, the square of the
/// stores.
#[test]
fn stores_then_loads_through_a_computed_address_decompile_in_linear_time() {
    let _serial = super::serial();
    assert_scales(
        "stores then computed loads",
        300,
        8,
        32,
        decompiled(|rungs| {
            slots_and_computed_loads(rungs, |code| {
                for k in 0..wide(rungs) {
                    store_rdx(code, k);
                }
                for _ in 0..rungs {
                    computed_load(code);
                }
            })
        }),
    );
}

/// One call's result stored to many slots, which a read through a
/// computed address then writes out, decompiles in linear time.
///
/// Each slot's line assigns it the same name, and retyping the slots asks
/// of each line what that name was assigned once before it. Every ask read
/// the lines naming the name up to its own, the square of the stores.
#[test]
fn one_value_stored_to_many_slots_decompiles_in_linear_time() {
    let _serial = super::serial();
    assert_scales(
        "one value in many slots",
        300,
        8,
        32,
        decompiled(|rungs| {
            let rungs = wide(rungs);
            let (mut code, close) = frame_of(0x20 + 8 * rungs + 8);
            let callee = 7 + 5 + 8 * rungs + 4 + wide(close.len());
            code.push(0xe8); // ASM: call the callee
            code.extend(le32(callee - (wide(code.len()) + 4)));
            for k in 0..rungs {
                code.extend([0x48, 0x89, 0x84, 0x24]); // ASM: mov [rsp+0x20+8k], rax
                code.extend(le32(0x20 + 8 * k));
            }
            code.extend([0x03, 0x44, 0x8c, 0x20]); // ASM: add eax, [rsp+rcx*4+0x20]
            code.extend(close);
            code.extend([0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3]); // ASM: mov eax, 1; ret
            (code, Arch::X86_64)
        }),
    );
}

/// Stores to fresh slots, each followed by a call that takes a slot's
/// address, decompile in linear time and memory.
///
/// Each call kept the set of slots written before it, and the liveness
/// checked every slot against it for every call: 10,000 calls held 1.2 GB.
/// Eight times the calls held 27 times the heap.
#[test]
fn stores_each_before_a_call_taking_an_address_decompile_in_linear_time_and_memory() {
    let _serial = super::serial();
    let decompile = decompiled(|rungs| {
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
    assert_scales("calls", 300, 8, 32, &decompile);
    let held = |rungs| measured(|| decompile(rungs)).1;
    let (few, many) = (held(600), held(4800));
    assert!(
        many <= few * 16,
        "4800 calls held {many} bytes, 600 held {few}"
    );
}

/// A 32-bit chain of jumps, each to the one before, decompiles in time
/// well below the cube of its jumps.
///
/// The text is a run of nested blocks closed by `goto`s. Each `goto`
/// looked back over the text for the opener of every brace it falls
/// through, each endless loop walked to its end for every loop around it,
/// and each unreachable run to its end past the label that keeps it.
/// Four times the jumps took 42 times as long.
#[test]
fn a_chain_of_jumps_back_decompiles_below_cubic_time() {
    let _serial = super::serial();
    assert_scales(
        "jump chain",
        200,
        4,
        24,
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

/// Blocks laid out backwards, each jumping to the one laid out before it,
/// decompile in time that grows as they do.
///
/// What the last block run reads is live in every block that leads to it.
/// The liveness of registers and of slots swept every block from the last
/// laid out to the first until nothing changed, which moved a read one
/// block per sweep: 20,000 blocks took 21 s. Sixteen times the blocks took
/// over 60 times as long.
#[test]
fn blocks_laid_out_backwards_decompile_in_linear_time() {
    /// Slots the last block reads.
    const READS: i64 = 1024;
    let _serial = super::serial();
    assert_scales(
        "backward blocks",
        600,
        16,
        32,
        decompiled(|rungs| {
            let (mut code, close) = frame_of(0x20 + 8 * READS + 8);
            let read = 7 * READS + wide(close.len());
            code.push(0xe9); // ASM: jmp the last block laid out
            code.extend(le32(read + 8 * (wide(rungs) - 1)));
            let mut before = wide(code.len());
            for k in 0..READS {
                code.extend([0x03, 0x84, 0x24]); // ASM: add eax, [rsp+0x20+8k]
                code.extend(le32(0x20 + 8 * k));
            }
            code.extend(close);
            for _ in 0..rungs {
                let start = wide(code.len());
                code.extend([0x83, 0xf0, 0x11]); // ASM: xor eax, 0x11
                code.push(0xe9); // ASM: jmp the block before
                code.extend(le32(before - (wide(code.len()) + 4)));
                before = start;
            }
            (code, Arch::X86_64)
        }),
    );
}

/// Returns a function of `rungs` calls in a row between two byte runs.
///
/// The calls follow the bytes `open`, each followed by `xor eax, eax` and
/// all to one small function laid out behind it; the bytes `close` gives
/// for the offset they start at end the function.
///
/// # Arguments
///
/// * `rungs` - The calls.
/// * `open` - The function's first instructions, before the first call.
/// * `close` - The function's last instructions, by their offset.
fn calls_in_a_row(rungs: usize, open: &[u8], close: impl Fn(i64) -> Vec<u8>) -> (Vec<u8>, Arch) {
    let calls = wide(open.len()) + 7 * wide(rungs);
    let close = close(calls);
    let callee = calls + wide(close.len());
    let mut code = open.to_vec();
    for _ in 0..rungs {
        code.push(0xe8); // ASM: call the callee
        code.extend(le32(callee - (wide(code.len()) + 4)));
        code.extend([0x31, 0xc0]); // ASM: xor eax, eax
    }
    code.extend(close);
    code.extend([0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3]); // ASM: mov eax, 1; ret
    (code, Arch::X86_64)
}

/// Calls in a row, each ending its block and all to one small function,
/// decompile in linear time.
///
/// Each block written searched every block still open after it for a loop
/// through it, in two tables as long as the function: 40,000 calls took
/// 59 s, 61 % of it in that search.
#[test]
fn calls_in_a_row_decompile_in_linear_time() {
    let _serial = super::serial();
    assert_scales(
        "calls in a row",
        5000,
        8,
        16,
        decompiled(|rungs| calls_in_a_row(rungs, &[], |_| vec![0xc3])), // ASM: ret
    );
}

/// Calls in a row that jump back to the first when they are done, one loop
/// of a block per call, decompile in linear time.
///
/// Every block of the loop shared the loop's component while the loop was
/// written, so each searched the rest of the loop for a loop through it.
#[test]
fn a_loop_of_calls_in_a_row_decompiles_in_linear_time() {
    let _serial = super::serial();
    assert_scales(
        "a loop of calls",
        5000,
        8,
        16,
        decompiled(|rungs| {
            calls_in_a_row(rungs, &[], |at| {
                let mut back = vec![0xe9]; // ASM: jmp the first call
                back.extend(le32(-(at + 5)));
                back
            })
        }),
    );
}

/// A `while` tested at its top around calls in a row, one block per call,
/// decompiles in linear time.
///
/// The `while` writes its header before its body and opened no table of
/// its own, so every block of the body shared the loop's component and
/// searched the rest of the body for a loop through it.
#[test]
fn a_while_around_calls_in_a_row_decompiles_in_linear_time() {
    let _serial = super::serial();
    assert_scales(
        "a while around calls",
        5000,
        8,
        16,
        decompiled(|rungs| {
            let mut open = vec![0x85, 0xc9]; // ASM: test ecx, ecx
            open.extend([0x0f, 0x84]); // ASM: jz the return
            open.extend(le32(7 * wide(rungs) + 5));
            calls_in_a_row(rungs, &open, |at| {
                let mut back = vec![0xe9]; // ASM: jmp the test
                back.extend(le32(-(at + 5)));
                back.push(0xc3); // ASM: ret
                back
            })
        }),
    );
}

/// A loop whose address range holds a chain of blocks, each jumping to
/// the one before and entered only from behind the loop, decompiles in
/// linear time.
///
/// The loop is its first block and its test laid out after the chain, and
/// skips the chain, which it does not enter. Each sweep of the range
/// skipped one more block of the chain, so finding them swept the range
/// once per block.
#[test]
fn a_loop_skipping_a_chain_in_its_range_decompiles_in_linear_time() {
    let _serial = super::serial();
    assert_scales(
        "a skipped chain",
        1000,
        8,
        16,
        decompiled(|rungs| {
            let test = 6 + 7 * wide(rungs);
            let mut code = vec![0xe9]; // ASM: jmp the test
            code.extend(le32(test - 5));
            code.push(0xc3); // ASM: ret
            let mut before = 5;
            for _ in 0..rungs {
                let start = wide(code.len());
                code.extend([0xff, 0xc0]); // ASM: inc eax
                code.push(0xe9); // ASM: jmp the block before
                code.extend(le32(before - (wide(code.len()) + 4)));
                before = start;
            }
            code.extend([0x85, 0xc0]); // ASM: test eax, eax
            code.extend([0x0f, 0x85]); // ASM: jnz the first block
            code.extend(le32(-(wide(code.len()) + 4)));
            code.push(0xe9); // ASM: jmp the last block of the chain
            code.extend(le32(before - (wide(code.len()) + 4)));
            (code, Arch::X86_64)
        }),
    );
}

/// Returns an x64 image of `links` functions, each tail-calling the one
/// laid out before it, and an entry that calls them all, reading only the
/// last one's result, with the first function's address.
///
/// The entry is `call f; xor eax, eax` for every function but the last,
/// then `call f; mov [rcx], eax; ret`. Each function is 16 bytes,
/// `mov eax, [rcx+8]` then `jmp` to the one before, the first `ret`.
///
/// # Arguments
///
/// * `links` - The functions in the chain, at least one.
fn tail_chain(links: usize) -> (Program, u64) {
    let base = (7 * links + 1).next_multiple_of(16);
    let mut code = Vec::with_capacity(base + 16 * links);
    let to = |code: &mut Vec<u8>, op: u8, link: usize| {
        code.push(op);
        code.extend(le32(wide(base + 16 * link) - wide(code.len() + 4)));
    };
    for link in 0..links - 1 {
        to(&mut code, 0xe8, link); // ASM: call the link
        code.extend([0x31, 0xc0]); // ASM: xor eax, eax
    }
    to(&mut code, 0xe8, links - 1); // ASM: call the last link
    code.extend([0x89, 0x01, 0xc3]); // ASM: mov [rcx], eax; ret
    code.resize(base, 0xcc);
    for link in 0..links {
        code.extend([0x8b, 0x41, 0x08]); // ASM: mov eax, [rcx+8]
        match link.checked_sub(1) {
            Some(before) => to(&mut code, 0xe9, before), // ASM: jmp the link before
            None => code.push(0xc3),                     // ASM: ret
        }
        code.resize(base + 16 * (link + 1), 0xcc);
    }
    let text = Section::mapped(".text", ENTRY, 0, from_usize(code.len()), false, true);
    let p = Program::raw(code, Arch::X86_64, 0x40_0000, Some(ENTRY), vec![text]);
    (p, ENTRY + from_usize(base))
}

/// A chain of functions, each tail-calling the one laid out before it and
/// handing its result on, loads in linear time.
///
/// Only the last function's result is read, and each one before it returns
/// a value because the one that tail-calls it does. The return verdicts
/// swept every function until none changed, which moved that fact one link
/// down the chain per sweep: 40,000 functions took 20 s more to load. A
/// worklist checks a function again only when one that tail-calls it
/// changed.
#[test]
fn a_chain_of_tail_calls_loads_in_linear_time() {
    let _serial = super::serial();
    assert_scales("tail chain", 2000, 8, 32, |links| {
        let (p, first) = tail_chain(links);
        let (a, took) = timed(|| Analysis::compute(&p));
        let verdict = a.function(first).and_then(|f| f.returns_value);
        assert_eq!(verdict, Some(true), "{links} links");
        took
    });
}

/// The blocks between the entry of a callee [`callee_heap`] builds and the
/// read of its argument, more than the states a parameter walk is given.
const CHAIN: usize = 5000;

/// Most heap the decompile of a call to a hostile callee may hold.
const CALL_HEAP_MAX: usize = 32 << 20;

/// Decompiles a call that passes 5 to a System V callee and requires the
/// callee to be read as taking that one argument.
///
/// The callee is `head`, [`CHAIN`] blocks that may each leave for a `ret`
/// at its end, then `mov rax, rdi; ret`.
///
/// # Arguments
///
/// * `head` - The callee's first bytes.
/// * `block` - The bytes of each block of the chain, by its position,
///   before its `jne`; all of one length.
///
/// # Returns
///
/// The most heap the caller's decompile held.
///
/// # Panics
///
/// When the call passes anything else.
fn callee_heap(head: &[u8], block: impl Fn(usize) -> Vec<u8>) -> usize {
    let mut code = vec![
        0xbf, 0x05, 0x00, 0x00, 0x00, // ASM: mov edi, 5
        0xe8, 0x06, 0x00, 0x00, 0x00, // ASM: call 0x401010
        0xc3, // ASM: ret
        0xcc, 0xcc, 0xcc, 0xcc, 0xcc, // ASM: int3 (padding)
    ];
    code.extend(head);
    let length = block(0).len() + 6;
    for k in 0..CHAIN {
        code.extend(block(k));
        code.extend([0x0f, 0x85]); // ASM: jne the last ret
        code.extend(le32(wide(length * (CHAIN - 1 - k)) + 4));
    }
    code.extend([0x48, 0x89, 0xf8, 0xc3]); // ASM: mov rax, rdi; ret
    code.push(0xc3); // ASM: ret
    let size = from_usize(code.len());
    let text = Section::mapped(".text", ENTRY, 0, size, false, true);
    let mut p = Program::raw(code, Arch::X86_64, 0x40_0000, Some(ENTRY), vec![text]);
    p.format = BinaryFormat::Elf;
    let a = Analysis::compute(&p);
    let (text, held) = measured(|| decompile(&p, &a, &Overlay::default(), ENTRY));
    let text = text.unwrap_or_default();
    assert!(text.contains("sub_401010(5)"), "{text}");
    held
}

/// A callee that writes ten argument registers on one side of a branch
/// each, before a chain of 5,000 blocks, is read for its parameters in
/// bounded heap, and the one its last block reads is found.
///
/// Each block of the chain is reached with any of 1,024 sets of registers
/// written. The walk kept every set at every block, 5 million states and
/// hundreds of megabytes. A walk that stops at 4,096 states ends inside the
/// chain, which is longer, and the call loses its argument. A callee
/// without the writes is decompiled first, so that no table built once per
/// process counts.
#[test]
fn one_sided_argument_writes_do_not_multiply_the_parameter_walk() {
    let _serial = super::serial();
    let writes: [&[u8]; 10] = [
        &[0x89, 0xc7],             // ASM: mov edi, eax
        &[0x89, 0xc6],             // ASM: mov esi, eax
        &[0x89, 0xc2],             // ASM: mov edx, eax
        &[0x89, 0xc1],             // ASM: mov ecx, eax
        &[0x41, 0x89, 0xc0],       // ASM: mov r8d, eax
        &[0x41, 0x89, 0xc1],       // ASM: mov r9d, eax
        &[0x66, 0x0f, 0x6e, 0xc0], // ASM: movd xmm0, eax
        &[0x66, 0x0f, 0x6e, 0xc8], // ASM: movd xmm1, eax
        &[0x66, 0x0f, 0x6e, 0xd0], // ASM: movd xmm2, eax
        &[0x66, 0x0f, 0x6e, 0xd8], // ASM: movd xmm3, eax
    ];
    let mut head = Vec::new();
    for write in writes {
        head.push(0x74); // ASM: je past the write
        head.push(u8::try_from(write.len()).expect("a write is short"));
        head.extend(write);
    }
    let test = |_| vec![0x85, 0xc0]; // ASM: test eax, eax
    callee_heap(&[], test);
    let held = callee_heap(&head, test);
    assert!(held <= CALL_HEAP_MAX, "the decompile held {held} bytes");
}

/// A callee whose 5,000 blocks each push six words, or each take a fresh
/// address in the frame, is read for its parameters in heap that grows with
/// its size.
///
/// Every block left a path waiting at its exit with a copy of all pushed,
/// or of every address taken, before it: 150 MB of pushes, 100 MB and more
/// of addresses, and the square of the blocks. A path now holds the latest
/// push of each argument register and no address.
#[test]
fn a_chain_of_pushes_or_addresses_is_not_copied_per_branch() {
    let _serial = super::serial();
    let pushes = |_| vec![0x50; 6]; // ASM: push rax, six times
    let addresses = |k: usize| {
        let mut lea = vec![0x48, 0x8d, 0x84, 0x24]; // ASM: lea rax, [rsp-8-8k]
        lea.extend(le32(-8 - 8 * wide(k)));
        lea
    };
    callee_heap(&[], |_| vec![0x85, 0xc0]); // ASM: test eax, eax
    for (what, held) in [
        ("pushes", callee_heap(&[], pushes)),
        ("addresses", callee_heap(&[], addresses)),
    ] {
        assert!(held <= CALL_HEAP_MAX, "{what}: held {held} bytes");
    }
}
