//! Functions built to take a pass the cube or the square of their size.
//!
//! Each decompiles, or loads, in time that grows with its size as the work
//! it holds does.

use std::collections::BTreeMap;
use std::time::Duration;

use borer_engine::analysis::decompile::view::view_of;
use borer_engine::analysis::decompile::{decompile, decompile_raw};
use borer_engine::analysis::{Analysis, Overlay};
use borer_engine::dwarf::{Extent, Parameter, Subprogram};
use borer_engine::num::from_usize;
use borer_engine::program::{Arch, BinaryFormat, Program, Section, Symbol, SymbolKind};
use borer_engine::view::Ref;

use super::shapes::{
    ENTRY, calls_in_a_row, computed_load, frame_of, image, jumps_back, le32,
    slots_and_computed_loads, store_rdx, tail_chain, wide,
};
use super::{assert_scales, comparable, measured, timed};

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
        let (text, took) = decompiled_in(&image(code, arch));
        assert!(text.is_some_and(|t| !t.is_empty()));
        took
    }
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
        let mut p = image(vec![0xc3], Arch::X86_64); // ASM: ret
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
        let mut p = image(vec![0xc3], Arch::X86_64); // ASM: ret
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

/// Blocks that each compare a fresh slot and may leave for one shared exit
/// decompile in linear time.
///
/// A build with debug assertions checks each lift it keeps on a copy of the
/// function's state, which held what every access said of every slot.
#[test]
fn a_ladder_of_slot_compares_decompiles_in_linear_time() {
    let _serial = super::serial();
    assert_scales(
        "slot compares",
        1000,
        8,
        16,
        decompiled(|rungs| {
            let rungs = wide(rungs);
            let (mut code, close) = frame_of(0x20 + 8 * rungs + 8);
            let leave = wide(code.len()) + 14 * rungs;
            for k in 0..rungs {
                code.extend([0x83, 0xbc, 0x24]); // ASM: cmp dword [rsp+0x20+8k], 0
                code.extend(le32(0x20 + 8 * k));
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

/// Copies from slot to slot, then as many loads through a computed frame
/// address above every copy, decompile in square time.
///
/// Each copy is a pending store whose value reads the frame, and no load
/// may reach one. Each load still held every pending store against every
/// pending read, the cube: 64 times as long for four times the rungs. The
/// square takes 16, under the bound of 32.
#[test]
fn copies_below_loads_through_a_computed_address_decompile_in_square_time() {
    let _serial = super::serial();
    assert_scales(
        "copies below computed loads",
        300,
        4,
        32,
        decompiled(|rungs| {
            let rungs = wide(rungs);
            let (mut code, close) = frame_of(0x480 + 16 * rungs);
            code.extend([0x0f, 0xb6, 0x11]); // ASM: movzx edx, byte [rcx]
            for k in 0..rungs {
                code.extend([0x48, 0x8b, 0x84, 0x24]); // ASM: mov rax, [rsp+0x20+8k]
                code.extend(le32(0x20 + 8 * k));
                code.extend([0x48, 0x89, 0x84, 0x24]); // ASM: mov [rsp+0x20+8*rungs+8k], rax
                code.extend(le32(0x20 + 8 * rungs + 8 * k));
            }
            for _ in 0..rungs {
                code.extend([0x44, 0x8b, 0x84, 0x94]); // ASM: mov r8d, [rsp+rdx*4+0x60+16*rungs]
                code.extend(le32(0x60 + 16 * rungs));
            }
            code.extend(close);
            (code, Arch::X86_64)
        }),
    );
}

/// Stores to fresh slots, then four times as many arm64 pair loads of the
/// first two, decompile in linear time.
///
/// No load reaches the other slots, but each gathered every pending value,
/// the square of the stores.
#[test]
fn stores_then_pair_loads_decompile_in_linear_time() {
    let _serial = super::serial();
    assert_scales(
        "stores then pair loads",
        300,
        8,
        32,
        decompiled(|rungs| {
            let slots = u32::try_from(rungs).expect("a count of rungs fits");
            let pages = (8 * slots).div_ceil(0x1000) << 10;
            let mut words = vec![0xd140_03ff | pages]; // ASM: sub sp, sp, pages, lsl 12
            words.extend((0..slots).map(|k| 0xf900_03e1 | k << 10)); // ASM: str x1, [sp, 8k]
            words.extend((0..4 * slots).map(|_| 0xa940_0fe2)); // ASM: ldp x2, x3, [sp]
            words.push(0x9140_03ff | pages); // ASM: add sp, sp, pages, lsl 12
            words.push(0xd65f_03c0); // ASM: ret
            let code = words.into_iter().flat_map(u32::to_le_bytes).collect();
            (code, Arch::Arm64)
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
    let held = |rungs| comparable(|| rungs, |&rungs| decompile(rungs)).2;
    let (few, many) = (held(600), held(4800));
    assert!(
        many <= few * 16,
        "4800 calls held {many} bytes, 600 held {few}"
    );
}

/// Registers read after a run of stores, or of `nop`s, add no table to what
/// the decompile holds for each instruction they are live over.
///
/// The set of registers still needed was kept whole for every instruction,
/// a table of 116 bytes for two registers and of 816 for fifteen, then only
/// while the block's needs were worked out: more than all else a `nop` takes.
#[test]
fn registers_live_over_many_stores_cost_no_heap_at_each() {
    /// The stores or `nop`s each function makes.
    const LENGTH: usize = 4000;
    /// Most heap one may hold for the registers live over it.
    const EACH: usize = 200;
    /// Returns a run of so many of them.
    type Run = fn(usize) -> Vec<u8>;
    let _serial = super::serial();
    let stores = |n| {
        let mut code = Vec::new();
        for k in 0..wide(n) {
            code.extend([0x89, 0x81]); // ASM: mov [rcx+4k], eax
            code.extend(le32(4 * k));
        }
        code
    };
    let nops = |n| vec![0x90; n]; // ASM: nop
    let shapes: [(&str, Run); 2] = [("stores", stores), ("nops", nops)];
    for (shape, body) in shapes {
        let held = |adds: &[[u8; 3]]| {
            let run = decompiled(|n| {
                let mut code = body(n);
                code.extend(adds.iter().flatten());
                code.push(0xc3); // ASM: ret
                (code, Arch::X86_64)
            });
            comparable(|| LENGTH, |&length| run(length)).2
        };
        let few = held(&[[0x48, 0x01, 0xc8]; 13]); // ASM: add rax, rcx
        let many = held(&[
            [0x48, 0x01, 0xd0], // ASM: add rax, rdx
            [0x48, 0x01, 0xd8], // ASM: add rax, rbx
            [0x48, 0x01, 0xe8], // ASM: add rax, rbp
            [0x48, 0x01, 0xf0], // ASM: add rax, rsi
            [0x48, 0x01, 0xf8], // ASM: add rax, rdi
            [0x4c, 0x01, 0xc0], // ASM: add rax, r8
            [0x4c, 0x01, 0xc8], // ASM: add rax, r9
            [0x4c, 0x01, 0xd0], // ASM: add rax, r10
            [0x4c, 0x01, 0xd8], // ASM: add rax, r11
            [0x4c, 0x01, 0xe0], // ASM: add rax, r12
            [0x4c, 0x01, 0xe8], // ASM: add rax, r13
            [0x4c, 0x01, 0xf0], // ASM: add rax, r14
            [0x4c, 0x01, 0xf8], // ASM: add rax, r15
        ]);
        println!("{LENGTH} {shape} held {few} bytes under two registers, {many} under fifteen");
        assert!(
            many <= few + LENGTH * EACH,
            "{LENGTH} {shape} held {many} bytes under fifteen registers, {few} under two"
        );
    }
}

/// Returns `rungs` stores of `ebx` to `[rsi]` and up, each behind a test
/// of `ebx` and a jump over it.
///
/// # Arguments
///
/// * `rungs` - How many.
fn guarded_stores(rungs: usize) -> Vec<u8> {
    let mut code = Vec::new();
    for k in 0..wide(rungs) {
        code.extend([0xf7, 0xc3]); // ASM: test ebx, k+1
        code.extend(le32(k + 1));
        code.extend([0x74, 0x06]); // ASM: je over the store
        code.extend([0x89, 0x9e]); // ASM: mov [rsi+4k], ebx
        code.extend(le32(4 * k));
    }
    code
}

/// Registers read after a run of blocks add no table to what the decompile
/// keeps for each block they are live over.
///
/// The registers live at a block's entry were kept in a hash map of its
/// own, 116 bytes for three registers and 816 for twenty-eight, and each
/// register its first instruction leaves needed took 24 bytes.
#[test]
fn registers_live_over_many_blocks_cost_no_heap_at_each() {
    /// The conditional blocks each function has.
    const RUNGS: usize = 400;
    /// Most heap a rung may hold for the registers live over it.
    const PER_RUNG: usize = 250;
    let _serial = super::serial();
    let held = |adds: &[[u8; 3]]| {
        let run = decompiled(|rungs| {
            let mut code = guarded_stores(rungs);
            code.extend(adds.iter().flatten());
            code.push(0xc3); // ASM: ret
            (code, Arch::X86_64)
        });
        comparable(|| RUNGS, |&rungs| run(rungs)).2
    };
    let few = held(&[[0x48, 0x01, 0xc8]; 12]); // ASM: add rax, rcx
    let mut adds = vec![
        [0x48, 0x01, 0xc8], // ASM: add rax, rcx
        [0x48, 0x01, 0xd0], // ASM: add rax, rdx
        [0x48, 0x01, 0xe8], // ASM: add rax, rbp
        [0x48, 0x01, 0xf8], // ASM: add rax, rdi
    ];
    adds.extend((0xc0..=0xf8).step_by(8).map(|rm| [0x4c, 0x01, rm])); // ASM: add rax, r8 to r15
    let many = held(&adds);
    println!("{RUNGS} rungs held {few} bytes under five registers, {many} under sixteen");
    assert!(
        many <= few + RUNGS * PER_RUNG,
        "{RUNGS} rungs held {many} bytes under sixteen registers, {few} under five"
    );
}

/// The registers a call clobbers add no tree to the state kept at each
/// block after it.
///
/// A block's state held its register sets in trees of 16-byte keys: the
/// thirteen registers a call leaves clobbered took 672 bytes in every state.
#[test]
fn a_call_before_many_blocks_costs_no_set_at_each() {
    /// The conditional blocks each function has.
    const RUNGS: usize = 400;
    /// Most heap a rung may hold for the registers the call clobbers.
    const PER_RUNG: usize = 512;
    let _serial = super::serial();
    let held = |first: &[u8]| {
        let run = decompiled(|rungs| {
            let mut code = first.to_vec();
            code.extend(guarded_stores(rungs));
            code.push(0xc3); // ASM: ret
            (code, Arch::X86_64)
        });
        comparable(|| RUNGS, |&rungs| run(rungs)).2
    };
    let bare = held(&[]);
    let called = held(&[0xff, 0xd1]); // ASM: call rcx
    println!("{RUNGS} rungs held {bare} bytes, {called} after a call");
    assert!(
        called <= bare + RUNGS * PER_RUNG,
        "{RUNGS} rungs held {called} bytes after a call, {bare} without one"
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
    assert_scales("jump chain", 200, 4, 24, decompiled(jumps_back));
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
    let mut p = image(code, Arch::X86_64);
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

/// A run of A32 compares, each under the condition the one before it
/// leaves, is lifted in linear time.
///
/// None of them ends the flags' readers, so a scan from each for its own
/// readers takes the square of the run. Eight times the run may take
/// sixteen times as long. The passes over the finished text are left out:
/// they are no part of the reading.
#[test]
fn a_run_of_conditional_compares_is_lifted_in_linear_time() {
    let _serial = super::serial();
    assert_scales("conditional compares", 8192, 8, 16, |compares| {
        let p = compares_in_a_row(compares);
        let a = Analysis::compute(&p);
        let (text, took) = timed(|| decompile_raw(&p, &a, &Overlay::default(), ENTRY));
        assert!(text.is_some_and(|t| !t.is_empty()));
        took
    });
}

/// A run of conditional compares decompiles in linear time, the passes over
/// the finished text included.
///
/// Each line of the run is a choice that no rule takes, and each was held
/// against every line of the function before its own shape was read. Eight
/// times the run may take sixteen times as long.
#[test]
fn a_run_of_conditional_compares_decompiles_in_linear_time() {
    let _serial = super::serial();
    assert_scales("choices in a row", 2048, 8, 16, |compares| {
        let (text, took) = decompiled_in(&compares_in_a_row(compares));
        assert!(text.is_some_and(|t| t.contains(" ? ")));
        took
    });
}

/// Returns an A32 function that compares `r0` with 1, then with each of
/// `compares` numbers while none has matched, and returns 7 when one did.
///
/// # Arguments
///
/// * `compares` - How many compares run under a condition.
fn compares_in_a_row(compares: usize) -> Program {
    let mut code = vec![0xe350_0001_u32]; // ASM: cmp r0, #1
    code.extend((0_u32..256).cycle().take(compares).map(|k| 0x1350_0000 | k)); // ASM: cmpne r0, #k
    code.push(0x03a0_0007); // ASM: moveq r0, #7
    code.push(0xe12f_ff1e); // ASM: bx lr
    image(
        code.iter().flat_map(|w| w.to_le_bytes()).collect(),
        Arch::Arm,
    )
}

/// The slot of glibc's `error` in what [`reopened_calls`] builds.
const ERROR_SLOT: u64 = ENTRY + 0x10_0000;

/// Returns an ELF function of `2 * calls` calls to glibc's `error` with
/// status 1, a branch past each, then `calls` branches to the later half of
/// the calls and a return.
///
/// A branch past the `mov` that sets the status is a way in, so the later
/// half returns and the instruction after each of its calls runs. That
/// instruction after a call of the first half is never reached.
///
/// # Arguments
///
/// * `code` - The function's bytes of a number of calls.
/// * `arch` - Its machine.
/// * `calls` - Half the calls.
fn reopened_calls(code: fn(usize) -> Vec<u8>, arch: Arch, calls: usize) -> Program {
    let mut bytes = code(calls);
    let size = from_usize(bytes.len());
    bytes.extend([0; 8]);
    let sections = vec![
        Section::mapped(".text", ENTRY, 0, size, false, true),
        Section::mapped(".got", ERROR_SLOT, size, 8, true, false),
    ];
    let mut p = Program::raw(bytes, arch, 0x40_0000, Some(ENTRY), sections);
    p.format = BinaryFormat::Elf;
    p.symbols.push(Symbol {
        name: "error".to_owned(),
        addr: ERROR_SLOT,
        kind: SymbolKind::Import,
    });
    p
}

/// Returns the x64 bytes of [`reopened_calls`], the stub of `error` last.
///
/// # Arguments
///
/// * `calls` - Half the calls.
fn reopened_on_x64(calls: usize) -> Vec<u8> {
    let stub = wide(34 * calls + 1);
    let mut code = Vec::new();
    for _ in 0..2 * calls {
        code.extend([0x75, 0x0c]); // ASM: jne the next block
        code.extend([0xbf, 0x01, 0x00, 0x00, 0x00]); // ASM: mov edi, 1
        code.push(0xe8); // ASM: call the stub
        code.extend(le32(stub - (wide(code.len()) + 4)));
        code.extend([0xff, 0xc1]); // ASM: inc ecx
    }
    for k in calls..2 * calls {
        code.extend([0x0f, 0x85]); // ASM: jne the call of block k
        code.extend(le32(wide(14 * k + 7) - (wide(code.len()) + 4)));
    }
    code.push(0xc3); // ASM: ret
    let slot = i64::try_from(ERROR_SLOT - ENTRY).expect("the slot is near");
    code.extend([0xff, 0x25]); // ASM: jmp [the slot]
    code.extend(le32(slot - (stub + 6)));
    code
}

/// Returns the arm64 bytes of [`reopened_calls`], the stub of `error` last.
///
/// # Arguments
///
/// * `calls` - Half the calls.
fn reopened_on_arm64(calls: usize) -> Vec<u8> {
    let field = |distance: i64, bits: u32| {
        u32::try_from(distance & ((1 << bits) - 1)).expect("the field fits its bits")
    };
    let stub = 9 * calls + 1;
    let mut code: Vec<u32> = Vec::new();
    for _ in 0..2 * calls {
        code.push(0x3500_0081); // ASM: cbnz w1, the next block
        code.push(0x5280_0020); // ASM: mov w0, #1
        code.push(0x9400_0000 | field(wide(stub) - wide(code.len()), 26)); // ASM: bl the stub
        code.push(0x1100_0442); // ASM: add w2, w2, #1
    }
    for k in calls..2 * calls {
        let back = field(wide(4 * k + 2) - wide(code.len()), 19);
        code.push(0x3500_0001 | back << 5); // ASM: cbnz w1, the call of block k
    }
    code.push(0xd65f_03c0); // ASM: ret
    let page = |va: u64| i64::try_from(va >> 12).expect("a page number fits");
    let pages = page(ERROR_SLOT) - page(ENTRY + 4 * from_usize(stub));
    code.extend([
        0x9000_0010 | field(pages, 2) << 29 | field(pages >> 2, 19) << 5, // ASM: adrp x16, the slot
        0xf940_0211,                                                      // ASM: ldr x17, [x16]
        0x9100_0210,                                                      // ASM: add x16, x16, #0
        0xd61f_0220,                                                      // ASM: br x17
    ]);
    code.iter().flat_map(|w| w.to_le_bytes()).collect()
}

/// Calls to `error` that a branch found later enters past their status are
/// taken back in time that grows with the calls.
///
/// Each one taken back was looked for from the first call still ended, past
/// the half that stay so, the square of the calls. Eight times the calls may
/// take 24 times as long.
#[test]
fn many_calls_a_later_branch_enters_load_in_linear_time() {
    let _serial = super::serial();
    let shapes: [(&str, fn(usize) -> Vec<u8>, Arch); 2] = [
        ("reopened x64 calls", reopened_on_x64, Arch::X86_64),
        ("reopened arm64 calls", reopened_on_arm64, Arch::Arm64),
    ];
    for (what, code, arch) in shapes {
        assert_scales(what, 500, 8, 24, |calls| {
            let p = reopened_calls(code, arch, calls);
            let (a, took) = timed(|| Analysis::compute(&p));
            let walked = a.function(ENTRY).map(|f| f.instr_count);
            assert_eq!(walked, Some(8 * calls + 1), "{what}: {calls}");
            took
        });
    }
}
