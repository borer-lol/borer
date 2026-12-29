//! Code whose offsets reach the far end of the 64-bit range: a stack
//! pointer moved there, a thread-local slot stated there. Each case
//! decompiles.

use borer_engine::analysis::decompile::decompile;
use borer_engine::analysis::render::next_steps_for;
use borer_engine::analysis::{Analysis, Overlay};
use borer_engine::num::from_usize;
use borer_engine::program::{Arch, BinaryFormat, Program, Section, Symbol, SymbolKind};

/// A push, a pop, a `leave`, stores, loads and calls at a stack offset the
/// code moved to the end of the 64-bit range decompile, where a sum over
/// the offset overflowed.
///
/// `add rsp, rax` moves the stack pointer by whatever `rax` holds, so the
/// offset folded to `i64::MIN` or within a word of `i64::MAX`, and a
/// subtraction of the size `rax` held before a call moved it as far. The next push,
/// pop or `leave` moved it by a word; a second store to the slot there
/// added the first one's width; a call added its home space; a load
/// through `rsp` plus a register spanned the slot past it; a load at the
/// offset was named by its distance from the first stack argument: each a
/// panic in a build that traps overflow. The lifter now folds and probes
/// an offset only within a reach of the entry's, which a push or a pop
/// passes only by a word.
#[test]
fn a_stack_move_past_the_offset_range_decompiles() {
    let _serial = super::serial();
    let after = |imm: u64, rest: &[u8]| {
        let mut code = vec![0x48, 0xb8]; // ASM: mov rax, imm
        code.extend(imm.to_le_bytes());
        code.extend(rest);
        code
    };
    let top = i64::MAX.cast_unsigned();
    let cases = [
        after(
            1 << 63,
            &[
                0x48, 0x01, 0xc4, // ASM: add rsp, rax
                0x50, // ASM: push rax
                0xc3, // ASM: ret
            ],
        ),
        after(
            top - 7,
            &[
                0x48, 0x01, 0xc4, // ASM: add rsp, rax
                0x59, // ASM: pop rcx
                0xc3, // ASM: ret
            ],
        ),
        after(
            top - 7,
            &[
                0x48, 0x01, 0xe0, // ASM: add rax, rsp
                0x48, 0x89, 0xc5, // ASM: mov rbp, rax
                0xc9, // ASM: leave
                0xc3, // ASM: ret
            ],
        ),
        after(
            top - 3,
            &[
                0x48, 0x01, 0xc4, // ASM: add rsp, rax
                0x48, 0x89, 0x0c, 0x24, // ASM: mov [rsp], rcx
                0x66, 0x89, 0x14, 0x24, // ASM: mov [rsp], dx
                0xc3, // ASM: ret
            ],
        ),
        after(
            top - 7,
            &[
                0x48, 0x01, 0xc4, // ASM: add rsp, rax
                0xff, 0xd1, // ASM: call rcx
                0xc3, // ASM: ret
            ],
        ),
        after(
            top - 3,
            &[
                0x48, 0x01, 0xc4, // ASM: add rsp, rax
                0x48, 0x89, 0x0c, 0x24, // ASM: mov [rsp], rcx
                0x8b, 0x04, 0x14, // ASM: mov eax, [rsp+rdx]
                0xc3, // ASM: ret
            ],
        ),
        after(
            1 << 63,
            &[
                0x48, 0x01, 0xc4, // ASM: add rsp, rax
                0x48, 0x8b, 0x04, 0x24, // ASM: mov rax, [rsp]
                0xc3, // ASM: ret
            ],
        ),
        after(
            1 << 63,
            &[
                0xff, 0xd1, // ASM: call rcx
                0x48, 0x29, 0xc4, // ASM: sub rsp, rax
                0x48, 0x8b, 0x04, 0x24, // ASM: mov rax, [rsp]
                0xc3, // ASM: ret
            ],
        ),
    ];
    for code in cases {
        assert!(decompiles(&code, "__chkstk", 0x1080), "{code:x?}");
    }
}

/// A thread-local slot a constructor's code states past the top of the
/// address space decompiles, where naming the slot's global added its
/// offset to the TLS base unchecked.
///
/// `Foo::Foo` stores through its TLS block at `-8`: the class scan ignores
/// offsets above `u32::MAX`, and even when a caller inserts that slot
/// directly, naming its global keeps the address as it is rather than
/// overflowing the TLS base.
#[test]
fn a_thread_local_slot_past_the_top_decompiles() {
    let _serial = super::serial();
    let code = [
        0x65, 0x48, 0x8b, 0x04, 0x25, 0x58, 0x00, 0x00, 0x00, // ASM: mov rax, gs:[0x58]
        0x48, 0x8b, 0x04, 0xd0, // ASM: mov rax, [rax+rdx*8]
        0x48, 0x89, 0x48, 0xf8, // ASM: mov [rax-8], rcx
        0xc3, // ASM: ret
    ];
    let text = Section::mapped(".text", 0x1000, 0, 0x100, false, true);
    let mut bytes = vec![0xcc; 0x100];
    bytes[..code.len()].copy_from_slice(&code);
    let mut p = Program::raw(bytes, Arch::X86_64, 0, Some(0x1000), vec![text]);
    p.symbols = vec![Symbol {
        name: "Foo::Foo".to_owned(),
        addr: 0x1000,
        kind: SymbolKind::Local,
    }];
    let mut a = Analysis::compute(&p);
    assert!(a.classes.tls_slots.is_empty());
    a.classes.tls_slots.insert(u64::MAX - 7, "Foo".to_owned());
    assert!(decompile(&p, &a, &Overlay::default(), 0x1000).is_some());
}

/// A 32-bit function of many jumps back to its entry decompiles, with
/// its next steps, in time well under the square of the jumps.
///
/// `F: mov eax, [ecx]`, then the jumps, each `jnz F`, then `ret`. Each
/// jump is a block. Reading the convention asks nothing of a conditional
/// jump, and a scan of a function's head stops at its cap of instructions
/// rather than stepping through every block after it. Three readings took
/// the square of the jumps: each jump's test was compared with every
/// earlier one's for a twin, each guard merge copied the entry's whole
/// predecessor list for every jump it took in, and the next steps' loop
/// rule read every block for each jump back, sixty-four times as long for
/// eight times the jumps. A guard merge still scans the entry's list once
/// for each jump it takes in, one comparison per entry and no copy, so a
/// square term with a small step stays. The bound, thirty-two, holds while
/// the gate runs heavy steps beside it.
#[test]
fn a_ladder_of_jumps_to_the_entry_decompiles() {
    /// The jumps back to the entry in the shorter ladder.
    const RUNGS: usize = 4000;
    let _serial = super::serial();
    let timed = |rungs: usize| {
        let mut code = vec![0x8b, 0x01]; // ASM: mov eax, [ecx]
        for _ in 0..rungs {
            let back = i32::try_from(code.len() + 6).unwrap();
            code.extend([0x0f, 0x85]); // ASM: jnz 0x401000
            code.extend((-back).to_le_bytes());
        }
        code.push(0xc3); // ASM: ret
        let size = u64::try_from(code.len()).unwrap();
        let text = Section::mapped(".text", 0x40_1000, 0, size, false, true);
        let mut p = Program::raw(code, Arch::X86, 0x40_0000, Some(0x40_1000), vec![text]);
        p.format = BinaryFormat::Pe;
        let a = Analysis::compute(&p);
        let o = Overlay::default();
        let (text, took) = super::timed(|| {
            let text = decompile(&p, &a, &o, 0x40_1000);
            std::hint::black_box(next_steps_for(
                &p,
                &a,
                &o,
                0x40_1000,
                text.as_deref().unwrap_or_default(),
            ));
            text
        });
        assert!(text.is_none_or(|t| !t.is_empty()));
        took
    };
    super::assert_scales("ladder", RUNGS, 8, 32, timed);
}

/// Checks that a function of twice the blocks takes at most three times the
/// heap to decompile, where each block leaves the ones after it facts of
/// its own.
///
/// A block's state knows what every block before it left. A copy of it all
/// per block takes four times the heap for twice the blocks.
///
/// # Arguments
///
/// * `arch` - The instruction set, x86 or x64.
/// * `head` - What the function starts with.
/// * `short` - The blocks of the shorter function.
/// * `fills` - The facts a block leaves, then it branches to `tail`.
/// * `fill` - The instructions that leave the fact of a number, as many
///   bytes for each.
/// * `tail` - The one exit.
fn blocks_that_fill_take_little_heap(
    arch: Arch,
    head: &[u8],
    short: u32,
    fills: u32,
    fill: impl Fn(u32) -> Vec<u8>,
    tail: &[u8],
) {
    let filled = |blocks: u32| {
        let mut code = head.to_vec();
        for i in 0..blocks {
            let start = code.len();
            code.extend((0..fills).flat_map(|n| fill(fills * i + n)));
            code.extend([0xf7, 0xc7]); // ASM: test edi, 1 << (i % 31)
            code.extend((1u32 << (i % 31)).to_le_bytes());
            code.extend([0x0f, 0x85]); // ASM: jnz to the tail
            let block = u32::try_from(code.len() + 4 - start).unwrap_or(u32::MAX);
            code.extend((block * (blocks - 1 - i)).to_le_bytes());
        }
        code.extend(tail);
        let size = from_usize(code.len());
        let text = Section::mapped(".text", 0x1000, 0, size, false, true);
        let p = Program::raw(code, arch, 0, Some(0x1000), vec![text]);
        let a = Analysis::compute(&p);
        (p, a)
    };
    let [little, much] = [short, 2 * short].map(|blocks| {
        let (_, text, peak) = super::comparable(
            || filled(blocks),
            |(p, a)| decompile(p, a, &Overlay::default(), 0x1000),
        );
        assert!(text.is_some(), "{blocks} blocks do not decompile");
        peak
    });
    assert!(
        much < 3 * little,
        "{little} bytes for {short} blocks, {much} for twice as many"
    );
}

/// Returns an instruction that ends in 32 bits of displacement or constant.
///
/// # Arguments
///
/// * `opcode` - Its bytes before them.
/// * `last` - Their value.
fn with_dword(opcode: &[u8], last: u32) -> Vec<u8> {
    [opcode, &last.to_le_bytes()].concat()
}

/// Blocks that each fill stack slots of their own decompile in little heap,
/// sixteen a block or one.
#[test]
fn a_slot_filled_per_block_decompiles_in_little_heap() {
    let _serial = super::serial();
    for (short, fills) in [(128, 16), (256, 1)] {
        blocks_that_fill_take_little_heap(
            Arch::X86_64,
            &[0x48, 0x81, 0xec, 0x00, 0x00, 0x04, 0x00], // ASM: sub rsp, 0x40000
            short,
            fills,
            |i| {
                let store = [0xc7, 0x84, 0x24]; // ASM: mov dword [rsp + 8 * i], i + 7
                with_dword(&with_dword(&store, 8 * i), i + 7)
            },
            &[
                0x48, 0x81, 0xc4, 0x00, 0x00, 0x04, 0x00, // ASM: add rsp, 0x40000
                0xc3, // ASM: ret
            ],
        );
    }
}

/// Blocks that each push words a call left nothing in decompile in little
/// heap.
#[test]
fn a_room_pushed_per_block_decompiles_in_little_heap() {
    let _serial = super::serial();
    blocks_that_fill_take_little_heap(
        Arch::X86,
        &[
            0x55, // ASM: push ebp
            0x89, 0xe5, // ASM: mov ebp, esp
            0xff, 0xd0, // ASM: call eax
        ],
        128,
        16,
        |_| vec![0x51], // ASM: push ecx
        &[
            0x89, 0xec, // ASM: mov esp, ebp
            0x5d, // ASM: pop ebp
            0xc3, // ASM: ret
        ],
    );
}

/// Blocks that each store and load 32 bytes of the frame at offsets of their
/// own decompile in little heap.
#[test]
fn a_wide_access_per_block_decompiles_in_little_heap() {
    let _serial = super::serial();
    blocks_that_fill_take_little_heap(
        Arch::X86_64,
        &[0x48, 0x81, 0xec, 0x00, 0x00, 0x04, 0x00], // ASM: sub rsp, 0x40000
        128,
        16,
        |i| {
            let store = [0xc5, 0xfc, 0x11, 0x84, 0x24]; // ASM: vmovups [rsp + 64 * i], ymm0
            let load = [0xc5, 0xfc, 0x10, 0x8c, 0x24]; // ASM: vmovups ymm1, [rsp + 64 * i + 32]
            [with_dword(&store, 64 * i), with_dword(&load, 64 * i + 32)].concat()
        },
        &[
            0x48, 0x81, 0xc4, 0x00, 0x00, 0x04, 0x00, // ASM: add rsp, 0x40000
            0xc3, // ASM: ret
        ],
    );
}

/// Blocks that each make room of a size only known at run time decompile in
/// little heap.
#[test]
fn an_alloca_per_block_decompiles_in_little_heap() {
    let _serial = super::serial();
    blocks_that_fill_take_little_heap(
        Arch::X86_64,
        &[
            0x55, // ASM: push rbp
            0x48, 0x89, 0xe5, // ASM: mov rbp, rsp
        ],
        128,
        16,
        |_| {
            vec![
                0x48, 0x89, 0xec, // ASM: mov rsp, rbp
                0x48, 0x29, 0xc4, // ASM: sub rsp, rax
            ]
        },
        &[
            0x48, 0x89, 0xec, // ASM: mov rsp, rbp
            0x5d, // ASM: pop rbp
            0xc3, // ASM: ret
        ],
    );
}

/// Builds a 32-bit image of a caller above `levels` functions of tail
/// jumps, the last one jumping to a lone `ret 4`.
///
/// The caller is `push 1; call f` `calls` times, then `ret`. With `thunks`
/// it calls each of that many functions `jmp f` in turn instead. `f` and
/// each function after it is `jumps` jumps to the next one, each but the
/// last behind a `jz` over it.
///
/// # Arguments
///
/// * `calls` - The caller's calls.
/// * `thunks` - The thunks the calls go through, 0 to call `f` itself.
/// * `jumps` - The tail jumps of each function, at least one.
/// * `levels` - The functions of tail jumps.
///
/// # Returns
///
/// The image and the entry of every function but the thunks, the caller's
/// first and the `ret`'s last.
fn tail_tower(calls: u32, thunks: u32, jumps: u32, levels: u32) -> (Program, Vec<u64>) {
    /// The caller's entry.
    const CALLER: u32 = 0x40_1000;
    /// The bytes of a `jmp` with a 32-bit displacement.
    const THUNK: u32 = 5;
    let first_thunk = CALLER + 7 * calls + 1;
    let stride = (7 * calls.max(jumps) + 1 + THUNK * thunks).next_multiple_of(0x1000);
    let mut code = Vec::new();
    let mut ranges = Vec::new();
    let mut entries = Vec::new();
    let to = |code: &mut Vec<u8>, op: u8, target: u32| {
        code.push(op);
        let next = CALLER + u32::try_from(code.len()).expect("the image fits 32 bits") + 4;
        code.extend(target.wrapping_sub(next).to_le_bytes());
    };
    for level in 0..=levels + 1 {
        let entry = CALLER + level * stride;
        code.resize(
            usize::try_from(level * stride).expect("the image fits 32 bits"),
            0xcc,
        );
        if level == 0 {
            for call in 0..calls {
                let callee = call
                    .checked_rem(thunks)
                    .map_or(entry + stride, |k| first_thunk + THUNK * k);
                code.extend([0x6a, 0x01]); // ASM: push 1
                to(&mut code, 0xe8, callee); // ASM: call f or its thunk
            }
            code.push(0xc3); // ASM: ret
        } else if level <= levels {
            for _ in 1..jumps {
                code.extend([0x74, 0x05]); // ASM: jz past the jmp
                to(&mut code, 0xe9, entry + stride); // ASM: jmp the next level
            }
            to(&mut code, 0xe9, entry + stride); // ASM: jmp the next level
        } else {
            code.extend([0xc2, 0x04, 0x00]); // ASM: ret 4
        }
        let end = CALLER + u32::try_from(code.len()).expect("the image fits 32 bits");
        ranges.push((u64::from(entry), u64::from(end)));
        entries.push(u64::from(entry));
        if level == 0 {
            for k in 0..thunks {
                to(&mut code, 0xe9, entry + stride); // ASM: jmp f
                let thunk = u64::from(first_thunk + THUNK * k);
                ranges.push((thunk, thunk + u64::from(THUNK)));
            }
        }
    }
    let size = u64::try_from(code.len()).expect("the image fits 32 bits");
    let base = u64::from(CALLER);
    let text = Section::mapped(".text", base, 0, size, false, true);
    let mut p = Program::raw(code, Arch::X86, 0x40_0000, Some(base), vec![text]);
    p.function_ranges = ranges;
    (p, entries)
}

/// A 32-bit call to a function four levels of a thousand tail jumps above
/// its `ret` decompiles.
///
/// Reading what the callee pops walked every jump's target afresh, 1000^4
/// walks of the `ret`; each level is now read once.
#[test]
fn a_call_above_levels_of_tail_jumps_decompiles() {
    let _serial = super::serial();
    let (p, entries) = tail_tower(1, 0, 1000, 4);
    let a = Analysis::compute(&p);
    for pair in entries[1..].windows(2) {
        let f = a.function(pair[0]).unwrap();
        assert_eq!(f.blocks.len(), 1999, "{:#x}", pair[0]);
        assert_eq!(f.callees, pair[1..], "{:#x}", pair[0]);
    }
    assert!(decompile(&p, &a, &Overlay::default(), entries[0]).is_some());
}

/// Many 32-bit calls to one function of many tail jumps decompile in time
/// that grows with the calls and the jumps, not with their product, whether
/// they name it or each goes through a thunk of its own.
///
/// Every call site asks what its callee pops, several times over, and each
/// ask read all the callee's jumps again: eight times the calls to eight
/// times the jumps took 64 times as long. Keeping the answer for the callee
/// alone left a thunk per call reading them again for each thunk, and so
/// did asking what the callee does to the x87 stack. Both answers are now
/// kept for every function on the way, and 32 leaves room for a loaded
/// machine.
#[test]
fn many_calls_to_one_function_of_tail_jumps_decompile_in_linear_time() {
    /// The tail jumps of the callee for each call to it.
    const JUMPS_PER_CALL: usize = 50;
    let _serial = super::serial();
    for (what, thunks_per_call) in [
        ("calls above tail jumps", 0),
        ("calls through thunks above tail jumps", 1),
    ] {
        super::assert_scales(what, 250, 8, 32, |calls| {
            let jumps = JUMPS_PER_CALL * calls;
            let thunks = thunks_per_call * calls;
            let (p, entries) = tail_tower(
                u32::try_from(calls).unwrap(),
                u32::try_from(thunks).unwrap(),
                u32::try_from(jumps).unwrap(),
                1,
            );
            let a = Analysis::compute(&p);
            let f = a.function(entries[1]).unwrap();
            assert_eq!(f.blocks.len(), 2 * jumps - 1, "{what}: {calls} calls");
            let caller = a.function(entries[0]).unwrap();
            assert_eq!(caller.callees.len(), thunks.max(1), "{what}");
            let (text, took) = super::timed(|| decompile(&p, &a, &Overlay::default(), entries[0]));
            assert!(text.is_some_and(|t| !t.is_empty()));
            took
        });
    }
}

/// Decompiles 64-bit `code` at 0x1000, a `ret` at 0x1080, with one symbol.
///
/// # Arguments
///
/// * `code` - The function's bytes, at most 0x80 of them.
/// * `name` - The symbol's name.
/// * `addr` - Where it names.
///
/// # Returns
///
/// Whether the function decompiled.
fn decompiles(code: &[u8], name: &str, addr: u64) -> bool {
    let text = Section::mapped(".text", 0x1000, 0, 0x100, false, true);
    let mut bytes = vec![0xcc; 0x100];
    bytes[..code.len()].copy_from_slice(code);
    bytes[0x80] = 0xc3; // ASM: ret
    let mut p = Program::raw(bytes, Arch::X86_64, 0, Some(0x1000), vec![text]);
    p.symbols = vec![Symbol {
        name: name.to_owned(),
        addr,
        kind: SymbolKind::Local,
    }];
    let a = Analysis::compute(&p);
    decompile(&p, &a, &Overlay::default(), 0x1000).is_some()
}
