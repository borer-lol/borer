//! Code whose offsets reach the far end of the 64-bit range: a stack
//! pointer moved there, a thread-local slot stated there. Each case
//! decompiles.

use borer_engine::analysis::decompile::decompile;
use borer_engine::analysis::render::next_steps_for;
use borer_engine::analysis::{Analysis, Overlay};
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

/// A 32-bit call to a function four levels of a thousand tail jumps above
/// its `ret` decompiles.
///
/// The caller is `call f; ret`. `f` is a thousand jumps to `g`, each but
/// the last behind a `jz` over it, `g` the same to `h`, `h` to `i` and `i`
/// to a lone `ret 4`. Reading what `f` pops walked every jump's target
/// afresh, 1000^4 walks of the `ret`; each level is now read once.
#[test]
fn a_call_above_levels_of_tail_jumps_decompiles() {
    /// The tail jumps of each function.
    const JUMPS: u32 = 1000;
    /// The functions of tail jumps, one above the other.
    const LEVELS: u32 = 4;
    /// The bytes from one function's entry to the next one's.
    const STRIDE: u32 = 0x2000;
    /// The caller's entry.
    const CALLER: u32 = 0x40_1000;
    let _serial = super::serial();
    let mut code = Vec::new();
    let mut ranges = Vec::new();
    let to = |code: &mut Vec<u8>, op: u8, target: u32| {
        code.push(op);
        let next = CALLER + u32::try_from(code.len()).unwrap() + 4;
        code.extend(target.wrapping_sub(next).to_le_bytes());
    };
    for level in 0..=LEVELS + 1 {
        let entry = CALLER + level * STRIDE;
        code.resize(usize::try_from(level * STRIDE).unwrap(), 0xcc);
        if level == 0 {
            to(&mut code, 0xe8, entry + STRIDE); // ASM: call f
            code.push(0xc3); // ASM: ret
        } else if level <= LEVELS {
            for _ in 1..JUMPS {
                code.extend([0x74, 0x05]); // ASM: jz past the jmp
                to(&mut code, 0xe9, entry + STRIDE); // ASM: jmp the next level
            }
            to(&mut code, 0xe9, entry + STRIDE); // ASM: jmp the next level
        } else {
            code.extend([0xc2, 0x04, 0x00]); // ASM: ret 4
        }
        let end = CALLER + u32::try_from(code.len()).unwrap();
        ranges.push((u64::from(entry), u64::from(end)));
    }
    let size = u64::try_from(code.len()).unwrap();
    let base = u64::from(CALLER);
    let text = Section::mapped(".text", base, 0, size, false, true);
    let mut p = Program::raw(code, Arch::X86, 0x40_0000, Some(base), vec![text]);
    p.function_ranges = ranges;
    let a = Analysis::compute(&p);
    for level in 1..=LEVELS {
        let f = a.function(u64::from(CALLER + level * STRIDE)).unwrap();
        assert_eq!(f.blocks.len(), 1999, "level {level}");
        let next = u64::from(CALLER + (level + 1) * STRIDE);
        assert_eq!(f.callees, [next], "level {level}");
    }
    assert!(decompile(&p, &a, &Overlay::default(), base).is_some());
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
