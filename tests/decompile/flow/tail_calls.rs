//! Conditional jumps into another function, on x86.
//!
//! A `jne f` with the frame torn down is the tail call `if (c) return
//! f(args);`, written as an unconditional `jmp f` is, when something calls
//! `f`. A jump to a piece only jumps reach, or with the frame still up,
//! stays a jump.

use borer_engine::analysis::protos::Proto;
use borer_engine::program::{Program, Symbol, SymbolKind};

use crate::*;

/// Where the 64-bit images start.
const TEXT64: u64 = 0x1_4000_1000;
/// Where the 32-bit image starts.
const TEXT32: u64 = 0x40_1000;

/// Names three functions, one every 16 bytes: the one with the conditional
/// jump, another that reaches its target, and the target.
///
/// # Arguments
///
/// * `p` - The image.
/// * `at` - Its first address.
/// * `target` - The target's name.
fn named(mut p: Program, at: u64, target: &str) -> Program {
    p.symbols = [("caller", at), ("other", at + 0x10), (target, at + 0x20)]
        .iter()
        .map(|&(name, addr)| Symbol {
            name: name.to_owned(),
            addr,
            kind: SymbolKind::Local,
        })
        .collect();
    p
}

/// Lays out three functions, one every 16 bytes, `int3` between them.
///
/// # Arguments
///
/// * `bodies` - Their bytes, at most 16 each.
fn spaced(bodies: [&[u8]; 3]) -> Vec<u8> {
    bodies
        .iter()
        .flat_map(|body| body.iter().copied().chain(std::iter::repeat(0xcc)).take(16))
        .collect()
}

/// `add2`, which adds its two register arguments.
const ADD2: [u8; 5] = [
    0x48, 0x8d, 0x04, 0x11, // ASM: lea rax,[rcx+rdx]
    0xc3, // ASM: ret
];

/// A conditional jump to a function something calls returns its call.
///
/// The caller never names `rdx`, which only the callee reads: it is its
/// second parameter.
#[test]
fn a_conditional_jump_to_a_called_function_returns_its_call() {
    let caller = [
        0x48, 0x85, 0xc9, // ASM: test rcx,rcx
        0x75, 0x1b, // ASM: jne add2
        0x31, 0xc0, // ASM: xor eax,eax
        0xc3, // ASM: ret
    ];
    let other = [
        0xba, 0x03, 0x00, 0x00, 0x00, // ASM: mov edx,3
        0xe8, 0x06, 0x00, 0x00, 0x00, // ASM: call add2
        0x48, 0xff, 0xc0, // ASM: inc rax
        0xc3, // ASM: ret
    ];
    let p = named(program64(&spaced([&caller, &other, &ADD2])), TEXT64, "add2");
    let text = runs_agree(&p, TEXT64);
    assert!(text.contains("return add2(a1, a2);"), "{text}");
    assert!(!text.contains("goto"), "{text}");
    replays_clean(&p, &Analysis::compute(&p), &[TEXT64]);
}

/// The stack arguments a 32-bit conditional tail call hands on are the
/// caller's own, above the return address the jump leaves in place.
#[test]
fn a_32_bit_conditional_tail_call_hands_its_stack_arguments_on() {
    let caller = [
        0x83, 0x7c, 0x24, 0x04, 0x00, // ASM: cmp dword [esp+4],0
        0x75, 0x19, // ASM: jne add2
        0x31, 0xc0, // ASM: xor eax,eax
        0xc3, // ASM: ret
    ];
    let other = [
        0x6a, 0x02, // ASM: push 2
        0x6a, 0x01, // ASM: push 1
        0xe8, 0x07, 0x00, 0x00, 0x00, // ASM: call add2
        0x83, 0xc4, 0x08, // ASM: add esp,8
        0x40, // ASM: inc eax
        0xc3, // ASM: ret
    ];
    let add2 = [
        0x8b, 0x44, 0x24, 0x04, // ASM: mov eax,[esp+4]
        0x03, 0x44, 0x24, 0x08, // ASM: add eax,[esp+8]
        0xc3, // ASM: ret
    ];
    let p = named(program32(&spaced([&caller, &other, &add2])), TEXT32, "add2");
    let text = decompiled(&p, TEXT32);
    assert!(text.contains("return add2(a1, a2);"), "{text}");
    assert!(!text.contains("goto"), "{text}");
    replays_clean(&p, &Analysis::compute(&p), &[TEXT32]);
}

/// A function that hands nothing back writes the call as a statement.
#[test]
fn a_conditional_tail_call_of_a_void_function_is_a_statement() {
    let caller = [
        0x48, 0x85, 0xc9, // ASM: test rcx,rcx
        0x75, 0x1b, // ASM: jne clear
        0xc3, // ASM: ret
    ];
    let other = [
        0xe8, 0x0b, 0x00, 0x00, 0x00, // ASM: call clear
        0x31, 0xc0, // ASM: xor eax,eax
        0xc3, // ASM: ret
    ];
    let clear = [
        0x48, 0xc7, 0x01, 0x00, 0x00, 0x00, 0x00, // ASM: mov qword [rcx],0
        0xc3, // ASM: ret
    ];
    let p = named(
        program64(&spaced([&caller, &other, &clear])),
        TEXT64,
        "clear",
    );
    let text = decompiled(&p, TEXT64);
    assert!(text.contains("clear(a1);"), "{text}");
    assert!(!text.contains("return clear("), "{text}");
    assert!(!text.contains("goto"), "{text}");
}

/// A conditional jump that is no certain tail call stays a jump.
///
/// Nothing calls the first one's target, which another jump alone reaches,
/// as the cold part of a split function is. The second one's frame is
/// still up, so its target runs on that frame. Neither header lists the
/// parameter only the target reads, or widens the result to the target's.
#[test]
fn a_conditional_jump_to_a_piece_or_from_a_live_frame_stays_a_jump() {
    let torn_down = [
        0x48, 0x85, 0xc9, // ASM: test rcx,rcx
        0x75, 0x1b, // ASM: jne target
        0x31, 0xc0, // ASM: xor eax,eax
        0xc3, // ASM: ret
    ];
    let live = [
        0x48, 0x83, 0xec, 0x08, // ASM: sub rsp,8
        0x48, 0x85, 0xc9, // ASM: test rcx,rcx
        0x75, 0x17, // ASM: jne target
        0x59, // ASM: pop rcx
        0x31, 0xc0, // ASM: xor eax,eax
        0xc3, // ASM: ret
    ];
    let jumps = [0xeb, 0x0e]; // ASM: jmp target
    let calls = [
        0xe8, 0x0b, 0x00, 0x00, 0x00, // ASM: call target
        0x48, 0xff, 0xc0, // ASM: inc rax
        0xc3, // ASM: ret
    ];
    let cases: [(&[u8], &[u8]); 2] = [(&torn_down[..], &jumps[..]), (&live[..], &calls[..])];
    for (caller, other) in cases {
        let p = named(program64(&spaced([caller, other, &ADD2])), TEXT64, "target");
        let text = decompiled(&p, TEXT64);
        assert!(text.contains("goto *0x140001020;"), "{text}");
        assert!(!text.contains("target("), "{text}");
        assert!(!text.contains("a2"), "{text}");
        assert!(text.contains("uint32_t caller("), "{text}");
    }
}

/// A caller passes a function that starts with a conditional tail call what
/// the tail call's target takes.
///
/// `outer` jumps to `caller`, whose `jne add2` alone reads `rdx`: both take
/// two parameters.
#[test]
fn a_caller_of_a_conditional_tail_call_passes_its_arguments_on() {
    let caller = [
        0x48, 0x85, 0xc9, // ASM: test rcx,rcx
        0x75, 0x1b, // ASM: jne add2
        0x31, 0xc0, // ASM: xor eax,eax
        0xc3, // ASM: ret
    ];
    let other = [
        0xba, 0x03, 0x00, 0x00, 0x00, // ASM: mov edx,3
        0xe8, 0x06, 0x00, 0x00, 0x00, // ASM: call add2
        0x48, 0xff, 0xc0, // ASM: inc rax
        0xc3, // ASM: ret
    ];
    let mut code = spaced([&caller, &other, &ADD2]);
    code.extend([0xeb, 0xce]); // ASM: jmp caller
    let mut p = named(program64(&code), TEXT64, "add2");
    p.symbols.push(Symbol {
        name: "outer".to_owned(),
        addr: TEXT64 + 0x30,
        kind: SymbolKind::Local,
    });
    let text = decompiled(&p, TEXT64 + 0x30);
    assert!(text.contains("return caller(a1, a2);"), "{text}");
}

/// A 32-bit conditional jump to a function that pops other argument bytes
/// than its own stays a jump: whoever called would find its stack moved.
#[test]
fn a_conditional_jump_to_a_function_that_pops_otherwise_stays_a_jump() {
    let caller = [
        0x83, 0x7c, 0x24, 0x04, 0x00, // ASM: cmp dword [esp+4],0
        0x75, 0x19, // ASM: jne add2
        0x31, 0xc0, // ASM: xor eax,eax
        0xc2, 0x04, 0x00, // ASM: ret 4
    ];
    let other = [
        0x6a, 0x02, // ASM: push 2
        0x6a, 0x01, // ASM: push 1
        0xe8, 0x07, 0x00, 0x00, 0x00, // ASM: call add2
        0x40, // ASM: inc eax
        0xc3, // ASM: ret
    ];
    let add2 = [
        0x8b, 0x44, 0x24, 0x04, // ASM: mov eax,[esp+4]
        0x03, 0x44, 0x24, 0x08, // ASM: add eax,[esp+8]
        0xc2, 0x08, 0x00, // ASM: ret 8
    ];
    let p = named(program32(&spaced([&caller, &other, &add2])), TEXT32, "add2");
    let text = decompiled(&p, TEXT32);
    assert!(text.contains("goto *0x401020;"), "{text}");
    assert!(!text.contains("a2"), "{text}");
}

/// Stating how an import pops its argument, after the function was read
/// without it, makes the jump past the call a tail call.
///
/// Until then nothing says where the stack pointer stands at the `jne`. The
/// text read again on the same analysis is that of a fresh one.
#[test]
fn a_prototype_stated_for_a_call_before_the_jump_is_read_again() {
    const SLOT: u64 = 0x40_2000;
    let mut code = vec![
        0xff, 0x74, 0x24, 0x04, // ASM: push dword [esp+4]
        0xff, 0x15, 0x00, 0x20, 0x40, 0x00, // ASM: call [0x402000]
        0x85, 0xc0, // ASM: test eax,eax
        0x75, 0x12, // ASM: jne next
        0x31, 0xc0, // ASM: xor eax,eax
        0xc2, 0x04, 0x00, // ASM: ret 4
    ];
    code.resize(0x20, 0xcc);
    code.extend([
        0x8b, 0x44, 0x24, 0x04, // ASM: mov eax,[esp+4]
        0x40, // ASM: inc eax
        0xc2, 0x04, 0x00, // ASM: ret 4
    ]);
    code.resize(0x30, 0xcc);
    code.extend([
        0x6a, 0x01, // ASM: push 1
        0xe8, 0xe9, 0xff, 0xff, 0xff, // ASM: call next
        0xc3, // ASM: ret
    ]);
    let mut p = program32(&code);
    p.symbols = [
        ("caller", TEXT32, SymbolKind::Local),
        ("next", TEXT32 + 0x20, SymbolKind::Local),
        ("other", TEXT32 + 0x30, SymbolKind::Local),
        ("own.dll!check", SLOT, SymbolKind::Import),
    ]
    .into_iter()
    .map(|(name, addr, kind)| Symbol {
        name: name.to_owned(),
        addr,
        kind,
    })
    .collect();
    let a = Analysis::compute(&p);
    let mut stated = Overlay::default();
    let before = decompile(&p, &a, &stated, TEXT32).expect("decompiles");
    assert!(before.contains("goto *0x401020;"), "{before}");
    let plain = stated.clone();
    let proto = Proto::parse("int __stdcall f(int)").expect("a prototype");
    stated.prototypes.insert(SLOT, proto);
    a.derived.moved(&a, &plain, &stated);
    let after = decompile(&p, &a, &stated, TEXT32).expect("decompiles");
    let fresh = decompile(&p, &Analysis::compute(&p), &stated, TEXT32);
    assert_eq!(Some(&after), fresh.as_ref());
    assert!(after.contains("return next("), "{after}");
    assert!(!after.contains("goto"), "{after}");
}
