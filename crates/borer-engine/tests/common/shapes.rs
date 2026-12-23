//! Functions of a chosen size and shape, hand-assembled: what the bars on
//! growth and the perf scenarios decompile.

use borer_engine::num::from_usize;
use borer_engine::program::{Arch, Program, Section};

/// Where each function's code is mapped and entered.
pub(crate) const ENTRY: u64 = 0x40_1000;

/// Returns an image of `code` alone, mapped and entered at [`ENTRY`].
///
/// # Arguments
///
/// * `code` - The bytes of `.text`.
/// * `arch` - The instruction set they are written in.
pub(crate) fn image(code: Vec<u8>, arch: Arch) -> Program {
    let size = from_usize(code.len());
    let text = Section::mapped(".text", ENTRY, 0, size, false, true);
    Program::raw(code, arch, 0x40_0000, Some(ENTRY), vec![text])
}

/// Returns `v` as the 32-bit little-endian field an instruction holds.
///
/// # Arguments
///
/// * `v` - A displacement or immediate that fits 32 bits.
pub(crate) fn le32(v: i64) -> [u8; 4] {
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
pub(crate) fn frame_of(frame: i64) -> (Vec<u8>, Vec<u8>) {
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
pub(crate) fn wide(n: usize) -> i64 {
    i64::try_from(n).expect("a count of rungs fits")
}

/// Returns an x64 function whose frame holds a slot per rung above 0x20
/// bytes of its own, the bytes `fill` writes between its opening and its
/// return.
///
/// # Arguments
///
/// * `rungs` - The slots.
/// * `fill` - Writes the function's body.
pub(crate) fn slots_and_computed_loads(
    rungs: usize,
    fill: impl FnOnce(&mut Vec<u8>),
) -> (Vec<u8>, Arch) {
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
pub(crate) fn store_rdx(code: &mut Vec<u8>, k: i64) {
    code.extend([0x48, 0x89, 0x94, 0x24]); // ASM: mov [rsp+0x20+8k], rdx
    code.extend(le32(0x20 + 8 * k));
}

/// Writes a load through a computed address that may reach any slot of
/// [`slots_and_computed_loads`].
///
/// # Arguments
///
/// * `code` - The function's bytes so far.
pub(crate) fn computed_load(code: &mut Vec<u8>) {
    code.extend([0x03, 0x44, 0x8c, 0x20]); // ASM: add eax, [rsp+rcx*4+0x20]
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
pub(crate) fn calls_in_a_row(
    rungs: usize,
    open: &[u8],
    close: impl Fn(i64) -> Vec<u8>,
) -> (Vec<u8>, Arch) {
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

/// Returns a 32-bit chain of jumps, each to the one before, whose text is a
/// run of nested blocks closed by `goto`s.
///
/// # Arguments
///
/// * `rungs` - The jumps.
pub(crate) fn jumps_back(rungs: usize) -> (Vec<u8>, Arch) {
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
pub(crate) fn tail_chain(links: usize) -> (Program, u64) {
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
    (image(code, Arch::X86_64), ENTRY + from_usize(base))
}
