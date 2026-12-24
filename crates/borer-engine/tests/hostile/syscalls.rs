//! Code full of the bytes of a system call that make none: finding the
//! real one reads each block once.

use std::time::Duration;

use borer_engine::analysis::Analysis;
use borer_engine::analysis::syscalls::syscall_sites;
use borer_engine::isa::a32::{Mode, Modes};
use borer_engine::program::{Arch, BinaryFormat, Program, Section};

use super::{assert_scales, serial, timed};

/// Where the code is mapped, and entered.
const TEXT: u64 = 0x1000;

/// Instructions in the smaller block.
const SIZE: usize = 1 << 13;

/// Returns the time to find the system calls of a block that repeats one
/// instruction before it makes a call, its analysis left out.
///
/// # Arguments
///
/// * `arch` - The machine.
/// * `filler` - The instruction repeated.
/// * `call` - The call and the return after it.
/// * `count` - How often the instruction is repeated.
///
/// # Panics
///
/// When the one call is not found.
fn search(arch: Arch, filler: &[u8], call: &[u8], count: usize) -> Duration {
    let mut code = filler.repeat(count);
    code.extend_from_slice(call);
    let len = u64::try_from(code.len()).expect("a small image");
    let text = Section::mapped(".text", TEXT, 0, len, false, true);
    let mut p = Program::raw(code, arch, 0, Some(TEXT), vec![text]);
    p.format = BinaryFormat::Elf;
    if arch == Arch::Arm {
        p.modes = Modes::from_marks(vec![(TEXT, Mode::Arm)]);
    }
    let a = Analysis::compute(&p);
    let (sites, took) = timed(|| syscall_sites(&p, &a));
    assert_eq!(sites.len(), 1, "{count} instructions before the call");
    took
}

/// Immediates that hold `int 0x80` do not make the search read their block
/// again for each.
#[test]
fn immediates_that_encode_a_system_call_are_read_once() {
    let _serial = serial();
    let filler = [0xb8, 0xcd, 0x80, 0xcd, 0x80]; // ASM: mov eax, 0x80cd80cd
    let call = [
        0x0f, 0x05, // ASM: syscall
        0xc3, // ASM: ret
    ];
    assert_scales("encoded calls", SIZE, 8, 32, |n| {
        search(Arch::X86_64, &filler, &call, n)
    });
}

/// Calls of another immediate, which end in the two bytes the search looks
/// for, do not make the search read their block again for each.
#[test]
fn calls_of_another_immediate_are_read_once() {
    let _serial = serial();
    let filler = [0x01, 0x00, 0x00, 0xef]; // ASM: svc #1
    let call = [
        0x00, 0x00, 0x00, 0xef, // ASM: svc #0
        0x1e, 0xff, 0x2f, 0xe1, // ASM: bx lr
    ];
    assert_scales("other calls", SIZE, 8, 32, |n| {
        search(Arch::Arm, &filler, &call, n)
    });
}
