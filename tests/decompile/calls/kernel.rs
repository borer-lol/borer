//! Calls into the kernel: how many arguments one is shown with, and that
//! each is given a value first.

use borer_engine::program::Arch;

use super::escapes::lifted_linux;
use crate::values::overlaps::ordered;

/// A system call with a variable argument list is shown with no more
/// arguments than the kernel's own function takes, however many registers
/// were set.
#[test]
fn a_variadic_system_call_takes_no_more_than_the_kernel_reads() {
    let calls = [
        (2_u32, "open(a1, 65, 5)"),
        (16, "ioctl(a1, 65, 5)"),
        (72, "fcntl(a1, 65, 5)"),
        (157, "prctl(a1, 65, 5, 7, 8)"),
        (257, "openat(a1, 65, 64, 7)"),
    ];
    for (number, call) in calls {
        let third = if number == 257 { 64 } else { 5 };
        let mut code = vec![
            0xbe, 0x41, 0x00, 0x00, 0x00, // ASM: mov esi,65
            0xba, third, 0x00, 0x00, 0x00, // ASM: mov edx,third
            0x41, 0xba, 0x07, 0x00, 0x00, 0x00, // ASM: mov r10d,7
            0x41, 0xb8, 0x08, 0x00, 0x00, 0x00, // ASM: mov r8d,8
            0x41, 0xb9, 0x09, 0x00, 0x00, 0x00, // ASM: mov r9d,9
            0xb8, // ASM: mov eax,number
        ];
        code.extend(number.to_le_bytes());
        code.extend([
            0x0f, 0x05, // ASM: syscall
            0xc3, // ASM: ret
        ]);
        let text = lifted_linux(Arch::X86_64, &code);
        assert!(text.contains(call), "{call}\n{text}");
    }
}

/// Nor with one the flags or the command before the list say the kernel
/// leaves unread: a mode when no file is created, an argument to a command
/// that only asks.
#[test]
fn a_variadic_system_call_shows_no_argument_the_kernel_leaves_unread() {
    let open = [
        0x41, 0xba, 0x05, 0x00, 0x00, 0x00, // ASM: mov r10d,5
        0x31, 0xd2, // ASM: xor edx,edx
        0x31, 0xf6, // ASM: xor esi,esi
        0xb8, 0x02, 0x00, 0x00, 0x00, // ASM: mov eax,2
        0x0f, 0x05, // ASM: syscall
        0x4c, 0x89, 0xd0, // ASM: mov rax,r10
        0xc3, // ASM: ret
    ];
    let text = lifted_linux(Arch::X86_64, &open);
    assert!(text.contains("open(a1, 0)"), "{text}");
    assert!(text.contains("return 5;"), "{text}");
    let fcntl = [
        0xbe, 0x03, 0x00, 0x00, 0x00, // ASM: mov esi,3
        0xba, 0x05, 0x00, 0x00, 0x00, // ASM: mov edx,5
        0xb8, 0x48, 0x00, 0x00, 0x00, // ASM: mov eax,72
        0x0f, 0x05, // ASM: syscall
        0xc3, // ASM: ret
    ];
    let text = lifted_linux(Arch::X86_64, &fcntl);
    assert!(text.contains("fcntl(a1, 3)"), "{text}");
}

/// An argument each path set is assigned on each, though the block that
/// makes the call does not set it: a mode past the declared arguments, and
/// one `int 0x80` takes.
#[test]
fn a_system_call_is_given_the_argument_each_path_set() {
    let openat = [
        0x85, 0xf6, // ASM: test esi,esi
        0x74, 0x08, // ASM: je 0x40100c
        0x41, 0xba, 0xa4, 0x01, 0x00, 0x00, // ASM: mov r10d,420
        0xeb, 0x06, // ASM: jmp 0x401012
        0x41, 0xba, 0x80, 0x01, 0x00, 0x00, // ASM: mov r10d,384
        0x48, 0x89, 0xfe, // ASM: mov rsi,rdi
        0xbf, 0x9c, 0xff, 0xff, 0xff, // ASM: mov edi,-100
        0xba, 0x41, 0x00, 0x00, 0x00, // ASM: mov edx,65
        0xb8, 0x01, 0x01, 0x00, 0x00, // ASM: mov eax,257
        0x0f, 0x05, // ASM: syscall
        0xc3, // ASM: ret
    ];
    let text = lifted_linux(Arch::X86_64, &openat);
    for assigned in ["r10 = 0x1a4;", "r10 = 0x180;"] {
        ordered(&text, assigned, "openat(-100, a1, 65, r10)");
    }
    let write = [
        0x8b, 0x44, 0x24, 0x08, // ASM: mov eax,[esp+8]
        0x85, 0xc0, // ASM: test eax,eax
        0x74, 0x07, // ASM: je 0x40100f
        0xba, 0x05, 0x00, 0x00, 0x00, // ASM: mov edx,5
        0xeb, 0x05, // ASM: jmp 0x401014
        0xba, 0x06, 0x00, 0x00, 0x00, // ASM: mov edx,6
        0xb9, 0x00, 0x20, 0x40, 0x00, // ASM: mov ecx,0x402000
        0xbb, 0x01, 0x00, 0x00, 0x00, // ASM: mov ebx,1
        0xb8, 0x04, 0x00, 0x00, 0x00, // ASM: mov eax,4
        0xcd, 0x80, // ASM: int 0x80
        0xc3, // ASM: ret
    ];
    let text = lifted_linux(Arch::X86, &write);
    for assigned in ["edx = 5;", "edx = 6;"] {
        ordered(&text, assigned, "write(1, 0x402000, edx)");
    }
}

/// So is the number itself, and what a call it does not name is shown with.
#[test]
fn a_system_call_of_an_unknown_number_is_given_what_each_path_set() {
    let code = [
        0x85, 0xf6, // ASM: test esi,esi
        0x74, 0x0c, // ASM: je 0x401010
        0xb8, 0x27, 0x00, 0x00, 0x00, // ASM: mov eax,39
        0xbf, 0x05, 0x00, 0x00, 0x00, // ASM: mov edi,5
        0xeb, 0x0a, // ASM: jmp 0x40101a
        0xb8, 0x66, 0x00, 0x00, 0x00, // ASM: mov eax,102
        0xbf, 0x06, 0x00, 0x00, 0x00, // ASM: mov edi,6
        0x0f, 0x05, // ASM: syscall
        0xc3, // ASM: ret
    ];
    let text = lifted_linux(Arch::X86_64, &code);
    for assigned in ["rax = 39;", "rdi = 5;", "rax = 102;", "rdi = 6;"] {
        ordered(&text, assigned, "syscall(rax, rdi)");
    }
}
