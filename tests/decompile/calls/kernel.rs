//! Calls into the kernel: how many arguments one is shown with, and that
//! each is given a value first.

use borer_engine::program::Arch;

use super::escapes::lifted_linux;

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
