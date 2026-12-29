//! Calls into the kernel: how many arguments one is shown with, and that
//! each is given a value first.

use borer_engine::program::{Arch, BinaryFormat, Symbol, SymbolKind};

use super::escapes::{code_of, lifted_linux};
use crate::raw;
use crate::values::overlaps::{lifted, ordered};

/// A system call several functions jump to is the call of the number the one
/// read sets, not of the number another sets for it.
#[test]
fn a_shared_system_call_is_named_by_the_function_read() {
    let after = [
        0xe9, 0x14, 0x00, 0x00, 0x00, // ASM: jmp 0x40101b
        0x31, 0xf6, // ASM: xor esi,esi
        0xe9, 0x08, 0x00, 0x00, 0x00, // ASM: jmp 0x401016
        0x31, 0xd2, // ASM: xor edx,edx
        0xe9, 0x01, 0x00, 0x00, 0x00, // ASM: jmp 0x401016
        0xcc, // ASM: int3
        0xb8, 0x3b, 0x00, 0x00, 0x00, // ASM: mov eax,59
        0x0f, 0x05, // ASM: syscall
        0xc3, // ASM: ret
    ];
    let numbers = [
        ([0x31, 0xc0], "read(a1, a2, a3)"), // ASM: xor eax,eax
        ([0x89, 0xf8], "syscall("),         // ASM: mov eax,edi
    ];
    for (number, call) in numbers {
        let mut p = raw::image(Arch::X86_64, &[&number[..], &after].concat(), &[]);
        p.format = BinaryFormat::Elf;
        p.symbols
            .extend([0x40_1000, 0x40_1007, 0x40_100e].map(|addr| Symbol {
                name: format!("at_{addr:x}"),
                addr,
                kind: SymbolKind::Local,
            }));
        let own = lifted(&p, 0x40_1000);
        assert!(own.contains(call), "{own}");
        assert!(!own.contains("execve"), "{own}");
        let other = lifted(&p, 0x40_1007);
        assert!(other.contains("execve("), "{other}");
    }
}

/// What a system call alone reads from memory stays in its line, and stands
/// before a store the call may see.
#[test]
fn a_load_only_a_system_call_reads_stays_in_its_line() {
    let loads = [
        0xf940_0802, // ASM: ldr x2, [x0, #0x10]
        0xf940_0401, // ASM: ldr x1, [x0, #0x8]
    ];
    let call = [
        0xd280_0020, // ASM: mov x0, #0x1
        0xd280_0808, // ASM: mov x8, #0x40
        0xd400_0001, // ASM: svc #0
    ];
    let words = [&loads[..], &call, &[0xd65f_03c0]].concat(); // ASM: ret
    let text = lifted_linux(Arch::Arm64, &code_of(&words));
    let line = text.lines().find(|l| l.contains("write(1, ")).expect(&text);
    assert_eq!(line.matches("a1").count(), 2, "{text}");
    let stored = [
        0xd100_43ff, // ASM: sub sp, sp, #0x10
        0xf940_0002, // ASM: ldr x2, [x0]
        0xf900_03e3, // ASM: str x3, [sp]
        0x9100_03e1, // ASM: mov x1, sp
    ];
    let end = [
        0x9100_43ff, // ASM: add sp, sp, #0x10
        0xd65f_03c0, // ASM: ret
    ];
    let words = [&stored[..], &call, &end].concat();
    let text = lifted_linux(Arch::Arm64, &code_of(&words));
    ordered(&text, "a1;", "local_10 = ");
    ordered(&text, "local_10 = ", "write(1, &local_10, ");
}

/// So does what is loaded into the register the call answers in. What is read
/// again after the call has a line of its own.
#[test]
fn only_a_load_read_again_after_a_system_call_leaves_its_line() {
    let arm64 = [
        0xf940_0000, // ASM: ldr x0, [x0]
        0xd280_0728, // ASM: mov x8, #57
        0xd400_0001, // ASM: svc #0
        0xd65f_03c0, // ASM: ret
    ];
    let riscv = [
        0x0005_3503, // ASM: ld a0, 0(a0)
        0x0390_0893, // ASM: li a7, 57
        0x0000_0073, // ASM: ecall
        0x0000_8067, // ASM: ret
    ];
    for (arch, words) in [(Arch::Arm64, arm64), (Arch::RiscV64, riscv)] {
        let text = lifted_linux(arch, &code_of(&words));
        assert!(text.contains("close(*(uint64_t*)a1)"), "{text}");
    }
    let read_again = [
        0xf940_0001, // ASM: ldr x1, [x0]
        0xd280_0020, // ASM: mov x0, #0x1
        0xd280_0102, // ASM: mov x2, #0x8
        0xd280_0808, // ASM: mov x8, #0x40
        0xd400_0001, // ASM: svc #0
        0xaa01_03e0, // ASM: mov x0, x1
        0xd65f_03c0, // ASM: ret
    ];
    let text = lifted_linux(Arch::Arm64, &code_of(&read_again));
    ordered(&text, "x1 = *(uint64_t*)a1;", "write(1, x1, 8)");
    assert!(text.contains("return x1;"), "{text}");
}

/// An argument a 32-bit write left is cut to its low half in the call's line.
#[test]
fn a_load_cut_to_a_word_is_cut_in_a_system_call() {
    let code = code_of(&[
        0xf940_0422, // ASM: ldr x2, [x1, #0x8]
        0x2a02_03e2, // ASM: mov w2, w2
        0xd280_0020, // ASM: mov x0, #0x1
        0xd280_0808, // ASM: mov x8, #0x40
        0xd400_0001, // ASM: svc #0
        0xd65f_03c0, // ASM: ret
    ]);
    let text = lifted_linux(Arch::Arm64, &code);
    let line = text.lines().find(|l| l.contains("write(1, ")).expect(&text);
    let cut = ["uint32_t", "0xffffffff"].iter().any(|c| line.contains(c));
    assert!(cut, "{text}");
}

/// The register a system call's arguments are read through is reloaded from a
/// slot the kernel may write: they are read before it changes.
///
/// The slot's address is handed to `f`, which the RISC-V text shows only if
/// `f` reads it.
#[test]
fn a_system_call_reads_through_a_register_before_it_is_reloaded() {
    let arm64 = [
        0xd100_83ff, // ASM: sub sp, sp, #0x20
        0xf900_0bfe, // ASM: str x30, [sp, #0x10]
        0xaa00_03f3, // ASM: mov x19, x0
        0x9100_23e0, // ASM: add x0, sp, #0x8
        0x9400_000b, // ASM: bl f
        0xf940_0a62, // ASM: ldr x2, [x19, #0x10] (loop)
        0xf940_0661, // ASM: ldr x1, [x19, #0x8]
        0xf940_07f3, // ASM: ldr x19, [sp, #0x8]
        0xd280_0020, // ASM: mov x0, #0x1
        0xd280_0808, // ASM: mov x8, #0x40
        0xd400_0001, // ASM: svc #0
        0xb5ff_ff53, // ASM: cbnz x19, loop
        0xf940_0bfe, // ASM: ldr x30, [sp, #0x10]
        0x9100_83ff, // ASM: add sp, sp, #0x20
        0xd65f_03c0, // ASM: ret
        0xd65f_03c0, // ASM: ret (f)
    ];
    let riscv = [
        0xfe01_0113, // ASM: addi sp, sp, -0x20
        0x0011_3823, // ASM: sd ra, 0x10(sp)
        0x0005_0493, // ASM: mv s1, a0
        0x0081_0513, // ASM: addi a0, sp, 0x8
        0x02c0_00ef, // ASM: jal f
        0x0104_b603, // ASM: ld a2, 0x10(s1) (loop)
        0x0084_b583, // ASM: ld a1, 0x8(s1)
        0x0081_3483, // ASM: ld s1, 0x8(sp)
        0x0010_0513, // ASM: li a0, 1
        0x0400_0893, // ASM: li a7, 64
        0x0000_0073, // ASM: ecall
        0xfe04_94e3, // ASM: bnez s1, loop
        0x0101_3083, // ASM: ld ra, 0x10(sp)
        0x0201_0113, // ASM: addi sp, sp, 0x20
        0x0000_8067, // ASM: ret
        0x0005_3783, // ASM: ld a5, 0(a0) (f)
        0x0000_8067, // ASM: ret
    ];
    for (arch, words, base) in [
        (Arch::Arm64, &arm64[..], "x19"),
        (Arch::RiscV64, &riscv[..], "s1"),
    ] {
        let text = lifted_linux(arch, &code_of(words));
        ordered(&text, &format!("{base} = local_18;"), "write(1, ");
        let line = text.lines().find(|l| l.contains("write(1, ")).expect(&text);
        assert!(!line.contains(base), "{text}");
    }
}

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
        ordered(&text, assigned, "openat(0xffffff9c, a1, 65, r10)");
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

/// What was set for one system call is no argument of the next, unless its
/// command says the kernel reads it, nor of a call to an unknown function.
#[test]
fn a_system_call_takes_nothing_set_for_the_one_before() {
    let ioctl = 0x5280_03a8; // ASM: mov w8, #29
    let fcntl = 0x5280_0328; // ASM: mov w8, #25
    for (number, command, call, rest) in [
        (ioctl, 0x5280_0081, "ioctl(", ", 4)"),    // ASM: mov w1, #4
        (fcntl, 0x5280_0061, "fcntl(", ", 3)"),    // ASM: mov w1, #3
        (fcntl, 0x5280_0081, "fcntl(", ", 4, 8)"), // ASM: mov w1, #4
    ] {
        let arm64 = code_of(&[
            0xd280_0102, // ASM: mov x2, #8
            0x5280_0808, // ASM: mov w8, #64
            0xd400_0001, // ASM: svc #0
            command,
            number,
            0xd400_0001, // ASM: svc #0
            0xd65f_03c0, // ASM: ret
        ]);
        let text = lifted_linux(Arch::Arm64, &arm64);
        assert!(text.contains("write(a1, a2, 8)"), "{text}");
        ordered(&text, call, rest);
    }
    let riscv = code_of(&[
        0xff01_0113, // ASM: addi sp, sp, -0x10
        0x0011_3423, // ASM: sd ra, 8(sp)
        0x0080_0613, // ASM: li a2, 8
        0x0400_0893, // ASM: li a7, 64
        0x0000_0073, // ASM: ecall
        0x0006_b303, // ASM: ld t1, 0(a3)
        0x0003_00e7, // ASM: jalr t1
        0x0081_3083, // ASM: ld ra, 8(sp)
        0x0101_0113, // ASM: addi sp, sp, 0x10
        0x0000_8067, // ASM: ret
    ]);
    let text = lifted_linux(Arch::RiscV64, &riscv);
    assert!(text.contains("write(a1, a2, 8)"), "{text}");
    assert_eq!(text.matches(", 8)").count(), 1, "{text}");
}

/// An i386 call that packs its arguments in memory is given their address
/// alone, and the registers it never reads are no parameters.
#[test]
fn an_i386_system_call_of_packed_arguments_takes_their_address() {
    let old_mmap = [
        0x83, 0xec, 0x18, // ASM: sub esp,0x18
        0x8d, 0x1c, 0x24, // ASM: lea ebx,[esp]
        0xb8, 0x5a, 0x00, 0x00, 0x00, // ASM: mov eax,90
        0xcd, 0x80, // ASM: int 0x80
        0x83, 0xc4, 0x18, // ASM: add esp,0x18
        0xc3, // ASM: ret
    ];
    let text = lifted_linux(Arch::X86, &old_mmap);
    assert!(text.contains("old_mmap(&local_14)"), "{text}");
    assert!(!text.contains("a1"), "{text}");
    let socketcall = [
        0x83, 0xec, 0x18, // ASM: sub esp,0x18
        0x89, 0xe1, // ASM: mov ecx,esp
        0xba, 0x05, 0x00, 0x00, 0x00, // ASM: mov edx,5
        0xbb, 0x01, 0x00, 0x00, 0x00, // ASM: mov ebx,1
        0xb8, 0x66, 0x00, 0x00, 0x00, // ASM: mov eax,102
        0xcd, 0x80, // ASM: int 0x80
        0x83, 0xc4, 0x18, // ASM: add esp,0x18
        0xc3, // ASM: ret
    ];
    let text = lifted_linux(Arch::X86, &socketcall);
    assert!(text.contains("socketcall(1, &local_14)"), "{text}");
}

/// The kernel's `syslog` takes three arguments, though the C library declares
/// another function of that name with a variable list.
#[test]
fn a_syslog_system_call_takes_the_arguments_of_the_kernel() {
    let arm64 = [
        0x5280_0e88, // ASM: mov w8, #116
        0xd400_0001, // ASM: svc #0
        0xd65f_03c0, // ASM: ret
    ];
    let riscv = [
        0x0740_0893, // ASM: li a7, 116
        0x0000_0073, // ASM: ecall
        0x0000_8067, // ASM: ret
    ];
    for (arch, words) in [(Arch::Arm64, arm64), (Arch::RiscV64, riscv)] {
        let text = lifted_linux(arch, &code_of(&words));
        assert!(text.contains("syslog(a1, a2, a3)"), "{text}");
    }
}

/// An argument the command says the kernel reads is shown though it was set
/// before the loop that makes the call: the lock of an `F_SETLKW` tried
/// again while a signal interrupts it.
#[test]
fn a_system_call_in_a_loop_shows_the_argument_its_command_reads() {
    let code = [
        0x48, 0x83, 0xec, 0x28, // ASM: sub rsp,0x28
        0x48, 0x8d, 0x14, 0x24, // ASM: lea rdx,[rsp]
        0xbe, 0x07, 0x00, 0x00, 0x00, // ASM: mov esi,7
        0xb8, 0x48, 0x00, 0x00, 0x00, // ASM: mov eax,72
        0x0f, 0x05, // ASM: syscall
        0x48, 0x83, 0xf8, 0xfc, // ASM: cmp rax,-4
        0x74, 0xf3, // ASM: je 0x40100d
        0x48, 0x83, 0xc4, 0x28, // ASM: add rsp,0x28
        0xc3, // ASM: ret
    ];
    let text = lifted_linux(Arch::X86_64, &code);
    assert!(text.contains("fcntl(a1, 7, &local_20)"), "{text}");
}

/// A wrapper takes every argument the kernel may read as a parameter, and
/// hands each on: a variable list's, one a path set before the call, and
/// those of a call whose number an earlier block set.
#[test]
fn a_system_call_wrapper_takes_what_the_kernel_may_read() {
    let ioctl = [
        0xb8, 0x10, 0x00, 0x00, 0x00, // ASM: mov eax,16
        0x0f, 0x05, // ASM: syscall
        0xc3, // ASM: ret
    ];
    let text = lifted_linux(Arch::X86_64, &ioctl);
    assert!(text.contains("ioctl(a1, a2, a3)"), "{text}");
    let set_on_one_path = [
        0x85, 0xd2, // ASM: test edx,edx
        0x75, 0x05, // ASM: jne 0x401009
        0xba, 0x05, 0x00, 0x00, 0x00, // ASM: mov edx,5
        0xb8, 0x10, 0x00, 0x00, 0x00, // ASM: mov eax,16
        0x0f, 0x05, // ASM: syscall
        0xc3, // ASM: ret
    ];
    let text = lifted_linux(Arch::X86_64, &set_on_one_path);
    ordered(&text, "rdx = 5;", "ioctl(a1, a2, rdx)");
    let widened = [
        0x48, 0x63, 0xf6, // ASM: movsxd rsi,esi
        0xb8, 0x10, 0x00, 0x00, 0x00, // ASM: mov eax,16
        0x0f, 0x05, // ASM: syscall
        0xc3, // ASM: ret
    ];
    let text = lifted_linux(Arch::X86_64, &widened);
    ordered(&text, "ioctl(a1, ", ", a3)");
    let write = [
        0xb8, 0x01, 0x00, 0x00, 0x00, // ASM: mov eax,1
        0x85, 0xff, // ASM: test edi,edi
        0x74, 0x02, // ASM: je 0x40100b
        0xff, 0xcf, // ASM: dec edi
        0x0f, 0x05, // ASM: syscall
        0xc3, // ASM: ret
    ];
    let text = lifted_linux(Arch::X86_64, &write);
    ordered(&text, "write(", ", a2, a3)");
    let arm64_ioctl = code_of(&[
        0x5280_03a8, // ASM: mov w8, #29
        0xd400_0001, // ASM: svc #0
        0xd65f_03c0, // ASM: ret
    ]);
    let text = lifted_linux(Arch::Arm64, &arm64_ioctl);
    assert!(text.contains("ioctl(a1, a2, a3)"), "{text}");
    let arm64_write = code_of(&[
        0x5280_0808, // ASM: mov w8, #64
        0x3400_0040, // ASM: cbz w0, 0x40100c
        0x5100_0400, // ASM: sub w0, w0, #1
        0xd400_0001, // ASM: svc #0
        0xd65f_03c0, // ASM: ret
    ]);
    let text = lifted_linux(Arch::Arm64, &arm64_write);
    ordered(&text, "write(", ", a2, a3)");
}

/// A function that sets the command itself passes the arguments it sets, so
/// what the kernel may read past those declared is no parameter.
#[test]
fn a_system_call_of_a_set_command_takes_only_what_is_declared() {
    let prctl = [
        0xbf, 0x03, 0x00, 0x00, 0x00, // ASM: mov edi,3
        0xb8, 0x9d, 0x00, 0x00, 0x00, // ASM: mov eax,157
        0x0f, 0x05, // ASM: syscall
        0xc3, // ASM: ret
    ];
    let ioctl = [
        0xbe, 0x51, 0x54, 0x00, 0x00, // ASM: mov esi,0x5451
        0xb8, 0x10, 0x00, 0x00, 0x00, // ASM: mov eax,16
        0x0f, 0x05, // ASM: syscall
        0xc3, // ASM: ret
    ];
    let with_another = [
        0x48, 0x01, 0xd7, // ASM: add rdi,rdx
        0xbe, 0x51, 0x54, 0x00, 0x00, // ASM: mov esi,0x5451
        0xb8, 0x10, 0x00, 0x00, 0x00, // ASM: mov eax,16
        0x0f, 0x05, // ASM: syscall
        0xc3, // ASM: ret
    ];
    let arm64 = code_of(&[
        0x528a_8a21, // ASM: mov w1, #0x5451
        0x5280_03a8, // ASM: mov w8, #29
        0xd400_0001, // ASM: svc #0
        0xd65f_03c0, // ASM: ret
    ]);
    for (arch, code, call) in [
        (Arch::X86_64, &prctl[..], "prctl(3)"),
        (Arch::X86_64, &ioctl[..], "ioctl(a1, 0x5451)"),
        (Arch::X86_64, &with_another[..], ", 0x5451)"),
        (Arch::Arm64, &*arm64, "ioctl(a1, 0x5451)"),
    ] {
        let text = lifted_linux(arch, code);
        assert!(text.contains(call), "{text}");
    }
}

/// So does one that loads the command, into the second register of a pair or
/// as what an atomic read.
#[test]
fn a_system_call_of_a_loaded_command_takes_only_what_is_declared() {
    let loads = [
        0xa940_0400, // ASM: ldp x0, x1, [x0]
        0xf820_0001, // ASM: ldadd x0, x1, [x0]
    ];
    for load in loads {
        let code = code_of(&[
            load,
            0x5280_03a8, // ASM: mov w8, #29
            0xd400_0001, // ASM: svc #0
            0xd65f_03c0, // ASM: ret
        ]);
        let text = lifted_linux(Arch::Arm64, &code);
        assert!(text.contains("ioctl("), "{text}");
        assert!(!text.contains("a2") && !text.contains("a3"), "{text}");
    }
}

/// What the flags say the kernel leaves unread is no parameter, though a
/// `movk` sets half of them.
#[test]
fn a_system_call_wrapper_takes_nothing_the_kernel_leaves_unread() {
    let open = [
        0x31, 0xf6, // ASM: xor esi,esi
        0xb8, 0x02, 0x00, 0x00, 0x00, // ASM: mov eax,2
        0x0f, 0x05, // ASM: syscall
        0xc3, // ASM: ret
    ];
    let text = lifted_linux(Arch::X86_64, &open);
    assert!(text.contains("open(a1, 0)"), "{text}");
    assert!(!text.contains("a2"), "{text}");
    let openat = code_of(&[
        0x5280_0042, // ASM: mov w2, #2
        0x72a0_0102, // ASM: movk w2, #8, lsl #16
        0x5280_0708, // ASM: mov w8, #56
        0xd400_0001, // ASM: svc #0
        0xd65f_03c0, // ASM: ret
    ]);
    let text = lifted_linux(Arch::Arm64, &openat);
    ordered(&text, "openat(a1, a2, ", ")");
    assert!(!text.contains("a3") && !text.contains("a4"), "{text}");
}
