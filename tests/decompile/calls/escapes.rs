//! Frame addresses handed to a call: the stores the callee may read are
//! written before it.

use borer_engine::analysis::Analysis;
use borer_engine::headers::ElfSystem;
use borer_engine::program::{Arch, BinaryFormat, Program};

use crate::decompiled::{program64, replays_clean};
use crate::program32;
use crate::raw;
use crate::values::overlaps::{lifted, lifted_words, ordered};

/// An argument register that holds a frame address each path chose hands it
/// to the callee, though the block that calls gives it no value.
#[test]
fn a_store_is_written_out_before_a_call_given_the_address_a_path_chose() {
    let p = program64(&[
        0x48, 0x83, 0xec, 0x78, // ASM: sub rsp,0x78
        0x48, 0x8d, 0x4c, 0x24, 0x60, // ASM: lea rcx,[rsp+0x60]
        0x48, 0x85, 0xd2, // ASM: test rdx,rdx
        0x74, 0x05, // ASM: je 0x140001013
        0x48, 0x8d, 0x4c, 0x24, 0x68, // ASM: lea rcx,[rsp+0x68]
        0x4c, 0x89, 0x44, 0x24, 0x68, // ASM: mov [rsp+0x68],r8
        0xe8, 0x05, 0x00, 0x00, 0x00, // ASM: call 0x140001022
        0x48, 0x83, 0xc4, 0x78, // ASM: add rsp,0x78
        0xc3, // ASM: ret
        0x48, 0x8b, 0x01, // ASM: mov rax,[rcx]
        0xc3, // ASM: ret
    ]);
    let text = lifted(&p, 0x1_4000_1000);
    ordered(&text, "local_8 = a3;", "sub_140001022(");
    replays_clean(&p, &Analysis::compute(&p), &[0x1_4000_1000]);
    let code = [
        0x83, 0xec, 0x20, // ASM: sub esp,0x20
        0x8d, 0x4c, 0x24, 0x10, // ASM: lea ecx,[esp+0x10]
        0x83, 0x7c, 0x24, 0x24, 0x00, // ASM: cmp dword [esp+0x24],0
        0x74, 0x04, // ASM: je 0x401012
        0x8d, 0x4c, 0x24, 0x14, // ASM: lea ecx,[esp+0x14]
        0x8b, 0x44, 0x24, 0x28, // ASM: mov eax,[esp+0x28]
        0x89, 0x44, 0x24, 0x14, // ASM: mov [esp+0x14],eax
        0xe8, 0x04, 0x00, 0x00, 0x00, // ASM: call 0x401023
        0x83, 0xc4, 0x20, // ASM: add esp,0x20
        0xc3, // ASM: ret
        0x8b, 0x01, // ASM: mov eax,[ecx]
        0xc3, // ASM: ret
    ];
    let text = lifted(&raw::image(Arch::X86, &code, &[]), 0x40_1000);
    ordered(&text, "local_8 = a2;", "sub_401023(");
}

/// A call given an address a loop moved may read what the loop passed over:
/// from its start up when the loop steps up, anywhere when it steps down.
#[test]
fn a_store_is_written_out_before_a_call_given_the_address_a_loop_moved() {
    let up = program64(&[
        0x48, 0x83, 0xec, 0x78, // ASM: sub rsp,0x78
        0x48, 0x8d, 0x44, 0x24, 0x60, // ASM: lea rax,[rsp+0x60]
        0x48, 0x89, 0x08, // ASM: mov [rax],rcx
        0x48, 0x83, 0xc0, 0x08, // ASM: add rax,8
        0x48, 0xff, 0xc9, // ASM: dec rcx
        0x75, 0xf4, // ASM: jne 0x140001009
        0x48, 0x89, 0x54, 0x24, 0x70, // ASM: mov [rsp+0x70],rdx
        0x4c, 0x89, 0x44, 0x24, 0x40, // ASM: mov [rsp+0x40],r8
        0x48, 0x89, 0xc1, // ASM: mov rcx,rax
        0xe8, 0x05, 0x00, 0x00, 0x00, // ASM: call 0x14000102c
        0x48, 0x83, 0xc4, 0x78, // ASM: add rsp,0x78
        0xc3, // ASM: ret
        0x48, 0x8b, 0x01, // ASM: mov rax,[rcx]
        0xc3, // ASM: ret
    ]);
    let text = lifted(&up, 0x1_4000_1000);
    ordered(&text, "local_0 = a2;", "sub_14000102c(");
    assert!(text.contains("&local_10 escapes"), "{text}");
    assert!(!text.contains("local_30 = "), "{text}");
    let down = program64(&[
        0x48, 0x83, 0xec, 0x78, // ASM: sub rsp,0x78
        0x48, 0x8d, 0x44, 0x24, 0x70, // ASM: lea rax,[rsp+0x70]
        0x48, 0x83, 0xe8, 0x08, // ASM: sub rax,8
        0x48, 0x89, 0x08, // ASM: mov [rax],rcx
        0x48, 0xff, 0xc9, // ASM: dec rcx
        0x75, 0xf4, // ASM: jne 0x140001009
        0x48, 0x89, 0x54, 0x24, 0x60, // ASM: mov [rsp+0x60],rdx
        0x48, 0x89, 0xc1, // ASM: mov rcx,rax
        0xe8, 0x05, 0x00, 0x00, 0x00, // ASM: call 0x140001027
        0x48, 0x83, 0xc4, 0x78, // ASM: add rsp,0x78
        0xc3, // ASM: ret
        0x48, 0x8b, 0x01, // ASM: mov rax,[rcx]
        0xc3, // ASM: ret
    ]);
    let text = lifted(&down, 0x1_4000_1000);
    ordered(&text, "local_10 = a2;", "sub_140001027(");
    for p in [up, down] {
        replays_clean(&p, &Analysis::compute(&p), &[0x1_4000_1000]);
    }
}

/// So may a call given a written out address with an unbounded index, which
/// may be negative.
#[test]
fn a_store_is_written_out_before_a_call_given_an_address_with_no_floor() {
    let p = program64(&[
        0x48, 0x83, 0xec, 0x78, // ASM: sub rsp,0x78
        0x48, 0x8d, 0x44, 0xd4, 0x60, // ASM: lea rax,[rsp+rdx*8+0x60]
        0x48, 0x85, 0xc9, // ASM: test rcx,rcx
        0x74, 0x05, // ASM: je 0x140001013
        0x48, 0x8d, 0x44, 0x24, 0x68, // ASM: lea rax,[rsp+0x68]
        0x4c, 0x89, 0x44, 0x24, 0x50, // ASM: mov [rsp+0x50],r8
        0x48, 0x89, 0xc1, // ASM: mov rcx,rax
        0xe8, 0x05, 0x00, 0x00, 0x00, // ASM: call 0x140001025
        0x48, 0x83, 0xc4, 0x78, // ASM: add rsp,0x78
        0xc3, // ASM: ret
        0x48, 0x8b, 0x01, // ASM: mov rax,[rcx]
        0xc3, // ASM: ret
    ]);
    let text = lifted(&p, 0x1_4000_1000);
    ordered(&text, "local_20 = a3;", "sub_140001025(");
    replays_clean(&p, &Analysis::compute(&p), &[0x1_4000_1000]);
}

/// So may a call given a frame address an unbounded index was taken off.
#[test]
fn a_store_is_written_out_before_a_call_given_an_address_less_an_index() {
    let p = program64(&[
        0x48, 0x83, 0xec, 0x78, // ASM: sub rsp,0x78
        0x48, 0x8d, 0x4c, 0x24, 0x70, // ASM: lea rcx,[rsp+0x70]
        0x4c, 0x89, 0x44, 0x24, 0x60, // ASM: mov [rsp+0x60],r8
        0x48, 0xc1, 0xe2, 0x03, // ASM: shl rdx,3
        0x48, 0x29, 0xd1, // ASM: sub rcx,rdx
        0xe8, 0x05, 0x00, 0x00, 0x00, // ASM: call 0x14000101f
        0x48, 0x83, 0xc4, 0x78, // ASM: add rsp,0x78
        0xc3, // ASM: ret
        0x48, 0x8b, 0x01, // ASM: mov rax,[rcx]
        0xc3, // ASM: ret
    ]);
    let text = lifted(&p, 0x1_4000_1000);
    ordered(&text, "local_10 = a3;", "sub_14000101f(");
    replays_clean(&p, &Analysis::compute(&p), &[0x1_4000_1000]);
}

/// Returns the lifted text of a function of a Linux image.
///
/// # Arguments
///
/// * `arch` - The instruction set.
/// * `code` - The function's code.
pub(super) fn lifted_linux(arch: Arch, code: &[u8]) -> String {
    let mut p = raw::image(arch, code, &[]);
    p.format = BinaryFormat::Elf;
    replays_clean(&p, &Analysis::compute(&p), &[0x40_1000]);
    lifted(&p, 0x40_1000)
}

/// Returns the bytes of code made of 32-bit words.
///
/// # Arguments
///
/// * `words` - The words.
pub(super) fn code_of(words: &[u32]) -> Vec<u8> {
    words.iter().flat_map(|w| w.to_le_bytes()).collect()
}

/// The kernel reads the buffer an x86 system call hands it, named or not.
#[test]
fn a_store_is_written_out_before_an_x86_system_call_given_its_address() {
    let numbers: [(&[u8], &str); 2] = [
        (&[0xb8, 0x01, 0x00, 0x00, 0x00], "write("), // ASM: mov eax,1
        (&[0x89, 0xc8], "syscall("),                 // ASM: mov eax,ecx
    ];
    for (number, call) in numbers {
        let mut code = vec![
            0x48, 0x83, 0xec, 0x18, // ASM: sub rsp,0x18
            0x48, 0x89, 0x7c, 0x24, 0x08, // ASM: mov [rsp+8],rdi
            0xbf, 0x01, 0x00, 0x00, 0x00, // ASM: mov edi,1
            0x48, 0x8d, 0x74, 0x24, 0x08, // ASM: lea rsi,[rsp+8]
            0xba, 0x08, 0x00, 0x00, 0x00, // ASM: mov edx,8
        ];
        code.extend_from_slice(number);
        code.extend_from_slice(&[
            0x0f, 0x05, // ASM: syscall
            0x48, 0x83, 0xc4, 0x18, // ASM: add rsp,0x18
            0xc3, // ASM: ret
        ]);
        ordered(&lifted_linux(Arch::X86_64, &code), "local_8 = a1;", call);
    }
    let gate = [
        0x83, 0xec, 0x10, // ASM: sub esp,0x10
        0x8b, 0x44, 0x24, 0x14, // ASM: mov eax,[esp+0x14]
        0x89, 0x44, 0x24, 0x08, // ASM: mov [esp+8],eax
        0xbb, 0x01, 0x00, 0x00, 0x00, // ASM: mov ebx,1
        0x8d, 0x4c, 0x24, 0x08, // ASM: lea ecx,[esp+8]
        0xba, 0x04, 0x00, 0x00, 0x00, // ASM: mov edx,4
        0xb8, 0x04, 0x00, 0x00, 0x00, // ASM: mov eax,4
        0xcd, 0x80, // ASM: int 0x80
        0x83, 0xc4, 0x10, // ASM: add esp,0x10
        0xc3, // ASM: ret
    ];
    ordered(&lifted_linux(Arch::X86, &gate), "local_4 = a1;", "write(");
}

/// A count read back from a slot is what the system call passes, though the
/// slot is set again before it.
#[test]
fn a_system_call_passes_what_was_read_before_a_store_is_written_out() {
    let code = [
        0x48, 0x83, 0xec, 0x18, // ASM: sub rsp,0x18
        0x31, 0xff, // ASM: xor edi,edi
        0x48, 0x8d, 0x74, 0x24, 0x08, // ASM: lea rsi,[rsp+8]
        0xba, 0x08, 0x00, 0x00, 0x00, // ASM: mov edx,8
        0x31, 0xc0, // ASM: xor eax,eax
        0x0f, 0x05, // ASM: syscall
        0x48, 0x8b, 0x54, 0x24, 0x08, // ASM: mov rdx,[rsp+8]
        0x48, 0xc7, 0x44, 0x24, 0x08, 0x41, 0x00, 0x00, 0x00, // ASM: mov qword [rsp+8],0x41
        0xbf, 0x01, 0x00, 0x00, 0x00, // ASM: mov edi,1
        0xb8, 0x01, 0x00, 0x00, 0x00, // ASM: mov eax,1
        0x0f, 0x05, // ASM: syscall
        0x48, 0x83, 0xc4, 0x18, // ASM: add rsp,0x18
        0xc3, // ASM: ret
    ];
    let text = lifted_linux(Arch::X86_64, &code);
    ordered(&text, "read(", "= local_8;");
    ordered(&text, "= local_8;", "local_8 = ");
    ordered(&text, "local_8 = ", "write(1, &local_8, ");
    assert!(!text.contains("write(1, &local_8, local_8)"), "{text}");
}

/// A value read from a slot between two system calls given its address is
/// saved before the second, which may change the slot.
#[test]
fn a_slot_read_between_two_system_calls_given_it_is_saved() {
    let read = [
        0x31, 0xff, // ASM: xor edi,edi
        0x48, 0x8d, 0x74, 0x24, 0x08, // ASM: lea rsi,[rsp+8]
        0xba, 0x08, 0x00, 0x00, 0x00, // ASM: mov edx,8
        0x31, 0xc0, // ASM: xor eax,eax
        0x0f, 0x05, // ASM: syscall
    ];
    let mut code = vec![
        0x53, // ASM: push rbx
        0x48, 0x83, 0xec, 0x10, // ASM: sub rsp,0x10
    ];
    code.extend(read);
    code.extend([0x48, 0x8b, 0x5c, 0x24, 0x08]); // ASM: mov rbx,[rsp+8]
    code.extend(read);
    code.extend([
        0x48, 0x89, 0xd8, // ASM: mov rax,rbx
        0x48, 0x83, 0xc4, 0x10, // ASM: add rsp,0x10
        0x5b, // ASM: pop rbx
        0xc3, // ASM: ret
    ]);
    let text = lifted_linux(Arch::X86_64, &code);
    let (call, saved) = ("read(0, &local_8, 8);", "rbx = local_8;");
    ordered(&text, call, saved);
    ordered(&text, saved, call);
    ordered(&text, saved, "return rbx;");
}

/// So does the arm64 kernel, whatever says which call it is, and the RISC-V
/// one.
#[test]
fn a_store_is_written_out_before_an_arm64_or_riscv_system_call_given_its_address() {
    let calls = [
        (0x5280_0808, 0xd400_0001, "write("), // ASM: mov w8, #64; svc #0
        (0xaa03_03e8, 0xd400_0001, "== 93"),  // ASM: mov x8, x3; svc #0
        (0xaa03_03e8, 0xd400_1001, "asm: svc"), // ASM: mov x8, x3; svc #0x80
    ];
    for (number, svc, call) in calls {
        let code = code_of(&[
            0xd100_83ff, // ASM: sub sp, sp, #0x20
            0xf900_0be0, // ASM: str x0, [sp, #0x10]
            0x9100_43e1, // ASM: add x1, sp, #0x10
            0x5280_0020, // ASM: mov w0, #1
            0xd280_0102, // ASM: mov x2, #8
            number,
            svc,
            0x9100_83ff, // ASM: add sp, sp, #0x20
            0xd65f_03c0, // ASM: ret
        ]);
        ordered(&lifted_linux(Arch::Arm64, &code), "local_10 = a1;", call);
    }
    let riscv = code_of(&[
        0xff01_0113, // ASM: addi sp, sp, -0x10
        0x00a1_3423, // ASM: sd a0, 8(sp)
        0x0081_0593, // ASM: addi a1, sp, 8
        0x0010_0513, // ASM: li a0, 1
        0x0080_0613, // ASM: li a2, 8
        0x0400_0893, // ASM: li a7, 64
        0x0000_0073, // ASM: ecall
        0x0101_0113, // ASM: addi sp, sp, 0x10
        0x0000_8067, // ASM: ret
    ]);
    let text = lifted_linux(Arch::RiscV64, &riscv);
    ordered(&text, "local_8 = a1;", "write(");
    assert!(text.contains("&local_8 escapes"), "{text}");
}

/// A system call with a variable argument list is handed the frame through
/// a register its declaration does not name.
#[test]
fn a_store_is_written_out_before_a_variadic_system_call_given_its_address() {
    let x64 = [
        0x48, 0x83, 0xec, 0x28, // ASM: sub rsp,0x28
        0x48, 0x89, 0x74, 0x24, 0x08, // ASM: mov [rsp+8],rsi
        0xbe, 0x06, 0x00, 0x00, 0x00, // ASM: mov esi,6
        0x48, 0x8d, 0x54, 0x24, 0x08, // ASM: lea rdx,[rsp+8]
        0xb8, 0x48, 0x00, 0x00, 0x00, // ASM: mov eax,72
        0x0f, 0x05, // ASM: syscall
        0x48, 0x83, 0xc4, 0x28, // ASM: add rsp,0x28
        0xc3, // ASM: ret
    ];
    let text = lifted_linux(Arch::X86_64, &x64);
    ordered(&text, "local_18 = a2;", "fcntl(a1, 6, &local_18)");
    let arm64 = [
        0xd100_83ff, // ASM: sub sp, sp, #0x20
        0xf900_0be1, // ASM: str x1, [sp, #0x10]
        0x5280_00c1, // ASM: mov w1, #6
        0x9100_43e2, // ASM: add x2, sp, #0x10
        0x5280_0328, // ASM: mov w8, #25
        0xd400_0001, // ASM: svc #0
        0x9100_83ff, // ASM: add sp, sp, #0x20
        0xd65f_03c0, // ASM: ret
    ];
    let text = lifted_linux(Arch::Arm64, &code_of(&arm64));
    ordered(&text, "local_10 = a2;", "fcntl(a1, 6, &local_10)");
}

/// An instruction the text shows as its assembly may leave a frame address in
/// the register it writes.
///
/// The kernel, or a callee, handed that register reads and writes the slot. The
/// RISC-V call stays its assembly, since nothing says what that register passes.
#[test]
fn a_call_reaches_a_slot_whose_address_went_through_an_unmodeled_instruction() {
    let x64 = [
        0x48, 0x83, 0xec, 0x18, // ASM: sub rsp,0x18
        0x48, 0x89, 0x3c, 0x24, // ASM: mov [rsp],rdi
        0x48, 0x8d, 0x04, 0x24, // ASM: lea rax,[rsp]
        0xc4, 0xe2, 0xe8, 0xf7, 0xf0, // ASM: bextr rsi,rax,rdx
        0x31, 0xc0, // ASM: xor eax,eax
        0x0f, 0x05, // ASM: syscall
        0x48, 0x8b, 0x04, 0x24, // ASM: mov rax,[rsp]
        0x48, 0x83, 0xc4, 0x18, // ASM: add rsp,0x18
        0xc3, // ASM: ret
    ];
    let arm64 = code_of(&[
        0xd100_83ff, // ASM: sub sp, sp, #0x20
        0xf900_03e0, // ASM: str x0, [sp]
        0x9adf_13e1, // ASM: irg x1, sp
        0x5280_07e8, // ASM: mov w8, #63
        0xd400_0001, // ASM: svc #0
        0xf940_03e0, // ASM: ldr x0, [sp]
        0x9100_83ff, // ASM: add sp, sp, #0x20
        0xd65f_03c0, // ASM: ret
    ]);
    let riscv = code_of(&[
        0xff01_0113, // ASM: addi sp, sp, -0x10
        0x00a1_3423, // ASM: sd a0, 8(sp)
        0x1401_15f3, // ASM: csrrw a1, sscratch, sp
        0x03f0_0893, // ASM: li a7, 63
        0x0000_0073, // ASM: ecall
        0x0081_3503, // ASM: ld a0, 8(sp)
        0x0101_0113, // ASM: addi sp, sp, 0x10
        0x0000_8067, // ASM: ret
    ]);
    let calls = [
        (Arch::X86_64, x64.to_vec(), "local_10", "read("),
        (Arch::Arm64, arm64, "local_20", "read("),
        (Arch::RiscV64, riscv, "local_8", "asm: ecall"),
    ];
    for (arch, code, slot, call) in calls {
        let text = lifted_linux(arch, &code);
        ordered(&text, &format!("{slot} = a1;"), call);
        ordered(&text, call, &format!("return {slot};"));
    }
    let arm = [
        0xe92d_4010, // ASM: push {r4, lr}
        0xe24d_d008, // ASM: sub sp, sp, #8
        0xe58d_0000, // ASM: str r0, [sp]
        0xe1a0_400d, // ASM: mov r4, sp
        0xe664_1f93, // ASM: uqadd8 r1, r4, r3
        0xe3a0_0000, // ASM: mov r0, #0
        0xeb00_0002, // ASM: bl 0x401028
        0xe59d_0000, // ASM: ldr r0, [sp]
        0xe28d_d008, // ASM: add sp, sp, #8
        0xe8bd_8010, // ASM: pop {r4, pc}
        0xe591_0000, // ASM: ldr r0, [r1]
        0xe12f_ff1e, // ASM: bx lr
    ];
    let text = lifted_words(Arch::Arm, &arm);
    ordered(&text, "local_10 = a1;", "sub_401028(");
}

/// So does one that leaves the address in a control register, which any later
/// code may read back.
#[test]
fn a_system_call_reaches_a_slot_whose_address_is_in_a_control_register() {
    let riscv = code_of(&[
        0xff01_0113, // ASM: addi sp, sp, -0x10
        0x00a1_3423, // ASM: sd a0, 8(sp)
        0x1401_1073, // ASM: csrw sscratch, sp
        0x0ac0_0893, // ASM: li a7, 172
        0x0000_0073, // ASM: ecall
        0x0081_3503, // ASM: ld a0, 8(sp)
        0x0101_0113, // ASM: addi sp, sp, 0x10
        0x0000_8067, // ASM: ret
    ]);
    let text = lifted_linux(Arch::RiscV64, &riscv);
    ordered(&text, "local_8 = a1;", "getpid()");
    ordered(&text, "getpid()", "return local_8;");
}

/// A compare moves the address it is given on. That hands the frame to no
/// callee, unless something reads where the compare left it.
#[test]
fn a_repeated_compare_leaks_the_address_it_moves_only_to_a_later_reader() {
    let compared = |then: &[u8]| {
        let mut code = vec![
            0x83, 0xec, 0x14, // ASM: sub esp,0x14
            0x8b, 0x44, 0x24, 0x18, // ASM: mov eax,[esp+0x18]
            0x89, 0x44, 0x24, 0x10, // ASM: mov [esp+0x10],eax
            0xb9, 0x04, 0x00, 0x00, 0x00, // ASM: mov ecx,4
            0xbf, 0x00, 0x10, 0x40, 0x00, // ASM: mov edi,0x401000
            0x8d, 0x34, 0x24, // ASM: lea esi,[esp]
            0xf3, 0xa7, // ASM: repe cmpsd
        ];
        code.extend_from_slice(then);
        code.extend_from_slice(&[
            0xe8, 0x08, 0x00, 0x00, 0x00, // ASM: call the function after the return
            0x8b, 0x44, 0x24, 0x10, // ASM: mov eax,[esp+0x10]
            0x83, 0xc4, 0x14, // ASM: add esp,0x14
            0xc3, // ASM: ret
            0x8b, 0x02, // ASM: mov eax,[edx]
            0xc3, // ASM: ret
        ]);
        lifted(&raw::image(Arch::X86, &code, &[]), 0x40_1000)
    };
    let dropped = compared(&[0x31, 0xd2]); // ASM: xor edx,edx
    assert!(dropped.contains("asm: repe cmpsd"), "{dropped}");
    assert!(!dropped.contains("escapes"), "{dropped}");
    assert!(dropped.contains("return a1;"), "{dropped}");
    let passed = compared(&[0x89, 0xf2]); // ASM: mov edx,esi
    assert!(passed.contains("&local_10 escapes"), "{passed}");
    ordered(&passed, "local_0 = a1;", "sub_401029(");
}

/// A kernel other than Linux's may read arguments from the stack, so what
/// is stored there comes before the call though no address was handed on.
#[test]
fn a_stack_word_is_stored_before_a_system_call_of_another_system() {
    let arm64 = [
        0xd100_83ff, // ASM: sub sp, sp, #0x20
        0xd280_00a9, // ASM: mov x9, #5
        0xf900_03e9, // ASM: str x9, [sp]
        0xd400_0aa1, // ASM: svc #0x55
        0x9100_83ff, // ASM: add sp, sp, #0x20
        0xd65f_03c0, // ASM: ret
    ];
    let riscv = [
        0xfe01_0113, // ASM: addi sp, sp, -0x20
        0x0050_0793, // ASM: li a5, 5
        0x00f1_3023, // ASM: sd a5, 0(sp)
        0x0000_0073, // ASM: ecall
        0x0201_0113, // ASM: addi sp, sp, 0x20
        0x0000_8067, // ASM: ret
    ];
    let mut windows = raw::image(Arch::Arm64, &code_of(&arm64), &[]);
    windows.format = BinaryFormat::Pe;
    let mut bsd = raw::image(Arch::RiscV64, &code_of(&riscv), &[]);
    bsd.format = BinaryFormat::Elf;
    bsd.headers.system = ElfSystem::Other("FreeBSD (OSABI 9)".to_owned());
    for p in [windows, bsd] {
        ordered(&lifted(&p, 0x40_1000), "local_20 = 5;", "asm: ");
    }
    let linux = lifted_linux(Arch::RiscV64, &code_of(&riscv));
    assert!(!linux.contains("local_20"), "{linux}");
}

/// Windows reads the fifth argument and those after it from the stack, by
/// `syscall` and by `int 0x2e`, and nothing says how many there are: the
/// store of one stays, and the call lists none.
#[test]
fn a_stack_argument_is_stored_before_a_windows_system_call() {
    let gates = [
        ([0x0f, 0x05], "syscall(85, a1);"), // ASM: syscall
        ([0xcd, 0x2e], "__interrupt(46);"), // ASM: int 0x2e
    ];
    for (gate, call) in gates {
        let mut code = vec![
            0x48, 0x83, 0xec, 0x38, // ASM: sub rsp,0x38
            0x48, 0xc7, 0x44, 0x24, 0x28, 0x05, 0x00, 0x00,
            0x00, // ASM: mov qword [rsp+0x28],5
            0x49, 0x89, 0xca, // ASM: mov r10,rcx
            0xb8, 0x55, 0x00, 0x00, 0x00, // ASM: mov eax,0x55
        ];
        code.extend(gate);
        code.extend([
            0x48, 0x83, 0xc4, 0x38, // ASM: add rsp,0x38
            0xc3, // ASM: ret
        ]);
        let text = lifted(&program64(&code), 0x1_4000_1000);
        ordered(&text, "local_8 = 5;", call);
    }
    let through_edx = program32(&[
        0x6a, 0x05, // ASM: push 5
        0x6a, 0x07, // ASM: push 7
        0x89, 0xe2, // ASM: mov edx,esp
        0xb8, 0x55, 0x00, 0x00, 0x00, // ASM: mov eax,0x55
        0xcd, 0x2e, // ASM: int 0x2e
    ]);
    let text = lifted(&through_edx, 0x40_1000);
    for store in ["local_4 = 7;", "local_0 = 5;"] {
        ordered(&text, store, "__interrupt(46);");
    }
}

/// The arguments end below the return address: a parameter saved to its home
/// above it is no argument of the call.
#[test]
fn a_saved_parameter_is_no_stack_argument_of_a_windows_system_call() {
    let text = lifted(
        &program64(&[
            0x48, 0x89, 0x4c, 0x24, 0x08, // ASM: mov [rsp+8],rcx
            0x48, 0x83, 0xec, 0x38, // ASM: sub rsp,0x38
            0x49, 0x89, 0xca, // ASM: mov r10,rcx
            0xb8, 0x55, 0x00, 0x00, 0x00, // ASM: mov eax,0x55
            0x0f, 0x05, // ASM: syscall
            0x48, 0x83, 0xc4, 0x38, // ASM: add rsp,0x38
            0xc3, // ASM: ret
        ]),
        0x1_4000_1000,
    );
    assert!(text.contains("syscall(85, a1);"), "{text}");
    assert!(!text.contains("= a1;"), "{text}");
}

/// A function that moved the stack pointer by less than the home space and
/// the return address take has the first stack argument in one of its homes.
#[test]
fn a_stack_argument_in_a_home_is_stored_before_a_windows_system_call() {
    let p = program64(&[
        0x53, // ASM: push rbx
        0x48, 0xc7, 0x44, 0x24, 0x28, 0x01, 0x00, 0x00, 0x00, // ASM: mov qword [rsp+0x28],1
        0x4c, 0x8b, 0xd1, // ASM: mov r10,rcx
        0xb8, 0x55, 0x00, 0x00, 0x00, // ASM: mov eax,0x55
        0x0f, 0x05, // ASM: syscall
        0x5b, // ASM: pop rbx
        0xc3, // ASM: ret
    ]);
    let text = lifted(&p, 0x1_4000_1000);
    ordered(&text, "home_18 = 1;", "syscall(85, a1);");
}

/// A BSD reads every argument of `int 0x80` from the stack, past the word a
/// call would leave its return address in. Linux reads none there.
#[test]
fn a_pushed_argument_is_stored_before_a_bsd_system_call() {
    let code = [
        0x6a, 0x05, // ASM: push 5
        0x6a, 0x00, // ASM: push 0
        0xb8, 0x14, 0x00, 0x00, 0x00, // ASM: mov eax,20
        0xcd, 0x80, // ASM: int 0x80
        0x83, 0xc4, 0x08, // ASM: add esp,8
        0xc3, // ASM: ret
    ];
    let mut bsd = raw::image(Arch::X86, &code, &[]);
    bsd.format = BinaryFormat::Elf;
    bsd.headers.system = ElfSystem::Other("FreeBSD (OSABI 9)".to_owned());
    ordered(&lifted(&bsd, 0x40_1000), "local_0 = 5;", "syscall(20);");
    let linux = lifted_linux(Arch::X86, &code);
    assert!(!linux.contains("local_0"), "{linux}");
    let over_the_return_address = [
        0x59, // ASM: pop ecx
        0x6a, 0x05, // ASM: push 5
        0x6a, 0x00, // ASM: push 0
        0xb8, 0x14, 0x00, 0x00, 0x00, // ASM: mov eax,20
        0xcd, 0x80, // ASM: int 0x80
    ];
    bsd = raw::image(Arch::X86, &over_the_return_address, &[]);
    bsd.format = BinaryFormat::Elf;
    bsd.headers.system = ElfSystem::Other("FreeBSD (OSABI 9)".to_owned());
    ordered(&lifted(&bsd, 0x40_1000), "= 5;", "syscall(20);");
}

/// A system call handed no address of the frame leaves what a slot holds
/// known.
#[test]
fn a_system_call_given_no_address_leaves_the_frame() {
    let arm64 = [
        0xd100_83ff, // ASM: sub sp, sp, #0x20
        0xd280_00a9, // ASM: mov x9, #5
        0xf900_07e9, // ASM: str x9, [sp, #8]
        0x5280_1588, // ASM: mov w8, #172
        0xd400_0001, // ASM: svc #0
        0xf940_07e0, // ASM: ldr x0, [sp, #8]
        0x9100_83ff, // ASM: add sp, sp, #0x20
        0xd65f_03c0, // ASM: ret
    ];
    let riscv = [
        0xff01_0113, // ASM: addi sp, sp, -0x10
        0x0050_0793, // ASM: li a5, 5
        0x00f1_3423, // ASM: sd a5, 8(sp)
        0x0ac0_0893, // ASM: li a7, 172
        0x0000_0073, // ASM: ecall
        0x0081_3503, // ASM: ld a0, 8(sp)
        0x0101_0113, // ASM: addi sp, sp, 0x10
        0x0000_8067, // ASM: ret
    ];
    for (arch, words) in [(Arch::Arm64, arm64), (Arch::RiscV64, riscv)] {
        let text = lifted_linux(arch, &code_of(&words));
        ordered(&text, "getpid()", "return 5;");
    }
}

/// So does an `svc` the text shows as its assembly, but not a call to a
/// hypervisor or a monitor, which may write any slot.
#[test]
fn an_unmodeled_supervisor_call_leaves_a_slot_that_never_escaped() {
    let calls = [
        (0xd400_1001, true),  // ASM: svc #0x80
        (0xd400_0002, false), // ASM: hvc #0
        (0xd400_0003, false), // ASM: smc #0
    ];
    for (call, known) in calls {
        let code = code_of(&[
            0xd100_83ff, // ASM: sub sp, sp, #0x20
            0xd280_00a9, // ASM: mov x9, #5
            0xf900_07e9, // ASM: str x9, [sp, #8]
            call,
            0xf940_07e0, // ASM: ldr x0, [sp, #8]
            0x9100_83ff, // ASM: add sp, sp, #0x20
            0xd65f_03c0, // ASM: ret
        ]);
        let text = lifted_linux(Arch::Arm64, &code);
        ordered(&text, "asm: ", "return ");
        assert_eq!(text.contains("return 5;"), known, "{text}");
    }
}

/// An `svc` the text shows as its assembly writes over the slots from the
/// lowest address it is handed up, and leaves those below.
#[test]
fn an_unmodeled_supervisor_call_ends_only_the_slots_it_reaches() {
    let code = code_of(&[
        0xd100_83ff, // ASM: sub sp, sp, #0x20
        0xd280_00a9, // ASM: mov x9, #5
        0xf900_07e9, // ASM: str x9, [sp, #8]
        0xd280_00ea, // ASM: mov x10, #7
        0xf900_0bea, // ASM: str x10, [sp, #0x10]
        0x9100_43e0, // ASM: add x0, sp, #0x10
        0xd400_1001, // ASM: svc #0x80
        0xf940_07e0, // ASM: ldr x0, [sp, #8]
        0xf940_0be1, // ASM: ldr x1, [sp, #0x10]
        0x8b01_0000, // ASM: add x0, x0, x1
        0x9100_83ff, // ASM: add sp, sp, #0x20
        0xd65f_03c0, // ASM: ret
    ]);
    let text = lifted_linux(Arch::Arm64, &code);
    ordered(&text, "local_10 = 7;", "asm: svc");
    let (_, after) = text.split_once("asm: svc").unwrap_or_default();
    let after: String = after.lines().skip(1).collect();
    assert!(after.contains("local_10"), "{text}");
    assert!(!after.contains("local_18"), "{text}");
}

/// A value read from a slot is written out before an `svc` handed the slot's
/// address through an instruction the text shows as its assembly.
#[test]
fn a_slot_read_is_kept_before_an_svc_given_its_address_by_an_unmodeled_instruction() {
    let text = lifted_words(
        Arch::Arm64,
        &[
            0xd100_83ff, // ASM: sub sp, sp, #0x20
            0xf900_03e0, // ASM: str x0, [sp]
            0xd400_1001, // ASM: svc #0x80
            0xf940_03e9, // ASM: ldr x9, [sp]
            0x9adf_13e1, // ASM: irg x1, sp
            0xd400_1001, // ASM: svc #0x80
            0xaa09_03e0, // ASM: mov x0, x9
            0x9100_83ff, // ASM: add sp, sp, #0x20
            0xd65f_03c0, // ASM: ret
        ],
    );
    ordered(&text, "= local_20;", "asm: svc");
    assert!(!text.contains("return local_20;"), "{text}");
}

/// Builds a program whose entry stores `a3` to the frame, stores its address
/// to `*a1` and calls a function that reads `*a1`.
///
/// # Arguments
///
/// * `store` - The code that stores `rdx`, the address, at `[rcx]`.
fn leak(store: &[u8]) -> Program {
    let mut code = vec![
        0x48, 0x83, 0xec, 0x38, // ASM: sub rsp,0x38
        0x4c, 0x89, 0x44, 0x24, 0x20, // ASM: mov [rsp+0x20],r8
        0x48, 0x8d, 0x54, 0x24, 0x20, // ASM: lea rdx,[rsp+0x20]
        0x31, 0xc0, // ASM: xor eax,eax
    ];
    code.extend_from_slice(store);
    code.extend_from_slice(&[
        0x31, 0xd2, // ASM: xor edx,edx
        0xe8, 0x05, 0x00, 0x00, 0x00, // ASM: call the function after the return
        0x48, 0x83, 0xc4, 0x38, // ASM: add rsp,0x38
        0xc3, // ASM: ret
        0x48, 0x8b, 0x01, // ASM: mov rax,[rcx]
        0xc3, // ASM: ret
    ]);
    program64(&code)
}

/// Returns the lifted text of [`leak`]'s entry, replayed.
///
/// # Arguments
///
/// * `store` - What [`leak`] takes.
fn lifted_leak(store: &[u8]) -> String {
    let p = leak(store);
    replays_clean(&p, &Analysis::compute(&p), &[0x1_4000_1000]);
    lifted(&p, 0x1_4000_1000)
}

/// An atomic that stores a frame address hands it to every later call, as a
/// plain store does.
#[test]
fn a_store_is_written_out_before_a_call_once_an_atomic_stored_its_address() {
    let stores: [&[u8]; 3] = [
        &[0xf0, 0x48, 0x0f, 0xb1, 0x11], // ASM: lock cmpxchg [rcx],rdx
        &[0xf0, 0x48, 0x0f, 0xc1, 0x11], // ASM: lock xadd [rcx],rdx
        &[0xf0, 0x48, 0x09, 0x11, 0x90], // ASM: lock or [rcx],rdx; nop
    ];
    for store in stores {
        ordered(&lifted_leak(store), "local_10 = a3;", "sub_140001021(");
    }
}

/// An exchange and a store of a vector register are lifted as plain stores,
/// which hand on what they store.
#[test]
fn a_store_is_written_out_before_a_call_once_a_plain_store_leaked_its_address() {
    let exchange = [0x48, 0x87, 0x11]; // ASM: xchg [rcx],rdx
    let vector = [
        0x66, 0x48, 0x0f, 0x6e, 0xc2, // ASM: movq xmm0,rdx
        0x0f, 0x11, 0x01, // ASM: movups [rcx],xmm0
    ];
    for store in [&exchange[..], &vector[..]] {
        ordered(&lifted_leak(store), "local_10 = a3;", "sub_1400010");
    }
}

/// An instruction without a model hands on the address it stores from a
/// general or a vector register, one its operands do not name among them.
#[test]
fn a_store_is_written_out_before_a_call_once_an_unmodeled_store_leaked_its_address() {
    let stores: [&[u8]; 3] = [
        &[0x48, 0x0f, 0x38, 0xf9, 0x11], // ASM: movdiri [rcx],rdx
        &[
            0x48, 0x89, 0xd3, // ASM: mov rbx,rdx
            0x31, 0xd2, // ASM: xor edx,edx
            0x48, 0x0f, 0xc7, 0x09, // ASM: cmpxchg16b [rcx]
        ],
        &[
            0x66, 0x48, 0x0f, 0x6e, 0xc2, // ASM: movq xmm0,rdx
            0x62, 0xf1, 0xfe, 0x08, 0x7f, 0x01, // ASM: vmovdqu64 [rcx],xmm0
        ],
    ];
    for store in stores {
        ordered(&lifted_leak(store), "local_10 = a3;", "sub_14000102");
    }
    let pair = [
        0xa9bf_7bfd, // ASM: stp x29, x30, [sp, #-0x10]!
        0xd100_83ff, // ASM: sub sp, sp, #0x20
        0xf900_0be2, // ASM: str x2, [sp, #0x10]
        0x9100_43ea, // ASM: add x10, sp, #0x10
        0xaa1f_03eb, // ASM: mov x11, xzr
        0x482c_7c0a, // ASM: casp x12, x13, x10, x11, [x0]
        0x9400_0004, // ASM: bl 0x401028
        0x9100_83ff, // ASM: add sp, sp, #0x20
        0xa8c1_7bfd, // ASM: ldp x29, x30, [sp], #0x10
        0xd65f_03c0, // ASM: ret
        0xf940_0000, // ASM: ldr x0, [x0]
        0xd65f_03c0, // ASM: ret
    ];
    let text = lifted_words(Arch::Arm64, &pair);
    ordered(&text, "local_20 = a3;", "sub_401028(");
}

/// So does a vector register packed with the address, though only one path
/// leaves it there.
#[test]
fn a_store_is_written_out_before_a_call_once_a_packed_register_leaked_its_address() {
    let p = program64(&[
        0x48, 0x83, 0xec, 0x38, // ASM: sub rsp,0x38
        0x48, 0x8d, 0x44, 0x24, 0x20, // ASM: lea rax,[rsp+0x20]
        0x66, 0x48, 0x0f, 0x6e, 0xc0, // ASM: movq xmm0,rax
        0x66, 0x0f, 0x6c, 0xc0, // ASM: punpcklqdq xmm0,xmm0
        0x48, 0x85, 0xd2, // ASM: test rdx,rdx
        0x74, 0x04, // ASM: je 0x14000101b
        0x66, 0x0f, 0xef, 0xc0, // ASM: pxor xmm0,xmm0
        0x4c, 0x89, 0x44, 0x24, 0x20, // ASM: mov [rsp+0x20],r8
        0x0f, 0x11, 0x01, // ASM: movups [rcx],xmm0
        0xe8, 0x05, 0x00, 0x00, 0x00, // ASM: call 0x14000102d
        0x48, 0x83, 0xc4, 0x38, // ASM: add rsp,0x38
        0xc3, // ASM: ret
        0x48, 0x8b, 0x01, // ASM: mov rax,[rcx]
        0xc3, // ASM: ret
    ]);
    let text = lifted(&p, 0x1_4000_1000);
    ordered(&text, "local_10 = a3;", "sub_14000102d(");
    replays_clean(&p, &Analysis::compute(&p), &[0x1_4000_1000]);
}

/// So does the low lane of a packed value computed from the address, which
/// may point below the slot it is computed from.
#[test]
fn a_store_is_written_out_before_a_call_once_a_packed_difference_leaked_its_address() {
    let p = program32(&[
        0x83, 0xec, 0x10, // ASM: sub esp,0x10
        0x8b, 0x44, 0x24, 0x14, // ASM: mov eax,[esp+0x14]
        0x89, 0x44, 0x24, 0x04, // ASM: mov [esp+4],eax
        0x8b, 0x54, 0x24, 0x18, // ASM: mov edx,[esp+0x18]
        0x8b, 0x4c, 0x24, 0x1c, // ASM: mov ecx,[esp+0x1c]
        0x8d, 0x44, 0x24, 0x08, // ASM: lea eax,[esp+8]
        0x66, 0x0f, 0x6e, 0xc0, // ASM: movd xmm0,eax
        0x66, 0x0f, 0x6e, 0xc9, // ASM: movd xmm1,ecx
        0x66, 0x0f, 0xfa, 0xc1, // ASM: psubd xmm0,xmm1
        0x66, 0x0f, 0x7e, 0x02, // ASM: movd [edx],xmm0
        0x31, 0xc0, // ASM: xor eax,eax
        0xe8, 0x04, 0x00, 0x00, 0x00, // ASM: call 0x401032
        0x83, 0xc4, 0x10, // ASM: add esp,0x10
        0xc3, // ASM: ret
        0x8b, 0x01, // ASM: mov eax,[ecx]
        0xc3, // ASM: ret
    ]);
    ordered(&lifted(&p, 0x40_1000), "local_8 = a1;", "sub_401032(");
}

/// So does a push onto a stack that is not the frame.
#[test]
fn a_store_is_written_out_before_a_call_once_a_push_elsewhere_leaked_its_address() {
    let p = leak(&[
        0x49, 0x89, 0xe2, // ASM: mov r10,rsp
        0x48, 0x8b, 0x21, // ASM: mov rsp,[rcx]
        0x52, // ASM: push rdx
        0x4c, 0x89, 0xd4, // ASM: mov rsp,r10
    ]);
    let text = lifted(&p, 0x1_4000_1000);
    ordered(&text, "local_10 = a3;", "sub_14000102");
}

/// An atomic that stores what it loaded from a slot leaks no address.
#[test]
fn an_atomic_that_stores_a_loaded_value_leaks_nothing() {
    let p = program64(&[
        0x48, 0x83, 0xec, 0x18, // ASM: sub rsp,0x18
        0x8b, 0x54, 0x24, 0x08, // ASM: mov edx,[rsp+8]
        0xf0, 0x0f, 0xc1, 0x11, // ASM: lock xadd [rcx],edx
        0x89, 0xd0, // ASM: mov eax,edx
        0x48, 0x83, 0xc4, 0x18, // ASM: add rsp,0x18
        0xc3, // ASM: ret
    ]);
    let text = lifted(&p, 0x1_4000_1000);
    ordered(&text, "local_8", "return ");
    assert!(!text.contains("escapes"), "{text}");
}

/// An instruction without a model leaks no address it only stores through.
#[test]
fn an_unmodeled_store_through_a_frame_address_leaks_nothing() {
    let p = program64(&[
        0x48, 0x83, 0xec, 0x38, // ASM: sub rsp,0x38
        0x48, 0x8d, 0x54, 0x24, 0x20, // ASM: lea rdx,[rsp+0x20]
        0x48, 0x0f, 0x38, 0xf9, 0x0a, // ASM: movdiri [rdx],rcx
        0x48, 0x8b, 0x44, 0x24, 0x20, // ASM: mov rax,[rsp+0x20]
        0x48, 0x83, 0xc4, 0x38, // ASM: add rsp,0x38
        0xc3, // ASM: ret
    ]);
    let text = lifted(&p, 0x1_4000_1000);
    ordered(&text, "asm: movdiri", "return ");
    assert!(!text.contains("escapes"), "{text}");
}

/// So does a repeated string store.
#[test]
fn a_store_is_written_out_before_a_call_once_a_string_store_filled_its_address() {
    let p = program64(&[
        0x48, 0x83, 0xec, 0x38, // ASM: sub rsp,0x38
        0x4c, 0x89, 0x44, 0x24, 0x20, // ASM: mov [rsp+0x20],r8
        0x48, 0x89, 0xcf, // ASM: mov rdi,rcx
        0x48, 0x8d, 0x44, 0x24, 0x20, // ASM: lea rax,[rsp+0x20]
        0x48, 0x89, 0xd1, // ASM: mov rcx,rdx
        0xf3, 0x48, 0xab, // ASM: rep stosq
        0x48, 0x89, 0xf9, // ASM: mov rcx,rdi
        0xe8, 0x05, 0x00, 0x00, 0x00, // ASM: call 0x140001024
        0x48, 0x83, 0xc4, 0x38, // ASM: add rsp,0x38
        0xc3, // ASM: ret
        0x48, 0x8b, 0x41, 0xf8, // ASM: mov rax,[rcx-8]
        0xc3, // ASM: ret
    ]);
    let text = lifted(&p, 0x1_4000_1000);
    ordered(&text, "local_10 = a3;", "sub_140001024(");
    replays_clean(&p, &Analysis::compute(&p), &[0x1_4000_1000]);
}

/// A store through a frame address hands the address to nobody, so no call
/// may read the frame on its account and no note says one may.
#[test]
fn a_store_through_a_frame_address_leaks_nothing() {
    let p = program64(&[
        0x48, 0x83, 0xec, 0x28, // ASM: sub rsp,0x28
        0x48, 0x8d, 0x04, 0x24, // ASM: lea rax,[rsp]
        0x48, 0x89, 0x08, // ASM: mov [rax],rcx
        0x48, 0x83, 0xc0, 0x08, // ASM: add rax,8
        0x48, 0xff, 0xc9, // ASM: dec rcx
        0x75, 0xf4, // ASM: jne 0x140001008
        0x48, 0x8b, 0x04, 0x24, // ASM: mov rax,[rsp]
        0x48, 0x83, 0xc4, 0x28, // ASM: add rsp,0x28
        0xc3, // ASM: ret
    ]);
    let arm = [
        0xe24d_d010, // ASM: sub sp, sp, #0x10
        0xe202_2001, // ASM: and r2, r2, #1
        0xe08d_3102, // ASM: add r3, sp, r2, lsl #2
        0xe350_0000, // ASM: cmp r0, #0
        0x1583_1000, // ASM: strne r1, [r3]
        0xe59d_0000, // ASM: ldr r0, [sp]
        0xe28d_d010, // ASM: add sp, sp, #0x10
        0xe12f_ff1e, // ASM: bx lr
    ];
    let arm64 = [
        0xd100_43ff, // ASM: sub sp, sp, #0x10
        0x9240_0042, // ASM: and x2, x2, #1
        0x8b22_6fe3, // ASM: add x3, sp, x2, lsl #3
        0xc8a1_7c60, // ASM: cas x1, x0, [x3]
        0xf940_03e0, // ASM: ldr x0, [sp]
        0x9100_43ff, // ASM: add sp, sp, #0x10
        0xd65f_03c0, // ASM: ret
    ];
    for (text, store) in [
        (lifted(&p, 0x1_4000_1000), "*(uint"),
        (lifted_words(Arch::Arm, &arm), "[a3 & 1] = a2;"),
        (lifted_words(Arch::Arm64, &arm64), "[a3 & 1] = a1;"),
    ] {
        ordered(&text, store, "return ");
        assert!(!text.contains("escapes"), "{text}");
    }
}
