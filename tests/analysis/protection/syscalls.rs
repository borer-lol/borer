//! Syscall sites of static Linux binaries.
//!
//! A static ELF imports nothing; its reach is the kernel calls it makes.
//! `mov eax, N; syscall` (x86-64), `int 0x80` with `eax` (i386) and
//! `svc #0` with `x8` (arm64) or `r7` (ARM32) are tagged with the call's
//! name, in the listing and the summary, and count toward the capability
//! map the way imports do; a number set outside the block is unresolved.

#![expect(
    clippy::missing_panics_doc,
    clippy::expect_used,
    reason = "assertions are the point of a test"
)]

use crate::elfgen::{self, A, AX, EM_X86_64, ET_EXEC, PROGBITS, Sec};
use borer_engine::analysis::decompile::{checked_header, decompile, decompile_raw};
use borer_engine::analysis::render::{
    capability_map_tsv, disasm_function, function_summary, triage_tsv,
};
use borer_engine::analysis::syscalls::{Gate, syscall_sites};
use borer_engine::analysis::{Analysis, Overlay};
use borer_engine::headers::ElfSystem;
use borer_engine::isa::a32::{Mode, Modes};
use borer_engine::program::{Arch, BinaryFormat, Program, Section};

/// A static x86-64 ELF whose entry opens a socket, connects it and runs a
/// program through `syscall`, then makes one more with `eax` copied from
/// `edi`.
fn static_x64() -> Program {
    Program::from_bytes(std::path::PathBuf::from("static.elf"), static_bytes(None))
        .expect("the image loads")
}

/// The file [`static_x64`] loads.
///
/// # Arguments
///
/// * `noted` - What a note section after the code holds, `None` for no such
///   section.
fn static_bytes(noted: Option<Vec<u8>>) -> Vec<u8> {
    /// `SHT_NOTE`.
    const NOTES: u32 = 7;
    let code: &[u8] = &[
        0xb8, 0x29, 0x00, 0x00, 0x00, // ASM: mov eax,41
        0xbf, 0x02, 0x00, 0x00, 0x00, // ASM: mov edi,2
        0xbe, 0x01, 0x00, 0x00, 0x00, // ASM: mov esi,1
        0x31, 0xd2, // ASM: xor edx,edx
        0x0f, 0x05, // ASM: syscall
        0x89, 0xc7, // ASM: mov edi,eax
        0xb8, 0x2a, 0x00, 0x00, 0x00, // ASM: mov eax,42
        0x0f, 0x05, // ASM: syscall
        0x6a, 0x3b, // ASM: push 59
        0x58, // ASM: pop rax
        0x0f, 0x05, // ASM: syscall
        0x89, 0xf8, // ASM: mov eax,edi
        0x0f, 0x05, // ASM: syscall
        0xc3, // ASM: ret
    ];
    let mut sections = vec![Sec::new(".text", PROGBITS, AX, 0x1000, code.to_vec())];
    sections.extend(noted.map(|held| Sec::new(".note.tag", NOTES, A, 0x1100, held)));
    elfgen::build(ET_EXEC, EM_X86_64, 0x1000, &sections)
}

/// `PT_INTERP`.
const INTERPRETER: u8 = 3;
/// `PT_NOTE`.
const NOTE: u8 = 4;

/// The file of [`static_x64`] with an ABI in its identification and one
/// more segment.
///
/// # Arguments
///
/// * `abi` - `EI_OSABI`.
/// * `kind` - The segment's type.
/// * `held` - What it holds.
fn stating(abi: u8, kind: u8, held: &[u8]) -> Vec<u8> {
    /// Where the second program header is.
    const HEADER: usize = 0x78;
    /// Where the segment is, in the padding before the code.
    const AT: usize = 0x800;
    let mut b = static_bytes(None);
    b[7] = abi;
    b[0x38] = 2;
    b[HEADER] = kind;
    b[HEADER + 8..HEADER + 10].copy_from_slice(&[0x00, 0x08]);
    b[HEADER + 32] = u8::try_from(held.len()).expect("a short segment");
    b[HEADER + 48] = 4;
    b[AT..AT + held.len()].copy_from_slice(held);
    b
}

/// A note of type 1, as [`stating`] takes it.
///
/// # Arguments
///
/// * `owner` - Its owner.
/// * `described` - What it describes, four bytes at most.
fn note(owner: &str, described: &[u8]) -> Vec<u8> {
    let word = |n: usize| u32::try_from(n).expect("a short note").to_le_bytes();
    let mut b = [word(owner.len() + 1), word(described.len()), word(1)].concat();
    b.extend_from_slice(owner.as_bytes());
    b.resize(12 + (owner.len() + 1).next_multiple_of(4), 0);
    b.extend_from_slice(described);
    b.resize(b.len().next_multiple_of(4), 0);
    b
}

/// A headerless image of `code` at 0x1000 read as an ELF of `arch`.
///
/// # Arguments
///
/// * `arch` - The instruction set.
/// * `code` - The code.
fn raw_elf(arch: Arch, code: &[u8]) -> Program {
    let mut bytes = vec![0u8; 0x1000];
    bytes[..code.len()].copy_from_slice(code);
    let mut p = Program::raw(
        bytes,
        arch,
        0,
        Some(0x1000),
        vec![Section::mapped(".text", 0x1000, 0, 0x1000, false, true)],
    );
    p.format = BinaryFormat::Elf;
    p
}

/// The sites as `(address, gate, number, name)`.
///
/// # Arguments
///
/// * `p` - The program.
/// * `a` - Its analysis.
fn sites(p: &Program, a: &Analysis) -> Vec<(u64, Gate, Option<u64>, Option<&'static str>)> {
    syscall_sites(p, a)
        .iter()
        .map(|s| (s.at, s.gate, s.nr, s.name))
        .collect()
}

/// `mov eax, N; syscall` is tagged `syscall` with its name, a number set
/// by `push N; pop rax` too, and one copied from another register is
/// unresolved, not guessed.
#[test]
fn a_syscall_is_tagged_with_its_name() {
    let p = static_x64();
    let a = Analysis::compute(&p);
    let o = Overlay::default();
    assert_eq!(
        sites(&p, &a),
        vec![
            (0x1011, Gate::Syscall, Some(41), Some("socket")),
            (0x101a, Gate::Syscall, Some(42), Some("connect")),
            (0x101f, Gate::Syscall, Some(59), Some("execve")),
            (0x1023, Gate::Syscall, None, None),
        ]
    );
    let listing = disasm_function(&p, &a, &o, 0x1000, 64, false).expect("a listing");
    assert!(
        listing.contains("0x1011  syscall  ; syscall socket\n"),
        "{listing}"
    );
    assert!(
        listing.contains("0x1023  syscall  ; syscall ?\n"),
        "{listing}"
    );
    let summary = function_summary(&p, &a, &o, 0x1000).expect("a summary");
    assert!(
        summary.contains("syscall connect") && summary.contains("syscall execve"),
        "{summary}"
    );
}

/// A system call in code that functions share is each one's, with the number
/// that function's own block sets: one that jumps past the `mov` has none.
#[test]
fn a_syscall_in_shared_code_is_listed_for_each_function() {
    let p = raw_elf(
        Arch::X86_64,
        &[
            0xe8, 0x0b, 0x00, 0x00, 0x00, // ASM: call 0x1010
            0xe8, 0x0d, 0x00, 0x00, 0x00, // ASM: call 0x1017
            0xe8, 0x0f, 0x00, 0x00, 0x00, // ASM: call 0x101e
            0xc3, // ASM: ret
            0x31, 0xff, // ASM: 0x1010: xor edi, edi
            0xe9, 0x0f, 0x00, 0x00, 0x00, // ASM: jmp 0x1026
            0x31, 0xf6, // ASM: 0x1017: xor esi, esi
            0xe9, 0x08, 0x00, 0x00, 0x00, // ASM: jmp 0x1026
            0x31, 0xd2, // ASM: 0x101e: xor edx, edx
            0xe9, 0x06, 0x00, 0x00, 0x00, // ASM: jmp 0x102b
            0xcc, // ASM: int3
            0xb8, 0x3b, 0x00, 0x00, 0x00, // ASM: 0x1026: mov eax, 59
            0x0f, 0x05, // ASM: 0x102b: syscall
            0xc3, // ASM: ret
        ],
    );
    let a = Analysis::compute(&p);
    let o = Overlay::default();
    for (entry, label) in [
        (0x1010, "syscall execve"),
        (0x1017, "syscall execve"),
        (0x101e, "syscall ?"),
    ] {
        let summary = function_summary(&p, &a, &o, entry).expect("a summary");
        assert!(summary.contains(label), "{entry:#x}: {summary}");
        let listing = disasm_function(&p, &a, &o, entry, 64, false).expect("a listing");
        let line = format!("0x102b  syscall  ; {label}\n");
        assert!(listing.contains(&line), "{entry:#x}: {listing}");
    }
    assert_eq!(a.derived.held("function_syscalls"), 3, "one kept for each");
    assert_eq!(sites(&p, &a).len(), 1);
}

/// An ELF that states another system has no Linux call.
///
/// FreeBSD's numbers name other ones. A file's note outweighs the dynamic
/// linker it asks for, that the ABI of its identification, and a file that
/// states none is read as Linux's.
#[test]
fn another_systems_calls_take_no_linux_name() {
    let kernel = |n: u32| note("GNU", &n.to_le_bytes());
    let linux = |path: &str| (9, INTERPRETER, path.as_bytes().to_vec(), None);
    let other = |path: &str, system| (0, INTERPRETER, path.as_bytes().to_vec(), Some(system));
    for (abi, kind, held, system) in [
        (0, NOTE, note("none", &[0; 4]), None),
        (3, NOTE, note("none", &[0; 4]), None),
        (9, NOTE, note("none", &[0; 4]), Some("FreeBSD (OSABI 9)")),
        (
            65,
            NOTE,
            note("none", &[0; 4]),
            Some("an unknown system (OSABI 65)"),
        ),
        (
            0,
            NOTE,
            note("FreeBSD", &[1; 4]),
            Some("FreeBSD (ABI note)"),
        ),
        (0, NOTE, kernel(3), Some("FreeBSD (ABI note)")),
        (9, NOTE, kernel(0), None),
        (0, NOTE, note("GNU", &[3, 0]), None),
        (9, NOTE, note("GNU", &[0, 0]), Some("FreeBSD (OSABI 9)")),
        (9, NOTE, note("Android", &[21, 0, 0, 0]), None),
        linux("/lib/ld-musl-x86_64.so.1\0"),
        linux("/lib64/ld-linux-x86-64.so.2\0"),
        linux("/system/bin/linker64\0"),
        other("/libexec/ld-elf.so.1\0", "FreeBSD (dynamic linker)"),
        other("/usr/lib/amd64/ld.so.1\0", "Solaris (dynamic linker)"),
    ] {
        let stated = (abi, String::from_utf8_lossy(&held).into_owned());
        let p = Program::from_bytes(
            std::path::PathBuf::from("stated.elf"),
            stating(abi, kind, &held),
        )
        .expect("the image loads");
        let a = Analysis::compute(&p);
        assert_eq!(sites(&p, &a).is_empty(), system.is_some(), "{stated:?}");
        let out = decompile(&p, &a, &Overlay::default(), 0x1000).expect("the entry decompiles");
        assert_eq!(
            out.contains("socket("),
            system.is_none(),
            "{stated:?}: {out}"
        );
        match (&p.headers.system, system) {
            (ElfSystem::Other(named), Some(system)) => assert_eq!(named, system, "{stated:?}"),
            (ElfSystem::Unstated | ElfSystem::Linux, None) => {}
            (named, _) => panic!("{stated:?} reads as {named:?}"),
        }
    }
}

/// A note only a section holds, which no segment covers, states the system
/// as well.
#[test]
fn a_note_section_states_the_system() {
    for (kernel, system) in [
        (0, ElfSystem::Linux),
        (3, ElfSystem::Other("FreeBSD (ABI note)".to_owned())),
    ] {
        let bytes = static_bytes(Some(note("GNU", &u32::to_le_bytes(kernel))));
        let p = Program::from_bytes(std::path::PathBuf::from("noted.elf"), bytes)
            .expect("the image loads");
        assert_eq!(p.headers.system, system);
    }
}

/// A file that hides its system calls behind another system's name is said
/// to: the triage names the system, what states it, how many calls it found
/// and by which encodings.
#[test]
fn the_triage_says_whose_system_calls_are_left_unnamed() {
    for (abi, said) in [(0, false), (9, true)] {
        let bytes = stating(abi, NOTE, &note("none", &[0; 4]));
        let p = Program::from_bytes(std::path::PathBuf::from("stated.elf"), bytes)
            .expect("the image loads");
        let a = Analysis::compute(&p);
        let out = triage_tsv(&p, &a, &Overlay::default());
        assert_eq!(
            out.contains("states FreeBSD (OSABI 9), not Linux: system calls are left unnamed and out of the capabilities (4 found as syscall or int 0x80, other forms not counted)"),
            said,
            "{out}"
        );
        assert_eq!(out.contains("not Linux"), said, "{out}");
    }
}

/// A system call of a form that is not searched for is not counted as none:
/// the triage says which forms it counted, and that RISC-V's are not.
#[test]
fn the_triage_does_not_count_the_calls_it_does_not_search_for() {
    let said = |arch, code: &[u8]| {
        let mut p = raw_elf(arch, code);
        p.headers.system = ElfSystem::Other("NetBSD (OSABI 2)".to_owned());
        let a = Analysis::compute(&p);
        triage_tsv(&p, &a, &Overlay::default())
    };
    let out = said(
        Arch::Arm64,
        &[
            0x81, 0x02, 0x00, 0xd4, // ASM: svc #20
            0xc0, 0x03, 0x5f, 0xd6, // ASM: ret
        ],
    );
    assert!(
        out.contains("(0 found as svc #0, other forms not counted)"),
        "{out}"
    );
    let out = said(
        Arch::RiscV64,
        &[
            0x73, 0x00, 0x00, 0x00, // ASM: ecall
            0x67, 0x80, 0x00, 0x00, // ASM: ret
        ],
    );
    assert!(
        out.contains("left unnamed and out of the capabilities (not counted)"),
        "{out}"
    );
}

/// Another system's `svc #0` stays its assembly: `fork`, `getpid` and an
/// exit by Linux's numbers are other calls there, so none returns zero, is
/// named or ends the function, and `x0` no longer holds the argument.
#[test]
fn another_systems_arm_calls_stay_unmodeled() {
    let text = |arch, mode, words: [u32; 3]| {
        let code: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
        let mut p = raw_elf(arch, &code);
        p.modes = Modes::from_marks(vec![(0x1000, mode)]);
        p.headers.system = ElfSystem::Other("FreeBSD (OSABI 9)".to_owned());
        let a = Analysis::compute(&p);
        assert!(sites(&p, &a).is_empty());
        decompile_raw(&p, &a, &Overlay::default(), 0x1000).unwrap_or_default()
    };
    for number in [
        0xd280_0728, // ASM: mov x8, #57
        0xd280_0288, // ASM: mov x8, #20
        0xd280_0ba8, // ASM: mov x8, #93
    ] {
        let out = text(
            Arch::Arm64,
            Mode::Arm,
            [
                number,
                0xd400_0001, // ASM: svc #0
                0xd65f_03c0, // ASM: ret
            ],
        );
        let (_, after) = out.split_once("/* asm: svc").unwrap_or_default();
        assert!(after.contains("return"), "{out}");
        assert!(!out.contains("return 0;"), "{out}");
        assert!(!after.contains("a1"), "{out}");
        assert!(!out.contains("fork") && !out.contains("getpid"), "{out}");
    }
    let out = text(
        Arch::Arm,
        Mode::Arm,
        [
            0xe3a0_7014, // ASM: mov r7, #20
            0xef00_0000, // ASM: svc #0
            0xe12f_ff1e, // ASM: bx lr
        ],
    );
    assert!(out.contains("/* asm: svc"), "{out}");
    assert!(!out.contains("getpid"), "{out}");
}

/// The registers Linux takes the arguments of `int 0x80` in are none of
/// another system's: a BSD's are on the stack, so its call shows the number
/// alone.
#[test]
fn another_systems_int80_shows_its_number_alone() {
    let text = |system| {
        let mut p = raw_elf(
            Arch::X86,
            &[
                0xbb, 0x05, 0x00, 0x00, 0x00, // ASM: mov ebx,5
                0xb8, 0x11, 0x00, 0x00, 0x00, // ASM: mov eax,17
                0xcd, 0x80, // ASM: int 0x80
                0xc3, // ASM: ret
            ],
        );
        p.headers.system = system;
        let a = Analysis::compute(&p);
        decompile(&p, &a, &Overlay::default(), 0x1000).expect("decompiles")
    };
    let linux = text(ElfSystem::Linux);
    assert!(linux.contains("syscall(17, 5"), "{linux}");
    let other = text(ElfSystem::Other("OpenBSD (ABI note)".to_owned()));
    assert!(other.contains("syscall(17)"), "{other}");
}

/// A block goes on after `int 0x80`, so what it reads there is stored before
/// the call where the stack pointer is unknown, though nothing after the
/// block reads the slot.
#[test]
fn a_slot_read_after_int80_in_its_block_is_stored() {
    let p = raw_elf(
        Arch::X86,
        &[
            0x55, // ASM: push ebp
            0x89, 0xe5, // ASM: mov ebp,esp
            0x83, 0xec, 0x10, // ASM: sub esp,0x10
            0xc7, 0x45, 0xf8, 0x05, 0x00, 0x00, 0x00, // ASM: mov dword [ebp-8],5
            0x8b, 0x45, 0x08, // ASM: mov eax,[ebp+8]
            0x85, 0xc0, // ASM: test eax,eax
            0x74, 0x02, // ASM: je 0x1016
            0x6a, 0x01, // ASM: push 1
            0xb8, 0x14, 0x00, 0x00, 0x00, // ASM: mov eax,20
            0xcd, 0x80, // ASM: int 0x80
            0x8b, 0x45, 0xf8, // ASM: mov eax,[ebp-8]
            0xc9, // ASM: leave
            0xc3, // ASM: ret
        ],
    );
    let a = Analysis::compute(&p);
    let out = decompile(&p, &a, &Overlay::default(), 0x1000).expect("decompiles");
    let store = out.find("local_8 = 5;");
    let read = out.find("return local_8;");
    assert!(store.is_some() && store < read, "{out}");
}

/// A static ELF with no imports reports network and process capability
/// from its `socket`, `connect` and `execve` syscalls.
///
/// Read from its imports alone it reported no capability at all.
#[test]
fn static_syscalls_report_network_capability() {
    let p = static_x64();
    let a = Analysis::compute(&p);
    let map = capability_map_tsv(&p, Some(&a));
    assert!(
        map.starts_with(
            "# 2 of 16 capabilities present across 0 imports and 4 syscall sites (1 whose number its block does not set)\n"
        ),
        "{map}"
    );
    assert!(
        map.contains("networking                connect (syscall), socket (syscall)\n"),
        "{map}"
    );
    assert!(
        map.contains("process control           execve (syscall)\n"),
        "{map}"
    );
    assert!(
        capability_map_tsv(&p, None).starts_with("# 0 of 16 capabilities"),
        "the imports alone say nothing"
    );
}

/// A prefix before the entry does not hide it: the site is where the
/// instruction starts, a byte before the two that encode the entry.
#[test]
fn a_prefixed_syscall_is_a_site() {
    let p = raw_elf(
        Arch::X86_64,
        &[
            0xb8, 0x29, 0x00, 0x00, 0x00, // ASM: mov eax,41
            0x48, 0x0f, 0x05, // ASM: rex.w syscall
            0xc3, // ASM: ret
        ],
    );
    let a = Analysis::compute(&p);
    assert_eq!(
        sites(&p, &a),
        vec![(0x1005, Gate::Syscall, Some(41), Some("socket"))]
    );
}

/// `int 0x80` reads its number from `eax` by the i386 table, and arm64's
/// `svc #0` from `x8` by the generic one.
#[test]
fn int_0x80_and_svc_are_tagged_by_their_tables() {
    let i386 = raw_elf(
        Arch::X86,
        &[
            0xb8, 0x67, 0x01, 0x00, 0x00, // ASM: mov eax,359
            0xcd, 0x80, // ASM: int 0x80
            0xb8, 0x66, 0x00, 0x00, 0x00, // ASM: mov eax,102
            0xcd, 0x80, // ASM: int 0x80
            0xc3, // ASM: ret
        ],
    );
    let a = Analysis::compute(&i386);
    assert_eq!(
        sites(&i386, &a),
        vec![
            (0x1005, Gate::Int80, Some(359), Some("socket")),
            (0x100c, Gate::Int80, Some(102), Some("socketcall")),
        ]
    );
    let arm64 = raw_elf(
        Arch::Arm64,
        &[
            0xc8, 0x18, 0x80, 0x52, // ASM: mov w8,#198
            0x01, 0x00, 0x00, 0xd4, // ASM: svc #0
            0x68, 0x19, 0x80, 0x52, // ASM: mov w8,#203
            0x01, 0x00, 0x00, 0xd4, // ASM: svc #0
            0xc0, 0x03, 0x5f, 0xd6, // ASM: ret
        ],
    );
    let a = Analysis::compute(&arm64);
    assert_eq!(
        sites(&arm64, &a),
        vec![
            (0x1004, Gate::Svc, Some(198), Some("socket")),
            (0x100c, Gate::Svc, Some(203), Some("connect")),
        ]
    );
}

/// A Linux `syscall` decompiles as the call its number names, with the
/// arguments the C library's function of that name takes, from the
/// registers the kernel reads them from.
///
/// The kernel leaves the argument registers alone, so `connect` and
/// `execve` still read the `1` and `0` set for `socket`, and both read the
/// descriptor `socket` returned. A number copied from `edi` is named by no
/// table and stays the C library's `syscall(nr, ...)`. All three read it
/// from `edi`, one variable with the first one's parameter name: POSIX's
/// (`sockfd`), not the Windows C runtime's (`s`), as the image is an ELF.
#[test]
fn syscalls_decompile_as_the_calls_they_name() {
    let p = static_x64();
    let a = Analysis::compute(&p);
    let out = decompile(&p, &a, &Overlay::default(), 0x1000).expect("the entry decompiles");
    assert!(
        out.contains("var1 = socket(AF_INET, SOCK_STREAM, IPPROTO_IP);\nsockfd = var1;"),
        "{out}"
    );
    assert!(out.contains("connect(sockfd, 1, 0);"), "{out}");
    assert!(out.contains("execve(sockfd, 1, NULL);"), "{out}");
    assert!(out.contains("return syscall(sockfd);"), "{out}");
    assert!(!out.contains("undeclared"), "{out}");
    let header = checked_header(&p, &a, &Overlay::default(), 0x1000).unwrap_or_default();
    assert!(header.contains("checked vs binary"), "{header}");
    assert!(!header.contains("differ"), "{header}");
}

/// An arm64 `svc #0` whose `x8` names a call decompiles as that call, its
/// arguments from `x0` up and its result in `x0`; an exit keeps the run's
/// end.
#[test]
fn arm64_syscalls_decompile_as_the_calls_they_name() {
    let p = raw_elf(
        Arch::Arm64,
        &[
            0x08, 0x08, 0x80, 0x52, // ASM: mov w8,#64
            0x01, 0x00, 0x00, 0xd4, // ASM: svc #0
            0x88, 0x15, 0x80, 0x52, // ASM: mov w8,#172
            0x01, 0x00, 0x00, 0xd4, // ASM: svc #0
            0xc0, 0x03, 0x5f, 0xd6, // ASM: ret
        ],
    );
    let a = Analysis::compute(&p);
    let out = decompile(&p, &a, &Overlay::default(), 0x1000).expect("the entry decompiles");
    assert!(out.contains("write(a1, a2, a3);"), "{out}");
    assert!(out.contains("return getpid();"), "{out}");
    assert!(!out.contains("== 93"), "{out}");
    let header = checked_header(&p, &a, &Overlay::default(), 0x1000).unwrap_or_default();
    assert!(header.contains("checked vs binary"), "{header}");
    assert!(!header.contains("differ"), "{header}");
}

/// ARM32's `svc #0` is tagged from `r7` by the table of the embedded ABI, in
/// either instruction set, and decompiles as the call it names. A number a
/// condition may not set is unresolved.
#[test]
fn arm32_syscalls_are_named_by_the_number_in_r7() {
    let (arm, a) = arm32(
        Mode::Arm,
        &[
            0x04, 0x70, 0xa0, 0xe3, // ASM: mov r7, #4
            0x00, 0x00, 0x00, 0xef, // ASM: svc #0
            0x14, 0x70, 0xa0, 0xe3, // ASM: mov r7, #20
            0x00, 0x00, 0x00, 0xef, // ASM: svc #0
            0x1e, 0xff, 0x2f, 0xe1, // ASM: bx lr
        ],
    );
    assert_eq!(
        sites(&arm, &a),
        vec![
            (0x1004, Gate::Eabi, Some(4), Some("write")),
            (0x100c, Gate::Eabi, Some(20), Some("getpid")),
        ]
    );
    let out = decompile(&arm, &a, &Overlay::default(), 0x1000).expect("the entry decompiles");
    assert!(out.contains("write(a1, a2, a3);"), "{out}");
    assert!(out.contains("return getpid();"), "{out}");
    let (thumb, a) = arm32(
        Mode::Thumb,
        &[
            0x04, 0x27, // ASM: movs r7, #4
            0x00, 0xdf, // ASM: svc #0
            0x00, 0x28, // ASM: cmp r0, #0
            0x08, 0xbf, // ASM: it eq
            0x14, 0x27, // ASM: moveq r7, #20
            0x00, 0xdf, // ASM: svc #0
            0x70, 0x47, // ASM: bx lr
        ],
    );
    assert_eq!(
        sites(&thumb, &a),
        vec![
            (0x1002, Gate::Eabi, Some(4), Some("write")),
            (0x100a, Gate::Eabi, None, None),
        ]
    );
}

/// An A32 `svc` under a condition is a site by itself, with no other call
/// in its block.
#[test]
fn a_conditional_arm32_call_is_a_site() {
    let (p, a) = arm32(
        Mode::Arm,
        &[
            0x06, 0x70, 0xa0, 0xe3, // ASM: mov r7, #6
            0x00, 0x00, 0x50, 0xe3, // ASM: cmp r0, #0
            0x00, 0x00, 0x00, 0x1f, // ASM: svcne #0
            0x1e, 0xff, 0x2f, 0xe1, // ASM: bx lr
        ],
    );
    assert_eq!(
        sites(&p, &a),
        vec![(0x1008, Gate::Eabi, Some(6), Some("close"))]
    );
}

/// Loads ARM32 code of one instruction set as an ELF, with its analysis.
///
/// # Arguments
///
/// * `mode` - The instruction set.
/// * `code` - The code, entered at its first byte.
fn arm32(mode: Mode, code: &[u8]) -> (Program, Analysis) {
    let mut p = raw_elf(Arch::Arm, code);
    p.modes = Modes::from_marks(vec![(0x1000, mode)]);
    let a = Analysis::compute(&p);
    (p, a)
}

/// Decompiles ARM32 code without the cleanup of its statements.
///
/// # Arguments
///
/// * `mode` - The instruction set.
/// * `code` - The code.
///
/// # Returns
///
/// The text, empty when the code does not decompile.
fn arm32_text(mode: Mode, code: &[u8]) -> String {
    let (p, a) = arm32(mode, code);
    decompile_raw(&p, &a, &Overlay::default(), 0x1000).unwrap_or_default()
}

/// A number loaded from a literal names the call as a moved one does: a
/// compiler has no other way to one above 255 before `ARMv6T2`.
#[test]
fn an_arm32_number_in_a_literal_names_the_call() {
    let (p, a) = arm32(
        Mode::Arm,
        &[
            0x04, 0x70, 0x9f, 0xe5, // ASM: ldr r7, =281
            0x00, 0x00, 0x00, 0xef, // ASM: svc #0
            0x1e, 0xff, 0x2f, 0xe1, // ASM: bx lr
            0x19, 0x01, 0x00, 0x00, // ASM: .word 281
        ],
    );
    assert_eq!(
        sites(&p, &a),
        vec![(0x1004, Gate::Eabi, Some(281), Some("socket"))]
    );
}

/// An `svc` nothing names keeps the arguments set for it in the text, and
/// what it returns is not the value `r0` held.
#[test]
fn an_unnamed_arm32_call_shows_its_arguments_and_replaces_r0() {
    let arm = [
        0x00, 0x00, 0xa0, 0xe3, // ASM: mov r0, #0
        0x2d, 0x70, 0xa0, 0xe3, // ASM: mov r7, #45
        0x00, 0x00, 0x00, 0xef, // ASM: svc #0
        0x1e, 0xff, 0x2f, 0xe1, // ASM: bx lr
    ];
    let thumb = [
        0x00, 0x20, // ASM: movs r0, #0
        0x2d, 0x27, // ASM: movs r7, #45
        0x00, 0xdf, // ASM: svc #0
        0x70, 0x47, // ASM: bx lr
    ];
    for (mode, code) in [(Mode::Arm, arm.as_slice()), (Mode::Thumb, &thumb)] {
        let text = arm32_text(mode, code);
        let (before, after) = text.split_once("/* asm: svc").unwrap_or_default();
        assert!(before.contains("r0 = 0;"), "{text}");
        assert!(after.contains("return r0;"), "{text}");
    }
}

/// The kernel leaves `r1` to `r3` alone, so one of them set before a call
/// still holds its value after it.
#[test]
fn an_arm32_call_keeps_the_registers_beside_r0() {
    let text = arm32_text(
        Mode::Arm,
        &[
            0x05, 0x10, 0xa0, 0xe3, // ASM: mov r1, #5
            0x14, 0x70, 0xa0, 0xe3, // ASM: mov r7, #20
            0x00, 0x00, 0x00, 0xef, // ASM: svc #0
            0x01, 0x00, 0xa0, 0xe1, // ASM: mov r0, r1
            0x1e, 0xff, 0x2f, 0xe1, // ASM: bx lr
        ],
    );
    assert!(text.contains("getpid();"), "{text}");
    assert!(text.contains("return 5;"), "{text}");
}

/// A call that finds a frame pointer in `r7` leaves it one: the store
/// through it reaches the slot the load reads, so the function returns its
/// third argument, not its second.
#[test]
fn a_frame_pointer_in_r7_survives_a_system_call() {
    let text = arm32_text(
        Mode::Thumb,
        &[
            0x82, 0xb0, // ASM: sub sp, #8
            0x6f, 0x46, // ASM: mov r7, sp
            0x00, 0xdf, // ASM: svc #0
            0x01, 0x91, // ASM: str r1, [sp, #4]
            0x7a, 0x60, // ASM: str r2, [r7, #4]
            0x01, 0x98, // ASM: ldr r0, [sp, #4]
            0x02, 0xb0, // ASM: add sp, #8
            0x70, 0x47, // ASM: bx lr
        ],
    );
    assert!(
        text.contains("return r2;") || text.contains("return a3;"),
        "{text}"
    );
}

/// What a call leaves in `r0` is the caller's to use or to drop, as after
/// any call.
///
/// `sync` stays without a result where its caller drops it. A second call
/// takes it as its argument when its number names one that has an argument,
/// made in place or in a function of its own.
#[test]
fn an_arm32_call_is_a_result_only_where_a_caller_uses_it() {
    for (after, returns) in [
        ([0xe3a0_1000_u32, 0xe3a0_1000], Some(false)), // ASM: mov r1, #0; mov r1, #0
        ([0xeb00_0005, 0xe3a0_1000], Some(true)),      // ASM: bl close; mov r1, #0
        ([0xe3a0_7006, 0xef00_0000], Some(true)),      // ASM: mov r7, #6; svc #0
        ([0xe3a0_7014, 0xef00_0000], Some(false)),     // ASM: mov r7, #20; svc #0
        ([0xe1a0_7004, 0xef00_0000], None),            // ASM: mov r7, r4; svc #0
    ] {
        let words = [
            0xe92d_4010, // ASM: push {r4, lr}
            0xeb00_0003, // ASM: bl sync
            after[0],
            after[1],
            0xe3a0_0000, // ASM: mov r0, #0
            0xe8bd_8010, // ASM: pop {r4, pc}
            0xe3a0_7024, // ASM: sync: mov r7, #36
            0xef00_0000, // ASM: svc #0
            0xe12f_ff1e, // ASM: bx lr
            0xe3a0_7006, // ASM: close: mov r7, #6
            0xef00_0000, // ASM: svc #0
            0xe12f_ff1e, // ASM: bx lr
        ];
        let code: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
        let (_, a) = arm32(Mode::Arm, &code);
        let sync = a.function(0x1018).expect("the callee is found");
        assert_eq!(sync.entry, 0x1018);
        assert_eq!(sync.returns_value, returns, "{after:x?}");
    }
}

/// A Windows `syscall` keeps its number and reads `r10`, `rdx`, `r8`, `r9`.
///
/// The service tables are per build, so no name replaces the number. In
/// the stub of a native API it takes as many arguments as the API does,
/// the stub's own parameters.
#[test]
fn a_native_api_stub_passes_its_parameters_to_syscall() {
    use borer_engine::program::{Symbol, SymbolKind};
    let code = [
        0x4c, 0x8b, 0xd1, // ASM: mov r10,rcx
        0xb8, 0x18, 0x00, 0x00, 0x00, // ASM: mov eax,0x18
        0x0f, 0x05, // ASM: syscall
        0xc3, // ASM: ret
    ];
    let mut bytes = vec![0u8; 0x1000];
    bytes[..code.len()].copy_from_slice(&code);
    let mut p = Program::raw(
        bytes,
        Arch::X86_64,
        0x400_000,
        Some(0x401_000),
        vec![Section::mapped(".text", 0x401_000, 0, 0x1000, false, true)],
    );
    p.format = BinaryFormat::Pe;
    p.symbols = vec![Symbol {
        name: "NtAllocateVirtualMemory".to_owned(),
        addr: 0x401_000,
        kind: SymbolKind::Export,
    }];
    let a = Analysis::compute(&p);
    let out = decompile(&p, &a, &Overlay::default(), 0x401_000).expect("the stub decompiles");
    assert!(out.contains("return syscall(24, a1, a2, a3, a4);"), "{out}");
}
