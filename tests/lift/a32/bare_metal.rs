//! The kernel an ARM image without an operating system calls: its own.

use std::path::PathBuf;

use borer_engine::analysis::render::triage_tsv;
use borer_engine::analysis::syscalls::syscall_sites;
use borer_engine::analysis::{Analysis, Overlay};
use borer_engine::headers::ElfSystem;
use borer_engine::isa::a32::Mode;
use borer_engine::program::Program;

use super::{ELF_TEXT, cortex_m, elf32, put};

/// The `svc` that starts the first task of an image that opens with a
/// vector table is its own kernel's, so it is no Linux call.
///
/// The triage says it is left out: counted as `svc #0`, and not as another
/// number.
#[test]
fn a_cortex_m_image_makes_no_linux_call() {
    for (call, counted) in [
        ([0x00, 0xdf], 1), // ASM: svc #0
        ([0x01, 0xdf], 0), // ASM: svc #1
    ] {
        let mut image = cortex_m();
        let task = [0x80, 0xb5, 0x00, 0x20]; // ASM: push {r7, lr}; movs r0, #0
        let at = image
            .windows(task.len())
            .position(|w| w == task)
            .expect("the function is there");
        image[at + 2..at + 4].copy_from_slice(&call);
        let p = Program::from_bytes(PathBuf::from("m.elf"), image).expect("parses");
        assert_eq!(p.headers.system, ElfSystem::BareMetal);
        let a = Analysis::compute(&p);
        assert!(syscall_sites(&p, &a).is_empty());
        let out = triage_tsv(&p, &a, &Overlay::default());
        assert!(
            out.contains(&format!(
                "opens with an ARM vector table: system calls are left unnamed and out of the capabilities ({counted} found as svc #0, other forms not counted)"
            )),
            "{out}"
        );
    }
}

/// The eighth word of a vector table may be the checksum an NXP boot ROM
/// asks for, which brings the first eight to zero; another value that is no
/// handler is no table.
#[test]
fn a_vector_table_may_hold_a_checksum() {
    /// Where the image's `.text` is in the file.
    const TABLE: usize = 0x80;
    let system = |eighth: u64| {
        let mut image = cortex_m();
        put(&mut image, TABLE + 4 * 7, eighth, 4);
        let p = Program::from_bytes(PathBuf::from("lpc.elf"), image).expect("parses");
        (p.headers.system.clone(), p.modes.at(ELF_TEXT + 0x40))
    };
    assert_eq!(system(0xdffd_ee64), (ElfSystem::BareMetal, Mode::Thumb));
    assert_eq!(system(0xdffd_ee68), (ElfSystem::Unstated, Mode::Arm));
}

/// An A32 image that opens with its processor's exception vectors makes no
/// Linux call: its `swi 0` is its own kernel's. Its code stays A32.
#[test]
fn an_a32_image_with_exception_vectors_makes_no_linux_call() {
    let sites = |vectors: [u32; 8]| {
        let mut words = vectors.to_vec();
        words.extend([0x1_00c0; 8]);
        words.extend([
            0xe3a0_7001, // ASM: mov r7, #1
            0xef00_0000, // ASM: svc #0
            0xe12f_ff1e, // ASM: bx lr
        ]);
        let text: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
        let entry = ELF_TEXT + 0x40;
        let p = Program::from_bytes(PathBuf::from("arm7.elf"), elf32(&text, &[], entry))
            .expect("parses");
        assert_eq!(p.modes.at(entry), Mode::Arm);
        let found = syscall_sites(&p, &Analysis::compute(&p)).len();
        (p.headers.system, found)
    };
    let vectors = [
        0xe59f_f018, // ASM: ldr pc, [pc, #0x18]
        0xe59f_f018, // ASM: ldr pc, [pc, #0x18]
        0xe59f_f018, // ASM: ldr pc, [pc, #0x18]
        0xeaff_fffe, // ASM: b .
        0xe59f_f018, // ASM: ldr pc, [pc, #0x18]
        0xb920_5f80,
        0xe51f_fff0, // ASM: ldr pc, [pc, #-0xff0]
        0xe59f_f018, // ASM: ldr pc, [pc, #0x18]
    ];
    assert_eq!(sites(vectors), (ElfSystem::BareMetal, 0));
    let mut other = vectors;
    other[2] = 0xe1a0_0000; // ASM: nop
    assert_eq!(sites(other), (ElfSystem::Unstated, 1));
}

/// The ABI byte of position-independent ARM code without a memory manager
/// is a format of Linux's, whatever the image opens with.
#[test]
fn an_fdpic_image_is_linux() {
    let mut image = cortex_m();
    image[7] = 65;
    let p = Program::from_bytes(PathBuf::from("fdpic.elf"), image).expect("parses");
    assert_eq!(p.headers.system, ElfSystem::Linux);
}
