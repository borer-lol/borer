//! The kernel an ARM image without an operating system calls: its own.

use std::path::PathBuf;

use borer_engine::analysis::render::triage_tsv;
use borer_engine::analysis::syscalls::syscall_sites;
use borer_engine::analysis::{Analysis, Overlay};
use borer_engine::headers::ElfSystem;
use borer_engine::program::Program;

use super::cortex_m;

/// The `svc` that starts the first task of an image that opens with a
/// vector table is its own kernel's, so it is no Linux call, and the triage
/// says one is left out.
#[test]
fn a_cortex_m_image_makes_no_linux_call() {
    let mut image = cortex_m();
    let task = [0x80, 0xb5, 0x00, 0x20]; // ASM: push {r7, lr}; movs r0, #0
    let at = image
        .windows(task.len())
        .position(|w| w == task)
        .expect("the function is there");
    image[at + 2..at + 4].copy_from_slice(&[0x00, 0xdf]); // ASM: svc #0
    let p = Program::from_bytes(PathBuf::from("m.elf"), image).expect("parses");
    assert_eq!(p.headers.system, ElfSystem::BareMetal);
    let a = Analysis::compute(&p);
    assert!(syscall_sites(&p, &a).is_empty());
    let out = triage_tsv(&p, &a, &Overlay::default());
    assert!(
        out.contains(
            "opens with an ARM vector table: system calls are left unnamed and out of the capabilities (1 found as svc #0, other forms not counted)"
        ),
        "{out}"
    );
}
