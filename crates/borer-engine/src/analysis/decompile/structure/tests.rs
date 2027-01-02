//! Tests for control-flow structuring.

use super::{body_len, return_len};
use crate::isa::x86::{Decoder, DecoderOptions, Instruction};

/// Folding one arm before emission leaves the same graph, effects and
/// text whether or not a caller keeps the lift for replay.
#[test]
fn a_folded_branch_keeps_its_live_path_with_or_without_a_witness() {
    use super::super::{Kept, decompile_with};
    let p = crate::program::Program::raw_x64(&[
        0x85, 0xd2, // ASM: test edx, edx
        0x74, 0x02, // ASM: je 0x1006
        0xff, 0xc2, // ASM: inc edx
        0x89, 0xd0, // ASM: mov eax, edx
        0xc3, // ASM: ret
    ]);
    let a = crate::analysis::Analysis::compute(&p);
    let o = crate::analysis::Overlay::default();
    let run = |kept| decompile_with(&p, &a, &o, 0x1000, true, &[(1, 0)], kept).unwrap();
    let plain = run(Kept::NOTHING);
    let checked = run(Kept::WITNESS);
    assert_eq!(plain.cut, 1);
    assert_eq!(plain.live.succs, [vec![2], vec![], vec![]]);
    assert_eq!(plain.live, checked.live);
    assert_eq!(plain.text, checked.text);
    assert!(plain.take_witness().is_none());
    assert_eq!(checked.take_witness().unwrap().emitted, [true, false, true]);
    for (b, block) in a.function(0x1000).unwrap().blocks.iter().enumerate() {
        assert_eq!(
            plain.effects.block(b, block.start).unwrap(),
            checked.effects.block(b, block.start).unwrap()
        );
    }
}

/// Decodes 64-bit code at address 0.
///
/// # Arguments
///
/// * `bytes` - The code.
fn code(bytes: &[u8]) -> Vec<Instruction> {
    Decoder::with_ip(64, bytes, 0, DecoderOptions::NONE)
        .into_iter()
        .collect()
}

/// A returning block's clearing of unused registers renders as nothing.
///
/// [`return_len`] counts it out, though [`body_len`] counts it; the same
/// clearing in a block that goes on counts, and so do the result
/// registers' and an `xor` of two registers.
#[test]
fn only_a_return_drops_the_registers_it_clears() {
    let clears: &[u8] = &[
        0x31, 0xc9, // ASM: xor ecx,ecx
        0x45, 0x31, 0xc0, // ASM: xor r8d,r8d
        0x66, 0x0f, 0xef, 0xc9, // ASM: pxor xmm1,xmm1
        0xc5, 0xf1, 0xef, 0xc9, // ASM: vpxor xmm1,xmm1,xmm1
        0x0f, 0x57, 0xd2, // ASM: xorps xmm2,xmm2
        0xd9, 0xee, // ASM: fldz
        0xdd, 0xd8, // ASM: fstp st(0)
    ];
    let ret: &[u8] = &[0xc3]; // ASM: ret
    let jmp: &[u8] = &[0xeb, 0x00]; // ASM: jmp $+2
    assert_eq!(return_len(&code(&[clears, ret].concat())), 0);
    assert_eq!(body_len(&code(&[clears, ret].concat())), 7);
    assert_eq!(return_len(&code(&[clears, jmp].concat())), 8);
    let kept: &[u8] = &[
        0x31, 0xc0, // ASM: xor eax,eax
        0x31, 0xd2, // ASM: xor edx,edx
        0x66, 0x0f, 0xef, 0xc0, // ASM: pxor xmm0,xmm0
        0x31, 0xd1, // ASM: xor ecx,edx
        0xc3, // ASM: ret
    ];
    assert_eq!(return_len(&code(kept)), 4);
}

/// A slot past a PE section's `VirtualSize` reads as the writable
/// section the loader puts there, so a jump through it does not fold.
///
/// `.rdata` maps 0x10 bytes at 0x402000 but its 0x1200 raw bytes reach
/// over `.data` at 0x403000; the slot 0x403008 may change at run time.
#[test]
fn a_slot_past_a_pe_sections_virtual_size_does_not_fold() {
    use crate::analysis::decompile::expr::{Expr, Ty};
    use crate::program::{Arch, FileOff, Program, Section, Va};
    let section = |name: &str, va: u64, vsize: u64, off: u64, size: u64| Section {
        name: name.to_owned(),
        va: Va(va),
        vsize,
        file_off: FileOff(off),
        file_size: size,
        lost: 0,
        thread_local: false,
        readable: true,
        writable: name == ".data",
        executable: false,
    };
    let mut bytes = vec![0u8; 0x2300];
    for at in [0x2008, 0x2208] {
        bytes[at..at + 8].copy_from_slice(&0x40_1010u64.to_le_bytes());
    }
    let p = Program::raw(
        bytes,
        Arch::X86_64,
        0x40_0000,
        Some(0x40_1000),
        vec![
            Section::mapped(".text", 0x40_1000, 0, 0x1000, false, true),
            section(".rdata", 0x40_2000, 0x10, 0x1000, 0x1200),
            section(".data", 0x40_3000, 0x100, 0x2200, 0x100),
        ],
    );
    let slot = |va| Expr::Deref(Box::new(Expr::Const(va)), Ty::U64);
    assert_eq!(super::fold_static(&p, &slot(0x40_3008), 4), None);
    assert_eq!(super::fold_static(&p, &slot(0x40_2000), 4), Some(0));
}
