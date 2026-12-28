//! Many jumps that dispatch through one jump table keep discovery within
//! bounds.
//!
//! Each jump keeps all the cases of its table, so a switch of a few
//! instructions brings thousands of them, and nothing in the file bounded how
//! many switches name one table.

use std::path::PathBuf;

use borer_engine::analysis::Analysis;
use borer_engine::program::{Arch, Program, Section, Symbol, SymbolKind};

use super::a32::thumb_image;
use super::{measured, serial};

/// Where the code maps.
const CODE: u32 = 0x1000;

/// Where the shared table maps.
const TABLE: u32 = 0x10_0000;

/// Builds an image of code whose last instruction is every case of the table
/// beside it.
///
/// # Arguments
///
/// * `arch` - The instruction set.
/// * `code` - The code, whose last four bytes are a return.
/// * `table` - Makes the table from the address of that return.
fn image(arch: Arch, mut bytes: Vec<u8>, table: impl Fn(u32) -> Vec<u8>) -> Program {
    let len = u32::try_from(bytes.len()).expect("fits");
    let cases = table(CODE + len - 4);
    let size = u64::try_from(cases.len()).expect("fits");
    bytes.extend(cases);
    let sections = vec![
        Section::mapped(".text", CODE.into(), 0, len.into(), false, true),
        Section::mapped(".rodata", TABLE.into(), len.into(), size, false, false),
    ];
    Program::raw(bytes, arch, 0, Some(CODE.into()), sections)
}

/// Returns instruction words as the file holds them.
///
/// # Arguments
///
/// * `code` - The words.
fn bytes_of(code: &[u32]) -> Vec<u8> {
    code.iter().flat_map(|w| w.to_le_bytes()).collect()
}

/// Checks that discovery keeps the entry and a whole table, tells that it was
/// cut, and stays under a heap bar.
///
/// # Arguments
///
/// * `p` - The image.
/// * `cases` - The cases of each table.
/// * `bar` - The most heap, in bytes.
///
/// # Panics
///
/// When one of them does not hold.
fn bounded(p: &Program, cases: usize, bar: usize) {
    let (a, heap) = measured(|| Analysis::compute(p));
    let entry = p.entry.expect("an entry");
    assert!(a.incomplete, "the cut is told");
    assert!(a.function(entry).is_some(), "the entry is kept");
    let whole = a.jump_tables.values().any(|t| t.len() == cases);
    assert!(whole, "a table of {cases} cases is read");
    assert!(heap < bar, "{heap} bytes");
}

/// Hundreds of arm64 exports that branch into a thousand switches on one
/// table of 4,096 cases.
///
/// Every walk held four million cases, and a batch of walks 17 gigabytes
/// before the first was kept.
#[test]
fn arm64_exports_into_switches_on_one_table_stay_bounded() {
    const EXPORTS: u32 = 256;
    const SWITCHES: u32 = 1_023;
    let _held = serial();
    let mut code: Vec<u32> = (0..EXPORTS).map(|k| 0x1400_0000 | (EXPORTS - k)).collect(); // ASM: b run
    for k in 0..SWITCHES {
        let off = TABLE - (CODE + 4 * (EXPORTS + 5 * k + 2));
        code.extend([
            0xf13f_fc1f,                                         // ASM: cmp x0, #4095
            0x5400_0088,                                         // ASM: b.hi next
            0x1000_0001 | ((off & 3) << 29) | ((off >> 2) << 5), // ASM: adr x1, table
            0xf860_7822,                                         // ASM: ldr x2, [x1, x0, lsl #3]
            0xd61f_0040,                                         // ASM: br x2
        ]);
    }
    code.push(0xd65f_03c0); // ASM: ret
    let mut p = image(Arch::Arm64, bytes_of(&code), |ret| {
        u64::from(ret).to_le_bytes().repeat(4_096)
    });
    p.symbols = (0..EXPORTS)
        .map(|k| Symbol {
            name: format!("leaf_{k}"),
            addr: u64::from(CODE + 4 * k),
            kind: SymbolKind::Export,
        })
        .collect();
    bounded(&p, 4_096, 200_000_000);
}

/// Thousands of 32-bit x86 switches on one table of 4,096 cases.
#[test]
fn x86_switches_on_one_table_stay_bounded() {
    const SWITCHES: usize = 15_000;
    let _held = serial();
    let mut unit = vec![
        0x3d, 0xff, 0x0f, 0x00, 0x00, // ASM: cmp eax, 4095
        0x77, 0x07, // ASM: ja next
        0xff, 0x24, 0x85, // ASM: jmp [eax*4+table]
    ];
    unit.extend(TABLE.to_le_bytes());
    let mut code = unit.repeat(SWITCHES);
    code.extend([0xc3; 4]); // ASM: ret
    let p = image(Arch::X86, code, |ret| ret.to_le_bytes().repeat(4_096));
    let (a, heap) = measured(|| Analysis::compute(&p));
    assert!(a.incomplete, "the cut is told");
    assert!(heap < 200_000_000, "{heap} bytes");
}

/// Thousands of RISC-V switches on one table of 2,048 cases.
#[test]
fn riscv_switches_on_one_table_stay_bounded() {
    const SWITCHES: u32 = 5_500;
    let _held = serial();
    let mut code: Vec<u32> = Vec::new();
    for k in 0..SWITCHES {
        let off = TABLE - (CODE + 4 * (9 * k + 2));
        code.extend([
            0x7ff0_0793,                                // ASM: li a5, 2047
            0x02a7_e063,                                // ASM: bltu a5, a0, next
            (off.wrapping_add(0x800) & !0xfff) | 0x717, // ASM: auipc a4, table
            ((off & 0xfff) << 20) | 0x0007_0713,        // ASM: addi a4, a4, table
            0x0025_1693,                                // ASM: slli a3, a0, 2
            0x00e6_86b3,                                // ASM: add a3, a3, a4
            0x0006_a683,                                // ASM: lw a3, 0(a3)
            0x00e6_86b3,                                // ASM: add a3, a3, a4
            0x0006_8067,                                // ASM: jr a3
        ]);
    }
    code.push(0x0000_8067); // ASM: ret
    let p = image(Arch::RiscV64, bytes_of(&code), |ret| {
        ret.wrapping_sub(TABLE).to_le_bytes().repeat(2_048)
    });
    bounded(&p, 2_048, 100_000_000);
}

/// Hundreds of Thumb switches on one table of 1,021 cases.
///
/// The table's one offset takes each switch to a return of its own.
#[test]
fn thumb_switches_on_one_table_stay_bounded() {
    const SWITCHES: usize = 285;
    const SIZE: usize = 14;
    const CASES: usize = 1_021;
    let _held = serial();
    let table = SWITCHES * SIZE + 2;
    let half = |v: usize| u16::try_from(v).expect("a half");
    let mut halves = Vec::new();
    for k in 0..SWITCHES {
        let off = table - ((k * SIZE + 10) & !3);
        halves.extend([
            0xf5b0,
            0x7f7f, // ASM: cmp.w r0, #1020
            0xd803, // ASM: bhi next
            0xf20f | half((off >> 11) << 10),
            0x0100 | half(((off >> 8) & 7) << 12) | half(off & 0xff), // ASM: adr.w r1, table
            0xe8d1,
            0xf010, // ASM: tbh [r1, r0, lsl #1]
        ]);
    }
    halves.push(0x4770); // ASM: bx lr
    halves.extend(vec![half(table / 2 + CASES); CASES]);
    halves.extend([0x4770; 2_048]); // ASM: bx lr
    let code: Vec<u8> = halves.into_iter().flat_map(u16::to_le_bytes).collect();
    let p = Program::from_bytes(PathBuf::from("switches.elf"), thumb_image(&code, 0));
    bounded(&p.expect("parses"), CASES, 100_000_000);
}
