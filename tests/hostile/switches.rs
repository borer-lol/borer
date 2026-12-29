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
use super::{assert_scales, measured, serial, timed};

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
fn image(arch: Arch, mut bytes: Vec<u8>, table: impl FnOnce(u32) -> Vec<u8>) -> Program {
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

/// Appends arm64 switches of 4,096 cases on the table to code, and a `ret`.
///
/// # Arguments
///
/// * `code` - The code before them.
/// * `switches` - How many, five instructions each.
fn arm64_switches(mut code: Vec<u32>, switches: u32) -> Vec<u8> {
    for _ in 0..switches {
        let at = CODE + 4 * u32::try_from(code.len()).expect("fits");
        let off = TABLE - (at + 8);
        code.extend([
            0xf13f_fc1f,                                         // ASM: cmp x0, #4095
            0x5400_0088,                                         // ASM: b.hi next
            0x1000_0001 | ((off & 3) << 29) | ((off >> 2) << 5), // ASM: adr x1, table
            0xf860_7822,                                         // ASM: ldr x2, [x1, x0, lsl #3]
            0xd61f_0040,                                         // ASM: br x2
        ]);
    }
    code.push(0xd65f_03c0); // ASM: ret
    bytes_of(&code)
}

/// Returns 32-bit x86 switches of 4,096 cases on the table, and a `ret`.
///
/// # Arguments
///
/// * `switches` - How many, three instructions each.
fn x86_switches(switches: usize) -> Vec<u8> {
    let mut unit = vec![
        0x3d, 0xff, 0x0f, 0x00, 0x00, // ASM: cmp eax, 4095
        0x77, 0x07, // ASM: ja next
        0xff, 0x24, 0x85, // ASM: jmp [eax*4+table]
    ];
    unit.extend(TABLE.to_le_bytes());
    let mut code = unit.repeat(switches);
    code.extend([0xc3; 4]); // ASM: ret
    code
}

/// Returns RISC-V switches of 2,048 cases on the table, and a `ret`.
///
/// # Arguments
///
/// * `switches` - How many, nine instructions each.
fn riscv_switches(switches: u32) -> Vec<u8> {
    let mut code: Vec<u32> = Vec::new();
    for k in 0..switches {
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
    bytes_of(&code)
}

/// The cases of each table [`thumb_switches`] dispatches through.
const THUMB_CASES: usize = 1_021;

/// Builds an image of Thumb switches on one table after them, and a `bx lr`.
///
/// # Arguments
///
/// * `switches` - How many, four instructions each.
/// * `offset` - Every entry of the table, made from its place in halfwords.
fn thumb_switches(switches: usize, offset: impl FnOnce(usize) -> usize) -> Program {
    const SIZE: usize = 14;
    let table = switches * SIZE + 2;
    let half = |v: usize| u16::try_from(v).expect("a half");
    let mut halves = Vec::new();
    for k in 0..switches {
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
    halves.extend(vec![half(offset(table / 2)); THUMB_CASES]);
    halves.extend([0x4770; 2_048]); // ASM: bx lr
    let code: Vec<u8> = halves.into_iter().flat_map(u16::to_le_bytes).collect();
    let image = thumb_image(&code, 0);
    Program::from_bytes(PathBuf::from("switches.elf"), image).expect("parses")
}

/// Hundreds of arm64 exports that branch into a thousand switches on one
/// table of 4,096 cases.
///
/// Every walk held four million cases, and a batch of walks 17 gigabytes
/// before the first was kept.
#[test]
fn arm64_exports_into_switches_on_one_table_stay_bounded() {
    const EXPORTS: u32 = 256;
    let _held = serial();
    let code: Vec<u32> = (0..EXPORTS).map(|k| 0x1400_0000 | (EXPORTS - k)).collect(); // ASM: b run
    let mut p = image(Arch::Arm64, arm64_switches(code, 1_023), |ret| {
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
    let _held = serial();
    let p = image(Arch::X86, x86_switches(15_000), |ret| {
        ret.to_le_bytes().repeat(4_096)
    });
    bounded(&p, 4_096, 100_000_000);
}

/// Thousands of RISC-V switches on one table of 2,048 cases.
#[test]
fn riscv_switches_on_one_table_stay_bounded() {
    let _held = serial();
    let p = image(Arch::RiscV64, riscv_switches(5_500), |ret| {
        ret.wrapping_sub(TABLE).to_le_bytes().repeat(2_048)
    });
    bounded(&p, 2_048, 100_000_000);
}

/// Hundreds of Thumb switches on one table of 1,021 cases.
///
/// The table's one offset takes each switch to a return of its own.
#[test]
fn thumb_switches_on_one_table_stay_bounded() {
    let _held = serial();
    let p = thumb_switches(285, |table| table + THUMB_CASES);
    bounded(&p, THUMB_CASES, 100_000_000);
}

/// What a jump table entry costs a walk, in instructions.
const CASE_COST: usize = 4;

/// Builds a function whose walk ends on a jump table of four cases, for 32-bit
/// x86, arm64, ARM32 and RISC-V.
///
/// It branches to its switch, else to a return, which is every case and the
/// default, else jumps over the switch and its table into a stretch of fillers
/// and a return. A walk takes the last way first, so the table comes last.
///
/// # Arguments
///
/// * `cost` - What a walk of it costs.
///
/// # Panics
///
/// When `cost` is less than the switch's.
fn ending_on_a_table(cost: usize) -> [Program; 4] {
    /// The return every case is, but on x86.
    const NEAR: u32 = CODE + 12;
    /// The three branches before the switch and the two returns.
    const AROUND: usize = 5;
    let whole = |arch, code: Vec<u8>| {
        let size = u64::try_from(code.len()).expect("fits");
        let text = Section::mapped(".text", CODE.into(), 0, size, false, true);
        Program::raw(code, arch, 0, Some(CODE.into()), vec![text])
    };
    let fillers = |switch: usize| cost - 4 * CASE_COST - AROUND - switch;
    let words = |arch, head: [u32; 3], (filler, ret), switch: &[u32], table: &[u32]| {
        let mut code = [&head[..], &[ret], switch, table].concat();
        code.resize(code.len() + fillers(switch.len()), filler);
        code.push(ret);
        whole(arch, bytes_of(&code))
    };

    let mut x86 = vec![
        0x74, 0x08, // ASM: je switch
        0x74, 0x05, // ASM: je near
        0xe9, 0x1d, 0, 0, 0,    // ASM: jmp fillers
        0xc3, // ASM: near: ret
        0x83, 0xf8, 0x03, // ASM: switch: cmp eax, 3
        0x77, 0xfa, // ASM: ja near
        0xff, 0x24, 0x85, // ASM: jmp [eax*4+table]
    ];
    x86.extend((CODE + 22).to_le_bytes());
    x86.extend((CODE + 9).to_le_bytes().repeat(4));
    x86.resize(x86.len() + fillers(3), 0x40); // ASM: inc eax
    x86.push(0xc3); // ASM: ret

    [
        whole(Arch::X86, x86),
        words(
            Arch::Arm64,
            [0x5400_0080, 0x5400_0040, 0x1400_0010], // ASM: b.eq switch; b.eq near; b fillers
            (0xaa00_03e0, 0xd65f_03c0),              // ASM: mov x0, x0; ret
            &[
                0xf100_0c1f, // ASM: cmp x0, #3
                0x54ff_ffc8, // ASM: b.hi near
                0x1000_0061, // ASM: adr x1, table
                0xf860_7822, // ASM: ldr x2, [x1, x0, lsl #3]
                0xd61f_0040, // ASM: br x2
            ],
            &[&[NEAR, 0].repeat(4)[..], &[0xd65f_03c0]].concat(), // ASM: ret after the table
        ),
        words(
            Arch::Arm,
            [0x0a00_0002, 0x0a00_0000, 0xea00_0008], // ASM: beq switch; beq near; b fillers
            (0xe1a0_0000, 0xe12f_ff1e),              // ASM: mov r0, r0; bx lr
            &[
                0xe350_0003, // ASM: cmp r0, #3
                0x8aff_fffc, // ASM: bhi near
                0xe79f_f100, // ASM: ldr pc, [pc, r0, lsl #2]
            ],
            &[0xe1a0_0000, NEAR, NEAR, NEAR, NEAR], // ASM: mov r0, r0 before the table
        ),
        words(
            Arch::RiscV64,
            [0x0005_8863, 0x0005_8463, 0x03c0_006f], // ASM: beqz a1, switch; beqz a1, near; j fillers
            (0x0005_0513, 0x0000_8067),              // ASM: mv a0, a0; ret
            &[
                0x0030_0793, // ASM: li a5, 3
                0xfea7_ece3, // ASM: bltu a5, a0, near
                0x0000_0717, // ASM: auipc a4, 0
                0x01c7_0713, // ASM: addi a4, a4, 28
                0x0025_1693, // ASM: slli a3, a0, 2
                0x00e6_86b3, // ASM: add a3, a3, a4
                0x0006_a683, // ASM: lw a3, 0(a3)
                0x00e6_86b3, // ASM: add a3, a3, a4
                0x0006_8067, // ASM: jr a3
            ],
            &[0u32.wrapping_sub(40); 4],
        ),
    ]
}

/// A walk whose last jump table takes the last of what it may cost is whole, and
/// one of an instruction more leaves the table out and is told as cut.
#[test]
fn a_table_that_just_fits_the_walk_cap_is_not_cut() {
    let _held = serial();
    for (cost, cut) in [(1_048_576, false), (1_048_577, true)] {
        for p in ending_on_a_table(cost) {
            let a = Analysis::compute(&p);
            assert_eq!(a.cut_walks.contains(&u64::from(CODE)), cut, "{:?}", p.arch);
            assert_eq!(a.jump_tables.is_empty(), cut, "{:?}", p.arch);
            let entry = a.function(CODE.into()).map(|f| f.instr_count);
            assert_eq!(entry, Some(cost - 4 * CASE_COST), "{:?}", p.arch);
        }
    }
}

/// An arm64 walk follows switches nested 32 deep, and one whose switches nest
/// deeper is told as cut.
///
/// Each switch's two cases are the next one, and the last one's a return.
#[test]
fn switches_nested_past_the_rounds_of_a_walk_are_told_as_cut() {
    let _held = serial();
    for (switches, cut) in [(32, false), (33, true)] {
        let code = (0..switches).flat_map(|k| {
            let next = CODE + 40 * (k + 1);
            [
                0xf100_041f, // ASM: cmp x0, #1
                0x5400_0088, // ASM: b.hi ret
                0x1000_0081, // ASM: adr x1, table
                0xf860_7822, // ASM: ldr x2, [x1, x0, lsl #3]
                0xd61f_0040, // ASM: br x2
                0xd65f_03c0, // ASM: ret
                next,
                0,
                next,
                0,
            ]
        });
        let code: Vec<u32> = code.chain([0xd65f_03c0]).collect(); // ASM: ret
        let bytes = bytes_of(&code);
        let size = u64::try_from(bytes.len()).expect("fits");
        let text = Section::mapped(".text", CODE.into(), 0, size, false, true);
        let p = Program::raw(bytes, Arch::Arm64, 0, Some(CODE.into()), vec![text]);
        let a = Analysis::compute(&p);
        assert_eq!(a.cut_walks.contains(&u64::from(CODE)), cut);
        let entry = a.function(CODE.into()).map(|f| f.instr_count);
        let last = usize::from(!cut);
        let read = usize::try_from(switches).expect("fits");
        assert_eq!(entry, Some(6 * read + last));
    }
}

/// Checks that the entry's walk is whole when a few of its switches read a
/// table that is refused, and cut when many do.
///
/// # Arguments
///
/// * `few` - An image of four switches.
/// * `many` - One of more than a walk may read the table for.
/// * `each` - The instructions of a switch.
///
/// # Panics
///
/// When one of them does not hold, or a table is accepted.
fn refused(few: &Program, many: &Program, each: usize) {
    let a = Analysis::compute(few);
    assert!(!a.incomplete && a.jump_tables.is_empty());
    let entry = few.entry.and_then(|e| a.function(e));
    assert_eq!(entry.map(|f| f.instr_count), Some(4 * each + 1));
    let a = Analysis::compute(many);
    assert!(a.incomplete && a.jump_tables.is_empty());
}

/// Switches on one table whose entries are no code cost their walk the entries
/// read, on every machine, though the table is refused.
///
/// Only a table accepted was charged, so a walk read thousands of entries for
/// each three instructions.
#[test]
fn switches_on_a_refused_table_are_charged_for_it() {
    let _held = serial();
    let zeros = |_: u32| vec![0; 0x8000];
    let arm64 = |n| image(Arch::Arm64, arm64_switches(Vec::new(), n), zeros);
    refused(&arm64(4), &arm64(100), 5);
    let x86 = |n| image(Arch::X86, x86_switches(n), zeros);
    refused(&x86(4), &x86(100), 3);
    let riscv = |n| image(Arch::RiscV64, riscv_switches(n), zeros);
    refused(&riscv(4), &riscv(200), 9);
    let thumb = |n| thumb_switches(n, |_| 0xffff);
    refused(&thumb(4), &thumb(285), 4);
}

/// A walk of jumps that each load through a register nothing writes takes
/// time in proportion to them, up to as many as one walk decodes.
///
/// Each once decoded the 4,096 instructions before it for that write: 171
/// times the jumps then cost over 800 times the decodes.
#[test]
fn jumps_through_a_register_nothing_writes_take_linear_time() {
    let _held = serial();
    assert_scales("jumps", 511, 171, 380, |jumps| {
        let unit = [
            0x74, 0x05, // ASM: je next
            0x8b, 0x04, 0x83, // ASM: mov eax, [ebx+eax*4]
            0xff, 0xe0, // ASM: jmp eax
        ];
        let mut code = unit.repeat(jumps);
        code.extend([0xc3; 4]); // ASM: ret
        let p = image(Arch::X86, code, |_| vec![0; 4]);
        let (a, took) = timed(|| Analysis::compute(&p));
        assert!(a.function(CODE.into()).is_some(), "the entry is kept");
        took
    });
}
