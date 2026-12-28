//! ELF dynamic relocations applied to the image.
//!
//! A position-independent ELF lld links keeps its pointer tables as zeros
//! on disk and states each pointer as a dynamic relocation. The loader
//! writes them, so borer does: a `RELATIVE` slot reads as its target, the
//! target is discovered and the slot is its cross-reference, an import's
//! GOT slots are named after it, a `DT_RELR` bitmap decodes into the words
//! it relocates, and a hostile table is refused without a panic.

#![expect(
    clippy::missing_panics_doc,
    clippy::expect_used,
    reason = "assertions are the point of a test"
)]

use crate::elfgen::{
    self, A, AX, DYNAMIC, DYNSYM, EM_X86_64, ET_DYN, ET_EXEC, PROGBITS, RELA, RELR, STRTAB, SYMTAB,
    Sec, WA,
};
use borer_engine::analysis::decompile::decompile;
use borer_engine::analysis::render::xrefs_tsv;
use borer_engine::analysis::{Analysis, Overlay};
use borer_engine::num::from_usize;
use borer_engine::program::{Program, SymbolKind};

/// The entry: `xor eax,eax; ret`.
const ENTRY: u64 = 0x1000;
/// Reached only through the `RELATIVE` slot: `mov eax,42; ret`.
const TABLED: u64 = 0x1010;
/// The defined symbol `helper` an absolute word names: `mov eax,7; ret`.
const HELPER: u64 = 0x1020;
/// The `.data.rel.ro` slot the `RELATIVE` entry writes.
const SLOT: u64 = 0x2000;
/// The slot the absolute word against `helper` writes.
const ABS_SLOT: u64 = 0x2008;
/// The GOT slot `GLOB_DAT` binds to `puts`.
const GOT_PUTS: u64 = 0x2100;
/// The GOT slot `JUMP_SLOT` binds to `puts`.
const PLT_PUTS: u64 = 0x2108;

/// `R_X86_64_64`.
const R_64: u32 = 1;
/// `R_X86_64_GLOB_DAT`.
const R_GLOB_DAT: u32 = 6;
/// `R_X86_64_JUMP_SLOT`.
const R_JUMP_SLOT: u32 = 7;
/// `R_X86_64_RELATIVE`.
const R_RELATIVE: u32 = 8;

/// Builds an x86-64 PIE with the given `.rela.dyn` entries and `DT_RELR`
/// table, its size stated as `relr_size`.
///
/// `.text` holds the three functions, `.data.rel.ro` and `.got` are zeros
/// on disk, `.dynsym` holds the import `puts` (1) and the defined `helper`
/// (2).
///
/// # Arguments
///
/// * `relas` - The `Elf64_Rela` entries.
/// * `rela_size` - The size `DT_RELASZ` states, `None` for theirs.
/// * `relr` - The `DT_RELR` words.
/// * `relr_size` - The size `DT_RELRSZ` states.
fn pie(relas: &[Vec<u8>], rela_size: Option<u64>, relr: &[u64], relr_size: u64) -> Program {
    let mut text = vec![0xccu8; 0x30];
    text[0..3].copy_from_slice(&[0x31, 0xc0, 0xc3]); // ASM: xor eax,eax; ret
    text[0x10..0x16].copy_from_slice(&[0xb8, 0x2a, 0, 0, 0, 0xc3]); // ASM: mov eax,42; ret
    text[0x20..0x26].copy_from_slice(&[0xb8, 0x07, 0, 0, 0, 0xc3]); // ASM: mov eax,7; ret
    let rela: Vec<u8> = relas.concat();
    let relr_bytes: Vec<u8> = relr.iter().flat_map(|w| w.to_le_bytes()).collect();
    let dynstr = b"\0puts\0helper\0".to_vec();
    let mut dynsym = vec![0u8; 24];
    dynsym.extend(elfgen::sym(1, 0x12, 0, 0));
    dynsym.extend(elfgen::sym(6, 0x12, 1, HELPER));
    let dynamic = elfgen::dynamic(&[
        (7, 0x3000),
        (
            8,
            rela_size.unwrap_or_else(|| u64::try_from(rela.len()).expect("fits")),
        ),
        (9, 24),
        (6, 0x3200),
        (5, 0x3300),
        (10, u64::try_from(dynstr.len()).expect("fits")),
        (11, 24),
        (36, 0x3500),
        (35, relr_size),
        (37, 8),
    ]);
    let mut secs = vec![
        Sec::new(".text", PROGBITS, AX, 0x1000, text),
        Sec::new(".data.rel.ro", PROGBITS, WA, 0x2000, vec![0; 0x40]),
        Sec::new(".got", PROGBITS, WA, 0x2100, vec![0; 0x10]),
        Sec::new(".rela.dyn", RELA, A, 0x3000, rela),
        Sec::new(".relr.dyn", RELR, A, 0x3500, relr_bytes),
        Sec::new(".dynsym", DYNSYM, A, 0x3200, dynsym),
        Sec::new(".dynstr", STRTAB, A, 0x3300, dynstr),
        Sec::new(".dynamic", DYNAMIC, WA, 0x3400, dynamic),
    ];
    secs[3].link = 6;
    secs[3].entsize = 24;
    secs[4].entsize = 8;
    secs[5].link = 7;
    secs[5].entsize = 24;
    secs[7].link = 7;
    secs[7].entsize = 16;
    let bytes = elfgen::build(ET_DYN, EM_X86_64, ENTRY, &secs);
    Program::from_bytes(std::path::PathBuf::from("pie.so"), bytes).expect("the PIE loads")
}

/// The well-formed image: a `RELATIVE` slot, an absolute word against
/// `helper`, `puts` bound through a GOT and a PLT slot, and a `DT_RELR`
/// table of an address and a bitmap.
fn applied() -> Program {
    pie(
        &[
            elfgen::rela(SLOT, 0, R_RELATIVE, i64::try_from(TABLED).expect("fits")),
            elfgen::rela(ABS_SLOT, 2, R_64, 0),
            elfgen::rela(GOT_PUTS, 1, R_GLOB_DAT, 0),
            elfgen::rela(PLT_PUTS, 1, R_JUMP_SLOT, 0),
        ],
        None,
        &[0x2010, 0b1011],
        16,
    )
}

/// Reads the word at `va` as the image holds it.
///
/// # Arguments
///
/// * `p` - The program.
/// * `va` - The word's address.
fn word(p: &Program, va: u64) -> u64 {
    let b = p.read_va(va, 8).expect("the word is mapped");
    u64::from_le_bytes(b.try_into().expect("eight bytes"))
}

/// A `RELATIVE` entry into a slot zero on disk reads as its target, the
/// target is discovered as a function, and `xrefs` lists the slot.
///
/// The slot read as the zero the file holds, so nothing pointed at the
/// function and nothing found it.
#[test]
fn a_relative_slot_reads_as_its_target_and_names_it() {
    let p = applied();
    assert_eq!(word(&p, SLOT), TABLED);
    assert_eq!(word(&p, ABS_SLOT), HELPER, "S + A against a defined symbol");
    assert!(
        p.bytes[0x2000..0x2010].iter().all(|b| *b == 0),
        "the file's own bytes stay as they were read"
    );
    let a = Analysis::compute(&p);
    assert!(
        a.function(TABLED).is_some(),
        "{:#x?}",
        a.functions.iter().map(|f| f.entry).collect::<Vec<_>>()
    );
    let xrefs = xrefs_tsv(&p, &a, &Overlay::default(), TABLED, 0, 50, false);
    assert!(xrefs.contains(&format!("-: {SLOT:#x} ")), "{xrefs}");
    let summary = p.summary();
    assert!(
        summary.contains("relocs:  7 dynamic relocation(s) applied to the image\n"),
        "{summary}"
    );
}

/// Every slot `GLOB_DAT` or `JUMP_SLOT` binds to an import is named after
/// it, so a call through either reads as the import.
///
/// Only the first slot any relocation named was the import's.
#[test]
fn every_slot_bound_to_an_import_is_named() {
    let p = applied();
    let mut puts: Vec<u64> = p
        .symbols
        .iter()
        .filter(|s| s.kind == SymbolKind::Import && s.name == "puts")
        .map(|s| s.addr)
        .collect();
    puts.sort_unstable();
    assert_eq!(puts, vec![GOT_PUTS, PLT_PUTS]);
}

/// A `DT_RELR` address and bitmap decode into the words they relocate,
/// which with the `RELATIVE` and absolute words are the image's pointers.
#[test]
fn a_relr_bitmap_decodes() {
    let p = applied();
    assert_eq!(
        p.relocated_words(),
        vec![SLOT, ABS_SLOT, 0x2010, 0x2018, 0x2028],
        "the address 0x2010, then bits 1 and 3 of the bitmap: the first and third words after it"
    );
}

/// A `DT_RELR` table is read no further than as many words as the file has, since
/// each of its bitmaps names 63: a slot stated after a hundred that name nothing the
/// file holds is not reached.
#[test]
fn a_relr_table_is_read_as_far_as_the_file_has_words() {
    let after = |bitmaps: usize| {
        let mut table = vec![0xdead_0000];
        table.resize(1 + bitmaps, u64::MAX);
        table.push(0x2010);
        let size = 8 * u64::try_from(table.len()).expect("fits");
        pie(&[], None, &table, size)
    };
    assert_eq!(after(1).relocated_words(), [0x2010]);
    let long = after(100);
    assert_eq!(long.relocated_words(), Vec::<u64>::new());
    assert!(
        long.summary().contains("; 6302 refused"),
        "{}",
        long.summary()
    );
}

/// A hostile table is refused entry by entry, and the load goes on.
///
/// A slot past every section, one at the top of the address space, a word
/// over one already written and a `DT_RELRSZ` no section holds each count
/// as refused, and the one sound entry still applies. A `DT_RELR` bitmap
/// claims only the words a section holds, and a `DT_RELASZ` past the end
/// of the file loads with no entry applied.
#[test]
fn a_hostile_table_is_refused_cleanly() {
    let p = pie(
        &[
            elfgen::rela(0xdead_0000, 0, R_RELATIVE, 0x1010),
            elfgen::rela(SLOT, 0, R_RELATIVE, i64::try_from(TABLED).expect("fits")),
            elfgen::rela(SLOT + 4, 0, R_RELATIVE, 0x1020),
            elfgen::rela(u64::MAX - 3, 0, R_RELATIVE, 0x1020),
        ],
        None,
        &[0x2030, u64::MAX],
        u64::MAX - 7,
    );
    assert_eq!(
        word(&p, SLOT),
        TABLED,
        "the sound entry applied and the one overlapping it did not"
    );
    assert_eq!(p.relocated_words(), vec![SLOT]);
    let summary = p.summary();
    assert!(
        summary.contains("relocs:  1 dynamic relocation(s) applied to the image; 4 refused"),
        "{summary}"
    );
    Analysis::compute(&p);

    let kept = pie(
        &[
            elfgen::rela(SLOT + 4, 0, R_RELATIVE, 0x1122_3344),
            elfgen::rela(SLOT, 0, R_RELATIVE, i64::MAX),
        ],
        None,
        &[],
        0,
    );
    assert_eq!(kept.relocated_words(), vec![SLOT + 4]);
    assert_eq!(
        [word(&kept, SLOT), word(&kept, SLOT + 8)],
        [0x1122_3344 << 32, 0],
        "of two words that overlap the first stated is written, and no byte of the other"
    );

    let bitmap = pie(&[], None, &[0x2030, u64::MAX], 16);
    assert_eq!(
        bitmap.relocated_words(),
        vec![0x2030, 0x2038, GOT_PUTS, PLT_PUTS],
        "of the 63 words the bitmap claims, the three a section holds"
    );
    assert!(
        bitmap
            .summary()
            .contains("relocs:  4 dynamic relocation(s) applied to the image; 60 refused"),
        "{}",
        bitmap.summary()
    );

    let absurd = pie(
        &[elfgen::rela(SLOT, 0, R_RELATIVE, 0x1010)],
        Some(1 << 40),
        &[],
        0,
    );
    assert_eq!(word(&absurd, SLOT), 0);
    Analysis::compute(&absurd);
}

/// Builds an RV64 PIE whose table at `0x2000` holds four relocated words.
///
/// # Arguments
///
/// * `text` - The code, at [`ENTRY`].
/// * `table` - The addresses the words hold.
fn riscv_pie(text: Vec<u8>, table: [u64; 4]) -> Program {
    let table: Vec<u8> = table.iter().flat_map(|w| w.to_le_bytes()).collect();
    let relr: Vec<u8> = [0x2000u64, 0b1111]
        .iter()
        .flat_map(|w| w.to_le_bytes())
        .collect();
    let dynamic = elfgen::dynamic(&[(36, 0x3100), (35, 16), (37, 8)]);
    let mut secs = vec![
        Sec::new(".text", PROGBITS, AX, 0x1000, text),
        Sec::new(".data.rel.ro", PROGBITS, WA, 0x2000, table),
        Sec::new(".relr.dyn", RELR, A, 0x3100, relr),
        Sec::new(".dynamic", DYNAMIC, WA, 0x3400, dynamic),
    ];
    secs[2].entsize = 8;
    secs[3].entsize = 16;
    let bytes = elfgen::build(ET_DYN, 243, ENTRY, &secs);
    Program::from_bytes(std::path::PathBuf::from("rv.so"), bytes).expect("the PIE loads")
}

/// A RISC-V PIE's functions that only a relocated table names are found.
///
/// A label the table names inside one leaves that one whole, and one that
/// jumps on to another leaves the other its own function.
#[test]
fn riscv_functions_only_a_relocated_table_names_are_found() {
    /// `ret`.
    const RET: u32 = 0x0000_8067;
    let mut text = vec![0u8; 0x30];
    for (at, word) in [
        (0x00, RET),
        (0x10, 0x02a0_0513), // ASM: li a0, 42
        (0x14, RET),
        (0x20, 0x0070_0513), // ASM: li a0, 7
        (0x24, RET),
        (0x28, 0xfe9f_f06f), // ASM: j 0x1010
    ] {
        text[at..at + 4].copy_from_slice(&u32::to_le_bytes(word));
    }
    let p = riscv_pie(text, [0x1010, 0x1020, 0x1024, 0x1028]);
    assert_eq!(p.relocated_words(), vec![0x2000, 0x2008, 0x2010, 0x2018]);
    let a = Analysis::compute(&p);
    for entry in [0x1010, 0x1020, 0x1028] {
        assert!(
            a.function(entry).is_some(),
            "{entry:#x}: {:#x?}",
            a.functions.iter().map(|f| f.entry).collect::<Vec<_>>()
        );
    }
    assert!(
        a.function_at(0x1024).is_some_and(|f| f.entry == 0x1020),
        "the label stays inside its callback"
    );
}

/// A callback only a relocated table names keeps its switch: the cases its
/// own relocated jump table names stay its blocks, not functions.
#[test]
fn a_riscv_callback_keeps_the_cases_of_its_relocated_switch() {
    let mut text = vec![0u8; 0x30];
    text[0..4].copy_from_slice(&u32::to_le_bytes(0x0000_8067)); // ASM: ret
    for (at, half) in [
        (0x10, 0x4589u16), // ASM: li a1, 2
        (0x16, 0x050e),    // ASM: slli a0, a0, 3
        (0x18, 0x6589),    // ASM: lui a1, 0x2
        (0x1a, 0x952e),    // ASM: add a0, a0, a1
        (0x1c, 0x6108),    // ASM: ld a0, 0(a0)
        (0x1e, 0x8502),    // ASM: jr a0
        (0x20, 0x4529),    // ASM: li a0, 10
        (0x22, 0x8082),    // ASM: ret
        (0x24, 0x4551),    // ASM: li a0, 20
        (0x26, 0x8082),    // ASM: ret
        (0x28, 0x4579),    // ASM: li a0, 30
        (0x2a, 0x8082),    // ASM: ret
        (0x2c, 0x4501),    // ASM: li a0, 0
        (0x2e, 0x8082),    // ASM: ret
    ] {
        text[at..at + 2].copy_from_slice(&half.to_le_bytes());
    }
    text[0x12..0x16].copy_from_slice(&u32::to_le_bytes(0x00a5_ed63)); // ASM: bltu a1, a0, 0x102c
    let p = riscv_pie(text, [0x1020, 0x1024, 0x1028, 0x1010]);
    let a = Analysis::compute(&p);
    assert!(a.jump_tables.contains_key(&0x101e), "{:x?}", a.jump_tables);
    for case in [0x1020, 0x1024, 0x1028] {
        assert!(
            a.function_at(case).is_some_and(|f| f.entry == 0x1010),
            "{case:#x}: {:#x?}",
            a.functions.iter().map(|f| f.entry).collect::<Vec<_>>()
        );
    }
}

/// The labels of a computed `goto` no walk resolves are no functions when the
/// file declares the extent they lie in.
///
/// Clang's `-O2 -fPIE` code of an interpreter, `goto *op[*pc++]` after each of
/// its operations: add a byte, double, call a function, and return.
#[test]
fn riscv_labels_inside_a_declared_function_are_no_functions() {
    let text: Vec<u8> = [
        (0x1101u32, 2),   // ASM: addi sp, sp, -0x20
        (0xec06, 2),      // ASM: sd ra, 0x18(sp)
        (0xe822, 2),      // ASM: sd s0, 0x10(sp)
        (0xe426, 2),      // ASM: sd s1, 0x8(sp)
        (0xe04a, 2),      // ASM: sd s2, 0x0(sp)
        (0x8432, 2),      // ASM: mv s0, a2
        (0x0000_1617, 4), // ASM: auipc a2, 0x1
        (0x0005_4683, 4), // ASM: lbu a3, 0x0(a0)
        (0x068e, 2),      // ASM: slli a3, a3, 0x3
        (0xff46_0493, 4), // ASM: addi s1, a2, -0xc
        (0x96a6, 2),      // ASM: add a3, a3, s1
        (0x6290, 2),      // ASM: ld a2, 0x0(a3)
        (0x0015_0913, 4), // ASM: addi s2, a0, 0x1
        (0x8602, 2),      // ASM: jr a2
        (0x0019_4503, 4), // ASM: lbu a0, 0x1(s2)     (0x1024)
        (0x050e, 2),      // ASM: slli a0, a0, 0x3
        (0x9526, 2),      // ASM: add a0, a0, s1
        (0x0009_4603, 4), // ASM: lbu a2, 0x0(s2)
        (0x6108, 2),      // ASM: ld a0, 0x0(a0)
        (0x4689, 2),      // ASM: li a3, 0x2
        (0x9936, 2),      // ASM: add s2, s2, a3
        (0x95b2, 2),      // ASM: add a1, a1, a2
        (0x8502, 2),      // ASM: jr a0
        (0x0009_4503, 4), // ASM: lbu a0, 0x0(s2)     (0x103a)
        (0x050e, 2),      // ASM: slli a0, a0, 0x3
        (0x9526, 2),      // ASM: add a0, a0, s1
        (0x6108, 2),      // ASM: ld a0, 0x0(a0)
        (0x4605, 2),      // ASM: li a2, 0x1
        (0x9932, 2),      // ASM: add s2, s2, a2
        (0x0586, 2),      // ASM: slli a1, a1, 0x1
        (0x8502, 2),      // ASM: jr a0
        (0x852e, 2),      // ASM: mv a0, a1           (0x104c)
        (0x9402, 2),      // ASM: jalr s0
        (0x85aa, 2),      // ASM: mv a1, a0
        (0x0009_4503, 4), // ASM: lbu a0, 0x0(s2)
        (0x050e, 2),      // ASM: slli a0, a0, 0x3
        (0x9526, 2),      // ASM: add a0, a0, s1
        (0x6108, 2),      // ASM: ld a0, 0x0(a0)
        (0x4605, 2),      // ASM: li a2, 0x1
        (0x9932, 2),      // ASM: add s2, s2, a2
        (0x8502, 2),      // ASM: jr a0
        (0x852e, 2),      // ASM: mv a0, a1           (0x1062)
        (0x60e2, 2),      // ASM: ld ra, 0x18(sp)
        (0x6442, 2),      // ASM: ld s0, 0x10(sp)
        (0x64a2, 2),      // ASM: ld s1, 0x8(sp)
        (0x6902, 2),      // ASM: ld s2, 0x0(sp)
        (0x6105, 2),      // ASM: addi sp, sp, 0x20
        (0x8082, 2),      // ASM: ret
    ]
    .iter()
    .flat_map(|&(word, len)| word.to_le_bytes().into_iter().take(len))
    .collect();
    assert_eq!(text.len(), 0x70);
    let mut p = riscv_pie(text, [0x1024, 0x103a, 0x104c, 0x1062]);
    p.function_ranges = vec![(ENTRY, ENTRY + 0x70)];
    let a = Analysis::compute(&p);
    let entries: Vec<u64> = a.functions.iter().map(|f| f.entry).collect();
    assert_eq!(entries, vec![ENTRY], "{entries:#x?}");
    let out = decompile(&p, &a, &Overlay::default(), ENTRY).expect("decompiles");
    assert!(out.contains("goto *"), "{out}");
}

/// A value search reads data words from the image as relocated: the
/// `RELATIVE` slot, zeros on disk, holds its target.
#[test]
fn a_value_search_reads_the_relocated_slot() {
    let p = applied();
    let a = Analysis::compute(&p);
    let spec = borer_engine::search::spec::parse("value:0x1010,width=8 and in=.data.rel.ro")
        .expect("reads");
    let hits =
        borer_engine::search::form::search(&p, &a, &Overlay::default(), &spec).expect("answers");
    assert_eq!(
        hits.iter().filter_map(|h| h.va).collect::<Vec<_>>(),
        vec![SLOT]
    );
}

/// How a machine states the dynamic relocations of [`tabled`].
struct Machine {
    /// `e_machine`.
    machine: u16,
    /// Bytes of an address.
    word: usize,
    /// The types of a relative word, an absolute one and a bound slot.
    types: [u32; 3],
    /// Whether an entry holds its addend, not the slot.
    addends: bool,
    /// The code at [`ENTRY`], [`TABLED`] and [`HELPER`], two instructions each.
    code: [[u32; 2]; 3],
    /// What an address of code has set in its low bits: 1 for Thumb.
    mode: u64,
}

impl Machine {
    /// Lays out addresses one after the other.
    ///
    /// # Arguments
    ///
    /// * `values` - The addresses.
    fn words(&self, values: &[u64]) -> Vec<u8> {
        let bytes = |v: &u64| v.to_le_bytes().into_iter().take(self.word);
        values.iter().flat_map(bytes).collect()
    }
}

/// The three functions of a RISC-V image.
const RISCV: [[u32; 2]; 3] = [
    [0x0000_8067, 0],           // ASM: ret
    [0x02a0_0513, 0x0000_8067], // ASM: li a0, 42; ret
    [0x0070_0513, 0x0000_8067], // ASM: li a0, 7; ret
];

/// Builds a PIE with a table of three words: [`TABLED`] by a relative relocation,
/// [`HELPER`] by an absolute one as an addend past the symbol `start`, and a slot
/// bound to the import `puts`.
///
/// # Arguments
///
/// * `m` - The machine.
/// * `packed` - Whether a `DT_RELR` table states the relative word, which then
///   holds its address in the file.
fn tabled(m: &Machine, packed: bool) -> Program {
    let wide = m.word == 8;
    let word = from_usize(m.word);
    let mut text = vec![0u8; 0x30];
    for (at, pair) in (0..).step_by(0x10).zip(m.code) {
        text[at..at + 8].copy_from_slice(&pair.map(u32::to_le_bytes).concat());
    }
    let tabled = TABLED | m.mode;
    let past = HELPER - ENTRY;
    let table = if m.addends {
        [if packed { tabled } else { 0 }, 0, 0]
    } else {
        [tabled, past, 0]
    };
    let [relative, absolute, bound] = m.types;
    let entry = |slot: u64, sym: u64, ty: u32, addend: u64| {
        let info = (sym << if wide { 32 } else { 8 }) | u64::from(ty);
        m.words(&[SLOT + slot * word, info, addend][..2 + usize::from(m.addends)])
    };
    let mut entries = entry(1, 2, absolute, past);
    entries.extend(entry(2, 1, bound, 0));
    if !packed {
        entries.extend(entry(0, 0, relative, tabled));
    }
    let symbol = |name: u32, shndx: u16, value: u64| {
        let mut wide_one = elfgen::sym(name, 0x12, shndx, value);
        if !wide {
            wide_one.drain(20..);
            wide_one.drain(12..16);
            wide_one[4..].rotate_left(4);
        }
        wide_one
    };
    let dynstr = b"\0puts\0start\0".to_vec();
    let symbols = [
        symbol(0, 0, 0),
        symbol(1, 0, 0),
        symbol(6, 1, ENTRY | m.mode),
    ];
    let [at, size, each] = if m.addends { [7, 8, 9] } else { [17, 18, 19] };
    let mut dynamic = vec![
        [at, 0x3000],
        [size, from_usize(entries.len())],
        [each, word * if m.addends { 3 } else { 2 }],
        [6, 0x3200],
        [5, 0x3300],
        [10, from_usize(dynstr.len())],
        [11, from_usize(symbols[0].len())],
    ];
    if packed {
        dynamic.extend([[36, 0x3100], [35, word], [37, word]]);
    }
    dynamic.push([0, 0]);
    let secs = [
        Sec::new(".text", PROGBITS, AX, ENTRY, text),
        Sec::new(".data.rel.ro", PROGBITS, WA, SLOT, m.words(&table)),
        Sec::new(".rel.dyn", PROGBITS, A, 0x3000, entries),
        Sec::new(".relr.dyn", PROGBITS, A, 0x3100, m.words(&[SLOT])),
        Sec::new(".dynsym", PROGBITS, A, 0x3200, symbols.concat()),
        Sec::new(".dynstr", PROGBITS, A, 0x3300, dynstr),
        Sec::new(".dynamic", DYNAMIC, WA, 0x3400, m.words(&dynamic.concat())),
    ];
    let bytes = elfgen::build_sized(m.word, ET_DYN, m.machine, ENTRY | m.mode, &secs);
    Program::from_bytes(std::path::PathBuf::from("tabled.so"), bytes).expect("the PIE loads")
}

/// Loads a PIE with plain and with packed relocations ([`tabled`]) and checks that
/// both read alike.
///
/// # Arguments
///
/// * `m` - The machine.
///
/// # Returns
///
/// The entries of the functions found.
///
/// # Panics
///
/// When a word is not the address the loader writes, or the two differ.
fn read_alike(m: &Machine) -> Vec<u64> {
    let [plain, packed] = [false, true].map(|packed| {
        let p = tabled(m, packed);
        let slot = |k: u64| SLOT + k * from_usize(m.word);
        assert_eq!(p.relocated_words(), [slot(0), slot(1)], "packed {packed}");
        for (k, target) in [(0, TABLED), (1, HELPER)] {
            let held = p.read_va_upto(slot(k), m.word);
            let want = m.words(&[target | m.mode]);
            assert_eq!(held, Some(&want[..]), "packed {packed}, {k}");
        }
        let import = p.symbols.iter().find(|s| s.addr == slot(2));
        let import = import.map(|s| (s.name.as_str(), s.kind));
        assert_eq!(import, Some(("puts", SymbolKind::Import)));
        let a = Analysis::compute(&p);
        a.functions.iter().map(|f| f.entry).collect::<Vec<_>>()
    });
    assert_eq!(plain, packed);
    plain
}

/// A RISC-V PIE's plain relocations are applied as its packed ones are, and a
/// function only a relative word names is found.
///
/// The types are those `ld.lld` writes for a table of callbacks: `R_RISCV_RELATIVE`,
/// `R_RISCV_64` or `R_RISCV_32` for a symbol, and `R_RISCV_JUMP_SLOT`. The one of
/// the other width writes no address.
#[test]
fn riscv_relocations_read_alike_plain_and_packed() {
    for (word, absolute, other) in [(8, 2, 1), (4, 1, 2)] {
        let machine = |absolute| Machine {
            machine: 243,
            word,
            types: [3, absolute, 5],
            addends: true,
            code: RISCV,
            mode: 0,
        };
        let functions = read_alike(&machine(absolute));
        assert_eq!(functions, [ENTRY, TABLED, HELPER], "{word} byte words");
        let p = tabled(&machine(other), false);
        assert_eq!(p.relocated_words(), [SLOT], "{word} byte words");
    }
}

/// An ARM32 PIE's relocations are applied, plain and packed, with the addend of a
/// word read from its slot. In Thumb code the word keeps the bit that says so, and
/// the function starts below it.
#[test]
fn arm32_relocations_read_alike_plain_and_packed() {
    let a32 = [
        [0xe12f_ff1e, 0],           // ASM: bx lr
        [0xe3a0_002a, 0xe12f_ff1e], // ASM: mov r0, #42; bx lr
        [0xe3a0_0007, 0xe12f_ff1e], // ASM: mov r0, #7; bx lr
    ];
    let thumb = [
        [0x4770, 0],      // ASM: bx lr
        [0x4770_202a, 0], // ASM: movs r0, #42; bx lr
        [0x4770_2007, 0], // ASM: movs r0, #7; bx lr
    ];
    for (mode, code) in [(0, a32), (1, thumb)] {
        let functions = read_alike(&Machine {
            machine: 40,
            word: 4,
            types: [23, 2, 22],
            addends: false,
            code,
            mode,
        });
        for entry in [TABLED, HELPER] {
            assert!(functions.contains(&entry), "mode {mode}: {functions:#x?}");
        }
    }
}

/// A function only an `IRELATIVE` relocation names is found, and the slot it fills
/// keeps what the file holds: what the function returns is not known.
///
/// ARM32 states a Thumb function by the low bit of the word, here beside A32 code.
#[test]
fn a_resolver_only_a_relocation_names_is_found() {
    /// `li a0, 42; ret`.
    const RISCV: [u32; 2] = [0x02a0_0513, 0x0000_8067];
    /// `mov eax, 42; ret`.
    const X86: [u32; 2] = [0x0000_2ab8, 0xcccc_c300];
    /// `mov w0, #42; ret`.
    const ARM64: [u32; 2] = [0x5280_0540, 0xd65f_03c0];
    /// `movs r0, #42; bx lr`, in Thumb code.
    const THUMB: [u32; 2] = [0x4770_202a, 0];
    for (machine, word, kind, code, ret) in [
        (243, 8, 58, RISCV, RISCV[1]),
        (243, 4, 58, RISCV, RISCV[1]),
        (62, 8, 37, X86, 0xcccc_ccc3),
        (3, 4, 42, X86, 0xcccc_ccc3),
        (183, 8, 1032, ARM64, ARM64[1]),
        (40, 4, 160, THUMB, 0xe12f_ff1e), // ASM: bx lr
    ] {
        let words = |values: &[u64]| -> Vec<u8> {
            let bytes = |v: &u64| v.to_le_bytes().into_iter().take(word);
            values.iter().flat_map(bytes).collect()
        };
        let mut text = vec![0u8; 0x20];
        text[..4].copy_from_slice(&u32::to_le_bytes(ret));
        text[0x10..0x18].copy_from_slice(&code.map(u32::to_le_bytes).concat());
        let addends = !matches!(machine, 3 | 40);
        let held = match machine {
            3 => TABLED,
            40 => TABLED | 1,
            _ => 0,
        };
        let entry = words(&[SLOT, kind, TABLED][..2 + usize::from(addends)]);
        let size = u64::try_from(entry.len()).expect("fits");
        let [at, total, each] = if addends { [7, 8, 9] } else { [17, 18, 19] };
        let dynamic = words(&[at, 0x3000, total, size, each, size, 0, 0]);
        let secs = [
            Sec::new(".text", PROGBITS, AX, ENTRY, text),
            Sec::new(".got", PROGBITS, WA, SLOT, words(&[held])),
            Sec::new(".rel.dyn", PROGBITS, A, 0x3000, entry),
            Sec::new(".dynamic", DYNAMIC, WA, 0x3400, dynamic),
        ];
        let bytes = elfgen::build_sized(word, ET_DYN, machine, ENTRY, &secs);
        let p = Program::from_bytes(std::path::PathBuf::from("ifunc.so"), bytes);
        let p = p.expect("the PIE loads");
        let a = Analysis::compute(&p);
        let what = format!("machine {machine}, {word} byte words");
        let found = a.function(TABLED).map(|f| f.instr_count);
        assert_eq!(found, Some(2), "{what}");
        assert_eq!(
            p.read_va_upto(SLOT, word),
            Some(&words(&[held])[..]),
            "{what}"
        );
        assert!(p.relocated_words().is_empty(), "{what}");
    }
}

/// A static image has no dynamic section, so the table its startup code applies is
/// found by its section, and a 32-bit addend in the upper half of the address space
/// names the address it states.
#[test]
fn a_resolver_of_a_static_image_is_found() {
    /// Where the 32-bit image is loaded.
    const HIGH: u64 = 0x8000_0000;
    /// `R_RISCV_IRELATIVE`.
    const R_IRELATIVE: u64 = 58;
    let mut text = vec![0u8; 0x20];
    text[..4].copy_from_slice(&u32::to_le_bytes(RISCV[0][0]));
    text[0x10..0x18].copy_from_slice(&RISCV[1].map(u32::to_le_bytes).concat());
    let entry = [HIGH + SLOT, R_IRELATIVE, HIGH + TABLED];
    let entry = entry
        .iter()
        .flat_map(|v| v.to_le_bytes().into_iter().take(4));
    let image = |flags: u64| {
        let secs = [
            Sec::new(".text", PROGBITS, AX, ENTRY, text.clone()),
            Sec::new(".got", PROGBITS, WA, SLOT, vec![0; 4]),
            Sec::new(".rela.plt", RELA, flags, 0x3000, entry.clone().collect()),
        ];
        let mut bytes = elfgen::build_sized(4, ET_EXEC, 243, ENTRY, &secs);
        let word = |bytes: &[u8], at: usize| {
            u32::from_le_bytes(bytes[at..at + 4].try_into().expect("four bytes"))
        };
        let sections = usize::try_from(word(&bytes, 0x20)).expect("fits");
        let addresses = (1..=secs.len()).map(|k| sections + 40 * k + 12);
        for at in [0x18, 0x34 + 8, 0x34 + 12].into_iter().chain(addresses) {
            let high = u64::from(word(&bytes, at)) + HIGH;
            bytes[at..at + 4].copy_from_slice(&high.to_le_bytes()[..4]);
        }
        let p = Program::from_bytes(std::path::PathBuf::from("static"), bytes);
        let p = p.expect("the image loads");
        Analysis::compute(&p).function(HIGH + TABLED).is_some()
    };
    assert!(image(A));
    assert!(!image(0), "a section that is not loaded is not applied");
}

/// A file of debug information alone states its code without the bytes (`NOBITS`), and
/// the symbol of a Thumb function there still loses the bit that says so.
///
/// `helper` is a global function of the first section, stated at `0x1011`.
#[test]
fn a_thumb_symbol_of_code_the_file_leaves_out_is_even() {
    const NOBITS: u32 = 8;
    let mut symbols = vec![0u8; 16];
    for field in [1u32, 0x1011, 0] {
        symbols.extend(field.to_le_bytes());
    }
    symbols.extend([0x12, 0, 1, 0]);
    let secs = [
        Sec {
            sh_type: NOBITS,
            ..Sec::new(".text", PROGBITS, AX, ENTRY, vec![0; 0x40])
        },
        Sec {
            link: 3,
            entsize: 16,
            ..Sec::new(".symtab", SYMTAB, 0, 0x2000, symbols)
        },
        Sec::new(".strtab", STRTAB, 0, 0x2100, b"\0helper\0".to_vec()),
    ];
    let p = Program::from_bytes(
        std::path::PathBuf::from("code.debug"),
        elfgen::build_sized(4, ET_EXEC, 40, 0, &secs),
    )
    .expect("the file loads");
    let named = p.symbols.iter().map(|s| (s.name.as_str(), s.addr));
    let named: Vec<_> = named.collect();
    assert_eq!(named, [("helper", 0x1010)]);
}
