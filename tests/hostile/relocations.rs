//! Dynamic relocations over many sections are applied in time linear in both.

use std::path::PathBuf;

use borer_engine::num::from_usize;
use borer_engine::program::Program;

use super::{assert_scales, elfgen, serial, timed};

/// Relocated words of each section.
const WORDS: u64 = 8;

/// Bytes from one section to the next: its words, and a gap that keeps the two
/// extents apart.
const STEP: u64 = 8 * (WORDS + 1);

/// Address of the first section.
const AT: u64 = 0x2000;

/// Builds an x86-64 PIE whose `.rela.dyn` writes `0x1000` into every word of
/// `count` sections.
///
/// # Arguments
///
/// * `count` - Sections of [`WORDS`] words, zeros in the file.
fn relocated(count: usize) -> Vec<u8> {
    /// `R_X86_64_RELATIVE`.
    const RELATIVE: u32 = 8;
    let slot = |section: u64, word: u64| AT + STEP * section + 8 * word;
    let sections = from_usize(count);
    let rela: Vec<u8> = (0..sections)
        .flat_map(|s| (0..WORDS).map(move |w| slot(s, w)))
        .flat_map(|at| elfgen::rela(at, 0, RELATIVE, 0x1000))
        .collect();
    let table = AT + STEP * sections;
    let size = from_usize(rela.len());
    let dynamic = elfgen::dynamic(&[(7, table), (8, size), (9, 24)]);
    let section = |name, kind, at, data| elfgen::Sec::new(name, kind, elfgen::WA, at, data);
    let words = 8 * usize::try_from(WORDS).expect("fits");
    let mut secs: Vec<elfgen::Sec> = (0..sections)
        .map(|s| section("", elfgen::PROGBITS, slot(s, 0), vec![0; words]))
        .collect();
    secs.push(section(".rela.dyn", elfgen::RELA, table, rela));
    secs.push(section(".dynamic", elfgen::DYNAMIC, table + size, dynamic));
    elfgen::build(elfgen::ET_DYN, elfgen::EM_X86_64, 0, &secs)
}

/// Eight times the sections, each with as many relocations, take about eight times
/// as long to load.
///
/// The words of each section were once looked for among those of all, 64 times the
/// work.
#[test]
fn relocations_over_many_sections_are_applied_in_linear_time() {
    let _serial = serial();
    assert_scales("relocated sections", 4_000, 8, 24, |count| {
        let bytes = relocated(count);
        let (loaded, took) = timed(|| Program::from_bytes(PathBuf::from("pie.so"), bytes));
        let p = loaded.expect("the PIE loads");
        let last = AT + STEP * from_usize(count) - 16;
        assert_eq!(p.read_va_upto(last, 8), Some(&0x1000u64.to_le_bytes()[..]));
        took
    });
}
