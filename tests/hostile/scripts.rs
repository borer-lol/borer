//! Pack scripts: what the scripts of a pack may cost the analysis they run
//! in.

use std::sync::Arc;

use borer_engine::analysis::Analysis;
use borer_engine::pack::{Pack, Packs};
use borer_engine::program::{Arch, Program, Section};

/// The scripts of a pack share one budget of decompiles: of 64 that each
/// decompile a hundred times, the first twenty spend it and the others stop
/// with an error that says so.
///
/// A budget each let one pack decompile 128,000 functions in an analysis.
#[test]
fn the_scripts_of_a_pack_share_one_decompile_budget() {
    let _serial = super::serial();
    let text = Section::mapped(".text", 0x1000, 0, 1, false, true);
    // ASM: ret
    let p = Program::raw(vec![0xc3], Arch::X86_64, 0, Some(0x1000), vec![text]);
    let (mut pack, _) = Pack::parse("pack busy 1\n", "busy.borer").expect("reads");
    pack.scripts = (0..64)
        .map(|i| {
            let code = "for i in 0..100 { decompile(0x1000); }";
            (format!("{i}.rhai"), code.to_owned())
        })
        .collect();
    let a = Analysis::compute_with(&p, Arc::new(Packs { packs: vec![pack] }));
    let errors: Vec<_> = a.pack_scripts.iter().map(|s| s.error.as_deref()).collect();
    let (within, past) = errors.split_at(20);
    assert_eq!(within, [None; 20]);
    assert_eq!(past.len(), 44);
    let spent = "decompile budget spent: 2000 calls per analysis";
    for error in past {
        assert!(error.is_some_and(|e| e.contains(spent)), "{error:?}");
    }
}
