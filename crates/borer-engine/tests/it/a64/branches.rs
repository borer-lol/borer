//! Arm64 branch register reads and call discovery.

use super::{Analysis, Arch, Reg, TEXT, a64, le_words};

/// Each new wave can discover a callee in the next one.
#[test]
fn discovery_tracks_calls_across_single_entry_waves() {
    let code = le_words(&[
        0x9400_0002, // ASM: bl 0x401008
        0xd65f_03c0, // ASM: ret
        0x9400_0002, // ASM: bl 0x401010
        0xd65f_03c0, // ASM: ret
        0xd65f_03c0, // ASM: ret
    ]);
    let p = crate::raw::image(Arch::Arm64, &code, &[]);
    let a = Analysis::compute(&p);
    for entry in [TEXT, TEXT + 8] {
        assert_eq!(a.function(entry).expect("caller").callees, [entry + 8]);
        assert_eq!(a.function(entry + 8).expect("callee").callers, [entry]);
    }
}

/// An authenticated branch reads the modifier as well as the destination.
#[test]
fn branch_register_reads_include_explicit_modifiers() {
    let reads = |word| a64::decode(word, 0).registers().reads;
    // ASM: br x16
    assert_eq!(reads(0xd61f_0200), [(Reg::X(16), 64)]);
    // ASM: braa x16, x17
    assert_eq!(reads(0xd71f_0a11), [(Reg::X(16), 64), (Reg::X(17), 64)]);
    // ASM: blraa x8, sp
    assert_eq!(reads(0xd73f_091f), [(Reg::X(8), 64), (Reg::Sp, 64)]);
}
