//! What the decoder says of the Advanced SIMD loads and stores, which the
//! engine does not model.

use borer_engine::isa::a32::{ItState, Mode, Op, decode};

/// An element or structure transfer says how many bytes it moves, and a
/// load to all lanes that it does not say.
#[test]
fn a_neon_transfer_says_its_length() {
    let transfers = [
        (0xf40d_078f_u32, Some(8)), // ASM: vst1.32 {d0}, [sp]
        (0xf40d_0a0f, Some(16)),    // ASM: vst1.8 {d0, d1}, [sp]
        (0xf40d_060f, Some(24)),    // ASM: vst1.8 {d0, d1, d2}, [sp]
        (0xf40d_020f, Some(32)),    // ASM: vst1.8 {d0, d1, d2, d3}, [sp]
        (0xf40d_080f, Some(16)),    // ASM: vst2.8 {d0, d1}, [sp]
        (0xf40d_090f, Some(16)),    // ASM: vst2.8 {d0, d2}, [sp]
        (0xf40d_030f, Some(32)),    // ASM: vst2.8 {d0, d1, d2, d3}, [sp]
        (0xf40d_040f, Some(24)),    // ASM: vst3.8 {d0, d1, d2}, [sp]
        (0xf40d_050f, Some(24)),    // ASM: vst3.8 {d0, d2, d4}, [sp]
        (0xf40d_000f, Some(32)),    // ASM: vst4.8 {d0, d1, d2, d3}, [sp]
        (0xf40d_010f, Some(32)),    // ASM: vst4.8 {d0, d2, d4, d6}, [sp]
        (0xf48d_080f, Some(4)),     // ASM: vst1.32 {d0[0]}, [sp]
        (0xf48d_054f, Some(4)),     // ASM: vst2.16 {d0[1], d1[1]}, [sp]
        (0xf48d_022f, Some(3)),     // ASM: vst3.8 {d0[1], d1[1], d2[1]}, [sp]
        (0xf48d_0b8f, Some(16)),    // ASM: vst4.32 {d0[1], d1[1], d2[1], d3[1]}, [sp]
        (0xf4ad_0c0f, None),        // ASM: vld1.8 {d0[]}, [sp]
    ];
    for (word, length) in transfers {
        let insn = decode(&word.to_le_bytes(), 0, Mode::Arm, &mut ItState::default());
        let said = insn.map(|i| i.op);
        assert!(
            matches!(said, Some(Op::Neon { transfer: Some(t), .. }) if t.bytes == length),
            "{word:#x}: {said:?}"
        );
    }
}
