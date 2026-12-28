//! The registers of the words the decoder does not model, and the text of
//! code that reads one after such a word wrote it.

use borer_engine::analysis::decompile::{decompile, decompile_raw};
use borer_engine::analysis::{Analysis, Overlay};
use borer_engine::isa::a32::{ItState, Mode, Op, Reg, decode, name};
use borer_engine::program::{Symbol, SymbolKind};

use crate::a32_image::{Code, image};

/// Where each function is placed.
const AT: u64 = 0x2_0000;

/// Requires an instruction to have no model, and to read and write the
/// registers named, lowest first.
///
/// # Arguments
///
/// * `bytes` - The instruction.
/// * `mode` - Its instruction set.
/// * `reads` - The registers read, as one text.
/// * `writes` - The registers written.
///
/// # Panics
///
/// If it decodes to a modeled instruction or names other registers.
fn named(bytes: &[u8], mode: Mode, reads: &str, writes: &str) {
    let insn = decode(bytes, 0, mode, &mut ItState::default());
    assert!(
        matches!(insn.map(|i| i.op), Some(Op::Unknown)),
        "{bytes:x?}: {insn:?}"
    );
    let regs = insn.map_or_default(|i| i.registers());
    let spelled = |mut list: Vec<Reg>| {
        list.sort_unstable();
        list.into_iter().map(name).collect::<Vec<_>>().join(" ")
    };
    assert_eq!(spelled(regs.reads), reads, "read by {bytes:x?}");
    assert_eq!(spelled(regs.writes), writes, "written by {bytes:x?}");
}

/// The bytes of a T32 instruction of two halfwords.
///
/// # Arguments
///
/// * `halves` - The halfwords.
fn wide(halves: [u16; 2]) -> Vec<u8> {
    halves.iter().flat_map(|h| h.to_le_bytes()).collect()
}

/// Lifts the function at [`AT`], its statements in the order the lifter
/// wrote them.
///
/// # Arguments
///
/// * `code` - The function.
fn lifted(code: Code<'_>) -> String {
    let p = image(AT, code);
    decompile_raw(&p, &Analysis::compute(&p), &Overlay::default(), AT).unwrap_or_default()
}

/// Analyzes a function whose one caller drops `r0`.
///
/// # Arguments
///
/// * `body` - The function's A32 words.
///
/// # Returns
///
/// Whether it returns a value, and the width of a float one.
fn returned(body: &[u32]) -> (Option<bool>, Option<u8>) {
    let len = u32::try_from(body.len()).unwrap_or(0);
    let mut words = body.to_vec();
    words.extend([
        0xe92d_4010,       // ASM: push {r4, lr}
        0xebff_fffd - len, // ASM: bl 0x20000
        0xe3a0_0000,       // ASM: mov r0, #0
        0xe8bd_8010,       // ASM: pop {r4, pc}
    ]);
    let mut p = image(AT, Code::Arm(&words));
    p.symbols = vec![Symbol {
        name: "caller".to_owned(),
        addr: AT + 4 * u64::from(len),
        kind: SymbolKind::Local,
    }];
    let a = Analysis::compute(&p);
    a.function(AT)
        .map_or((None, None), |f| (f.returns_value, f.ret_float))
}

/// Requires the text after an instruction's assembly line to return `r3`,
/// and nowhere the 5 it held before.
///
/// # Arguments
///
/// * `code` - A function that sets `r3` to 5, runs the instruction and
///   returns `r3`.
///
/// # Panics
///
/// If the text returns another value.
fn forgets_r3(code: Code<'_>) {
    let text = lifted(code);
    let after = text.split_once("/* asm: .inst ").map(|(_, rest)| rest);
    assert!(
        after.is_some_and(|rest| rest.contains("return r3;")),
        "{text}"
    );
    assert!(!text.contains("return 5;"), "{text}");
}

/// The coprocessor moves name one or two core registers, and a load its
/// base alone. A move into the flags names none.
#[test]
fn a_coprocessor_word_names_its_core_registers() {
    for (word, reads, writes) in [
        (0xee1d_0f70_u32, "", "r0"), // ASM: mrc p15, 0, r0, c13, c0, 3
        (0xee17_ff7e, "", ""),       // ASM: mrc p15, 0, apsr_nzcv, c7, c14, 3
        (0xee07_3fba, "r3", ""),     // ASM: mcr p15, 0, r3, c7, c10, 5
        (0xec53_2f1e, "", "r2 r3"),  // ASM: mrrc p15, 1, r2, r3, c14
        (0xec43_2f1c, "r2 r3", ""),  // ASM: mcrr p15, 1, r2, r3, c12
        (0xecb1_5e01, "r1", "r1"),   // ASM: ldc p14, c5, [r1], #4
        (0xed9d_1e00, "sp", ""),     // ASM: ldc p14, c1, [sp]
        (0xee01_0702, "", ""),       // ASM: cdp p7, 0, c0, c1, c2, 0
        (0x0e1d_0f70, "r0", "r0"),   // ASM: mrceq p15, 0, r0, c13, c0, 3
    ] {
        named(&word.to_le_bytes(), Mode::Arm, reads, writes);
    }
    // ASM: mrc p15, 0, r0, c13, c0, 3
    named(&wide([0xee1d, 0x0f70]), Mode::Thumb, "", "r0");
    // ASM: mcr p15, 0, r3, c7, c10, 5
    named(&wide([0xee07, 0x3fba]), Mode::Thumb, "r3", "");
    // ASM: mrrc p15, 1, r2, r3, c14
    named(&wide([0xec53, 0x2f1e]), Mode::Thumb, "", "r2 r3");
}

/// The VFP words without a model name their registers at the precision the
/// encoding gives each.
#[test]
fn an_unmodeled_vfp_word_names_its_registers() {
    for (word, reads, writes) in [
        (0xec41_0a11_u32, "r0 r1", "s2 s3"), // ASM: vmov s2, s3, r0, r1
        (0xec51_0a11, "s2 s3", "r0 r1"),     // ASM: vmov r0, r1, s2, s3
        (0xeeb2_0a60, "s1", "s0"),           // ASM: vcvtb.f32.f16 s0, s1
        (0xeeb3_0a60, "s0 s1", "s0"),        // ASM: vcvtb.f16.f32 s0, s1
        (0xeeba_0ac8, "s0", "s0"),           // ASM: vcvt.f32.s32 s0, s0, #16
        (0xeeb6_1bc2, "d2", "d1"),           // ASM: vrintz.f64 d1, d2
        (0xeeb9_0bc2, "d2", "s0"),           // ASM: vjcvt.s32.f64 s0, d2
    ] {
        named(&word.to_le_bytes(), Mode::Arm, reads, writes);
    }
    // ASM: vcvtb.f32.f16 s0, s1
    named(&wide([0xeeb2, 0x0a60]), Mode::Thumb, "s1", "s0");
}

/// A VFP word on half precision names the singles that hold its operands.
#[test]
fn a_half_precision_word_names_its_registers() {
    for (word, reads, writes) in [
        (0xee30_0920_u32, "s0 s1", "s0"), // ASM: vadd.f16 s0, s0, s1
        (0xeea1_1982, "s2 s3 s4", "s2"),  // ASM: vfma.f16 s2, s3, s4
        (0xeeb1_19e1, "s3", "s2"),        // ASM: vsqrt.f16 s2, s3
        (0xeeb6_19e1, "s3", "s2"),        // ASM: vrintz.f16 s2, s3
        (0xeeb4_1961, "s2 s3", ""),       // ASM: vcmp.f16 s2, s3
        (0xedd3_0902, "r3", "s1"),        // ASM: vldr.16 s1, [r3, #4]
        (0xedc3_0902, "r3 s1", ""),       // ASM: vstr.16 s1, [r3, #4]
        (0xee01_1910, "r1", "s2"),        // ASM: vmov.f16 s2, r1
        (0xee11_1910, "s2", "r1"),        // ASM: vmov.f16 r1, s2
    ] {
        named(&word.to_le_bytes(), Mode::Arm, reads, writes);
    }
    // ASM: vadd.f16 s0, s0, s1
    named(&wide([0xee30, 0x0920]), Mode::Thumb, "s0 s1", "s0");
}

/// The vector instructions of M-profile cores that compute into a core
/// register name it, and an accumulator among them is read too.
#[test]
fn a_vector_word_names_the_core_registers_it_writes() {
    for (halves, reads, writes) in [
        ([0xeef9, 0x0f06], "", "r0"),         // ASM: vaddv.s32 r0, q3
        ([0xeef9, 0x2f26], "r2", "r2"),       // ASM: vaddva.s32 r2, q3
        ([0xfef1, 0x4f02], "", "r4"),         // ASM: vaddv.u8 r4, q1
        ([0xee89, 0x0f06], "", "r0 r1"),      // ASM: vaddlv.s32 r0, r1, q3
        ([0xfea9, 0x2f26], "r2 r5", "r2 r5"), // ASM: vaddlva.u32 r2, r5, q3
        ([0xeef3, 0x0e04], "", "r0"),         // ASM: vmlav.s32 r0, q1, q2
        ([0xeea2, 0x2e24], "r2 r5", "r2 r5"), // ASM: vmlalva.s16 r2, r5, q1, q2
        ([0xeea3, 0x2e05], "", "r2 r5"),      // ASM: vmlsldav.s32 r2, r5, q1, q2
        ([0xfe82, 0x3f05], "r3", "r3"),       // ASM: vabav.u8 r3, q1, q2
        ([0xeee2, 0x3f02], "r3", "r3"),       // ASM: vmaxv.s8 r3, q1
        ([0xeea7, 0x0fc3], "r3", "r3"),       // ASM: vshlc q0, r3, #7
        ([0xee03, 0x0f6e], "r2", "r2"),       // ASM: vidup.u8 q0, r2, #1
        ([0xee23, 0x0fe4], "r2 r5", "r2"),    // ASM: viwdup.u32 q0, r2, r5, #4
        ([0xec01, 0x0f00], "", "r0 r1"),      // ASM: vmov r0, r1, q0[2], q0[0]
        ([0xec11, 0x0f00], "r0 r1", ""),      // ASM: vmov q0[2], q0[0], r0, r1
        ([0xfcb3, 0x0e88], "r3", "r3"),       // ASM: vldrb.u16 q0, [r3], #8
        ([0xedac, 0xaf1c], "r4", "r4"),       // ASM: vstrh.32 q5, [r4, #56]!
        ([0xedad, 0xaf1c], "r5", "r5"),       // ASM: vstrh.32 q5, [r5, #56]!
        ([0xecbd, 0xaf1c], "r5", "r5"),       // ASM: vldrh.s32 q5, [r5], #56
        ([0xfdbc, 0xaf1c], "r4", "r4"),       // ASM: vldrh.u32 q5, [r4, #56]!
        ([0xeda4, 0xae87], "r4", "r4"),       // ASM: vstrb.16 q5, [r4, #7]!
        ([0xedac, 0xbf0e], "r12", "r12"),     // ASM: vstrw.32 q5, [r12, #56]!
        ([0xec9c, 0xaf12], "r12", ""),        // ASM: vldrh.s32 q5, [r12, q1]
        ([0xfdb2, 0x1e01], "", ""),           // ASM: vldrw.u32 q0, [q1, #4]!
        ([0xee9d, 0x0fc3], "", ""),           // ASM: vshrnb.i32 q0, q1, #3
    ] {
        named(&wide(halves), Mode::Thumb, reads, writes);
    }
}

/// The second forms of the coprocessor instructions name what the first do.
#[test]
fn a_second_coprocessor_form_names_its_core_registers() {
    for (halves, reads, writes) in [
        ([0xfe1d, 0x0f70], "", "r0"),    // ASM: mrc2 p15, 0, r0, c13, c0, 3
        ([0xfe0d, 0x0770], "r0", ""),    // ASM: mcr2 p7, 0, r0, c13, c0, 3
        ([0xfc51, 0x070d], "", "r0 r1"), // ASM: mrrc2 p7, 0, r0, r1, c13
        ([0xfcb1, 0x5701], "r1", "r1"),  // ASM: ldc2 p7, c5, [r1], #4
        ([0xfe01, 0x0702], "", ""),      // ASM: cdp2 p7, 0, c0, c1, c2, 0
    ] {
        named(&wide(halves), Mode::Thumb, reads, writes);
    }
}

/// A call to a hypervisor or a monitor passes and returns `r0` to `r3`.
#[test]
fn a_firmware_call_names_the_registers_of_its_convention() {
    for word in [
        0xe140_0070_u32, // ASM: hvc #0
        0xe160_0070,     // ASM: smc #0
    ] {
        named(&word.to_le_bytes(), Mode::Arm, "r0 r1 r2 r3", "r0 r1 r2 r3");
    }
    for halves in [
        [0xf7e0, 0x8000], // ASM: hvc.w #0
        [0xf7f0, 0x8000], // ASM: smc #0
    ] {
        named(&wide(halves), Mode::Thumb, "r0 r1 r2 r3", "r0 r1 r2 r3");
    }
}

/// The A32 multiplies, saturations, parallel additions and checksums name
/// their operands.
#[test]
fn an_unmodeled_a32_computation_names_its_operands() {
    for (word, reads, writes) in [
        (0xe044_3192_u32, "r1 r2 r3 r4", "r3 r4"), // ASM: umaal r3, r4, r2, r1
        (0xe651_3f92, "r1 r2", "r3"),              // ASM: uadd8 r3, r1, r2
        (0x0651_3f92, "r1 r2 r3", "r3"),           // ASM: uadd8eq r3, r1, r2
        (0xe681_3fb2, "r1 r2", "r3"),              // ASM: sel r3, r1, r2
        (0xe681_3012, "r1 r2", "r3"),              // ASM: pkhbt r3, r1, r2
        (0xe681_3072, "r1 r2", "r3"),              // ASM: sxtab16 r3, r1, r2
        (0xe6cf_3072, "r2", "r3"),                 // ASM: uxtb16 r3, r2
        (0xe6a7_3f32, "r2", "r3"),                 // ASM: ssat16 r3, #8, r2
        (0xe6e8_3f32, "r2", "r3"),                 // ASM: usat16 r3, #8, r2
        (0xe703_0211, "r0 r1 r2", "r3"),           // ASM: smlad r3, r1, r2, r0
        (0xe703_f211, "r1 r2", "r3"),              // ASM: smuad r3, r1, r2
        (0xe703_0251, "r0 r1 r2", "r3"),           // ASM: smlsd r3, r1, r2, r0
        (0xe744_3211, "r1 r2 r3 r4", "r3 r4"),     // ASM: smlald r3, r4, r1, r2
        (0xe753_f231, "r1 r2", "r3"),              // ASM: smmulr r3, r1, r2
        (0xe753_02d1, "r0 r1 r2", "r3"),           // ASM: smmls r3, r1, r2, r0
        (0xe783_f211, "r1 r2", "r3"),              // ASM: usad8 r3, r1, r2
        (0xe102_3051, "r1 r2", "r3"),              // ASM: qadd r3, r1, r2
        (0xe123_0281, "r0 r1 r2", "r3"),           // ASM: smlawb r3, r1, r2, r0
        (0xe123_02a1, "r1 r2", "r3"),              // ASM: smulwb r3, r1, r2
        (0xe144_3281, "r1 r2 r3 r4", "r3 r4"),     // ASM: smlalbb r3, r4, r1, r2
        (0xe141_3042, "r1 r2", "r3"),              // ASM: crc32w r3, r1, r2
        (0xe14f_3000, "", "r3"),                   // ASM: mrs r3, spsr
        (0xe121_f000, "r0", ""),                   // ASM: msr cpsr_c, r0
        (0xe129_f000, "r0", ""),                   // ASM: msr cpsr_fc, r0
        (0xe128_f200, "r0", ""),                   // ASM: msr r8_fiq, r0
        (0xe100_0200, "", "r0"),                   // ASM: mrs r0, r8_usr
    ] {
        named(&word.to_le_bytes(), Mode::Arm, reads, writes);
    }
}

/// So do their T32 forms.
#[test]
fn an_unmodeled_t32_computation_names_its_operands() {
    for (halves, reads, writes) in [
        ([0xfbe2, 0x3160], "r0 r1 r2 r3", "r1 r3"), // ASM: umaal r3, r1, r2, r0
        ([0xfa81, 0xf342], "r1 r2", "r3"),          // ASM: uadd8 r3, r1, r2
        ([0xfa91, 0xf302], "r1 r2", "r3"),          // ASM: sadd16 r3, r1, r2
        ([0xfaa1, 0xf382], "r1 r2", "r3"),          // ASM: sel r3, r1, r2
        ([0xeac1, 0x0302], "r1 r2", "r3"),          // ASM: pkhbt r3, r1, r2
        ([0xfa21, 0xf382], "r1 r2", "r3"),          // ASM: sxtab16 r3, r1, r2
        ([0xfa3f, 0xf382], "r2", "r3"),             // ASM: uxtb16 r3, r2
        ([0xf322, 0x0307], "r2", "r3"),             // ASM: ssat16 r3, #8, r2
        ([0xf3a2, 0x0308], "r2", "r3"),             // ASM: usat16 r3, #8, r2
        ([0xfb21, 0x0302], "r0 r1 r2", "r3"),       // ASM: smlad r3, r1, r2, r0
        ([0xfb21, 0xf302], "r1 r2", "r3"),          // ASM: smuad r3, r1, r2
        ([0xfb31, 0x0302], "r0 r1 r2", "r3"),       // ASM: smlawb r3, r1, r2, r0
        ([0xfb61, 0x0302], "r0 r1 r2", "r3"),       // ASM: smmls r3, r1, r2, r0
        ([0xfb71, 0xf302], "r1 r2", "r3"),          // ASM: usad8 r3, r1, r2
        ([0xfbc1, 0x34c2], "r1 r2 r3 r4", "r3 r4"), // ASM: smlald r3, r4, r1, r2
        ([0xfbc1, 0x3482], "r1 r2 r3 r4", "r3 r4"), // ASM: smlalbb r3, r4, r1, r2
        ([0xfbd1, 0x34c2], "r1 r2 r3 r4", "r3 r4"), // ASM: smlsld r3, r4, r1, r2
        ([0xfa82, 0xf381], "r1 r2", "r3"),          // ASM: qadd r3, r1, r2
        ([0xfac1, 0xf3a2], "r1 r2", "r3"),          // ASM: crc32w r3, r1, r2
        ([0xfad1, 0xf3a2], "r1 r2", "r3"),          // ASM: crc32cw r3, r1, r2
        ([0xf3ff, 0x8300], "", "r3"),               // ASM: mrs r3, spsr
        ([0xf380, 0x8100], "r0", ""),               // ASM: msr cpsr_c, r0
        ([0xf380, 0x8900], "r0", ""),               // ASM: msr cpsr_fc, r0
        ([0xf390, 0x8800], "r0", ""),               // ASM: msr spsr_f, r0
        ([0xf380, 0x8820], "r0", ""),               // ASM: msr r8_fiq, r0
        ([0xf3e0, 0x8020], "", "r0"),               // ASM: mrs r0, r8_usr
        ([0xf3af, 0x8640], "", ""),                 // ASM: cpsid.w i
    ] {
        named(&wide(halves), Mode::Thumb, reads, writes);
    }
}

/// The swaps and the doubleword exclusives write what they load or their
/// status, and the block transfers of the user registers leave the stack
/// pointer of the current mode.
#[test]
fn an_unmodeled_transfer_names_its_registers() {
    for (word, reads, writes) in [
        (0xe102_0091_u32, "r1 r2", "r0"), // ASM: swp r0, r1, [r2]
        (0xe142_3091, "r1 r2", "r3"),     // ASM: swpb r3, r1, [r2]
        (0xe1b2_0f9f, "r2", "r0 r1"),     // ASM: ldrexd r0, r1, [r2]
        (0xe1a2_3f90, "r0 r1 r2", "r3"),  // ASM: strexd r3, r0, r1, [r2]
        (0xe1c1_30d0, "r1", "r3 r4"),     // ASM: ldrd with an odd first register
        (0xe1c1_10f0, "r1 r2", ""),       // ASM: strd with an odd first register
        (0xe1c1_f0d0, "r1", ""),          // ASM: ldrd with pc as its first register
        (0xe031_01b2, "r1 r2", "r0 r1"),  // ASM: ldrht r0, [r1], -r2, a reserved bit set
        (0xe8d1_2004, "r1", "r2"),        // ASM: ldm r1, {r2, sp}^
        (0xe8c1_2004, "r1 r2", ""),       // ASM: stm r1, {r2, sp}^
        (0xe8fd_8001, "sp", "r0 sp"),     // ASM: ldm sp!, {r0, pc}^
    ] {
        named(&word.to_le_bytes(), Mode::Arm, reads, writes);
    }
    for (halves, reads, writes) in [
        ([0xe8d2, 0x017f], "r2", "r0 r1"),    // ASM: ldrexd r0, r1, [r2]
        ([0xe8c2, 0x0173], "r0 r1 r2", "r3"), // ASM: strexd r3, r0, r1, [r2]
        ([0xe8d1, 0x0faf], "r1", "r0"),       // ASM: lda r0, [r1]
        ([0xe8c1, 0x0faf], "r0 r1", ""),      // ASM: stl r0, [r1]
        ([0xe8c1, 0x0fe3], "r0 r1", "r3"),    // ASM: stlex r3, r0, [r1]
        ([0xe9bd, 0xc000], "sp", "sp"),       // ASM: rfeia sp!
        ([0xe99d, 0xc000], "sp", ""),         // ASM: rfeia sp
        ([0xe82d, 0xc013], "lr", ""),         // ASM: srsdb sp!, #0x13
    ] {
        named(&wide(halves), Mode::Thumb, reads, writes);
    }
}

/// A word of no known class claims nothing.
#[test]
fn a_word_of_no_known_class_names_no_register() {
    for word in [
        0xe601_3f12_u32, // ASM: .inst 0xe6013f12, unallocated in the media space
        0xe054_3192,     // ASM: .inst 0xe0543192, unallocated beside umaal
        0xed33_097c,     // ASM: .inst 0xed33097c, a block load of halves, unallocated
        0xecb3_1902,     // ASM: .inst 0xecb31902, the same upwards
        0xec43_1912,     // ASM: .inst 0xec431912, a pair of halves, unallocated
    ] {
        named(&word.to_le_bytes(), Mode::Arm, "", "");
    }
    // ASM: .inst.w 0xfa81f372, unallocated beside uadd8
    named(&wide([0xfa81, 0xf372]), Mode::Thumb, "", "");
    // ASM: setend be
    named(&0xb658_u16.to_le_bytes(), Mode::Thumb, "", "");
}

/// A load through the thread pointer reads the register the `mrc` wrote,
/// not the argument it held before.
#[test]
fn a_load_through_the_thread_pointer_reads_no_argument() {
    let arm = lifted(Code::Arm(&[
        0xee1d_0f70, // ASM: mrc p15, 0, r0, c13, c0, 3
        0xe590_1000, // ASM: ldr r1, [r0]
        0xe1a0_0001, // ASM: mov r0, r1
        0xe12f_ff1e, // ASM: bx lr
    ]));
    let thumb = lifted(Code::Thumb(&[
        0xee1d, 0x0f70, // ASM: mrc p15, 0, r0, c13, c0, 3
        0x6801, // ASM: ldr r1, [r0]
        0x4608, // ASM: mov r0, r1
        0x4770, // ASM: bx lr
    ]));
    for text in [arm, thumb] {
        let after = text.split_once("/* asm: .inst 0xee1d0f70 */");
        assert!(after.is_some_and(|(_, rest)| rest.contains("r0")), "{text}");
        assert!(!text.contains("a1"), "{text}");
    }
}

/// No read after an unmodeled A32 word shows the constant its destination
/// held before.
#[test]
fn an_unmodeled_a32_write_ends_the_old_value() {
    for word in [
        0xee1d_3f70, // ASM: mrc p15, 0, r3, c13, c0, 3
        0xec52_3f1e, // ASM: mrrc p15, 1, r3, r2, c14
        0xe043_c192, // ASM: umaal r12, r3, r2, r1
        0xe102_3091, // ASM: swp r3, r1, [r2]
        0xe1b1_2f9f, // ASM: ldrexd r2, r3, [r1]
        0xe1a2_3f90, // ASM: strexd r3, r0, r1, [r2]
        0xe651_3f92, // ASM: uadd8 r3, r1, r2
        0xe681_3fb2, // ASM: sel r3, r1, r2
        0xe703_0211, // ASM: smlad r3, r1, r2, r0
        0xe102_3051, // ASM: qadd r3, r1, r2
        0xe141_3042, // ASM: crc32w r3, r1, r2
        0xe14f_3000, // ASM: mrs r3, spsr
    ] {
        forgets_r3(Code::Arm(&[
            0xe3a0_3005, // ASM: mov r3, #5
            word,
            0xe1a0_0003, // ASM: mov r0, r3
            0xe12f_ff1e, // ASM: bx lr
        ]));
    }
}

/// Nor does one after an unmodeled T32 instruction.
#[test]
fn an_unmodeled_t32_write_ends_the_old_value() {
    for [first, second] in [
        [0xee1d, 0x3f70], // ASM: mrc p15, 0, r3, c13, c0, 3
        [0xfbe2, 0x3160], // ASM: umaal r3, r1, r2, r0
        [0xe8d1, 0x237f], // ASM: ldrexd r2, r3, [r1]
        [0xe8c2, 0x0173], // ASM: strexd r3, r0, r1, [r2]
        [0xfa81, 0xf342], // ASM: uadd8 r3, r1, r2
        [0xfaa1, 0xf382], // ASM: sel r3, r1, r2
        [0xfb21, 0x0302], // ASM: smlad r3, r1, r2, r0
        [0xfa82, 0xf381], // ASM: qadd r3, r1, r2
        [0xfac1, 0xf3a2], // ASM: crc32w r3, r1, r2
        [0xf3ff, 0x8300], // ASM: mrs r3, spsr
    ] {
        forgets_r3(Code::Thumb(&[
            0x2305, // ASM: movs r3, #5
            first, second, 0x4618, // ASM: mov r0, r3
            0x4770, // ASM: bx lr
        ]));
    }
}

/// A rounding the engine does not model replaces the single it works on.
#[test]
fn an_unmodeled_rounding_ends_the_old_single() {
    let text = lifted(Code::Arm(&[
        0xee01_0a10, // ASM: vmov s2, r0
        0xeeb6_1ac1, // ASM: vrintz.f32 s2, s2
        0xee11_0a10, // ASM: vmov r0, s2
        0xe12f_ff1e, // ASM: bx lr
    ]));
    let after = text.split_once("/* asm: .inst 0xeeb61ac1 */");
    assert!(
        after.is_some_and(|(_, rest)| rest.contains("s2") && !rest.contains("a1")),
        "{text}"
    );
}

/// A register only an unmodeled word reads is still an argument.
#[test]
fn an_argument_only_an_unmodeled_word_reads_is_a_parameter() {
    let p = image(
        AT,
        Code::Arm(&[
            0xe650_0f91, // ASM: uadd8 r0, r0, r1
            0xe12f_ff1e, // ASM: bx lr
        ]),
    );
    let a = Analysis::compute(&p);
    let text = decompile(&p, &a, &Overlay::default(), AT).unwrap_or_default();
    assert!(text.contains("a2"), "{text}");
}

/// Returns the line that states the signature of an A32 function at [`AT`].
///
/// # Arguments
///
/// * `body` - The function's words.
fn signature(body: &[u32]) -> String {
    let p = image(AT, Code::Arm(body));
    let text = decompile(&p, &Analysis::compute(&p), &Overlay::default(), AT).unwrap_or_default();
    let line = text.lines().find(|l| l.starts_with("// signature:"));
    line.unwrap_or_default().to_owned()
}

/// The half of a conversion's destination it keeps is no argument: the
/// function takes `r0` and `s0`.
#[test]
fn the_kept_half_of_a_conversion_is_no_parameter() {
    let line = signature(&[
        0xeef3_7a40, // ASM: vcvtb.f16.f32 s15, s0
        0xee17_3a90, // ASM: vmov r3, s15
        0xe1c0_30b0, // ASM: strh r3, [r0]
        0xe12f_ff1e, // ASM: bx lr
    ]);
    assert!(line.contains("a2") && !line.contains("a3"), "{line}");
}

/// A conversion in place reads its argument, though it keeps half of the
/// register too: the function takes `s0`.
#[test]
fn a_conversion_in_place_reads_its_parameter() {
    let line = signature(&[
        0xeeb3_0a40, // ASM: vcvtb.f16.f32 s0, s0
        0xee10_0a10, // ASM: vmov r0, s0
        0xe12f_ff1e, // ASM: bx lr
    ]);
    assert!(line.contains("a1") && !line.contains("a2"), "{line}");
}

/// A base an unmodeled transfer writes back is no result: a function whose
/// only write of `r0` is one returns nothing to a caller that drops it.
#[test]
fn a_base_written_back_is_no_result() {
    let (returns, _) = returned(&[
        0xeca0_5e01, // ASM: stc p14, c5, [r0], #4
        0xe12f_ff1e, // ASM: bx lr
    ]);
    assert_eq!(returns, Some(false));
}

/// What a call to a monitor leaves in `r0` is its result, not one of the
/// function around it, and a float result set before it stands.
#[test]
fn a_firmware_call_is_no_result_of_its_own() {
    for word in [
        0xe140_0070, // ASM: hvc #0
        0xe160_0070, // ASM: smc #0
    ] {
        let (returns, _) = returned(&[
            0xe3a0_0005, // ASM: mov r0, #5
            word,
            0xe12f_ff1e, // ASM: bx lr
        ]);
        assert_eq!(returns, Some(false), "{word:#x}");
        let float = returned(&[
            0xeeb7_0a00, // ASM: vmov.f32 s0, #1.0
            word,
            0xe12f_ff1e, // ASM: bx lr
        ]);
        assert_eq!(float, (Some(true), Some(32)), "{word:#x}");
    }
}

/// `srs` stores through the stack pointer of another mode, so the frame of
/// this one is still known after it.
#[test]
fn a_store_through_another_modes_stack_pointer_keeps_the_frame() {
    let text = lifted(Code::Thumb(&[
        0xb082, // ASM: sub sp, #8
        0x9201, // ASM: str r2, [sp, #4]
        0xe82d, 0xc013, // ASM: srsdb sp!, #0x13
        0x9801, // ASM: ldr r0, [sp, #4]
        0xb002, // ASM: add sp, #8
        0x4770, // ASM: bx lr
    ]));
    assert!(text.contains("return local_4;"), "{text}");
}

/// A word under a condition may leave its destination alone, so what the
/// register held is written out before it.
#[test]
fn a_conditional_word_keeps_the_value_it_may_not_replace() {
    for word in [
        0x0e1d_3f70, // ASM: mrceq p15, 0, r3, c13, c0, 3
        0x0890_0008, // ASM: ldmeq r0, {r3}
    ] {
        let text = lifted(Code::Arm(&[
            0xe3a0_3005, // ASM: mov r3, #5
            word,
            0xe1a0_0003, // ASM: mov r0, r3
            0xe12f_ff1e, // ASM: bx lr
        ]));
        let (before, after) = text.split_once("/* asm: ").unwrap_or_default();
        assert!(before.contains("r3 = 5;"), "{text}");
        assert!(after.contains("return r3;"), "{text}");
    }
}

/// A call to a monitor takes the values its registers hold and hands others
/// back in them.
#[test]
fn a_monitor_call_ends_the_values_it_passes() {
    let text = lifted(Code::Arm(&[
        0xe3a0_0005, // ASM: mov r0, #5
        0xe160_0070, // ASM: smc #0
        0xe12f_ff1e, // ASM: bx lr
    ]));
    let (before, after) = text.split_once("/* asm: ").unwrap_or_default();
    assert!(before.contains("r0 = 5;"), "{text}");
    assert!(after.contains("return r0;"), "{text}");
}

/// A value only an unmodeled word reads is in the text, though the word's
/// line does not name the register.
#[test]
fn a_value_only_a_word_reads_is_kept() {
    let p = image(
        AT,
        Code::Arm(&[
            0xe3a0_c005, // ASM: mov r12, #5
            0xee07_cfba, // ASM: mcr p15, 0, r12, c7, c10, 5
            0xe12f_ff1e, // ASM: bx lr
        ]),
    );
    let text = decompile(&p, &Analysis::compute(&p), &Overlay::default(), AT).unwrap_or_default();
    let (before, _) = text.split_once("/* asm: ").unwrap_or_default();
    assert!(before.contains("r12 = 5;"), "{text}");
}

/// A frame pointer an unmodeled word reads still names the frame after it,
/// so a store through it replaces the one through the stack pointer.
#[test]
fn a_frame_pointer_a_word_reads_keeps_the_frame() {
    let text = lifted(Code::Thumb(&[
        0xb082, // ASM: sub sp, #8
        0x466f, // ASM: mov r7, sp
        0xee07, 0x7fba, // ASM: mcr p15, 0, r7, c7, c10, 5
        0x9101, // ASM: str r1, [sp, #4]
        0x607a, // ASM: str r2, [r7, #4]
        0x9801, // ASM: ldr r0, [sp, #4]
        0xb002, // ASM: add sp, #8
        0x4770, // ASM: bx lr
    ]));
    assert!(text.contains("return a3;"), "{text}");
}

/// A word that sets the floating-point flags, or may, ends the compare
/// before it, so a condition on them does not ask the old operands.
#[test]
fn an_unmodeled_compare_ends_the_one_before_it() {
    for word in [
        0xeeb4_1961, // ASM: vcmp.f16 s2, s3
        0x0eb4_1a61, // ASM: vcmpeq.f32 s2, s3
        0xeee1_0a10, // ASM: vmsr fpscr, r0
    ] {
        let text = lifted(Code::Arm(&[
            0xeeb4_0a60, // ASM: vcmp.f32 s0, s1
            word,
            0xeef1_fa10, // ASM: vmrs apsr_nzcv, fpscr
            0xe3a0_0000, // ASM: mov r0, #0
            0x43a0_0001, // ASM: movmi r0, #1
            0xe12f_ff1e, // ASM: bx lr
        ]));
        assert!(text.contains("/* asm: movmi r0, "), "{word:#x}: {text}");
    }
}
