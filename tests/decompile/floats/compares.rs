//! Float compares read after what they compared has changed: a store over
//! one side, or a register written out in between.

use crate::a32::thumb::replayed;
use crate::a32_image::Code;
use crate::values::overlaps::{lifted, lifted_words};
use crate::{program32, program64, runs_agree};
use borer_engine::analysis::render::{Verdict, check_generated};
use borer_engine::analysis::{Analysis, Overlay};
use borer_engine::program::{Arch, Section};

/// Where [`program32`] enters.
const ENTRY: u64 = 0x40_1000;

/// `fnstsw ax; sahf; seta al; movzx eax,al`.
const X87_GREATER: [u8; 9] = [
    0xdf, 0xe0, // ASM: fnstsw ax
    0x9e, // ASM: sahf
    0x0f, 0x97, 0xc0, // ASM: seta al
    0x0f, 0xb6, 0xc0, // ASM: movzx eax,al
];

/// Requires that a compare a later instruction ended is not what the
/// conditions after it read.
///
/// # Arguments
///
/// * `code` - A 32-bit function that compares, ends the compare and reads
///   `seta al`.
fn compare_is_gone(code: &[u8]) {
    let text = lifted(&program32(code), ENTRY);
    assert!(text.contains("/* asm: seta al */"), "{text}");
    assert!(!text.contains("isgreater"), "{text}");
    assert!(!text.contains(" > "), "{text}");
}

/// Requires that a function reads its x87 compare as the one of the double
/// at `[esp+0xc]` and the one at `[esp+0x14]`, in that order.
///
/// # Arguments
///
/// * `code` - A 32-bit function that tests whether the first is greater.
fn reads_the_compare(code: &[u8]) {
    let text = lifted(&program32(code), ENTRY);
    assert!(!text.contains("asm:"), "{text}");
    assert!(text.contains("isgreater(a3, a5)"), "{text}");
}

/// A store over an operand of an SSE compare leaves the compare the value
/// it read, in a `double`: a word of a 32-bit program holds half of it.
#[test]
fn an_sse_compare_keeps_the_double_a_store_overwrites() {
    let narrow = [
        0x8b, 0x44, 0x24, 0x04, // ASM: mov eax,[esp+4]
        0x8b, 0x4c, 0x24, 0x08, // ASM: mov ecx,[esp+8]
        0xf2, 0x0f, 0x10, 0x00, // ASM: movsd xmm0,[eax]
        0x66, 0x0f, 0x2e, 0x01, // ASM: ucomisd xmm0,[ecx]
        0xf2, 0x0f, 0x11, 0x01, // ASM: movsd [ecx],xmm0
        0x0f, 0x97, 0xc0, // ASM: seta al
        0x0f, 0xb6, 0xc0, // ASM: movzx eax,al
        0xc3, // ASM: ret
    ];
    let text = lifted(&program32(&narrow), ENTRY);
    assert!(text.contains("double tmp_1, tmp_2;"), "{text}");
    assert!(!text.contains("uint32_t tmp_"), "{text}");
    let wide = [
        0xf2, 0x0f, 0x10, 0x01, // ASM: movsd xmm0,[rcx]
        0x66, 0x0f, 0x2e, 0x02, // ASM: ucomisd xmm0,[rdx]
        0xf2, 0x0f, 0x11, 0x02, // ASM: movsd [rdx],xmm0
        0x0f, 0x97, 0xc0, // ASM: seta al
        0x0f, 0xb6, 0xc0, // ASM: movzx eax,al
        0xc3, // ASM: ret
    ];
    runs_agree(&program64(&wide), 0x1_4000_1000);
}

/// The text of each condition over an x87 compare of two parameters answers
/// as the binary does, on a NaN too: `!(a <= b)` is not what `ja` asks.
#[test]
fn each_condition_of_an_x87_compare_runs_as_the_binary_on_a_nan() {
    for set in [0x92, 0x93, 0x94, 0x95, 0x96, 0x97, 0x9a, 0x9b] {
        let p = program64(&[
            0xf2, 0x0f, 0x11, 0x44, 0x24, 0x08, // ASM: movsd [rsp+8],xmm0
            0xf2, 0x0f, 0x11, 0x4c, 0x24, 0x10, // ASM: movsd [rsp+0x10],xmm1
            0xdd, 0x44, 0x24, 0x08, // ASM: fld qword [rsp+8]
            0xdc, 0x5c, 0x24, 0x10, // ASM: fcomp qword [rsp+0x10]
            0xdf, 0xe0, // ASM: fnstsw ax
            0x9e, // ASM: sahf
            0x0f, set, 0xc0, // ASM: setcc al
            0x0f, 0xb6, 0xc0, // ASM: movzx eax,al
            0xc3, // ASM: ret
        ]);
        runs_agree(&p, 0x1_4000_1000);
        let a = Analysis::compute(&p);
        let o = Overlay::default();
        let runs = check_generated(&p, &a, &o, 0x1_4000_1000, 64, 1, 20_000).unwrap_or_default();
        assert!(
            runs.iter()
                .any(|(args, verdict)| args.contains("NAN") && *verdict == Verdict::Agrees),
            "{runs:?}"
        );
    }
}

/// A store between an x87 compare and the read of its status word leaves
/// the compare the values it read.
#[test]
fn an_x87_compare_keeps_the_double_a_store_overwrites() {
    let loaded = [
        0x8b, 0x44, 0x24, 0x04, // ASM: mov eax,[esp+4]
        0x8b, 0x4c, 0x24, 0x08, // ASM: mov ecx,[esp+8]
        0xdd, 0x00, // ASM: fld qword [eax]
        0xdc, 0x11, // ASM: fcom qword [ecx]
        0xdd, 0x19, // ASM: fstp qword [ecx]
    ];
    let code = [&loaded[..], &X87_GREATER, &[0xc3]].concat(); // ASM: ret
    let text = lifted(&program32(&code), ENTRY);
    assert!(text.contains("double tmp_1, tmp_2;"), "{text}");
    assert!(!text.contains("uint32_t tmp_"), "{text}");
    let loaded = [
        0xdd, 0x01, // ASM: fld qword [rcx]
        0xdc, 0x12, // ASM: fcom qword [rdx]
        0xdd, 0x1a, // ASM: fstp qword [rdx]
    ];
    let code = [&loaded[..], &X87_GREATER, &[0xc3]].concat(); // ASM: ret
    runs_agree(&program64(&code), 0x1_4000_1000);
}

/// A global an x87 compare reads is copied as the double the compare read,
/// though its name says nothing of its type.
#[test]
fn an_x87_compare_keeps_the_double_a_global_held() {
    let compared = [
        0x8b, 0x44, 0x24, 0x04, // ASM: mov eax,[esp+4]
        0xdd, 0x00, // ASM: fld qword [eax]
        0xdc, 0x1d, 0x00, 0x30, 0x40, 0x00, // ASM: fcomp qword [0x403000]
        0x89, 0x08, // ASM: mov [eax],ecx
    ];
    let mut p = program32(&[&compared[..], &X87_GREATER, &[0xc3]].concat()); // ASM: ret
    p.sections
        .push(Section::mapped(".data", 0x40_3000, 0x800, 8, true, false));
    let text = lifted(&p, ENTRY);
    assert!(text.contains("double tmp_1, tmp_2;"), "{text}");
    assert!(!text.contains("uint32_t tmp_"), "{text}");
}

/// A compare whose status word was read before the store needs no copy.
#[test]
fn an_x87_compare_already_read_is_not_kept() {
    let code = [
        0x8b, 0x44, 0x24, 0x04, // ASM: mov eax,[esp+4]
        0x8b, 0x4c, 0x24, 0x08, // ASM: mov ecx,[esp+8]
        0xdd, 0x00, // ASM: fld qword [eax]
        0xdc, 0x11, // ASM: fcom qword [ecx]
        0xdf, 0xe0, // ASM: fnstsw ax
        0xdd, 0x19, // ASM: fstp qword [ecx]
        0x33, 0xc0, // ASM: xor eax,eax
        0xc3, // ASM: ret
    ];
    let text = lifted(&program32(&code), ENTRY);
    assert!(!text.contains("tmp_"), "{text}");
}

/// A compare whose outcome nothing fetches, as one used for its pop, needs no
/// copy either.
#[test]
fn a_compare_nothing_reads_is_not_kept() {
    let popped = [
        0x8b, 0x44, 0x24, 0x04, // ASM: mov eax,[esp+4]
        0x8b, 0x4c, 0x24, 0x08, // ASM: mov ecx,[esp+8]
        0x8b, 0x54, 0x24, 0x0c, // ASM: mov edx,[esp+0xc]
        0xdd, 0x00, // ASM: fld qword [eax]
        0xdc, 0x19, // ASM: fcomp qword [ecx]
        0xc7, 0x02, 0x07, 0x00, 0x00, 0x00, // ASM: mov dword [edx],7
        0xc3, // ASM: ret
    ];
    let text = lifted(&program32(&popped), ENTRY);
    assert!(text.contains(" = 7;"), "{text}");
    assert!(!text.contains("tmp_"), "{text}");
    let single = [
        0xed90_0a00, // ASM: vldr s0, [r0]
        0xeeb4_0a60, // ASM: vcmp.f32 s0, s1
        0xe580_1000, // ASM: str r1, [r0]
        0xe3a0_0000, // ASM: mov r0, #0
        0xe12f_ff1e, // ASM: bx lr
    ];
    let text = lifted_words(Arch::Arm, &single);
    assert!(text.contains(" = a2;"), "{text}");
    assert!(!text.contains("tmp_"), "{text}");
}

/// A compare no instruction of its block fetches is not copied for the next
/// block, which could not read the copy: the text would call `fabs` for nothing.
#[test]
fn a_compare_its_block_does_not_read_is_not_kept() {
    let code = [
        0xdd, 0x01, // ASM: fld qword [rcx]
        0xd9, 0xe1, // ASM: fabs
        0xdc, 0x1a, // ASM: fcomp qword [rdx]
        0x4c, 0x89, 0x01, // ASM: mov [rcx],r8
        0x4d, 0x85, 0xc0, // ASM: test r8,r8
        0x74, 0x03, // ASM: je past the ret
        0x31, 0xc0, // ASM: xor eax,eax
        0xc3, // ASM: ret
        0xb8, 0x01, 0x00, 0x00, 0x00, // ASM: mov eax,1
        0xc3, // ASM: ret
    ];
    let text = lifted(&program64(&code), 0x1_4000_1000);
    assert!(text.contains(" = a3;"), "{text}");
    assert!(!text.contains("tmp_"), "{text}");
    assert!(!text.contains("fabs"), "{text}");
}

/// An x87 compare through a register the text writes out before the status
/// word is read keeps what it read through the old one.
#[test]
fn an_x87_compare_keeps_what_a_written_out_register_pointed_at() {
    let powers = [
        0x0f, 0xaf, 0xc9, // ASM: imul ecx,ecx
        0x0f, 0xaf, 0xc9, // ASM: imul ecx,ecx
        0x0f, 0xaf, 0xc9, // ASM: imul ecx,ecx
        0x0f, 0xaf, 0xc9, // ASM: imul ecx,ecx
    ];
    let compared = [
        0x8b, 0x44, 0x24, 0x04, // ASM: mov eax,[esp+4]
        0xdd, 0x00, // ASM: fld qword [eax]
        0xdc, 0x19, // ASM: fcomp qword [ecx]
    ];
    let summed = [
        0x03, 0xc1, // ASM: add eax,ecx
        0xc3, // ASM: ret
    ];
    let code = [&powers[..], &compared, &powers, &X87_GREATER, &summed].concat();
    let text = lifted(&program32(&code), ENTRY);
    let kept = text.find("= *(double*)ecx;").expect(&text);
    let rewritten = text.rfind("ecx = ecx * ecx").expect(&text);
    assert!(kept < rewritten, "{text}");
    assert!(text.contains("isgreater(*(double*)a2, tmp_1)"), "{text}");
}

/// A call and an instruction that loads the x87 state write the status word
/// over, so the `fnstsw` after one does not answer for the compare before.
#[test]
fn an_x87_compare_ends_where_the_status_word_is_replaced() {
    let replaced: [&[u8]; 3] = [
        &[0xff, 0xd1],       // ASM: call ecx
        &[0x0f, 0xae, 0x09], // ASM: fxrstor [ecx]
        &[0x0f, 0xae, 0x29], // ASM: xrstor [ecx]
    ];
    let compared = [
        0x8b, 0x44, 0x24, 0x04, // ASM: mov eax,[esp+4]
        0x8b, 0x4c, 0x24, 0x08, // ASM: mov ecx,[esp+8]
        0xdd, 0x00, // ASM: fld qword [eax]
        0xdc, 0x58, 0x08, // ASM: fcomp qword [eax+8]
    ];
    for by in replaced {
        compare_is_gone(&[&compared[..], by, &X87_GREATER, &[0xc3]].concat()); // ASM: ret
    }
}

/// An x87 compare outlives a call to a function that only returns, which the
/// text leaves out.
///
/// A store over an operand before the call ends it: no copy of what it read
/// reaches the block after the call.
#[test]
fn an_x87_compare_crosses_a_call_the_text_leaves_out() {
    let compared = [
        0xdd, 0x01, // ASM: fld qword [rcx]
        0xdc, 0x1a, // ASM: fcomp qword [rdx]
    ];
    let stored = [0x4c, 0x89, 0x02]; // ASM: mov [rdx],r8
    let called = [0xe8, 0x0a, 0x00, 0x00, 0x00]; // ASM: call past the ret
    let returns = [
        0xc3, // ASM: ret
        0xc3, // ASM: ret
    ];
    let code = [&compared[..], &called, &X87_GREATER, &returns].concat();
    let text = runs_agree(&program64(&code), 0x1_4000_1000);
    assert!(
        text.contains("return *(double*)a1 > *(double*)a2;"),
        "{text}"
    );
    let code = [&compared[..], &stored, &called, &X87_GREATER, &returns].concat();
    let text = lifted(&program64(&code), 0x1_4000_1000);
    assert!(text.contains("/* asm: seta al */"), "{text}");
    assert!(!text.contains("isgreater"), "{text}");
    assert!(!text.contains("tmp_"), "{text}");
}

/// `sahf` reads `ah`: loaded with anything but the status word, it says
/// nothing of the compare before it.
///
/// The third product is written out into `eax`, the name the status word had:
/// the text then reads `ah` alike for both.
#[test]
fn sahf_of_another_byte_is_not_the_compare() {
    let compared = [
        0x8b, 0x4c, 0x24, 0x04, // ASM: mov ecx,[esp+4]
        0x8b, 0x74, 0x24, 0x08, // ASM: mov esi,[esp+8]
        0xdd, 0x01, // ASM: fld qword [ecx]
        0xdc, 0x59, 0x08, // ASM: fcomp qword [ecx+8]
    ];
    let loaded = [0x8b, 0x06]; // ASM: mov eax,[esi]
    let written_out = [
        0xdf, 0xe0, // ASM: fnstsw ax
        0x89, 0x01, // ASM: mov [ecx],eax
        0x89, 0x41, 0x04, // ASM: mov [ecx+4],eax
        0x8b, 0x06, // ASM: mov eax,[esi]
        0x0f, 0xaf, 0xc0, // ASM: imul eax,eax
        0x0f, 0xaf, 0xc0, // ASM: imul eax,eax
        0x0f, 0xaf, 0xc0, // ASM: imul eax,eax
    ];
    let greater = [
        0x9e, // ASM: sahf
        0x0f, 0x97, 0xc0, // ASM: seta al
        0x0f, 0xb6, 0xc0, // ASM: movzx eax,al
        0xc3, // ASM: ret
    ];
    for ah in [&loaded[..], &written_out] {
        compare_is_gone(&[&compared[..], ah, &greater].concat());
    }
}

/// `ah` hands an x87 compare to the block that reads it, whether a store
/// writes `eax` out before the branch, after it or not at all.
#[test]
fn a_later_block_reads_the_compare_ah_holds() {
    let compared = [
        0x8b, 0x4c, 0x24, 0x04, // ASM: mov ecx,[esp+4]
        0x8b, 0x54, 0x24, 0x08, // ASM: mov edx,[esp+8]
        0xdd, 0x44, 0x24, 0x0c, // ASM: fld qword [esp+0xc]
        0xdc, 0x5c, 0x24, 0x14, // ASM: fcomp qword [esp+0x14]
        0xdf, 0xe0, // ASM: fnstsw ax
    ];
    let stored = [
        0x89, 0x01, // ASM: mov [ecx],eax
        0x89, 0x41, 0x04, // ASM: mov [ecx+4],eax
    ];
    let branched = [
        0x85, 0xd2, // ASM: test edx,edx
        0x74, 0x01, // ASM: je past the ret
        0xc3, // ASM: ret
    ];
    let greater = [
        0x9e, // ASM: sahf
        0x0f, 0x97, 0xc0, // ASM: seta al
        0x0f, 0xb6, 0xc0, // ASM: movzx eax,al
        0xc3, // ASM: ret
    ];
    for (before, after) in [(&[][..], &[][..]), (&stored, &[]), (&[], &stored)] {
        reads_the_compare(&[&compared[..], before, &branched, after, &greater].concat());
    }
}

/// `ah` hands an x87 compare to one block while a second, which another
/// path leads to as well, has the text write `eax` out. The first still
/// reads the status word itself, not the name it was given.
#[test]
fn a_later_block_reads_the_compare_ah_holds_beside_a_join() {
    reads_the_compare(&[
        0x8b, 0x4c, 0x24, 0x04, // ASM: mov ecx,[esp+4]
        0x8b, 0x54, 0x24, 0x08, // ASM: mov edx,[esp+8]
        0x33, 0xc0, // ASM: xor eax,eax
        0x85, 0xc9, // ASM: test ecx,ecx
        0x74, 0x16, // ASM: je to the test
        0xdd, 0x44, 0x24, 0x0c, // ASM: fld qword [esp+0xc]
        0xdc, 0x5c, 0x24, 0x14, // ASM: fcomp qword [esp+0x14]
        0xdf, 0xe0, // ASM: fnstsw ax
        0x85, 0xd2, // ASM: test edx,edx
        0x74, 0x08, // ASM: je to the test
        0x9e, // ASM: sahf
        0x0f, 0x97, 0xc0, // ASM: seta al
        0x0f, 0xb6, 0xc0, // ASM: movzx eax,al
        0xc3, // ASM: ret
        0xf6, 0xc4, 0x01, // ASM: test ah,1
        0x0f, 0x95, 0xc0, // ASM: setne al
        0x0f, 0xb6, 0xc0, // ASM: movzx eax,al
        0xc3, // ASM: ret
    ]);
}

/// Two reads of the status word are two values: a register that keeps the
/// first does not answer for the compare the second one read.
#[test]
fn a_kept_status_word_is_not_the_one_read_after_it() {
    let start = [
        0x8b, 0x4c, 0x24, 0x04, // ASM: mov ecx,[esp+4]
        0x33, 0xc0, // ASM: xor eax,eax
        0xdd, 0x01, // ASM: fld qword [ecx]
        0xdc, 0x59, 0x08, // ASM: fcomp qword [ecx+8]
        0xdf, 0xe0, // ASM: fnstsw ax
        0x8b, 0xd0, // ASM: mov edx,eax
        0xdd, 0x01, // ASM: fld qword [ecx]
        0xdc, 0x59, 0x10, // ASM: fcomp qword [ecx+0x10]
        0xdf, 0xe0, // ASM: fnstsw ax
    ];
    let tested = [
        0xf6, 0xc6, 0x41, // ASM: test dh,0x41
        0x0f, 0x95, 0xc0, // ASM: setne al
        0x0f, 0xb6, 0xc0, // ASM: movzx eax,al
        0xc3, // ASM: ret
    ];
    let text = lifted(&program32(&[&start[..], &tested].concat()), ENTRY);
    assert!(text.contains("fpu_status()"), "{text}");
    for compare in ["isgreater", "isless", " > ", " <= "] {
        assert!(!text.contains(compare), "{text}");
    }
    let restored = [
        0x8b, 0xc2, // ASM: mov eax,edx
        0x9e, // ASM: sahf
        0x0f, 0x97, 0xc0, // ASM: seta al
        0x0f, 0xb6, 0xc0, // ASM: movzx eax,al
        0xc3, // ASM: ret
    ];
    compare_is_gone(&[&start[..], &restored].concat());
}

/// A status word, or a byte `lahf` read, that a register keeps is written out
/// before the next one is read.
///
/// Both print the same, so a line that held the two would compare a value with
/// itself. `sahf` still restores the compare the later one holds.
#[test]
fn two_reads_of_the_status_word_never_share_a_line() {
    let words = [
        0x8b, 0x4c, 0x24, 0x04, // ASM: mov ecx,[esp+4]
        0x33, 0xc0, // ASM: xor eax,eax
        0xdd, 0x01, // ASM: fld qword [ecx]
        0xdc, 0x59, 0x08, // ASM: fcomp qword [ecx+8]
        0xdf, 0xe0, // ASM: fnstsw ax
        0x8b, 0xd0, // ASM: mov edx,eax
        0xdd, 0x01, // ASM: fld qword [ecx]
        0xdc, 0x59, 0x10, // ASM: fcomp qword [ecx+0x10]
        0xdf, 0xe0, // ASM: fnstsw ax
    ];
    let bytes = [
        0x8b, 0x4c, 0x24, 0x04, // ASM: mov ecx,[esp+4]
        0x33, 0xc0, // ASM: xor eax,eax
        0x0f, 0x2e, 0x01, // ASM: ucomiss xmm0,[ecx]
        0x9f, // ASM: lahf
        0x8b, 0xd0, // ASM: mov edx,eax
        0x0f, 0x2e, 0x41, 0x04, // ASM: ucomiss xmm0,[ecx+4]
        0x9f, // ASM: lahf
    ];
    let equal = [
        0x3b, 0xc2, // ASM: cmp eax,edx
        0x0f, 0x94, 0xc0, // ASM: sete al
        0x0f, 0xb6, 0xc0, // ASM: movzx eax,al
        0xc3, // ASM: ret
    ];
    let on_the_stack = [
        0x8b, 0x4c, 0x24, 0x04, // ASM: mov ecx,[esp+4]
        0x83, 0xec, 0x08, // ASM: sub esp,8
        0x33, 0xc0, // ASM: xor eax,eax
        0xdd, 0x01, // ASM: fld qword [ecx]
        0xdc, 0x59, 0x08, // ASM: fcomp qword [ecx+8]
        0xdf, 0xe0, // ASM: fnstsw ax
        0x89, 0x04, 0x24, // ASM: mov [esp],eax
        0xdd, 0x01, // ASM: fld qword [ecx]
        0xdc, 0x59, 0x10, // ASM: fcomp qword [ecx+0x10]
        0xdf, 0xe0, // ASM: fnstsw ax
        0x3b, 0x04, 0x24, // ASM: cmp eax,[esp]
        0x0f, 0x94, 0xc0, // ASM: sete al
        0x0f, 0xb6, 0xc0, // ASM: movzx eax,al
        0x83, 0xc4, 0x08, // ASM: add esp,8
        0xc3, // ASM: ret
    ];
    for (code, read) in [
        ([&words[..], &equal].concat(), "fpu_status()"),
        ([&bytes[..], &equal].concat(), "lahf()"),
        (on_the_stack.to_vec(), "fpu_status()"),
    ] {
        let text = lifted(&program32(&code), ENTRY);
        let lines: Vec<&str> = text.lines().filter(|line| line.contains(read)).collect();
        assert_eq!(lines.len(), 2, "{text}");
        let (kept, _) = lines[0].split_once(" = ").expect(&text);
        assert!(lines[1].contains(&format!(" == {}", kept.trim())), "{text}");
        assert_eq!(text.matches(read).count(), 2, "{text}");
    }
    let greater = [
        0x9e, // ASM: sahf
        0x0f, 0x97, 0xc0, // ASM: seta al
        0x0f, 0xb6, 0xc0, // ASM: movzx eax,al
        0x03, 0xc2, // ASM: add eax,edx
        0xc3, // ASM: ret
    ];
    for reads in [&words[..], &bytes] {
        let text = lifted(&program32(&[reads, &greater].concat()), ENTRY);
        assert!(!text.contains("asm:"), "{text}");
        assert!(text.contains("isgreater("), "{text}");
    }
}

/// A status word a register keeps over a call is written out before the
/// call, which leaves a status word of its own.
#[test]
fn a_status_word_kept_over_a_call_is_read_before_it() {
    let mut code = vec![
        0x8b, 0x4c, 0x24, 0x04, // ASM: mov ecx,[esp+4]
        0x53, // ASM: push ebx
        0x33, 0xc0, // ASM: xor eax,eax
        0xdd, 0x01, // ASM: fld qword [ecx]
        0xdc, 0x59, 0x08, // ASM: fcomp qword [ecx+8]
        0xdf, 0xe0, // ASM: fnstsw ax
        0x8b, 0xd8, // ASM: mov ebx,eax
        0xe8, 0x0b, 0x00, 0x00, 0x00, // ASM: call 0x401020
        0x8b, 0xc3, // ASM: mov eax,ebx
        0x5b, // ASM: pop ebx
        0xc3, // ASM: ret
    ];
    code.resize(0x20, 0xcc);
    code.extend([
        0xb8, 0x01, 0x00, 0x00, 0x00, // ASM: mov eax,1
        0xc3, // ASM: ret
    ]);
    let text = lifted(&program32(&code), ENTRY);
    let read = text.find("fpu_status()").expect(&text);
    let call = text.find("sub_401020(").expect(&text);
    assert!(read < call, "{text}");
    assert_eq!(text.matches("fpu_status()").count(), 1, "{text}");
}

/// A status word a register keeps is written out before an instruction left as
/// assembly writes another over it.
#[test]
fn a_status_word_kept_over_an_fxam_is_read_before_it() {
    let code = [
        0x8b, 0x4c, 0x24, 0x04, // ASM: mov ecx,[esp+4]
        0x33, 0xc0, // ASM: xor eax,eax
        0xdd, 0x01, // ASM: fld qword [ecx]
        0xdc, 0x51, 0x08, // ASM: fcom qword [ecx+8]
        0xdf, 0xe0, // ASM: fnstsw ax
        0x8b, 0xc8, // ASM: mov ecx,eax
        0xd9, 0xe5, // ASM: fxam
        0xdf, 0xe0, // ASM: fnstsw ax
        0xdd, 0xd8, // ASM: fstp st0
        0x8b, 0xc1, // ASM: mov eax,ecx
        0xc3, // ASM: ret
    ];
    let text = lifted(&program32(&code), ENTRY);
    let read = text.find("fpu_status()").expect(&text);
    let written = text.find("asm: fxam").expect(&text);
    assert!(read < written, "{text}");
}

/// A store between `vcmp` and `vmrs` leaves the compare the single it
/// read, and so does an operand written out there, in a register that
/// carries no argument and so is read by its own name.
///
/// The replay compares no block with a float move, so only the lift is held
/// against the emulator.
#[test]
fn a_vfp_compare_keeps_what_changes_before_it_is_read() {
    let stored = [
        0xed90_0a00, // ASM: vldr s0, [r0]
        0xeeb4_0a60, // ASM: vcmp.f32 s0, s1
        0xe580_1000, // ASM: str r1, [r0]
        0xeef1_fa10, // ASM: vmrs APSR_nzcv, fpscr
        0xe3a0_0000, // ASM: mov r0, #0
        0xc3a0_0001, // ASM: movgt r0, #1
        0xe12f_ff1e, // ASM: bx lr
    ];
    let mut doubled = vec![0xeeb4_8a68]; // ASM: vcmp.f32 s16, s17
    doubled.extend([0xee78_8aa8; 8]); // ASM: vadd.f32 s17, s17, s17
    doubled.extend([
        0xeef1_fa10, // ASM: vmrs APSR_nzcv, fpscr
        0xee18_0a90, // ASM: vmov r0, s17
        0xc3a0_0001, // ASM: movgt r0, #1
        0xe12f_ff1e, // ASM: bx lr
    ]);
    for (code, copied) in [(&stored[..], "float tmp_"), (&doubled, " = s17;")] {
        replayed(Code::Arm(code));
        let text = lifted_words(Arch::Arm, code);
        assert!(text.contains(copied), "{text}");
    }
}

/// A single that comes in a core register is compared as the float its bits
/// are: the text declares the parameter an integer, which C would convert.
#[test]
fn a_vfp_compare_reads_a_core_register_by_its_bits() {
    let code = [
        0xee00_0a10, // ASM: vmov s0, r0
        0xeeb4_0a60, // ASM: vcmp.f32 s0, s1
        0xe3a0_0000, // ASM: mov r0, #0
        0xeef1_fa10, // ASM: vmrs APSR_nzcv, fpscr
        0xc3a0_0001, // ASM: movgt r0, #1
        0xe12f_ff1e, // ASM: bx lr
    ];
    replayed(Code::Arm(&code));
    let text = lifted_words(Arch::Arm, &code);
    assert!(text.contains("isgreater(*(float*)&a1, a3)"), "{text}");
}

/// `vmrs` after a compare the lifter leaves as assembly does not read the
/// compare before it.
#[test]
fn a_vfp_compare_left_as_assembly_ends_the_one_before() {
    let text = lifted_words(
        Arch::Arm,
        &[
            0xeeb4_0a60, // ASM: vcmp.f32 s0, s1
            0xe350_0000, // ASM: cmp r0, #0
            0x1eb4_1a61, // ASM: vcmpne.f32 s2, s3
            0xeef1_fa10, // ASM: vmrs APSR_nzcv, fpscr
            0xe3a0_0000, // ASM: mov r0, #0
            0xc3a0_0001, // ASM: movgt r0, #1
            0xe12f_ff1e, // ASM: bx lr
        ],
    );
    assert!(!text.contains("isgreater"), "{text}");
    assert_eq!(text.matches("/* asm: ").count(), 2, "{text}");
}
