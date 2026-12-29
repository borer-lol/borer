//! The `float` or `double` a 64-bit function hands back in `xmm0`.
//!
//! It is read off the exits that return normally (an error exit that
//! calls a handler and an exit that hands the argument back past scratch
//! work in `eax` beside them), or stated by the function's declaration
//! whatever its body seems to say: the type library's row for its name, or
//! its debug information. The bodies are the shapes of `msvcrt.dll`'s math.

#![expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]

use std::collections::BTreeMap;

use borer_engine::analysis::decompile::decompile;
use borer_engine::analysis::protos::{Var, VarKey};
use borer_engine::analysis::render::check_generated;
use borer_engine::analysis::utypes::{UserType, parse_type};
use borer_engine::analysis::{Analysis, Overlay};
use borer_engine::dwarf::{Extent, Subprogram};
use borer_engine::program::{Program, Symbol, SymbolKind};

use crate::decompiled::{decompiled, program64, program64_with_data, replays_clean, runs_agree};

/// The single a function leaves in `xmm0` on its exits that return
/// normally is its result, though another exit ends calling the error
/// handler that returns the float for it.
///
/// `ceilf` hands a NaN to its handler and returns what the handler
/// returns: `ucomiss xmm0,xmm0; jp E; addss xmm0,xmm0; ret; E: call H;
/// ret`, which nothing calls, returns a `float` from both exits, and so
/// does the handler `mulss xmm0,xmm0; ret` it calls in tail position.
#[test]
fn an_exit_calling_an_error_handler_keeps_the_float_result() {
    let mut code = vec![
        0x48, 0x83, 0xec, 0x28, // ASM: sub rsp,0x28
        0x0f, 0x2e, 0xc0, // ASM: ucomiss xmm0,xmm0
        0x7a, 0x09, // ASM: jp 0x140001012
        0xf3, 0x0f, 0x58, 0xc0, // ASM: addss xmm0,xmm0
        0x48, 0x83, 0xc4, 0x28, // ASM: add rsp,0x28
        0xc3, // ASM: ret
        0xe8, 0x29, 0x00, 0x00, 0x00, // ASM: call 0x140001040
        0x48, 0x83, 0xc4, 0x28, // ASM: add rsp,0x28
        0xc3, // ASM: ret
    ];
    code.resize(0x40, 0xcc);
    code.extend_from_slice(&[
        0xf3, 0x0f, 0x59, 0xc0, // ASM: mulss xmm0,xmm0
        0xc3, // ASM: ret
    ]);
    let p = program64(&code);
    let a = Analysis::compute(&p);
    let widths = [0x1_4000_1000, 0x1_4000_1040].map(|e| a.function(e).and_then(|f| f.ret_float));
    assert_eq!(widths, [Some(32), Some(32)]);
    let text = decompile(&p, &a, &Overlay::default(), 0x1_4000_1000).unwrap_or_default();
    assert!(text.contains("// signature: float "), "{text}");
    assert!(text.contains("return sub_140001040("), "{text}");
    assert!(!text.contains("return;"), "{text}");
    replays_clean(&p, &a, &[0x1_4000_1000, 0x1_4000_1040]);
}

/// `_copysignf` as `msvcrt.dll` has it: the two singles' bits are
/// compared in `eax`, and the first comes back as it was or negated.
const COPYSIGNF: [u8; 39] = [
    0xf3, 0x0f, 0x11, 0x44, 0x24, 0x08, // ASM: movss [rsp+8],xmm0
    0x8b, 0x4c, 0x24, 0x08, // ASM: mov ecx,[rsp+8]
    0xf3, 0x0f, 0x11, 0x4c, 0x24, 0x08, // ASM: movss [rsp+8],xmm1
    0x8b, 0x44, 0x24, 0x08, // ASM: mov eax,[rsp+8]
    0x33, 0xc1, // ASM: xor eax,ecx
    0x7d, 0x0e, // ASM: jge 0x140001026
    0x0f, 0xba, 0xf9, 0x1f, // ASM: btc ecx,0x1f
    0x89, 0x4c, 0x24, 0x08, // ASM: mov [rsp+8],ecx
    0xf3, 0x0f, 0x10, 0x44, 0x24, 0x08, // ASM: movss xmm0,[rsp+8]
    0xc3, // ASM: ret
];

/// The `xor eax, ecx` of [`COPYSIGNF`] is scratch, not the result.
///
/// The exit it reaches hands the argument back in `xmm0` untouched, the
/// other exit loads the negated single into `xmm0`, so the function
/// returns a `float`, never `eax`.
#[test]
fn a_scratch_eax_beside_the_float_argument_is_no_result() {
    let p = program64(&COPYSIGNF);
    let a = Analysis::compute(&p);
    let f = a.function(0x1_4000_1000).map(|f| f.ret_float);
    assert_eq!(f, Some(Some(32)));
    let text = decompile(&p, &a, &Overlay::default(), 0x1_4000_1000).unwrap_or_default();
    assert!(text.contains("// signature: float "), "{text}");
    assert!(text.contains("var1 = a1;"), "{text}");
    assert!(text.contains("return var1;"), "{text}");
    replays_clean(&p, &a, &[0x1_4000_1000]);
}

/// A write of `eax` nearest an exit is the result where `xmm0` holds no
/// float argument.
///
/// That is after the function wrote `xmm0` (`movss xmm0,[rcx]; comiss
/// xmm0,xmm1; jbe R; xor eax,eax; R: ret`), or in a function that never
/// reads `xmm0` before writing it (`mov eax,[rdx]; test eax,eax; je R;
/// movss xmm0,[rcx]; R: ret`).
#[test]
fn eax_written_where_xmm0_holds_no_argument_decides_against_a_float() {
    let written_first = [
        0xf3, 0x0f, 0x10, 0x01, // ASM: movss xmm0,[rcx]
        0x0f, 0x2f, 0xc1, // ASM: comiss xmm0,xmm1
        0x76, 0x03, // ASM: jbe 0x14000100c
        0x31, 0xc0, // ASM: xor eax,eax
        0xc3, // ASM: ret
        0xc3, // ASM: ret
    ];
    let no_argument = [
        0x8b, 0x02, // ASM: mov eax,[rdx]
        0x85, 0xc0, // ASM: test eax,eax
        0x74, 0x04, // ASM: je 0x14000100a
        0xf3, 0x0f, 0x10, 0x01, // ASM: movss xmm0,[rcx]
        0xc3, // ASM: ret
    ];
    for code in [&written_first[..], &no_argument[..]] {
        let a = Analysis::compute(&program64(code));
        let f = a.function(0x1_4000_1000).map(|f| f.ret_float);
        assert_eq!(f, Some(None), "{code:02x?}");
    }
}

/// An `atof` shape: the double comes from the record a callee returns a
/// pointer to, and a stack-cookie check sits between that load and the
/// `ret`, so no exit's nearest write shows the float.
///
/// `sub rsp,0x28; call P; movsd xmm0,[rax+0x10]; call C; add rsp,0x28;
/// ret`, with `P` = `lea rax,[rcx+8]; ret` and `C` = `cmp rcx,rdx; jne F;
/// ret; F: int3`.
///
/// # Arguments
///
/// * `name` - The export the entry is named, if any.
fn atof_shape(name: Option<&str>) -> Program {
    let mut code = vec![
        0x48, 0x83, 0xec, 0x28, // ASM: sub rsp,0x28
        0xe8, 0x37, 0x00, 0x00, 0x00, // ASM: call 0x140001040
        0xf2, 0x0f, 0x10, 0x40, 0x10, // ASM: movsd xmm0,[rax+0x10]
        0xe8, 0x4d, 0x00, 0x00, 0x00, // ASM: call 0x140001060
        0x48, 0x83, 0xc4, 0x28, // ASM: add rsp,0x28
        0xc3, // ASM: ret
    ];
    code.resize(0x40, 0xcc);
    code.extend_from_slice(&[
        0x48, 0x8d, 0x41, 0x08, // ASM: lea rax,[rcx+8]
        0xc3, // ASM: ret
    ]);
    code.resize(0x60, 0xcc);
    code.extend_from_slice(&[
        0x48, 0x3b, 0xca, // ASM: cmp rcx,rdx
        0x75, 0x01, // ASM: jne 0x140001066
        0xc3, // ASM: ret
        0xcc, // ASM: int3
    ]);
    let mut p = program64(&code);
    p.symbols = name
        .map(|n| Symbol {
            name: n.to_owned(),
            addr: 0x1_4000_1000,
            kind: SymbolKind::Export,
        })
        .into_iter()
        .collect();
    p
}

/// A function declared to return a `double` returns the double in `xmm0`.
///
/// The type library's `atof` returns it, not the pointer its last call
/// left in `rax`; a function the debug information declares so does too,
/// and the body alone proves nothing.
#[test]
fn a_declared_double_is_the_result_whatever_the_body_shows() {
    let p = atof_shape(Some("atof"));
    let a = Analysis::compute(&p);
    let f = a.function(0x1_4000_1000).map(|f| f.ret_float);
    assert_eq!(f, Some(Some(64)));
    let text = decompile(&p, &a, &Overlay::default(), 0x1_4000_1000).unwrap_or_default();
    assert!(text.contains("// signature: double atof("), "{text}");
    assert!(text.contains("(double*)"), "{text}");
    assert!(!text.contains("return sub_140001040("), "{text}");
    replays_clean(&p, &a, &[0x1_4000_1000]);
    let mut p = atof_shape(None);
    p.debug_functions.push(Subprogram {
        low_pc: 0x1_4000_1000,
        name: "parse".to_owned(),
        extent: Extent::Whole,
        parameters: Vec::new(),
        return_type: Some("double".to_owned()),
        locals: BTreeMap::new(),
    });
    let f = Analysis::compute(&p)
        .function(0x1_4000_1000)
        .map(|f| f.ret_float);
    assert_eq!(f, Some(Some(64)));
    let f = Analysis::compute(&atof_shape(None))
        .function(0x1_4000_1000)
        .map(|f| f.ret_float);
    assert_eq!(f, Some(None));
}

/// A declaration that states an integer result outweighs a body that
/// looks like a float's: [`COPYSIGNF`] exported as `_isnanf`, which the
/// type library declares to return an `int`, hands back no float.
#[test]
fn a_declared_integer_is_no_float_result() {
    let mut p = program64(&COPYSIGNF);
    p.symbols = vec![Symbol {
        name: "_isnanf".to_owned(),
        addr: 0x1_4000_1000,
        kind: SymbolKind::Export,
    }];
    let f = Analysis::compute(&p)
        .function(0x1_4000_1000)
        .map(|f| f.ret_float);
    assert_eq!(f, Some(None));
}

/// `tanf`'s tail as `msvcrt.dll` has it: the kernel's `double` is negated
/// on one path by a sign mask loaded into `xmm5`, then narrowed to the
/// result.
const TANF_TAIL: [u8; 40] = [
    0x48, 0x83, 0xec, 0x28, // ASM: sub rsp,0x28
    0x89, 0x54, 0x24, 0x20, // ASM: mov [rsp+0x20],edx
    0xe8, 0x33, 0x00, 0x00, 0x00, // ASM: call 0x140001040
    0xf2, 0x0f, 0x10, 0x2d, 0xeb, 0x00, 0x00, 0x00, // ASM: movsd xmm5,[rip+0xeb]
    0x83, 0x7c, 0x24, 0x20, 0x00, // ASM: cmp dword [rsp+0x20],0
    0x74, 0x03, // ASM: je 0x14000101f
    0x0f, 0x57, 0xc5, // ASM: xorps xmm0,xmm5
    0xf2, 0x0f, 0x5a, 0xc0, // ASM: cvtsd2ss xmm0,xmm0
    0x48, 0x83, 0xc4, 0x28, // ASM: add rsp,0x28
    0xc3, // ASM: ret
];

/// A caller that reads `xmm0` after a branch past the call still takes the
/// callee's `double`, and the sign mask it loaded into a register negates
/// that `double`.
///
/// [`TANF_TAIL`] tests a flag before either path reads the result, so the
/// scan after the call follows both ways; the mask in `xmm5` is a known
/// constant, so `xorps` is the negation, not a vector of integer bits.
#[test]
fn a_result_read_past_a_branch_is_a_float() {
    let mut code = TANF_TAIL.to_vec();
    code.resize(0x40, 0xcc);
    code.extend_from_slice(&[
        0xf2, 0x0f, 0x59, 0xc0, // ASM: mulsd xmm0,xmm0
        0xc3, // ASM: ret
    ]);
    code.resize(0x100, 0xcc);
    code.extend_from_slice(&[0, 0, 0, 0, 0, 0, 0, 0x80, 0, 0, 0, 0, 0, 0, 0, 0]);
    let p = program64(&code);
    let a = Analysis::compute(&p);
    assert_eq!(
        a.function(0x1_4000_1040).and_then(|f| f.ret_float),
        Some(64)
    );
    let text = decompile(&p, &a, &Overlay::default(), 0x1_4000_1000).unwrap_or_default();
    assert!(text.contains("double sub_140001040("), "{text}");
    assert!(text.contains("= -var"), "{text}");
    assert!(!text.contains("u64x2"), "{text}");
    replays_clean(&p, &a, &[0x1_4000_1000, 0x1_4000_1040]);
}

/// `acosf`'s sign flip as `msvcrt.dll` has it: a broadcast single sign
/// mask from memory over a copy of the argument.
const ACOSF_FLIP: [u8; 18] = [
    0x0f, 0x28, 0xe0, // ASM: movaps xmm4,xmm0
    0x85, 0xd2, // ASM: test edx,edx
    0x79, 0x07, // ASM: jns 0x14000100e
    0x0f, 0x57, 0x25, 0xf2, 0x00, 0x00, 0x00, // ASM: xorps xmm4,[rip+0xf2]
    0x0f, 0x28, 0xc4, // ASM: movaps xmm0,xmm4
    0xc3, // ASM: ret
];

/// A sign mask over a register the text declares as an integer flips the
/// bits the machine flips, where C's `-` would negate the integer.
#[test]
fn a_sign_mask_over_integer_bits_flips_the_bits() {
    let mut code = ACOSF_FLIP.to_vec();
    code.resize(0x100, 0xcc);
    code.extend_from_slice(&[0, 0, 0, 0x80].repeat(4));
    let p = program64(&code);
    let a = Analysis::compute(&p);
    let text = decompile(&p, &a, &Overlay::default(), 0x1_4000_1000).unwrap_or_default();
    assert!(text.contains("^= 0x8000000080000000;"), "{text}");
    assert!(!text.contains("= -var"), "{text}");
    replays_clean(&p, &a, &[0x1_4000_1000]);
}

/// A conversion of a register the text declares as an integer converts the
/// `double` its bits encode, not the integer.
///
/// The broadcast mask leaves `xmm4` integer bits ([`ACOSF_FLIP`]'s
/// shape), and `cvtsd2ss` then reads them as a `double`.
#[test]
fn a_conversion_reads_integer_declared_bits_as_a_float() {
    let mut code = ACOSF_FLIP[..14].to_vec();
    code.extend_from_slice(&[
        0xf2, 0x0f, 0x5a, 0xc4, // ASM: cvtsd2ss xmm0,xmm4
        0xc3, // ASM: ret
    ]);
    code.resize(0x100, 0xcc);
    code.extend_from_slice(&[0, 0, 0, 0x80].repeat(4));
    let p = program64(&code);
    let a = Analysis::compute(&p);
    let text = decompile(&p, &a, &Overlay::default(), 0x1_4000_1000).unwrap_or_default();
    assert!(text.contains("*(double*)&var"), "{text}");
    replays_clean(&p, &a, &[0x1_4000_1000]);
}

/// A single loaded into a register that is no sign mask leaves `xorps`
/// to the vector code, and the decompiler does not fail on it.
#[test]
fn a_single_held_in_a_register_is_no_mask() {
    let mut code = vec![
        0xf3, 0x0f, 0x10, 0x0d, 0xf8, 0x00, 0x00, 0x00, // ASM: movss xmm1,[rip+0xf8]
        0x0f, 0x57, 0xc1, // ASM: xorps xmm0,xmm1
        0xc3, // ASM: ret
    ];
    code.resize(0x100, 0xcc);
    code.extend_from_slice(&[0x00, 0x00, 0x80, 0x3f]);
    let p = program64(&code);
    let a = Analysis::compute(&p);
    assert!(decompile(&p, &a, &Overlay::default(), 0x1_4000_1000).is_some());
    replays_clean(&p, &a, &[0x1_4000_1000]);
}

/// A mask in a register whose lanes are not of one shape over a `double`
/// is bits, not the `double`'s negation: the machine flips bit 31 too.
#[test]
fn a_mixed_mask_over_a_double_is_no_negation() {
    let mut code = vec![
        0xf2, 0x0f, 0x59, 0xc0, // ASM: mulsd xmm0,xmm0
        0xf2, 0x0f, 0x10, 0x0d, 0xf4, 0x00, 0x00, 0x00, // ASM: movsd xmm1,[rip+0xf4]
        0x0f, 0x57, 0xc1, // ASM: xorps xmm0,xmm1
        0xc3, // ASM: ret
    ];
    code.resize(0x100, 0xcc);
    code.extend_from_slice(&[0, 0, 0, 0x80, 0, 0, 0, 0x80]);
    let p = program64(&code);
    let a = Analysis::compute(&p);
    let text = decompile(&p, &a, &Overlay::default(), 0x1_4000_1000).unwrap_or_default();
    assert!(!text.contains("= -"), "{text}");
    replays_clean(&p, &a, &[0x1_4000_1000]);
}

/// A double's sign mask over a single loaded through a pointer is vector
/// work on the register, never an integer bit operation over a float,
/// which would not be C.
#[test]
fn a_mask_over_a_float_of_another_width_is_no_bit_operation() {
    let mut code = vec![
        0xf3, 0x0f, 0x10, 0x01, // ASM: movss xmm0,[rcx]
        0x66, 0x0f, 0x57, 0x05, 0xf4, 0x00, 0x00, 0x00, // ASM: xorpd xmm0,[rip+0xf4]
        0xf2, 0x0f, 0x11, 0x02, // ASM: movsd [rdx],xmm0
        0xc3, // ASM: ret
    ];
    code.resize(0x100, 0xcc);
    code.extend_from_slice(&[0, 0, 0, 0, 0, 0, 0, 0x80, 0, 0, 0, 0, 0, 0, 0, 0]);
    let p = program64(&code);
    let a = Analysis::compute(&p);
    let text = decompile(&p, &a, &Overlay::default(), 0x1_4000_1000).unwrap_or_default();
    assert!(!text.contains(" ^ 0x8000000000000000"), "{text}");
    assert!(!text.contains("^= 0x8000000000000000"), "{text}");
    replays_clean(&p, &a, &[0x1_4000_1000]);
}

/// A single's sign mask whose later lanes mix over a double flips bit 31,
/// not the double's sign: no negation of the double.
#[test]
fn a_mixed_single_mask_over_a_double_is_no_negation() {
    let mut code = vec![
        0xf2, 0x0f, 0x10, 0x01, // ASM: movsd xmm0,[rcx]
        0x0f, 0x57, 0x05, 0xf5, 0x00, 0x00, 0x00, // ASM: xorps xmm0,[rip+0xf5]
        0xf2, 0x0f, 0x11, 0x02, // ASM: movsd [rdx],xmm0
        0xc3, // ASM: ret
    ];
    code.resize(0x100, 0xcc);
    code.extend_from_slice(&[0, 0, 0, 0x80, 0, 0, 0, 0, 0, 0, 0, 0x80, 0, 0, 0, 0]);
    let p = program64(&code);
    let a = Analysis::compute(&p);
    let text = decompile(&p, &a, &Overlay::default(), 0x1_4000_1000).unwrap_or_default();
    assert!(!text.contains("= -"), "{text}");
    replays_clean(&p, &a, &[0x1_4000_1000]);
}

/// A single's broadcast sign mask over a double flips bit 31 and bit 63
/// of the double's bits, an integer `^` over those bits: `^` over a
/// `double` would not be C, and the store keeps the bits.
#[test]
fn a_single_sign_mask_over_a_double_xors_its_bits() {
    let mut code = vec![
        0xf2, 0x0f, 0x10, 0x01, // ASM: movsd xmm0,[rcx]
        0x0f, 0x57, 0x05, 0xf5, 0x00, 0x00, 0x00, // ASM: xorps xmm0,[rip+0xf5]
        0xf2, 0x0f, 0x11, 0x02, // ASM: movsd [rdx],xmm0
        0xc3, // ASM: ret
    ];
    code.resize(0x100, 0xcc);
    code.extend_from_slice(&[0, 0, 0, 0x80].repeat(4));
    let p = program64(&code);
    let a = Analysis::compute(&p);
    let text = decompile(&p, &a, &Overlay::default(), 0x1_4000_1000).unwrap_or_default();
    assert!(
        text.contains("*(uint64_t*)a2 = *(uint64_t*)a1 ^ 0x8000000080000000;"),
        "{text}"
    );
    assert!(!text.contains("*(double*)"), "{text}");
    replays_clean(&p, &a, &[0x1_4000_1000]);
}

/// A float copied into a register the text declares as an integer is
/// copied as its bits, and returned as the result's bits.
///
/// A plain `movaps` copies the argument into the register whose bits a
/// sign mask flips, and that register is handed back in `xmm0`: C would
/// convert the number on both copies. [`ACOSF_FLIP`] copies a `float`
/// argument, and the same shape ending in `cvtsd2ss xmm0,xmm4` copies a
/// `double` one.
#[test]
fn a_float_copied_into_integer_bits_is_copied_as_its_bits() {
    let mut code = ACOSF_FLIP.to_vec();
    code.resize(0x100, 0xcc);
    code.extend_from_slice(&[0, 0, 0, 0x80].repeat(4));
    let p = program64(&code);
    let a = Analysis::compute(&p);
    let text = decompile(&p, &a, &Overlay::default(), 0x1_4000_1000).unwrap_or_default();
    assert!(text.contains("var1 = *(uint32_t*)&a1;"), "{text}");
    assert!(!text.contains("return var1;"), "{text}");
    assert!(text.contains("return *("), "{text}");
    replays_clean(&p, &a, &[0x1_4000_1000]);

    let mut code = ACOSF_FLIP[..14].to_vec();
    code.extend_from_slice(&[
        0xf2, 0x0f, 0x5a, 0xc4, // ASM: cvtsd2ss xmm0,xmm4
        0xc3, // ASM: ret
    ]);
    code.resize(0x100, 0xcc);
    code.extend_from_slice(&[0, 0, 0, 0x80].repeat(4));
    let p = program64(&code);
    let a = Analysis::compute(&p);
    let text = decompile(&p, &a, &Overlay::default(), 0x1_4000_1000).unwrap_or_default();
    assert!(text.contains("var1 = *(uint64_t*)&a1;"), "{text}");
    replays_clean(&p, &a, &[0x1_4000_1000]);
}

/// A run passes floating parameters where the convention puts them, and
/// checks the floating result the text returns against `xmm0`.
///
/// On Microsoft x64 a float takes its position's `xmm` register; on
/// System V the floats count apart from the integers, so the second
/// parameter after an `int` arrives in `xmm0`. A call in the text to a
/// function returning a float reads its result from `xmm0`.
#[test]
fn a_run_checks_floating_parameters_and_results() {
    use crate::decompiled::{program64, runs_agree};
    let pe = [
        0xf3, 0x0f, 0x2a, 0xc1, // ASM: cvtsi2ss xmm0,ecx
        0xf3, 0x0f, 0x59, 0xc1, // ASM: mulss xmm0,xmm1
        0xc3, // ASM: ret
    ];
    let text = runs_agree(&program64(&pe), 0x1_4000_1000);
    assert!(text.contains("float"), "{text}");
    let sum = [
        0xf2, 0x0f, 0x58, 0xc1, // ASM: addsd xmm0,xmm1
        0xc3, // ASM: ret
    ];
    let text = runs_agree(&program64(&sum), 0x1_4000_1000);
    assert!(text.contains("double"), "{text}");
    let sysv = [
        0xf3, 0x0f, 0x2a, 0xcf, // ASM: cvtsi2ss xmm1,edi
        0xf3, 0x0f, 0x59, 0xc1, // ASM: mulss xmm0,xmm1
        0xc3, // ASM: ret
    ];
    let mut p = program64(&sysv);
    p.format = borer_engine::program::BinaryFormat::Elf;
    let text = runs_agree(&p, 0x1_4000_1000);
    assert!(text.contains("float"), "{text}");
    let stacked = crate::raw::image(
        borer_engine::program::Arch::X86,
        &[
            0xd9, 0x44, 0x24, 0x04, // ASM: fld dword [esp+4]
            0xd8, 0xc0, // ASM: fadd st0,st0
            0xc3, // ASM: ret
        ],
        &[],
    );
    let mut wrapper = vec![
        0x48, 0x83, 0xec, 0x28, // ASM: sub rsp,0x28
        0xe8, 0x17, 0x00, 0x00, 0x00, // ASM: call 0x140001020
        0xf2, 0x0f, 0x58, 0xc0, // ASM: addsd xmm0,xmm0
        0x48, 0x83, 0xc4, 0x28, // ASM: add rsp,0x28
        0xc3, // ASM: ret
    ];
    wrapper.resize(0x20, 0xcc);
    wrapper.extend_from_slice(&[0xf2, 0x0f, 0x2a, 0xc1, 0xc3]); // ASM: cvtsi2sd xmm0,ecx; ret
    let text = runs_agree(&program64(&wrapper), 0x1_4000_1000);
    assert!(text.contains("double"), "{text}");
    let a = Analysis::compute(&stacked);
    let why = check_generated(&stacked, &a, &Overlay::default(), 0x401_000, 4, 1, 1000);
    assert!(why.is_err_and(|w| w.contains("on the stack")), "{text}");
}

/// A float result handed straight to a call that takes a floating first
/// argument is read: `sink(f())` keeps `f`'s `double`.
///
/// The caller calls `f` (`addsd xmm0,xmm1; ret`) and then `sink`, whose
/// entry reads xmm0 before writing it (`movq rax,xmm0; ret`), so the
/// value in xmm0 at that call is `f`'s result.
#[test]
fn a_float_result_passed_to_a_float_argument_is_read() {
    let mut code = vec![
        0x48, 0x83, 0xec, 0x28, // ASM: sub rsp,0x28
        0xe8, 0x17, 0x00, 0x00, 0x00, // ASM: call 0x140001020
        0xe8, 0x32, 0x00, 0x00, 0x00, // ASM: call 0x140001040
        0x48, 0x83, 0xc4, 0x28, // ASM: add rsp,0x28
        0xc3, // ASM: ret
    ];
    code.resize(0x20, 0xcc);
    code.extend_from_slice(&[0xf2, 0x0f, 0x58, 0xc1, 0xc3]); // ASM: addsd xmm0,xmm1; ret
    code.resize(0x40, 0xcc);
    code.extend_from_slice(&[0x66, 0x48, 0x0f, 0x7e, 0xc0, 0xc3]); // ASM: movq rax,xmm0; ret
    let p = program64(&code);
    let a = Analysis::compute(&p);
    assert_eq!(
        a.function(0x1_4000_1020).and_then(|f| f.ret_float),
        Some(64)
    );
    let text = decompile(&p, &a, &Overlay::default(), 0x1_4000_1020).unwrap_or_default();
    assert!(text.contains("// signature: double "), "{text}");
}

/// A widthless read by a call that hands xmm0 back does not hide a later
/// read that names the width: `f(); helper(); movss [rbx],xmm0` keeps
/// `f`'s `float`.
#[test]
fn a_read_past_a_preserving_call_names_the_width() {
    let mut code = vec![
        0x48, 0x83, 0xec, 0x28, // ASM: sub rsp,0x28
        0xe8, 0x17, 0x00, 0x00, 0x00, // ASM: call 0x140001020
        0xe8, 0x32, 0x00, 0x00, 0x00, // ASM: call 0x140001040
        0xf3, 0x0f, 0x11, 0x03, // ASM: movss [rbx],xmm0
        0x48, 0x83, 0xc4, 0x28, // ASM: add rsp,0x28
        0xc3, // ASM: ret
    ];
    code.resize(0x20, 0xcc);
    code.extend_from_slice(&[0x66, 0x0f, 0x6e, 0xc1, 0xc3]); // ASM: movd xmm0,ecx; ret
    code.resize(0x40, 0xcc);
    code.extend_from_slice(&[0x66, 0x48, 0x0f, 0x7e, 0xc0, 0xc3]); // ASM: movq rax,xmm0; ret
    let p = program64(&code);
    let a = Analysis::compute(&p);
    assert_eq!(
        a.function(0x1_4000_1020).and_then(|f| f.ret_float),
        Some(32)
    );
}

/// The text check passes a floating argument to a call the text makes, in
/// the `xmm` register the callee's convention reads it from.
///
/// `return sub_140001020(a1 + a1) * ...` hands the callee a double; the
/// run of the text puts it in `xmm0` and reads the callee's double back
/// from there, so the inputs are checked instead of left unchecked.
#[test]
fn a_text_call_passes_a_floating_argument() {
    let mut code = vec![
        0x48, 0x83, 0xec, 0x28, // ASM: sub rsp,0x28
        0xf2, 0x0f, 0x58, 0xc0, // ASM: addsd xmm0,xmm0
        0xe8, 0x13, 0x00, 0x00, 0x00, // ASM: call 0x140001020
        0xf2, 0x0f, 0x59, 0xc0, // ASM: mulsd xmm0,xmm0
        0x48, 0x83, 0xc4, 0x28, // ASM: add rsp,0x28
        0xc3, // ASM: ret
    ];
    code.resize(0x20, 0xcc);
    code.extend_from_slice(&[0xf2, 0x0f, 0x58, 0xc0, 0xc3]); // ASM: addsd xmm0,xmm0; ret
    let text = runs_agree(&program64(&code), 0x1_4000_1000);
    assert!(text.contains("sub_140001020("), "{text}");
}

/// Calls a function that returns a `double`, spills the result, calls it again
/// and reloads the first result.
///
/// # Arguments
///
/// * `reload` - The instruction that reads `[rsp+0x20]`.
///
/// # Returns
///
/// The text, once a run of it agrees with the machine.
fn spilled_past_a_call(reload: &[u8]) -> String {
    let mut code = vec![
        0x53, // ASM: push rbx
        0x48, 0x83, 0xec, 0x30, // ASM: sub rsp,0x30
        0x48, 0x89, 0xd3, // ASM: mov rbx,rdx
        0x48, 0x8b, 0x0b, // ASM: mov rcx,[rbx]
        0xe8, 0x50, 0x00, 0x00, 0x00, // ASM: call 0x140001060
        0xf2, 0x0f, 0x11, 0x44, 0x24, 0x20, // ASM: movsd [rsp+0x20],xmm0
        0x48, 0x8b, 0x4b, 0x08, // ASM: mov rcx,[rbx+8]
        0xe8, 0x41, 0x00, 0x00, 0x00, // ASM: call 0x140001060
        0xf2, 0x0f, 0x11, 0x43, 0x08, // ASM: movsd [rbx+8],xmm0
    ];
    code.extend_from_slice(reload);
    code.extend_from_slice(&[
        0x48, 0x83, 0xc4, 0x30, // ASM: add rsp,0x30
        0x5b, // ASM: pop rbx
        0xc3, // ASM: ret
    ]);
    code.resize(0x60, 0xcc);
    code.extend_from_slice(&[
        0xf2, 0x48, 0x0f, 0x2a, 0xc1, // ASM: cvtsi2sd xmm0,rcx
        0xc3, // ASM: ret
    ]);
    runs_agree(&program64(&code), 0x1_4000_1000)
}

/// A spilled `double` read back as an integer is its bits, not the number
/// converted.
#[test]
fn a_spilled_double_is_read_back_as_its_bits() {
    let text = spilled_past_a_call(&[
        0x48, 0x8b, 0x44, 0x24, 0x20, // ASM: mov rax,[rsp+0x20]
        0x48, 0xff, 0xc0, // ASM: inc rax
        0x48, 0x89, 0x03, // ASM: mov [rbx],rax
    ]);
    assert!(text.contains("*(uint64_t*)&local_"), "{text}");
}

/// A spilled `double` read back as a `double` is the slot's name.
#[test]
fn a_spilled_double_is_read_back_by_its_name() {
    let text = spilled_past_a_call(&[
        0xf2, 0x0f, 0x10, 0x44, 0x24, 0x20, // ASM: movsd xmm0,[rsp+0x20]
    ]);
    assert!(text.contains("local_"), "{text}");
    assert!(!text.contains("&local_"), "{text}");
}

/// An integer stored to a slot declared `double` stores its bits, and a
/// comparison of the stored value reads them back as an integer.
#[test]
fn an_integer_stored_to_a_double_slot_stores_its_bits() {
    let tails: [&[u8]; 2] = [
        &[0x48, 0x89, 0x54, 0x24, 0x08], // ASM: mov [rsp+8],rdx
        &[
            0x48, 0x8d, 0x04, 0x12, // ASM: lea rax,[rdx+rdx]
            0x48, 0x89, 0x44, 0x24, 0x08, // ASM: mov [rsp+8],rax
            0x48, 0x83, 0xf8, 0x05, // ASM: cmp rax,5
            0x72, 0x03, // ASM: jb past the store
            0x48, 0x89, 0x11, // ASM: mov [rcx],rdx
        ],
    ];
    for tail in tails {
        let past = u8::try_from(tail.len()).expect("a short tail");
        let mut code = vec![
            0x48, 0x83, 0xec, 0x18, // ASM: sub rsp,0x18
            0xf2, 0x0f, 0x10, 0x01, // ASM: movsd xmm0,[rcx]
            0xf2, 0x0f, 0x11, 0x44, 0x24, 0x08, // ASM: movsd [rsp+8],xmm0
            0x48, 0x85, 0xd2, // ASM: test rdx,rdx
            0x74, past, // ASM: je past the tail
        ];
        code.extend_from_slice(tail);
        code.extend_from_slice(&[
            0x48, 0x8b, 0x44, 0x24, 0x08, // ASM: mov rax,[rsp+8]
            0x48, 0x83, 0xc4, 0x18, // ASM: add rsp,0x18
            0xc3, // ASM: ret
        ]);
        let text = runs_agree(&program64(&code), 0x1_4000_1000);
        let stores =
            |l: &str| l.trim_start().starts_with("*(uint64_t*)&local_") && l.contains(" = ");
        assert!(text.lines().any(stores), "{text}");
    }
}

/// A spilled `double` moved to a vector register through a general one is the
/// `double`, not its bits as a number.
#[test]
fn a_spilled_double_reloaded_through_a_general_register_stays_a_double() {
    let text = spilled_past_a_call(&[
        0x48, 0x8b, 0x44, 0x24, 0x20, // ASM: mov rax,[rsp+0x20]
        0x66, 0x48, 0x0f, 0x6e, 0xc0, // ASM: movq xmm0,rax
        0xf2, 0x0f, 0x58, 0xc0, // ASM: addsd xmm0,xmm0
        0xf2, 0x0f, 0x11, 0x03, // ASM: movsd [rbx],xmm0
    ]);
    assert!(text.contains("local_10 + local_10"), "{text}");
}

/// A copy of a `double` slot into another slot or a register declared `double`
/// is an assignment of its name, also through a general register.
#[test]
fn a_double_slot_copied_through_a_general_register_is_assigned_by_name() {
    let to_a_slot = spilled_past_a_call(&[
        0xf2, 0x0f, 0x11, 0x44, 0x24, 0x28, // ASM: movsd [rsp+0x28],xmm0
        0x48, 0x83, 0x3b, 0x00, // ASM: cmp qword [rbx],0
        0x74, 0x0a, // ASM: je past the copy
        0x48, 0x8b, 0x44, 0x24, 0x20, // ASM: mov rax,[rsp+0x20]
        0x48, 0x89, 0x44, 0x24, 0x28, // ASM: mov [rsp+0x28],rax
        0xf2, 0x0f, 0x10, 0x44, 0x24, 0x28, // ASM: movsd xmm0,[rsp+0x28]
    ]);
    assert!(to_a_slot.contains("local_8 = local_10;"), "{to_a_slot}");
    let to_a_register = spilled_past_a_call(&[
        0x48, 0x8b, 0x44, 0x24, 0x20, // ASM: mov rax,[rsp+0x20]
        0x66, 0x48, 0x0f, 0x6e, 0xc0, // ASM: movq xmm0,rax
        0x48, 0x83, 0x3b, 0x00, // ASM: cmp qword [rbx],0
        0x74, 0x04, // ASM: je past the sum
        0xf2, 0x0f, 0x58, 0xc0, // ASM: addsd xmm0,xmm0
        0xf2, 0x0f, 0x11, 0x03, // ASM: movsd [rbx],xmm0
    ]);
    assert!(to_a_register.contains(" = local_10;"), "{to_a_register}");
}

/// A `double` loaded into a general register and moved to a vector one is the
/// `double` where an operation or a callee takes it.
#[test]
fn a_double_loaded_through_a_general_register_stays_a_double() {
    let sum = [
        0x48, 0x8b, 0x01, // ASM: mov rax,[rcx]
        0x66, 0x48, 0x0f, 0x6e, 0xc0, // ASM: movq xmm0,rax
        0xf2, 0x0f, 0x58, 0xc0, // ASM: addsd xmm0,xmm0
        0xc3, // ASM: ret
    ];
    let text = runs_agree(&program64(&sum), 0x1_4000_1000);
    assert!(text.contains("*(double*)a1 + *(double*)a1"), "{text}");
    let mut call = vec![
        0x48, 0x83, 0xec, 0x28, // ASM: sub rsp,0x28
        0x48, 0x8b, 0x01, // ASM: mov rax,[rcx]
        0x66, 0x48, 0x0f, 0x6e, 0xc0, // ASM: movq xmm0,rax
        0xe8, 0x0f, 0x00, 0x00, 0x00, // ASM: call 0x140001020
        0x48, 0x83, 0xc4, 0x28, // ASM: add rsp,0x28
        0xc3, // ASM: ret
    ];
    call.resize(0x20, 0xcc);
    call.extend_from_slice(&[0xf2, 0x0f, 0x58, 0xc0, 0xc3]); // ASM: addsd xmm0,xmm0; ret
    let text = runs_agree(&program64(&call), 0x1_4000_1000);
    assert!(text.contains("sub_140001020(*(double*)a1)"), "{text}");
}

/// Builds a function that passes one of two loaded doubles on the stack.
///
/// # Arguments
///
/// * `at` - Where from the stack pointer: `0x20` is the fifth argument.
/// * `call` - The code from `0x14000101f` up to the call.
/// * `callee` - The code at `0x140001040`.
fn double_on_the_stack(at: u8, call: &[u8], callee: &[u8]) -> Program {
    let mut code = vec![
        0x48, 0x83, 0xec, 0x38, // ASM: sub rsp,0x38
        0x85, 0xd2, // ASM: test edx,edx
        0x74, 0x0c, // ASM: je 0x140001014
        0xf2, 0x0f, 0x10, 0x01, // ASM: movsd xmm0,[rcx]
        0xf2, 0x0f, 0x11, 0x44, 0x24, at, // ASM: movsd [rsp+at],xmm0
        0xeb, 0x0b, // ASM: jmp 0x14000101f
        0xf2, 0x0f, 0x10, 0x41, 0x08, // ASM: movsd xmm0,[rcx+8]
        0xf2, 0x0f, 0x11, 0x44, 0x24, at, // ASM: movsd [rsp+at],xmm0
    ];
    code.extend_from_slice(call);
    code.extend_from_slice(&[
        0x48, 0x83, 0xc4, 0x38, // ASM: add rsp,0x38
        0xc3, // ASM: ret
    ]);
    code.resize(0x40, 0xcc);
    code.extend_from_slice(callee);
    program64_with_data(&code, &[0; 8])
}

/// A `double` slot passed on the stack is handed on by its name, and as its
/// bits to an import whose prototype states a pointer there.
#[test]
fn a_double_on_the_stack_is_its_bits_where_a_prototype_states_no_float() {
    let own = double_on_the_stack(
        0x20,
        &[0xe8, 0x1c, 0x00, 0x00, 0x00], // ASM: call 0x140001040
        &[
            0xf2, 0x0f, 0x10, 0x44, 0x24, 0x28, // ASM: movsd xmm0,[rsp+0x28]
            0xf2, 0x0f, 0x58, 0xc0, // ASM: addsd xmm0,xmm0
            0xc3, // ASM: ret
        ],
    );
    let text = decompiled(&own, 0x1_4000_1000);
    assert!(text.contains(", local_10)"), "{text}");
    let mut import = double_on_the_stack(
        0x20,
        &[0xff, 0x15, 0xdb, 0x0f, 0x00, 0x00], // ASM: call [0x140002000]
        &[],
    );
    import.symbols = vec![Symbol {
        name: "KERNEL32.dll!ReadFile".to_owned(),
        addr: 0x1_4000_2000,
        kind: SymbolKind::Import,
    }];
    let text = decompiled(&import, 0x1_4000_1000);
    assert!(text.contains(", *(uint64_t*)&local_10)"), "{text}");
}

/// A loaded word passed on the stack to an import nothing declares stays the
/// integer it is loaded as.
#[test]
fn a_loaded_word_on_the_stack_of_an_unknown_callee_is_an_integer() {
    let code = [
        0x48, 0x83, 0xec, 0x38, // ASM: sub rsp,0x38
        0x48, 0x8b, 0x01, // ASM: mov rax,[rcx]
        0x48, 0x89, 0x44, 0x24, 0x20, // ASM: mov [rsp+0x20],rax
        0x31, 0xd2, // ASM: xor edx,edx
        0x45, 0x31, 0xc0, // ASM: xor r8d,r8d
        0x45, 0x31, 0xc9, // ASM: xor r9d,r9d
        0xff, 0x15, 0xe6, 0x0f, 0x00, 0x00, // ASM: call [0x140002000]
        0x48, 0x83, 0xc4, 0x38, // ASM: add rsp,0x38
        0xc3, // ASM: ret
    ];
    let mut p = program64_with_data(&code, &[0; 8]);
    p.symbols = vec![Symbol {
        name: "engine.dll!start_job".to_owned(),
        addr: 0x1_4000_2000,
        kind: SymbolKind::Import,
    }];
    let text = decompiled(&p, 0x1_4000_1000);
    assert!(text.contains("*(uint64_t*)a1"), "{text}");
    assert!(!text.contains("*(double*)"), "{text}");
}

/// The hidden pointer to a structure an import returns takes the first
/// position, so the `double` it declares fifth is passed sixth.
#[test]
fn a_double_beside_a_hidden_result_pointer_is_passed_as_stored() {
    let mut p = double_on_the_stack(
        0x28,
        &[
            0xc7, 0x44, 0x24, 0x20, 0x07, 0x00, 0x00, 0x00, // ASM: mov dword [rsp+0x20],7
            0xff, 0x15, 0xd3, 0x0f, 0x00, 0x00, // ASM: call [0x140002000]
        ],
        &[],
    );
    p.symbols = vec![Symbol {
        name: "engine.dll!?f@@YA?AUFoo@@HHHHNH@Z".to_owned(),
        addr: 0x1_4000_2000,
        kind: SymbolKind::Import,
    }];
    let text = decompiled(&p, 0x1_4000_1000);
    assert!(text.contains(", local_8"), "{text}");
    assert!(!text.contains("*(uint64_t*)&local_8"), "{text}");
}

/// A `float` argument spilled across a call and loaded back through a general
/// register is passed as the `float`.
#[test]
fn a_spilled_single_is_passed_through_a_general_register_as_a_single() {
    let mut code = vec![
        0x53, // ASM: push rbx
        0x48, 0x83, 0xec, 0x30, // ASM: sub rsp,0x30
        0x48, 0x89, 0xd3, // ASM: mov rbx,rdx
        0x48, 0x8b, 0x0b, // ASM: mov rcx,[rbx]
        0xe8, 0x50, 0x00, 0x00, 0x00, // ASM: call 0x140001060
        0xf3, 0x0f, 0x11, 0x44, 0x24, 0x20, // ASM: movss [rsp+0x20],xmm0
        0x48, 0x8b, 0x4b, 0x08, // ASM: mov rcx,[rbx+8]
        0xe8, 0x41, 0x00, 0x00, 0x00, // ASM: call 0x140001060
        0x8b, 0x44, 0x24, 0x20, // ASM: mov eax,[rsp+0x20]
        0x66, 0x0f, 0x6e, 0xc0, // ASM: movd xmm0,eax
        0xe8, 0x44, 0x00, 0x00, 0x00, // ASM: call 0x140001070
        0x48, 0x83, 0xc4, 0x30, // ASM: add rsp,0x30
        0x5b, // ASM: pop rbx
        0xc3, // ASM: ret
    ];
    code.resize(0x60, 0xcc);
    code.extend([0xf3, 0x48, 0x0f, 0x2a, 0xc1, 0xc3]); // ASM: cvtsi2ss xmm0,rcx; ret
    code.resize(0x70, 0xcc);
    code.extend([0xf3, 0x0f, 0x58, 0xc0, 0xc3]); // ASM: addss xmm0,xmm0; ret
    let text = decompiled(&program64(&code), 0x1_4000_1000);
    assert!(text.contains("sub_140001070(local_10)"), "{text}");
}

/// Builds a function that passes a loaded `double` on the stack to a callee that
/// takes one, then one of two integers in the same word to another.
///
/// # Arguments
///
/// * `second` - The second callee's code, at `0x140001060`.
fn reused_stack_word(second: &[u8]) -> Program {
    let mut code = vec![
        0x53, // ASM: push rbx
        0x48, 0x83, 0xec, 0x30, // ASM: sub rsp,0x30
        0x48, 0x89, 0xd3, // ASM: mov rbx,rdx
        0xf2, 0x0f, 0x10, 0x01, // ASM: movsd xmm0,[rcx]
        0xf2, 0x0f, 0x11, 0x44, 0x24, 0x20, // ASM: movsd [rsp+0x20],xmm0
        0xe8, 0x39, 0x00, 0x00, 0x00, // ASM: call 0x140001050
        0x85, 0xdb, // ASM: test ebx,ebx
        0x74, 0x07, // ASM: je 0x140001022
        0x48, 0x89, 0x5c, 0x24, 0x20, // ASM: mov [rsp+0x20],rbx
        0xeb, 0x09, // ASM: jmp 0x14000102b
        0x48, 0xc7, 0x44, 0x24, 0x20, 0x05, 0x00, 0x00, 0x00, // ASM: mov qword [rsp+0x20],5
        0xe8, 0x30, 0x00, 0x00, 0x00, // ASM: call 0x140001060
        0x48, 0x83, 0xc4, 0x30, // ASM: add rsp,0x30
        0x5b, // ASM: pop rbx
        0xc3, // ASM: ret
    ];
    code.resize(0x50, 0xcc);
    code.extend([
        0xf2, 0x0f, 0x10, 0x44, 0x24, 0x28, // ASM: movsd xmm0,[rsp+0x28]
        0xf2, 0x0f, 0x58, 0xc0, // ASM: addsd xmm0,xmm0
        0xc3, // ASM: ret
    ]);
    code.resize(0x60, 0xcc);
    code.extend_from_slice(second);
    program64(&code)
}

/// An integer stored to a `double` slot reaches the callee as its bits.
///
/// It is read as an integer where the callee takes one, and as the `double` the
/// slot is where the callee reads the word in both ways, as a `double` whose
/// bits it takes.
#[test]
fn an_integer_on_the_stack_in_a_double_slot_is_passed_as_its_bits() {
    let integer = [
        0x48, 0x8b, 0x44, 0x24, 0x28, // ASM: mov rax,[rsp+0x28]
        0x48, 0x01, 0xc0, // ASM: add rax,rax
        0xc3, // ASM: ret
    ];
    let both = [
        0x45, 0x85, 0xc0, // ASM: test r8d,r8d
        0x74, 0x0b, // ASM: je 0x140001070
        0xf2, 0x0f, 0x10, 0x44, 0x24, 0x28, // ASM: movsd xmm0,[rsp+0x28]
        0xf2, 0x0f, 0x11, 0x01, // ASM: movsd [rcx],xmm0
        0xc3, // ASM: ret
        0x48, 0x8b, 0x44, 0x24, 0x28, // ASM: mov rax,[rsp+0x28]
        0x48, 0x89, 0x01, // ASM: mov [rcx],rax
        0xc3, // ASM: ret
    ];
    for (second, taken) in [(&integer[..], "uint64_t a5)"), (&both, "double a5)")] {
        let double = taken.starts_with("double");
        let p = reused_stack_word(second);
        let text = decompiled(&p, 0x1_4000_1000);
        assert_eq!(text.contains(", *(uint64_t*)&local_10)"), !double, "{text}");
        let callee = decompiled(&p, 0x1_4000_1060);
        assert!(callee.contains(taken), "{callee}");
        assert_eq!(callee.contains("*(uint64_t*)&a5"), double, "{callee}");
    }
}

/// A `double` moved to the stack through a general register reaches a callee that
/// reads one there as the `double`, and one that reads an integer as its bits.
#[test]
fn a_stack_word_takes_the_type_the_callee_reads() {
    let passed = |callee: &[u8]| {
        let mut code = vec![
            0x48, 0x83, 0xec, 0x38, // ASM: sub rsp,0x38
            0x48, 0x8b, 0x01, // ASM: mov rax,[rcx]
            0x48, 0x89, 0x44, 0x24, 0x20, // ASM: mov [rsp+0x20],rax
            0xe8, 0x1f, 0x00, 0x00, 0x00, // ASM: call 0x140001030
            0x48, 0x83, 0xc4, 0x38, // ASM: add rsp,0x38
            0xc3, // ASM: ret
        ];
        code.resize(0x30, 0xcc);
        code.extend_from_slice(callee);
        decompiled(&program64(&code), 0x1_4000_1000)
    };
    let double = passed(&[
        0xf2, 0x0f, 0x10, 0x44, 0x24, 0x28, // ASM: movsd xmm0,[rsp+0x28]
        0xf2, 0x0f, 0x58, 0xc0, // ASM: addsd xmm0,xmm0
        0xc3, // ASM: ret
    ]);
    assert!(double.contains("*(double*)a1)"), "{double}");
    let integer = passed(&[
        0x48, 0x8b, 0x44, 0x24, 0x28, // ASM: mov rax,[rsp+0x28]
        0x48, 0x01, 0xc0, // ASM: add rax,rax
        0xc3, // ASM: ret
    ]);
    assert!(integer.contains("*(uint64_t*)a1)"), "{integer}");
}

/// Decompiles a function that stores its fifth argument and calls a function that
/// reads a `float` there, beside writable data at `0x140002000`.
///
/// # Arguments
///
/// * `store` - The code before the call.
fn passed_to_a_float(store: &[u8]) -> String {
    let mut code = vec![0x48, 0x83, 0xec, 0x38]; // ASM: sub rsp,0x38
    code.extend_from_slice(store);
    code.resize(0x30, 0x90);
    code.extend([
        0xe8, 0x0b, 0x00, 0x00, 0x00, // ASM: call 0x140001040
        0x48, 0x83, 0xc4, 0x38, // ASM: add rsp,0x38
        0xc3, // ASM: ret
    ]);
    code.resize(0x40, 0xcc);
    code.extend([
        0xf3, 0x0f, 0x10, 0x44, 0x24, 0x28, // ASM: movss xmm0,[rsp+0x28]
        0xf3, 0x0f, 0x58, 0xc0, // ASM: addss xmm0,xmm0
        0xc3, // ASM: ret
    ]);
    let mut p = program64_with_data(&code, &[0; 8]);
    for section in &mut p.sections {
        section.writable = !section.executable;
    }
    let callee = decompiled(&p, 0x1_4000_1040);
    assert!(callee.contains("float a5)"), "{callee}");
    decompiled(&p, 0x1_4000_1000)
}

/// A callee that reads a `float` from a word a `double` was stored to takes the
/// low four bytes, never the number: of a loaded one, of a parameter, of a
/// global and of a sum with a variable.
#[test]
fn a_double_on_the_stack_of_a_callee_that_reads_a_float_is_its_low_half() {
    let loaded = [
        0xf2, 0x0f, 0x10, 0x01, // ASM: movsd xmm0,[rcx]
        0xf2, 0x0f, 0x11, 0x44, 0x24, 0x20, // ASM: movsd [rsp+0x20],xmm0
    ];
    let parameter = [
        0xf2, 0x0f, 0x11, 0x4c, 0x24, 0x20, // ASM: movsd [rsp+0x20],xmm1
    ];
    let global = [
        0xf2, 0x0f, 0x10, 0x05, 0xf4, 0x0f, 0x00, 0x00, // ASM: movsd xmm0,[0x140002000]
        0xf2, 0x0f, 0x11, 0x44, 0x24, 0x20, // ASM: movsd [rsp+0x20],xmm0
    ];
    let sum = [
        0xf2, 0x0f, 0x10, 0x01, // ASM: movsd xmm0,[rcx]
        0xf2, 0x0f, 0x10, 0x51, 0x08, // ASM: movsd xmm2,[rcx+8]
        0x45, 0x85, 0xc9, // ASM: test r9d,r9d
        0x74, 0x09, // ASM: je 0x14000101b
        0xf2, 0x0f, 0x10, 0x02, // ASM: movsd xmm0,[rdx]
        0xf2, 0x0f, 0x10, 0x52, 0x08, // ASM: movsd xmm2,[rdx+8]
        0xf2, 0x0f, 0x58, 0xc2, // ASM: addsd xmm0,xmm2
        0xf2, 0x0f, 0x11, 0x44, 0x24, 0x20, // ASM: movsd [rsp+0x20],xmm0
    ];
    for (store, passed) in [
        (&loaded[..], "*(float*)a1)"),
        (&parameter, "*(uint64_t*)&a2 & 0xffffffff"),
        (&global, " & 0xffffffff"),
        (&sum, " & 0xffffffff"),
    ] {
        let text = passed_to_a_float(store);
        assert!(text.contains(passed), "{text}");
    }
}

/// A single stored from a variable declared a `double` is passed as the number the
/// variable holds, which C converts back to the `float`.
#[test]
fn a_single_a_double_variable_holds_is_passed_as_the_number() {
    let text = passed_to_a_float(&[
        0xf2, 0x0f, 0x10, 0x09, // ASM: movsd xmm1,[rcx]
        0xf2, 0x0f, 0x11, 0x0a, // ASM: movsd [rdx],xmm1
        0xf3, 0x41, 0x0f, 0x10, 0x08, // ASM: movss xmm1,[r8]
        0x45, 0x85, 0xc9, // ASM: test r9d,r9d
        0x74, 0x0b, // ASM: je 0x140001021
        0xf3, 0x41, 0x0f, 0x10, 0x48, 0x04, // ASM: movss xmm1,[r8+4]
        0xf3, 0x0f, 0x11, 0x4a, 0x08, // ASM: movss [rdx+8],xmm1
        0xf3, 0x0f, 0x11, 0x4c, 0x24, 0x20, // ASM: movss [rsp+0x20],xmm1
    ]);
    let double = text
        .lines()
        .find_map(|line| line.strip_prefix("double ")?.strip_suffix(';'))
        .unwrap_or_default();
    assert!(!double.is_empty(), "{text}");
    assert!(text.contains(&format!(", {double})")), "{text}");
    assert!(!text.contains(&format!("&{double}")), "{text}");
}

/// A register loaded with a single and doubled on one path is a `float`, though
/// the function also moves a `double` through it.
#[test]
fn a_single_doubled_in_a_reused_register_is_a_float() {
    let text = passed_to_a_float(&[
        0xf2, 0x0f, 0x10, 0x09, // ASM: movsd xmm1,[rcx]
        0xf2, 0x0f, 0x11, 0x0a, // ASM: movsd [rdx],xmm1
        0xf3, 0x41, 0x0f, 0x10, 0x08, // ASM: movss xmm1,[r8]
        0x45, 0x85, 0xc9, // ASM: test r9d,r9d
        0x74, 0x04, // ASM: je 0x14000101a
        0xf3, 0x0f, 0x58, 0xc9, // ASM: addss xmm1,xmm1
        0xf3, 0x0f, 0x11, 0x4c, 0x24, 0x20, // ASM: movss [rsp+0x20],xmm1
    ]);
    assert!(text.lines().any(|line| line == "float var1;"), "{text}");
    assert!(text.contains(", var1)"), "{text}");
    assert!(!text.contains("0xffffffff"), "{text}");
}

/// Runs the text of a function that computes in `xmm0` and `xmm1`, which it
/// reads and writes at one type for each, against its machine code.
///
/// # Arguments
///
/// * `code` - The function.
fn merged_runs_agree(code: &[u8]) -> String {
    runs_agree(&program64(code), 0x1_4000_1000)
}

/// A single a register held before a branch and one it doubled past it are the
/// `float` the text declares, whether it was loaded, summed or converted.
#[test]
fn a_single_in_a_register_that_moved_a_double_is_a_float() {
    let loaded = [0xf3, 0x41, 0x0f, 0x10, 0x08]; // ASM: movss xmm1,[r8]
    let summed = [
        0xf3, 0x41, 0x0f, 0x10, 0x08, // ASM: movss xmm1,[r8]
        0xf3, 0x41, 0x0f, 0x58, 0x48, 0x04, // ASM: addss xmm1,[r8+4]
    ];
    let converted = [
        0x0f, 0x57, 0xc9, // ASM: xorps xmm1,xmm1
        0xf3, 0x41, 0x0f, 0x2a, 0xc9, // ASM: cvtsi2ss xmm1,r9d
    ];
    for single in [&loaded[..], &summed, &converted] {
        let mut code = vec![
            0xf2, 0x0f, 0x10, 0x09, // ASM: movsd xmm1,[rcx]
            0xf2, 0x0f, 0x11, 0x0a, // ASM: movsd [rdx],xmm1
        ];
        code.extend_from_slice(single);
        code.extend([
            0x45, 0x85, 0xc9, // ASM: test r9d,r9d
            0x74, 0x04, // ASM: je over the next
            0xf3, 0x0f, 0x58, 0xc9, // ASM: addss xmm1,xmm1
            0xf3, 0x0f, 0x11, 0x4a, 0x08, // ASM: movss [rdx+8],xmm1
            0xc3, // ASM: ret
        ]);
        let text = merged_runs_agree(&code);
        assert!(text.contains("float var1;"), "{text}");
    }
}

/// A register a double sum and a conversion to a single write is read as the
/// double it held, never as a single or a converted integer.
#[test]
fn a_double_in_a_register_of_bits_is_read_as_a_double() {
    let text = merged_runs_agree(&[
        0xf2, 0x0f, 0x10, 0x01, // ASM: movsd xmm0,[rcx]
        0x85, 0xd2, // ASM: test edx,edx
        0x74, 0x09, // ASM: je 0x11
        0xf2, 0x41, 0x0f, 0x59, 0x00, // ASM: mulsd xmm0,[r8]
        0xf2, 0x0f, 0x5a, 0xc0, // ASM: cvtsd2ss xmm0,xmm0
        0xf2, 0x41, 0x0f, 0x11, 0x01, // ASM: movsd [r9],xmm0
        0xc3, // ASM: ret
    ]);
    assert!(text.contains("*(double*)&var1"), "{text}");
}

/// A computed single is written as its bits to a register whose upper half a
/// later store reads.
#[test]
fn a_sum_in_a_register_of_bits_is_written_as_its_bits() {
    let text = merged_runs_agree(&[
        0xf2, 0x0f, 0x10, 0x09, // ASM: movsd xmm1,[rcx]
        0xf2, 0x0f, 0x11, 0x0a, // ASM: movsd [rdx],xmm1
        0xf3, 0x41, 0x0f, 0x10, 0x08, // ASM: movss xmm1,[r8]
        0xf3, 0x41, 0x0f, 0x58, 0x48, 0x04, // ASM: addss xmm1,[r8+4]
        0x45, 0x85, 0xc9, // ASM: test r9d,r9d
        0x74, 0x04, // ASM: je 0x1c
        0xf3, 0x0f, 0x58, 0xc9, // ASM: addss xmm1,xmm1
        0xf2, 0x0f, 0x11, 0x4a, 0x08, // ASM: movsd [rdx+8],xmm1
        0xc3, // ASM: ret
    ]);
    assert!(!text.contains("float var"), "{text}");
}

/// A register whose upper half a merge keeps for another register, which is then
/// stored whole, stays an integer.
#[test]
fn a_register_whose_upper_half_another_keeps_is_no_float() {
    let text = merged_runs_agree(&[
        0xf3, 0x0f, 0x10, 0x01, // ASM: movss xmm0,[rcx]
        0x45, 0x85, 0xc9, // ASM: test r9d,r9d
        0x74, 0x04, // ASM: je 0xd
        0xf3, 0x0f, 0x58, 0xc0, // ASM: addss xmm0,xmm0
        0x0f, 0x28, 0xc8, // ASM: movaps xmm1,xmm0
        0xf3, 0x41, 0x0f, 0x58, 0x08, // ASM: addss xmm1,[r8]
        0x45, 0x85, 0xc9, // ASM: test r9d,r9d
        0x74, 0x04, // ASM: je 0x1e
        0xf3, 0x0f, 0x58, 0xc9, // ASM: addss xmm1,xmm1
        0xf3, 0x0f, 0x11, 0x02, // ASM: movss [rdx],xmm0
        0xf2, 0x0f, 0x11, 0x4a, 0x08, // ASM: movsd [rdx+8],xmm1
        0xc3, // ASM: ret
    ]);
    assert!(!text.contains("float var"), "{text}");
}

/// `fld` of a single and `fstp` of a quadword leave the bits of the `double` in the
/// slot, for a general register as for a callee that takes its two halves.
#[test]
fn a_single_the_x87_stores_as_a_quadword_is_widened() {
    let text = runs_agree(
        &program64(&[
            0x48, 0x83, 0xec, 0x18, // ASM: sub rsp,0x18
            0xd9, 0x01, // ASM: fld dword [rcx]
            0xdd, 0x5c, 0x24, 0x08, // ASM: fstp qword [rsp+8]
            0x48, 0x8b, 0x44, 0x24, 0x08, // ASM: mov rax,[rsp+8]
            0x48, 0x83, 0xc4, 0x18, // ASM: add rsp,0x18
            0xc3, // ASM: ret
        ]),
        0x1_4000_1000,
    );
    assert!(text.contains("(double)*(float*)a1"), "{text}");
}

/// A 32-bit callee takes the low half of the `double` on the stack, as `_isnan`
/// reads its argument by halves: of a single the x87 widened, and of a loaded
/// `double`, as an integer and as a `float`.
#[test]
fn a_32_bit_callee_takes_the_low_half_of_a_double() {
    let halves = [
        0x8b, 0x44, 0x24, 0x08, // ASM: mov eax,[esp+8]
        0x0b, 0x44, 0x24, 0x04, // ASM: or eax,[esp+4]
        0xc3, // ASM: ret
    ];
    let float = [
        0xd9, 0x44, 0x24, 0x04, // ASM: fld dword [esp+4]
        0xd8, 0xc0, // ASM: fadd st0,st0
        0xc3, // ASM: ret
    ];
    let single = [0xd9, 0x00]; // ASM: fld dword [eax]
    let double = [0xdd, 0x00]; // ASM: fld qword [eax]
    let widened = ".from = (double)*(float*)a1 }).to";
    for (load, callee, passed) in [
        (single, &halves[..], widened),
        (single, &float, widened),
        (double, &halves, "(*(uint32_t*)a1"),
        (double, &float, "(*(float*)a1"),
    ] {
        let mut code = vec![0x8b, 0x44, 0x24, 0x04]; // ASM: mov eax,[esp+4]
        code.extend(load);
        code.extend([
            0x83, 0xec, 0x08, // ASM: sub esp,8
            0xdd, 0x1c, 0x24, // ASM: fstp qword [esp]
            0xe8, 0x0f, 0x00, 0x00, 0x00, // ASM: call 0x401020
            0x83, 0xc4, 0x08, // ASM: add esp,8
            0xc3, // ASM: ret
        ]);
        code.resize(0x20, 0xcc);
        code.extend_from_slice(callee);
        let text = decompiled(&crate::program32(&code), 0x40_1000);
        assert!(text.contains(passed), "{text}");
    }
}

/// A System V callee that reads a `float` takes the low four bytes of the sixteen
/// stored for it.
#[test]
fn sixteen_bytes_on_the_stack_of_a_callee_that_reads_a_float_are_cut() {
    let mut code = vec![
        0x48, 0x83, 0xec, 0x18, // ASM: sub rsp,0x18
        0x0f, 0x10, 0x07, // ASM: movups xmm0,[rdi]
        0x0f, 0x11, 0x04, 0x24, // ASM: movups [rsp],xmm0
        0xe8, 0x10, 0x00, 0x00, 0x00, // ASM: call 0x140001020
        0x48, 0x83, 0xc4, 0x18, // ASM: add rsp,0x18
        0xc3, // ASM: ret
    ];
    code.resize(0x20, 0xcc);
    code.extend([
        0xf3, 0x0f, 0x10, 0x44, 0x24, 0x08, // ASM: movss xmm0,[rsp+8]
        0xf3, 0x0f, 0x58, 0xc0, // ASM: addss xmm0,xmm0
        0xc3, // ASM: ret
    ]);
    let mut p = program64(&code);
    p.format = borer_engine::program::BinaryFormat::Elf;
    let text = decompiled(&p, 0x1_4000_1000);
    assert!(text.contains("*(float*)a1)"), "{text}");
}

/// A constant is passed as the `double` its bits are to a callee that reads its
/// word both as a `double` and as an integer, since its header says `double`.
#[test]
fn a_constant_on_the_stack_is_the_double_its_bits_are_for_a_callee_that_reads_both() {
    let mut code = vec![
        0x48, 0x83, 0xec, 0x38, // ASM: sub rsp,0x38
        0x48, 0xc7, 0x44, 0x24, 0x20, 0x05, 0x00, 0x00, 0x00, // ASM: mov qword [rsp+0x20],5
        0xe8, 0x1e, 0x00, 0x00, 0x00, // ASM: call 0x140001030
        0x48, 0x83, 0xc4, 0x38, // ASM: add rsp,0x38
        0xc3, // ASM: ret
    ];
    code.resize(0x30, 0xcc);
    code.extend([
        0x45, 0x85, 0xc0, // ASM: test r8d,r8d
        0x74, 0x0b, // ASM: je 0x140001040
        0xf2, 0x0f, 0x10, 0x44, 0x24, 0x28, // ASM: movsd xmm0,[rsp+0x28]
        0xf2, 0x0f, 0x11, 0x01, // ASM: movsd [rcx],xmm0
        0xc3, // ASM: ret
        0x48, 0x8b, 0x44, 0x24, 0x28, // ASM: mov rax,[rsp+0x28]
        0x48, 0x89, 0x01, // ASM: mov [rcx],rax
        0xc3, // ASM: ret
    ]);
    let text = decompiled(&program64(&code), 0x1_4000_1000);
    assert!(text.contains(", 0x0.0000000000005p-1022)"), "{text}");
}

/// A `double` moved to the stack through a general register reaches an import
/// that declares one there as the `double`.
///
/// Nothing says whether the structure it returns is small enough for `rax` or
/// moves the arguments by one, so the word stays its bits where only one of the
/// two positions is a `double`.
#[test]
fn a_double_moved_to_the_stack_by_its_bits_reaches_an_import_as_one() {
    let code = [
        0x48, 0x83, 0xec, 0x38, // ASM: sub rsp,0x38
        0x48, 0x8b, 0x01, // ASM: mov rax,[rcx]
        0x48, 0x89, 0x44, 0x24, 0x28, // ASM: mov [rsp+0x28],rax
        0xc7, 0x44, 0x24, 0x20, 0x07, 0x00, 0x00, 0x00, // ASM: mov dword [rsp+0x20],7
        0xff, 0x15, 0xe6, 0x0f, 0x00, 0x00, // ASM: call [0x140002000]
        0x48, 0x83, 0xc4, 0x38, // ASM: add rsp,0x38
        0xc3, // ASM: ret
    ];
    for (name, passed) in [
        ("?f@@YA?AUFoo@@HHHHNN@Z", ", *(double*)a1"),
        ("?f@@YA?AUFoo@@HHHHNH@Z", ", *(uint64_t*)a1"),
    ] {
        let mut p = program64_with_data(&code, &[0; 8]);
        p.symbols = vec![Symbol {
            name: format!("engine.dll!{name}"),
            addr: 0x1_4000_2000,
            kind: SymbolKind::Import,
        }];
        let text = decompiled(&p, 0x1_4000_1000);
        assert!(text.contains(passed), "{name}: {text}");
    }
}

/// A `float` an import's name declares is passed as one, also from a slot whose
/// eight bytes were copied as a `double`.
#[test]
fn a_float_parameter_of_an_import_takes_the_low_half_of_a_double_slot() {
    let mut p = double_on_the_stack(
        0x20,
        &[0xff, 0x15, 0xdb, 0x0f, 0x00, 0x00], // ASM: call [0x140002000]
        &[],
    );
    p.symbols = vec![Symbol {
        name: "engine.dll!?g@@YAXHHHHM@Z".to_owned(),
        addr: 0x1_4000_2000,
        kind: SymbolKind::Import,
    }];
    let text = decompiled(&p, 0x1_4000_1000);
    assert!(text.contains(", *(float*)&local_10)"), "{text}");
}

/// Decompiles a function with its callee's fifth parameter typed by an agent.
///
/// # Arguments
///
/// * `p` - The program.
/// * `callee` - The entry of the function whose parameter is typed.
/// * `declaration` - The parameter's type and name.
/// * `entry` - The entry of the function decompiled.
fn with_a_typed_fifth(p: &Program, callee: u64, declaration: &str, entry: u64) -> String {
    with_a_typed_fifth_under(Overlay::default(), p, callee, declaration, entry)
}

/// Decompiles as [`with_a_typed_fifth`] does, under an overlay.
///
/// # Arguments
///
/// * `overlay` - What the agent stated before.
/// * `p` - The program.
/// * `callee` - The entry of the function whose parameter is typed.
/// * `declaration` - The parameter's type and name.
/// * `entry` - The entry of the function decompiled.
fn with_a_typed_fifth_under(
    mut overlay: Overlay,
    p: &Program,
    callee: u64,
    declaration: &str,
    entry: u64,
) -> String {
    let stated = Var::parse(declaration).map(|var| (VarKey::Param(4), var));
    assert!(stated.is_ok(), "{declaration} does not parse");
    overlay.vars.entry(callee).or_default().extend(stated);
    decompile(p, &Analysis::compute(p), &overlay, entry).unwrap_or_default()
}

/// A parameter typed `FLOAT` is a `float`, so an integer read of it takes its
/// bits.
#[test]
fn a_parameter_typed_by_another_name_of_float_is_read_by_its_bits() {
    let p = program64(&[
        0x8b, 0x44, 0x24, 0x28, // ASM: mov eax,[rsp+0x28]
        0xc3, // ASM: ret
    ]);
    let text = with_a_typed_fifth(&p, 0x1_4000_1000, "FLOAT x", 0x1_4000_1000);
    assert!(text.contains("FLOAT x)"), "{text}");
    assert!(text.contains("*(uint32_t*)&x"), "{text}");
}

/// An agent's typedef wins over the SDK's of the same name: a `FLOAT` stated to
/// be an integer has no bits to take.
#[test]
fn an_agents_typedef_wins_over_an_sdk_name() {
    let p = program64(&[
        0x8b, 0x44, 0x24, 0x28, // ASM: mov eax,[rsp+0x28]
        0xc3, // ASM: ret
    ]);
    let mut overlay = Overlay::default();
    let integer = UserType::Alias(parse_type("u32").expect("a type the language spells"));
    overlay.types.insert("FLOAT".to_owned(), integer);
    let text = with_a_typed_fifth_under(overlay, &p, 0x1_4000_1000, "FLOAT x", 0x1_4000_1000);
    assert!(text.contains("FLOAT x)"), "{text}");
    assert!(!text.contains("&x"), "{text}");
}

/// A stack parameter typed an integer is read as a `double` by its bits.
#[test]
fn an_integer_parameter_on_the_stack_is_read_as_a_double_by_its_bits() {
    let p = program64(&[
        0xf2, 0x0f, 0x10, 0x44, 0x24, 0x28, // ASM: movsd xmm0,[rsp+0x28]
        0xf2, 0x0f, 0x58, 0xc0, // ASM: addsd xmm0,xmm0
        0xc3, // ASM: ret
    ]);
    let text = with_a_typed_fifth(&p, 0x1_4000_1000, "uint64_t x", 0x1_4000_1000);
    assert!(text.contains("*(double*)&x"), "{text}");
    let text = with_a_typed_fifth(&p, 0x1_4000_1000, "double x", 0x1_4000_1000);
    assert!(text.contains("double x)"), "{text}");
    assert!(!text.contains("&x"), "{text}");
}

/// A function at `0x140001000` that copies a `double` to the stack for its
/// callee at `0x140001030`, whose body reads the word as an integer.
fn copies_a_double_to_a_callees_stack() -> Program {
    let mut code = vec![
        0x48, 0x83, 0xec, 0x38, // ASM: sub rsp,0x38
        0xf2, 0x0f, 0x10, 0x01, // ASM: movsd xmm0,[rcx]
        0xf2, 0x0f, 0x11, 0x44, 0x24, 0x20, // ASM: movsd [rsp+0x20],xmm0
        0xe8, 0x1d, 0x00, 0x00, 0x00, // ASM: call 0x140001030
        0x48, 0x83, 0xc4, 0x38, // ASM: add rsp,0x38
        0xc3, // ASM: ret
    ];
    code.resize(0x30, 0xcc);
    code.extend([
        0x48, 0x8b, 0x44, 0x24, 0x28, // ASM: mov rax,[rsp+0x28]
        0x48, 0x89, 0x01, // ASM: mov [rcx],rax
        0xc3, // ASM: ret
    ]);
    program64(&code)
}

/// A stack word is passed at the type the callee's header prints, though its body
/// reads the word otherwise.
#[test]
fn a_stack_word_takes_the_type_an_agent_gave_the_parameter() {
    let p = copies_a_double_to_a_callees_stack();
    for (declaration, passed) in [
        ("double x", "*(double*)a1)"),
        ("DOUBLE x", "*(double*)a1)"),
        ("uint64_t x", "*(uint64_t*)a1)"),
    ] {
        let text = with_a_typed_fifth(&p, 0x1_4000_1030, declaration, 0x1_4000_1000);
        assert!(text.contains(passed), "{declaration}: {text}");
    }
}

/// A stack word nobody typed is passed as a `double` once an agent makes the word
/// its callee's header prints a typedef of one, also after the text was kept.
#[test]
fn a_stack_word_follows_an_edit_of_the_word_its_callee_prints() {
    let p = copies_a_double_to_a_callees_stack();
    let a = Analysis::compute(&p);
    let plain = Overlay::default();
    let text = decompile(&p, &a, &plain, 0x1_4000_1000).unwrap_or_default();
    assert!(text.contains("*(uint64_t*)a1)"), "{text}");
    let mut edited = plain.clone();
    let double = UserType::Alias(parse_type("f64").expect("a type the language spells"));
    edited.types.insert("uint64_t".to_owned(), double);
    a.derived.moved(&a, &plain, &edited);
    let text = decompile(&p, &a, &edited, 0x1_4000_1000).unwrap_or_default();
    assert!(text.contains("*(double*)a1)"), "{text}");
}

/// A word stored zero-extended and read back as a `double` is no `float` load:
/// the `double` has the word in its low half.
#[test]
fn a_word_read_back_as_a_double_is_no_single() {
    let text = decompiled(
        &program64(&[
            0x8b, 0x01, // ASM: mov eax,[rcx]
            0x48, 0x89, 0x44, 0x24, 0x08, // ASM: mov [rsp+8],rax
            0xf2, 0x0f, 0x10, 0x44, 0x24, 0x08, // ASM: movsd xmm0,[rsp+8]
            0xc3, // ASM: ret
        ]),
        0x1_4000_1000,
    );
    assert!(!text.contains("*(float*)"), "{text}");
}

/// A 32-bit load zero-extended and read as a `double` is the `double` those 64
/// bits encode, not the integer converted and not eight bytes loaded.
///
/// It is reloaded from the stack and returned or passed, and moved from a
/// general register and added.
#[test]
fn a_zero_extended_load_read_as_a_double_is_its_bits() {
    const BITS: &str = "((union { uint64_t from; double to; }){ .from = *(uint32_t*)a1 }).to";
    let spilled = [
        0x8b, 0x01, // ASM: mov eax,[rcx]
        0x48, 0x89, 0x44, 0x24, 0x08, // ASM: mov [rsp+8],rax
        0xf2, 0x0f, 0x10, 0x44, 0x24, 0x08, // ASM: movsd xmm0,[rsp+8]
        0xc3, // ASM: ret
    ];
    let text = runs_agree(&program64(&spilled), 0x1_4000_1000);
    assert!(text.contains(&format!("return {BITS};")), "{text}");
    let added = [
        0x8b, 0x01, // ASM: mov eax,[rcx]
        0x66, 0x48, 0x0f, 0x6e, 0xc0, // ASM: movq xmm0,rax
        0xf2, 0x0f, 0x58, 0xc0, // ASM: addsd xmm0,xmm0
        0xc3, // ASM: ret
    ];
    let text = runs_agree(&program64(&added), 0x1_4000_1000);
    assert!(text.contains(&format!("{BITS} + {BITS}")), "{text}");
    let reloaded = [
        0x8b, 0x01, // ASM: mov eax,[rcx]
        0x48, 0x89, 0x44, 0x24, 0x20, // ASM: mov [rsp+0x20],rax
        0xf2, 0x0f, 0x10, 0x4c, 0x24, 0x20, // ASM: movsd xmm1,[rsp+0x20]
    ];
    let (text, _) = passed_a_float(&reloaded, &TAKES_A_DOUBLE);
    assert!(
        text.contains(&format!("sub_140001020(a1, {BITS})")),
        "{text}"
    );
}

/// The bits of a `float` moved whole to a general register are its 32 bits with
/// zeros above, not those of the `double` of its value: of one loaded and of a
/// sum.
#[test]
fn the_whole_register_of_a_float_is_its_bits_zero_extended() {
    let loaded = [
        0xf3, 0x0f, 0x10, 0x01, // ASM: movss xmm0,[rcx]
        0x66, 0x48, 0x0f, 0x7e, 0xc0, // ASM: movq rax,xmm0
        0x48, 0x89, 0x02, // ASM: mov [rdx],rax
        0xc3, // ASM: ret
    ];
    let text = runs_agree(&program64(&loaded), 0x1_4000_1000);
    assert!(text.contains("*(uint32_t*)a1;"), "{text}");
    let summed = [
        0xf3, 0x0f, 0x10, 0x01, // ASM: movss xmm0,[rcx]
        0xf3, 0x0f, 0x58, 0xc0, // ASM: addss xmm0,xmm0
        0x66, 0x48, 0x0f, 0x7e, 0xc0, // ASM: movq rax,xmm0
        0x48, 0x89, 0x02, // ASM: mov [rdx],rax
        0xc3, // ASM: ret
    ];
    let text = runs_agree(&program64(&summed), 0x1_4000_1000);
    assert!(
        text.contains("union { float from; uint32_t to; }"),
        "{text}"
    );
}

/// A function that adds the `double` it takes in `xmm1` to itself and stores it
/// through its pointer.
const TAKES_A_DOUBLE: [u8; 9] = [
    0xf2, 0x0f, 0x58, 0xc9, // ASM: addsd xmm1,xmm1
    0xf2, 0x0f, 0x11, 0x09, // ASM: movsd [rcx],xmm1
    0xc3, // ASM: ret
];

/// Returns the text of a function that calls one at `0x140001020` with a pointer
/// and a float, and the text of that one.
///
/// # Arguments
///
/// * `load` - The code that sets `xmm1`, at `0x140001004`.
/// * `callee` - The code of the function called.
fn passed_a_float(load: &[u8], callee: &[u8]) -> (String, String) {
    let call = 0x20 - 4 - 5 - load.len().to_le_bytes()[0];
    let mut code = vec![0x48, 0x83, 0xec, 0x28]; // ASM: sub rsp,0x28
    code.extend_from_slice(load);
    code.extend([
        0xe8, call, 0x00, 0x00, 0x00, // ASM: call 0x140001020
        0x48, 0x83, 0xc4, 0x28, // ASM: add rsp,0x28
        0xc3, // ASM: ret
    ]);
    code.resize(0x20, 0xcc);
    code.extend_from_slice(callee);
    let p = program64(&code);
    (decompiled(&p, 0x1_4000_1000), decompiled(&p, 0x1_4000_1020))
}

/// An integer a register holds is passed to a callee that takes a `double` as
/// the `double` its bits are: a 32-bit load zero-extended, which is no `float`,
/// and a parameter.
#[test]
fn an_integer_register_is_passed_as_the_double_its_bits_are() {
    let loaded = [
        0x8b, 0x01, // ASM: mov eax,[rcx]
        0x66, 0x48, 0x0f, 0x6e, 0xc8, // ASM: movq xmm1,rax
    ];
    let (load, _) = passed_a_float(&loaded, &TAKES_A_DOUBLE);
    let bits = "((union { uint64_t from; double to; }){ .from = *(uint32_t*)a1 }).to";
    assert!(
        load.contains(&format!("sub_140001020(a1, {bits})")),
        "{load}"
    );
    let moved = [0x66, 0x48, 0x0f, 0x6e, 0xca]; // ASM: movq xmm1,rdx
    let (parameter, _) = passed_a_float(&moved, &TAKES_A_DOUBLE);
    assert!(
        parameter.contains("sub_140001020(a1, *(double*)&a2)"),
        "{parameter}"
    );
}

/// A callee that stores its argument whole tells no width, and its header says
/// `float`. The 64 bits passed to it are not cut to 32.
#[test]
fn an_integer_register_is_not_cut_to_a_float_of_unknown_width() {
    let moved = [0x66, 0x48, 0x0f, 0x6e, 0xca]; // ASM: movq xmm1,rdx
    let stores = [0x0f, 0x13, 0x09, 0xc3]; // ASM: movlps [rcx],xmm1; ret
    let (caller, callee) = passed_a_float(&moved, &stores);
    assert!(callee.contains("float a2)"), "{callee}");
    assert!(caller.contains("sub_140001020(a1, a2)"), "{caller}");
}

/// An integer returned or added as a float is the float its bits are, not the
/// number converted: a parameter reloaded from the stack, a sum, a negation, a
/// call's result and the low half `movd` moves.
#[test]
fn an_integer_read_as_a_float_is_its_bits() {
    let mut call = vec![
        0x48, 0x83, 0xec, 0x28, // ASM: sub rsp,0x28
        0xe8, 0x17, 0x00, 0x00, 0x00, // ASM: call 0x140001020
        0x66, 0x48, 0x0f, 0x6e, 0xc0, // ASM: movq xmm0,rax
        0xf2, 0x0f, 0x58, 0xc0, // ASM: addsd xmm0,xmm0
        0x48, 0x83, 0xc4, 0x28, // ASM: add rsp,0x28
        0xc3, // ASM: ret
    ];
    call.resize(0x20, 0xcc);
    call.extend([0x48, 0x8d, 0x41, 0x01, 0xc3]); // ASM: lea rax,[rcx+1]; ret
    let cases: [(&[u8], &str); 5] = [
        (
            &[
                0x48, 0x89, 0x4c, 0x24, 0x08, // ASM: mov [rsp+8],rcx
                0xf2, 0x0f, 0x10, 0x44, 0x24, 0x08, // ASM: movsd xmm0,[rsp+8]
                0xc3, // ASM: ret
            ],
            "return *(double*)&a1;",
        ),
        (
            &[
                0x48, 0x8d, 0x04, 0x11, // ASM: lea rax,[rcx+rdx]
                0x66, 0x48, 0x0f, 0x6e, 0xc0, // ASM: movq xmm0,rax
                0xf2, 0x0f, 0x58, 0xc0, // ASM: addsd xmm0,xmm0
                0xc3, // ASM: ret
            ],
            "double to; }){ .from = a1 + a2 }).to + ",
        ),
        (
            &[
                0x48, 0xf7, 0xd9, // ASM: neg rcx
                0x66, 0x48, 0x0f, 0x6e, 0xc1, // ASM: movq xmm0,rcx
                0xf2, 0x0f, 0x58, 0xc0, // ASM: addsd xmm0,xmm0
                0xc3, // ASM: ret
            ],
            "double to; }){ .from = -a1 }).to + ",
        ),
        (
            &[
                0x66, 0x0f, 0x6e, 0xc1, // ASM: movd xmm0,ecx
                0xf3, 0x0f, 0x58, 0xc0, // ASM: addss xmm0,xmm0
                0xc3, // ASM: ret
            ],
            "float to; }){ .from = a1",
        ),
        (&call, "*(double*)&"),
    ];
    for (code, want) in cases {
        let text = runs_agree(&program64(code), 0x1_4000_1000);
        assert!(text.contains(want), "{text}");
    }
}

/// A register declared a `double` takes an integer written out before a join by
/// its bits.
#[test]
fn an_integer_written_to_a_double_register_is_its_bits() {
    let code = [
        0x66, 0x48, 0x0f, 0x6e, 0xc1, // ASM: movq xmm0,rcx
        0x48, 0x85, 0xd2, // ASM: test rdx,rdx
        0x74, 0x04, // ASM: je past the sum
        0xf2, 0x0f, 0x58, 0xc0, // ASM: addsd xmm0,xmm0
        0xf2, 0x0f, 0x59, 0xc0, // ASM: mulsd xmm0,xmm0
        0xc3, // ASM: ret
    ];
    let text = runs_agree(&program64(&code), 0x1_4000_1000);
    assert!(text.contains("*(double*)&a1"), "{text}");
    assert!(
        !text.contains("= a1;") && !text.contains("return a1;"),
        "{text}"
    );
}

/// `movsd` of an integer to memory stores the integer, where a `double` store
/// would convert it.
#[test]
fn an_integer_stored_by_a_float_move_is_stored_as_the_integer() {
    let code = [
        0x66, 0x48, 0x0f, 0x6e, 0xc1, // ASM: movq xmm0,rcx
        0xf2, 0x0f, 0x11, 0x02, // ASM: movsd [rdx],xmm0
        0xc3, // ASM: ret
    ];
    let text = runs_agree(&program64(&code), 0x1_4000_1000);
    assert!(text.contains("(uint64_t*)a2 = a1;"), "{text}");
}

/// `movq` of a register that holds a `double` on one path and an integer's bits
/// on the other stores the `double` it is declared.
#[test]
fn an_integer_store_of_a_double_register_is_the_double() {
    let code = [
        0x66, 0x48, 0x0f, 0x6e, 0xc1, // ASM: movq xmm0,rcx
        0x4d, 0x85, 0xc0, // ASM: test r8,r8
        0x74, 0x04, // ASM: je past the sum
        0xf2, 0x0f, 0x58, 0xc0, // ASM: addsd xmm0,xmm0
        0x66, 0x0f, 0xd6, 0x02, // ASM: movq [rdx],xmm0
        0xc3, // ASM: ret
    ];
    let text = runs_agree(&program64(&code), 0x1_4000_1000);
    assert!(text.contains("*(double*)a2 = "), "{text}");
}

/// A truncated float whose zero-extended 32 bits a `double` reads is not
/// sign-extended by the union that reads them.
#[test]
fn a_truncated_float_read_as_a_double_is_zero_extended() {
    let text = decompiled(
        &program64(&[
            0xf3, 0x0f, 0x2c, 0xc0, // ASM: cvttss2si eax,xmm0
            0x66, 0x48, 0x0f, 0x6e, 0xc0, // ASM: movq xmm0,rax
            0xf2, 0x0f, 0x58, 0xc0, // ASM: addsd xmm0,xmm0
            0xc3, // ASM: ret
        ]),
        0x1_4000_1000,
    );
    assert!(text.contains(".from = "), "{text}");
    assert!(!text.contains(".from = (int32_t)a1 }"), "{text}");
}

/// `fld` of an integer sum pushed on the stack loads the `float` its bits are, and
/// so does one of an integer parameter saved there.
#[test]
fn an_integer_loaded_on_the_x87_stack_is_its_bits() {
    let text = decompiled(
        &super::program32(&[
            0x8b, 0x44, 0x24, 0x04, // ASM: mov eax,[esp+4]
            0x03, 0x44, 0x24, 0x08, // ASM: add eax,[esp+8]
            0x50, // ASM: push eax
            0xd9, 0x04, 0x24, // ASM: fld dword [esp]
            0x59, // ASM: pop ecx
            0xc3, // ASM: ret
        ]),
        0x401_000,
    );
    assert!(text.contains("float to; }){ .from = "), "{text}");
    let text = runs_agree(
        &program64(&[
            0x89, 0x4c, 0x24, 0x08, // ASM: mov [rsp+8],ecx
            0xd9, 0x44, 0x24, 0x08, // ASM: fld dword [rsp+8]
            0xdd, 0x1a, // ASM: fstp qword [rdx]
            0xc3, // ASM: ret
        ]),
        0x1_4000_1000,
    );
    assert!(text.contains("*(double*)a2 = "), "{text}");
    assert!(!text.contains("= a1;"), "{text}");
}
