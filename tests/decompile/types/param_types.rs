//! Parameter types read off the code: what a function's own accesses and
//! the calls it makes show its parameters to be.

#![expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]

use crate::decompiled;
use borer_engine::analysis::decompile::{decompile, decompile_all, decompile_named};
use borer_engine::analysis::protos::Proto;
use borer_engine::analysis::utypes::{UserType, parse_type};
use borer_engine::analysis::{Analysis, Overlay};
use borer_engine::dwarf::{self, Extent, Parameter, Subprogram, Typedefs};
use borer_engine::program::{Arch, BinaryFormat, Program, Section, Symbol, SymbolKind};
use borer_engine::progress::Workers;
use decompiled::{program64, program64_with_data, replays_clean, runs_agree};
use std::collections::BTreeMap;
use std::num::NonZeroUsize;

/// The caller of [`passes_to_strlen`] that hands its `rcx` to `g`:
/// `sub rsp,0x28; mov rax,rcx; mov rcx,rax; call g; add rsp,0x28; ret`.
const PASSES_A1: [u8; 20] = [
    0x48, 0x83, 0xec, 0x28, // ASM: sub rsp, 0x28
    0x48, 0x89, 0xc8, // ASM: mov rax, rcx
    0x48, 0x89, 0xc1, // ASM: mov rcx, rax
    0xe8, 0x11, 0x00, 0x00, 0x00, // ASM: call 0x140001020
    0x48, 0x83, 0xc4, 0x28, // ASM: add rsp, 0x28
    0xc3, // ASM: ret
];

/// Returns the image of a caller and a callee.
///
/// The caller `f` at `0x1_4000_1000` calls `g` at `0x1_4000_1020`, which
/// runs `nops` no-ops and hands its `rcx` to `strlen`.
///
/// # Arguments
///
/// * `caller` - The bytes of `f`, at most `0x20`.
/// * `nops` - The no-ops `g` runs first, which make it larger.
fn passes_to_strlen(caller: &[u8], nops: u8) -> Program {
    let mut code = caller.to_vec();
    code.resize(0x20, 0xcc);
    code.extend_from_slice(&[0x48, 0x83, 0xec, 0x28]); // ASM: sub rsp, 0x28
    code.resize(code.len() + usize::from(nops), 0x90); // ASM: nop
    call_strlen(&mut code);
    code.extend_from_slice(&[
        0x48, 0x83, 0xc4, 0x28, // ASM: add rsp, 0x28
        0xc3, // ASM: ret
    ]);
    with_strlen(&code)
}

/// Appends a call of `strlen` through its import slot at `0x1_4000_2000`
/// ([`with_strlen`]) to code placed at `0x1_4000_1000`.
///
/// # Arguments
///
/// * `code` - The code so far.
#[expect(
    clippy::unwrap_used,
    reason = "a fixture builder: the code stays within its page"
)]
fn call_strlen(code: &mut Vec<u8>) {
    let disp = u32::try_from(0x1000 - (code.len() + 6)).unwrap();
    code.extend_from_slice(&[0xff, 0x15]); // ASM: call [rip+disp]
    code.extend_from_slice(&disp.to_le_bytes());
}

/// Returns the image of `code` at `0x1_4000_1000` with the import slot of
/// `strlen` at `0x1_4000_2000`.
///
/// # Arguments
///
/// * `code` - The bytes of `.text`, at most a page.
fn with_strlen(code: &[u8]) -> Program {
    let mut p = program64_with_data(code, &[0u8; 8]);
    p.symbols = vec![Symbol {
        name: "msvcrt.dll!strlen".to_owned(),
        addr: 0x1_4000_2000,
        kind: SymbolKind::Import,
    }];
    p
}

/// What one function of [`calling`] does.
#[derive(Debug, Clone, Copy)]
enum Body {
    /// Stores its first parameter, then calls each function named, by
    /// position, with it in turn.
    Calls(&'static [usize]),
    /// Stores its first parameter, then hands it to `strlen`.
    Strlen,
    /// Returns its first parameter plus one, `lea eax, [rcx+1]; ret`: a
    /// body a caller's unit defines.
    Closed,
}

/// Returns the image of functions `0x40` bytes apart from `0x1_4000_1000`,
/// function `i` doing what `bodies[i]` says.
///
/// # Arguments
///
/// * `bodies` - Per function, what it does.
#[expect(
    clippy::unwrap_used,
    reason = "a fixture builder: every offset fits in its page"
)]
fn calling(bodies: &[Body]) -> Program {
    let mut code = Vec::new();
    for (i, body) in bodies.iter().enumerate() {
        code.resize(0x40 * i, 0xcc);
        let callees = match body {
            Body::Closed => {
                code.extend_from_slice(&[
                    0x8d, 0x41, 0x01, // ASM: lea eax, [rcx+1]
                    0xc3, // ASM: ret
                ]);
                continue;
            }
            Body::Calls(callees) => callees,
            Body::Strlen => &[][..],
        };
        code.extend_from_slice(&[
            0x48, 0x83, 0xec, 0x28, // ASM: sub rsp, 0x28
            0x48, 0x89, 0x4c, 0x24, 0x30, // ASM: mov [rsp+0x30], rcx
        ]);
        for &c in callees {
            code.extend_from_slice(&[0x48, 0x8b, 0x4c, 0x24, 0x30]); // ASM: mov rcx, [rsp+0x30]
            let rel = i32::try_from(0x40 * c).unwrap() - i32::try_from(code.len() + 5).unwrap();
            code.push(0xe8); // ASM: call rel32
            code.extend_from_slice(&rel.to_le_bytes());
        }
        if callees.is_empty() {
            call_strlen(&mut code);
        }
        code.extend_from_slice(&[
            0x48, 0x83, 0xc4, 0x28, // ASM: add rsp, 0x28
            0xc3, // ASM: ret
        ]);
    }
    with_strlen(&code)
}

/// Sweeps the functions at `entries` on one worker.
///
/// # Arguments
///
/// * `p` - The image.
/// * `entries` - The functions' entries.
///
/// # Returns
///
/// The analysis the sweep ran on, with what it left in the memo, and the
/// texts in the order of `entries`, each one checked to be there.
fn swept_on_one_worker(p: &Program, entries: &[u64]) -> (Analysis, Vec<String>) {
    let a = Analysis::compute(p);
    let one = Workers(NonZeroUsize::MIN);
    let texts = one.within(|| decompile_all(p, &a, &Overlay::default(), entries));
    assert!(texts.iter().all(Option::is_some), "{texts:?}");
    (a, texts.into_iter().flatten().collect())
}

/// Sweeps [`PASSES_A1`] and a `g` running `nops` no-ops, larger than its
/// caller, on one worker, so the sweep decompiles `g` first.
///
/// # Arguments
///
/// * `nops` - The no-ops `g` runs first.
///
/// # Returns
///
/// The plain decompiles the sweep left in the memo, the caller's swept
/// text and its text decompiled alone.
fn swept_after_a_larger_callee(nops: u8) -> (usize, String, String) {
    let p = passes_to_strlen(&PASSES_A1, nops);
    let entries = [0x1_4000_1000, 0x1_4000_1020];
    let (a, swept) = swept_on_one_worker(&p, &entries);
    let caller = swept.into_iter().next().unwrap_or_default();
    let alone = decompile(&p, &Analysis::compute(&p), &Overlay::default(), entries[0]);
    (
        a.derived.held("plain_text"),
        caller,
        alone.unwrap_or_default(),
    )
}

/// A swept caller reads a callee's parameter types from the decompile the
/// callee filed and decompiles it no second time.
///
/// `g` runs 30 no-ops: larger than its caller, so the sweep takes it
/// first, and too large for the unit to define, so only its parameter
/// types are read.
#[test]
fn a_caller_reads_a_swept_callees_pointer_types() {
    let (plain, caller, alone) = swept_after_a_larger_callee(30);
    assert!(caller.contains("(char *a1)"), "{caller}");
    assert_eq!(caller, alone);
    assert_eq!(plain, 0, "the callee was decompiled again for its caller");
}

/// A swept caller builds a small callee's definition in its unit from the
/// decompile the callee filed, as it reads its parameter types.
///
/// `g` runs 8 no-ops: larger than its caller, so the sweep takes it
/// first, and small enough for the caller's unit to ask for its
/// definition.
#[test]
fn a_caller_defines_a_swept_callee_from_its_filed_decompile() {
    let (plain, caller, alone) = swept_after_a_larger_callee(8);
    assert!(caller.contains("sub_140001020(char *)"), "{caller}");
    assert_eq!(caller, alone);
    assert_eq!(plain, 0, "the callee was decompiled again for its caller");
}

/// Checks a sweep decompiles a callee whose types its caller reads once.
///
/// The sweep renders the callee first, and the caller reads the decompile
/// the callee filed, which the sweep lets go of once the caller is done.
///
/// The image of [`a_parameter_passed_to_a_typed_callee_takes_its_type`],
/// whose caller is the larger function, which a sweep taking the largest
/// first rendered before its callee.
#[test]
fn a_sweep_decompiles_a_called_leaf_once() {
    let p = passes_to_strlen(&PASSES_A1, 0);
    let (a, _) = swept_on_one_worker(&p, &[0x1_4000_1000, 0x1_4000_1020]);
    assert_eq!(
        a.derived.held("plain_text"),
        0,
        "the leaf was decompiled again"
    );
    assert_eq!(a.derived.held("callee_pointers"), 1);
    assert_eq!(
        a.derived.held("swept_text"),
        0,
        "the filed decompile was kept"
    );
}

/// Checks a two-worker sweep decompiles a callee its caller reads once.
///
/// This holds though the second worker starts the caller while the
/// callee runs: the caller waits for the decompile the callee files before
/// it reads it.
///
/// `g` runs 255 no-ops, so the sweep takes it first and it runs long.
/// Twenty sweeps, each on a fresh analysis; on a host of one core the
/// sweep has one worker and the callee always ends first.
#[test]
fn a_caller_started_beside_its_callee_waits_for_it() {
    let p = passes_to_strlen(&PASSES_A1, 255);
    let entries = [0x1_4000_1000, 0x1_4000_1020];
    let two = Workers(NonZeroUsize::new(2).unwrap_or(NonZeroUsize::MIN));
    for _ in 0..20 {
        let a = Analysis::compute(&p);
        let texts = two.within(|| decompile_all(&p, &a, &Overlay::default(), &entries));
        assert!(texts.iter().all(Option::is_some), "{texts:?}");
        assert_eq!(a.derived.held("plain_text"), 0, "decompiled twice");
    }
}

/// A sweep's texts do not depend on the order it takes its functions in:
/// on one worker and on four, over its entries in either order, each
/// function comes out as it decompiles alone.
///
/// Seven functions, each passing its first parameter on: the first calls
/// the second and third, which call the fourth, the third calls the fifth
/// too, the fourth calls the sixth, which hands it to `strlen`, and the
/// fifth calls the sixth and the seventh, whose closed body the fifth's
/// unit defines. On either count of workers the sweep decompiles no
/// function twice.
#[test]
fn sweep_order_does_not_change_text() {
    use Body::{Calls, Closed, Strlen};
    let p = calling(&[
        Calls(&[1, 2]),
        Calls(&[3]),
        Calls(&[3, 4]),
        Calls(&[5]),
        Calls(&[5, 6]),
        Strlen,
        Closed,
    ]);
    let o = Overlay::default();
    let forward: Vec<u64> = (0..7).map(|i| 0x1_4000_1000 + 0x40 * i).collect();
    let backward: Vec<u64> = forward.iter().rev().copied().collect();
    let alone: BTreeMap<u64, Option<String>> = forward
        .iter()
        .map(|&e| (e, decompile(&p, &Analysis::compute(&p), &o, e)))
        .collect();
    assert!(alone.values().all(Option::is_some), "{alone:?}");
    let fifth = alone
        .get(&forward[4])
        .cloned()
        .flatten()
        .unwrap_or_default();
    let declared = |l: &str| l.starts_with("extern ") && l.contains("sub_140001180(");
    assert!(fifth.contains("sub_140001180(a1)"), "{fifth}");
    assert!(!fifth.lines().any(declared), "not defined: {fifth}");
    for workers in [1, 4] {
        for entries in [&forward, &backward] {
            let a = Analysis::compute(&p);
            let cap = Workers(NonZeroUsize::new(workers).unwrap_or(NonZeroUsize::MIN));
            let texts = cap.within(|| decompile_all(&p, &a, &o, entries));
            let swept: BTreeMap<u64, Option<String>> = entries.iter().copied().zip(texts).collect();
            assert_eq!(swept, alone, "{workers} workers");
            let twice = a.derived.held("plain_text");
            assert_eq!(twice, 0, "decompiled twice on {workers} workers");
        }
    }
}

/// A swept callee passed no parameter gets no parameter types: no caller
/// reads them.
///
/// `f` is `sub rsp,0x28; call g; add rsp,0x28; ret` and `g` is `mov
/// eax,1; ret`, which takes no parameter.
#[test]
fn a_callee_passed_no_parameter_gets_no_types() {
    let mut code = vec![
        0x48, 0x83, 0xec, 0x28, // ASM: sub rsp, 0x28
        0xe8, 0x17, 0x00, 0x00, 0x00, // ASM: call 0x140001020
        0x48, 0x83, 0xc4, 0x28, // ASM: add rsp, 0x28
        0xc3, // ASM: ret
    ];
    code.resize(0x20, 0xcc);
    code.extend_from_slice(&[
        0xb8, 0x01, 0x00, 0x00, 0x00, // ASM: mov eax, 1
        0xc3, // ASM: ret
    ]);
    let p = program64(&code);
    let a = Analysis::compute(&p);
    let entries = [0x1_4000_1000, 0x1_4000_1020];
    let texts = decompile_all(&p, &a, &Overlay::default(), &entries);
    assert!(texts.iter().all(Option::is_some), "{texts:?}");
    assert_eq!(a.derived.held("callee_pointers"), 0);
}

/// A swept callee whose caller passes it a constant gets no parameter
/// types, though its own text types its parameter: the caller passes it
/// none of its own parameters, so it reads none.
///
/// `f` is `sub rsp,0x28; mov ecx,5; call g; add rsp,0x28; ret` and `g`
/// hands its `rcx` to `strlen`.
#[test]
fn a_callee_passed_a_constant_gets_no_types() {
    const PASSES_5: [u8; 19] = [
        0x48, 0x83, 0xec, 0x28, // ASM: sub rsp, 0x28
        0xb9, 0x05, 0x00, 0x00, 0x00, // ASM: mov ecx, 5
        0xe8, 0x12, 0x00, 0x00, 0x00, // ASM: call 0x140001020
        0x48, 0x83, 0xc4, 0x28, // ASM: add rsp, 0x28
        0xc3, // ASM: ret
    ];
    let p = passes_to_strlen(&PASSES_5, 0);
    let (a, texts) = swept_on_one_worker(&p, &[0x1_4000_1000, 0x1_4000_1020]);
    assert!(texts[1].contains("(char *a1)"), "{texts:?}");
    assert_eq!(a.derived.held("callee_pointers"), 0);
}

/// A swept leaf the binary exports gets no definition: its caller's unit
/// declares it from its ABI facts, so it reads none.
///
/// The image of [`sweep_order_does_not_change_text`]'s closed leaf, called
/// by one function and exported as `leaf`.
#[test]
fn an_exported_swept_leaf_gets_no_definition() {
    let mut p = calling(&[Body::Calls(&[1]), Body::Closed]);
    p.symbols.push(Symbol {
        name: "leaf".to_owned(),
        addr: 0x1_4000_1040,
        kind: SymbolKind::Export,
    });
    let (a, texts) = swept_on_one_worker(&p, &[0x1_4000_1000, 0x1_4000_1040]);
    assert!(texts[0].contains("leaf(a1)"), "{texts:?}");
    assert_eq!(a.derived.held("unit_definition"), 0);
}

/// Two functions that call each other, each passing the other its first
/// parameter, sweep to the texts each decompiles to alone.
///
/// A callee's parameter types are built from its own text with the callee
/// notes left out; built with them, each function's item would wait on
/// the other's.
#[test]
fn mutual_callers_both_finish() {
    let mut code = PASSES_A1.to_vec();
    code.resize(0x20, 0xcc);
    code.extend_from_slice(&PASSES_A1[..10]);
    code.extend_from_slice(&[0xe8, 0xd1, 0xff, 0xff, 0xff]); // ASM: call 0x140001000
    code.extend_from_slice(&PASSES_A1[15..]);
    let (p, o) = (program64(&code), Overlay::default());
    let entries = [0x1_4000_1000, 0x1_4000_1020];
    let swept = decompile_all(&p, &Analysis::compute(&p), &o, &entries);
    let alone: Vec<Option<String>> = entries
        .iter()
        .map(|&e| decompile(&p, &Analysis::compute(&p), &o, e))
        .collect();
    assert!(alone.iter().all(Option::is_some), "{alone:?}");
    assert_eq!(swept, alone);
}

/// A parameter a call clobbers is no pointer through what the call hands
/// back.
///
/// `mov eax, edx` copies the second parameter into `rax`, the call returns
/// its own value there, and `mov rax, [rax]` loads through that result:
/// the load says nothing of `a2`, which is not a `uint64_t *`.
#[test]
fn a_load_through_a_call_result_types_no_parameter() {
    let mut code = vec![
        0x48, 0x83, 0xec, 0x28, // ASM: sub rsp,0x28
        0x89, 0xd0, // ASM: mov eax,edx
        0xe8, 0x35, 0x00, 0x00, 0x00, // ASM: call 0x1_4000_1040
        0x48, 0x8b, 0x00, // ASM: mov rax,[rax]
        0x48, 0x83, 0xc4, 0x28, // ASM: add rsp,0x28
        0xc3, // ASM: ret
    ];
    code.resize(0x40, 0xcc);
    code.extend_from_slice(&[
        0x48, 0x89, 0xc8, // ASM: mov rax,rcx
        0xc3, // ASM: ret
    ]);
    let p = program64(&code);
    let a = Analysis::compute(&p);
    let text = decompile(&p, &a, &Overlay::default(), 0x1_4000_1000).unwrap_or_default();
    assert!(!text.contains("*a2"), "{text}");
    replays_clean(&p, &a, &[0x1_4000_1000]);
}

/// A parameter passed whole to a function of the image takes the pointer
/// type that function's own text gives the parameter it lands in.
///
/// `sub rsp,0x28; mov rax,rcx; mov rcx,rax; call g; add rsp,0x28; ret`
/// hands its `rcx` to `g`, which hands its own to `strlen`: `g` takes a
/// `char *`, and so does the caller's `a1`, where it read `uint64_t`.
#[test]
fn a_parameter_passed_to_a_typed_callee_takes_its_type() {
    let p = passes_to_strlen(&PASSES_A1, 0);
    let a = Analysis::compute(&p);
    let o = Overlay::default();
    let callee = decompile(&p, &a, &o, 0x1_4000_1020).unwrap_or_default();
    assert!(callee.contains("(char *a1)"), "{callee}");
    let text = decompile(&p, &Analysis::compute(&p), &o, 0x1_4000_1000).unwrap_or_default();
    assert!(text.contains("(char *a1)"), "{text}");
    assert!(!text.contains("// callee "), "{text}");
    replays_clean(&p, &a, &[0x1_4000_1000]);
}

/// The unit declares a function of the image with the pointer type both
/// its own text and the caller's give the parameter passed to it, where
/// its ABI facts said only how wide it is.
///
/// The image of [`a_parameter_passed_to_a_typed_callee_takes_its_type`]:
/// `f(char *a1)` passes `a1` to `g`, whose own text reads `char *a1`, so
/// the declaration of `g` before `f` takes a `char *` and not a
/// `uint64_t`, and the call reads as C that compiles cleanly.
#[test]
fn a_callee_is_declared_with_the_type_both_texts_agree_on() {
    let p = passes_to_strlen(&PASSES_A1, 0);
    let a = Analysis::compute(&p);
    let text = decompile(&p, &a, &Overlay::default(), 0x1_4000_1000).unwrap_or_default();
    assert!(text.contains("(char *a1)"), "{text}");
    let extern_g = text
        .lines()
        .find(|l| l.starts_with("extern ") && l.contains("sub_140001020("))
        .unwrap_or_default();
    assert!(extern_g.contains("sub_140001020(char *)"), "{text}");
}

/// A call passing a callee anything but a parameter of the type keeps the
/// callee's declaration at its ABI type.
///
/// `f` calls `g(a1)`, then `g(0x10)`: `a1` is a `char *` as `g`'s own
/// text reads its parameter, but a declaration `g(char *)` would refuse
/// the second call, so `g` stays declared as taking a `uint64_t`.
#[test]
fn a_callee_passed_an_integer_keeps_its_abi_declaration() {
    let p = passes_to_strlen(
        &[
            0x48, 0x83, 0xec, 0x28, // ASM: sub rsp, 0x28
            0x48, 0x89, 0xc8, // ASM: mov rax, rcx
            0x48, 0x89, 0xc1, // ASM: mov rcx, rax
            0xe8, 0x11, 0x00, 0x00, 0x00, // ASM: call 0x140001020
            0xb9, 0x10, 0x00, 0x00, 0x00, // ASM: mov ecx, 0x10
            0xe8, 0x07, 0x00, 0x00, 0x00, // ASM: call 0x140001020
            0x48, 0x83, 0xc4, 0x28, // ASM: add rsp, 0x28
            0xc3, // ASM: ret
        ],
        0,
    );
    let a = Analysis::compute(&p);
    let text = decompile(&p, &a, &Overlay::default(), 0x1_4000_1000).unwrap_or_default();
    assert!(text.contains("(char *a1)"), "{text}");
    assert!(text.contains("sub_140001020(16)"), "{text}");
    let extern_g = text
        .lines()
        .find(|l| l.starts_with("extern ") && l.contains("sub_140001020("))
        .unwrap_or_default();
    assert!(extern_g.contains("sub_140001020(uint64_t)"), "{text}");
}

/// A Windows x64 parameter that unoptimized code stores to its frame as a
/// dword is an `int`-sized parameter, as on System V.
///
/// clang `-O0` for Windows writes `mov [rsp+4], ecx` and reads the slot
/// from then on. The header said `uint64_t a1`, and where a use left the
/// text no cast to narrow it by (a copy, a `switch`), every compare kept
/// one: `case_ifchain` printed `(uint32_t)a1` 136 times.
#[test]
fn a_dword_spilled_windows_parameter_is_32_bits() {
    let code = [
        0x50, // ASM: push rax
        0x89, 0x4c, 0x24, 0x04, // ASM: mov [rsp+4], ecx
        0xc7, 0x04, 0x24, 0x00, 0x00, 0x00, 0x00, // ASM: mov dword [rsp], 0
        0x83, 0x7c, 0x24, 0x04, 0x00, // ASM: cmp dword [rsp+4], 0
        0x74, 0x1a, // ASM: je 0x14000102d
        0x8b, 0x44, 0x24, 0x04, // ASM: mov eax, [rsp+4]
        0x83, 0xe8, 0x01, // ASM: sub eax, 1
        0x23, 0x44, 0x24, 0x04, // ASM: and eax, [rsp+4]
        0x89, 0x44, 0x24, 0x04, // ASM: mov [rsp+4], eax
        0x8b, 0x04, 0x24, // ASM: mov eax, [rsp]
        0x83, 0xc0, 0x01, // ASM: add eax, 1
        0x89, 0x04, 0x24, // ASM: mov [rsp], eax
        0xeb, 0xdf, // ASM: jmp 0x14000100c
        0x8b, 0x04, 0x24, // ASM: mov eax, [rsp]
        0x59, // ASM: pop rcx
        0xc3, // ASM: ret
    ];
    let text = runs_agree(&program64(&code), 0x1_4000_1000);
    assert!(text.contains("(uint32_t a1)"), "{text}");
}

/// A floating parameter copied whole into another register is typed by
/// the scalar instructions reading the copy.
///
/// `movapd xmm2, xmm0; addsd xmm2, xmm1` reads the first parameter as a
/// double through its copy, so the text declares `double a1`, not the
/// `float` a parameter with no width read defaults to.
#[test]
fn a_parameter_copied_whole_is_typed_by_the_copy_reads() {
    let code = [
        0x66, 0x0f, 0x28, 0xd0, // ASM: movapd xmm2,xmm0
        0xf2, 0x0f, 0x58, 0xd1, // ASM: addsd xmm2,xmm1
        0x66, 0x0f, 0x28, 0xc2, // ASM: movapd xmm0,xmm2
        0xc3, // ASM: ret
    ];
    let p = program64(&code);
    let text = runs_agree(&p, 0x1_4000_1000);
    assert!(text.contains("(double a1, double a2)"), "{text}");
}

/// A floating parameter read only by packed double instructions is a
/// double: `andpd xmm0, xmm1` names both parameters' precision, where a
/// parameter with no read naming one would print as `float`.
#[test]
fn a_parameter_read_by_a_packed_double_op_is_a_double() {
    let code = [
        0x66, 0x0f, 0x54, 0xc1, // ASM: andpd xmm0,xmm1
        0xc3, // ASM: ret
    ];
    let p = program64(&code);
    let a = Analysis::compute(&p);
    let text = decompile(&p, &a, &Overlay::default(), 0x1_4000_1000).unwrap_or_default();
    assert!(text.contains("(double a1, double a2)"), "{text}");
}

/// A register a function hands on unset to a call of unknown arity is its
/// parameter.
///
/// The call passes every argument slot up to the last register its block
/// set, so `rcx` before a set `rdx` is the caller's own first argument,
/// whether the call goes through the import's slot or a thunk to it. A
/// register set in an earlier block, or the register the call goes
/// through, passes nothing and makes no parameter.
#[test]
fn a_register_handed_to_an_undeclared_import_is_a_parameter() {
    let signature = |code: &[u8]| {
        let mut p = program64_with_data(code, &[0u8; 8]);
        p.symbols = vec![Symbol {
            name: "nolib.dll!UndeclaredApi".to_owned(),
            addr: 0x1_4000_2000,
            kind: SymbolKind::Import,
        }];
        let a = Analysis::compute(&p);
        let text = decompile(&p, &a, &Overlay::default(), 0x1_4000_1000).unwrap_or_default();
        let sig = text
            .lines()
            .find(|l| l.starts_with("// signature: "))
            .unwrap_or_default()
            .to_owned();
        (sig, text)
    };
    let slot = [
        0x48, 0x83, 0xec, 0x28, // ASM: sub rsp,0x28
        0x48, 0x8d, 0x54, 0x24, 0x30, // ASM: lea rdx,[rsp+0x30]
        0xff, 0x15, 0xf1, 0x0f, 0x00, 0x00, // ASM: call [rip+0xff1]
        0x48, 0x83, 0xc4, 0x28, // ASM: add rsp,0x28
        0xc3, // ASM: ret
    ];
    let mut thunk = vec![
        0x48, 0x83, 0xec, 0x28, // ASM: sub rsp,0x28
        0x48, 0x8d, 0x54, 0x24, 0x30, // ASM: lea rdx,[rsp+0x30]
        0xe8, 0x12, 0x00, 0x00, 0x00, // ASM: call 0x140001020
        0x48, 0x83, 0xc4, 0x28, // ASM: add rsp,0x28
        0xc3, // ASM: ret
    ];
    thunk.resize(0x20, 0xcc);
    thunk.extend_from_slice(&[0xff, 0x25, 0xda, 0x0f, 0x00, 0x00]); // ASM: jmp [rip+0xfda]
    for code in [&slot[..], &*thunk] {
        let (sig, text) = signature(code);
        assert!(sig.contains("(uint64_t a1)"), "{text}");
    }
    let earlier = [
        0xba, 0x01, 0x00, 0x00, 0x00, // ASM: mov edx,1
        0xeb, 0x00, // ASM: jmp 0x140001007
        0xff, 0x15, 0xf3, 0x0f, 0x00, 0x00, // ASM: call [rip+0xff3]
        0xc3, // ASM: ret
    ];
    let through = [
        0x48, 0x8b, 0x15, 0xf9, 0x0f, 0x00, 0x00, // ASM: mov rdx,[rip+0xff9]
        0xff, 0xd2, // ASM: call rdx
        0xc3, // ASM: ret
    ];
    for code in [&earlier[..], &through[..]] {
        let (sig, text) = signature(code);
        assert!(!sig.contains("a1"), "{text}");
    }
}

/// On a 32-bit target a call of unknown arity takes its arguments on the
/// stack, so a register it is handed unset is no parameter.
///
/// `mov edx, 1; call [UndeclaredApi]; ret`: `edx` set and `ecx` not, as
/// MinGW's `xmemcmpi` calls `tolower`, which made `ecx` a `this` the
/// source does not have.
#[test]
fn a_register_handed_to_a_32_bit_import_is_no_parameter() {
    let code = [
        0xba, 0x01, 0x00, 0x00, 0x00, // ASM: mov edx,1
        0xff, 0x15, 0x00, 0x20, 0x40, 0x00, // ASM: call [0x402000]
        0xc3, // ASM: ret
    ];
    let mut p = crate::raw::image(Arch::X86, &code, &[0u8; 8]);
    p.symbols = vec![Symbol {
        name: "nolib.dll!UndeclaredApi".to_owned(),
        addr: 0x40_2000,
        kind: SymbolKind::Import,
    }];
    let a = Analysis::compute(&p);
    let text = decompile(&p, &a, &Overlay::default(), 0x40_1000).unwrap_or_default();
    let sig = text
        .lines()
        .find(|l| l.starts_with("// signature: "))
        .unwrap_or_default();
    assert!(sig.starts_with("// signature: "), "{text}");
    assert!(!sig.contains("this") && !sig.contains("a1"), "{text}");
}

/// Checks a 32-bit sweep decompiles a callee pushed a word once.
///
/// `f` is `mov eax,[esp+4]; push eax; call g; add esp,4; ret`: it passes
/// `g` its first parameter on the stack and cleans it up, though `g`, 39
/// `mov eax,1` and a `ret`, reads no argument, so its ABI facts list none.
/// `f`'s text still reads `g`'s parameter types, once, so the sweep files
/// `g` for it.
#[test]
fn a_callee_pushed_a_word_it_does_not_read_is_decompiled_once() {
    let mut code = vec![
        0x8b, 0x44, 0x24, 0x04, // ASM: mov eax, [esp+4]
        0x50, // ASM: push eax
        0xe8, 0x06, 0x00, 0x00, 0x00, // ASM: call 0x401010
        0x83, 0xc4, 0x04, // ASM: add esp, 4
        0xc3, // ASM: ret
    ];
    code.resize(0x10, 0xcc);
    for _ in 0..39 {
        code.extend_from_slice(&[0xb8, 0x01, 0x00, 0x00, 0x00]); // ASM: mov eax, 1
    }
    code.push(0xc3); // ASM: ret
    let p = crate::raw::image(Arch::X86, &code, &[]);
    let (a, _) = swept_on_one_worker(&p, &[0x40_1000, 0x40_1010]);
    assert_eq!(a.derived.held("plain_text"), 0, "g was decompiled twice");
    assert_eq!(
        a.derived.held("callee_pointers"),
        1,
        "f did not read g's types"
    );
}

/// Returns the program of `mov eax, <n>; shl rax, 8; ret`, whose one parameter
/// the debug information names `n`.
///
/// # Arguments
///
/// * `format` - The file's format, which picks the register `n` is in.
/// * `ty` - The type the debug information gives `n`.
fn shifting(format: BinaryFormat, ty: &str) -> Program {
    let first = if format == BinaryFormat::Pe {
        0xc8 // ASM: mov eax, ecx
    } else {
        0xf8 // ASM: mov eax, edi
    };
    let mut p = program64(&[
        0x89, first, // ASM: mov eax, ecx or mov eax, edi
        0x48, 0xc1, 0xe0, 0x08, // ASM: shl rax, 8
        0xc3, // ASM: ret
    ]);
    p.format = format;
    for (name, to) in [("uInt", "unsigned int"), ("uLong", "unsigned long")] {
        p.debug_typedefs.state(name, Some(to.to_owned()));
    }
    p.debug_functions.push(Subprogram {
        low_pc: super::ENTRY,
        name: "shifted".to_owned(),
        extent: Extent::Whole,
        parameters: vec![Parameter {
            name: "n".to_owned(),
            type_name: Some(ty.to_owned()),
        }],
        return_type: Some("uint64_t".to_owned()),
        locals: BTreeMap::new(),
    });
    p.symbols.push(Symbol {
        name: "shifted".to_owned(),
        addr: super::ENTRY,
        kind: SymbolKind::Export,
    });
    p
}

/// Returns the text of [`shifting`], after a run of it beside the machine.
///
/// # Arguments
///
/// * `format` - The file's format.
/// * `ty` - The type the debug information gives `n`.
fn shifted_parameter(format: BinaryFormat, ty: &str) -> String {
    let text = runs_agree(&shifting(format, ty), super::ENTRY);
    assert!(text.contains(&format!("({ty} n)")), "{text}");
    text
}

/// What the text of [`shifting`] returns for an `n` of 32 bits.
const CAST: &str = "return (uint64_t)n << 8;";

/// What it returns for an `n` of 64 bits, and for one of no certain width.
const MASKED: &str = "return (n & 0xffffffff) << 8;";

/// What it returns for an `n` of 32 bits with a sign: C copies the sign up, and
/// the mask clears the copies as `mov eax` does.
const CLEARED: &str = "return ((int64_t)n & 0xffffffff) << 8;";

/// What it returns for an `n` the text defines with 32 bits and the file leaves
/// open: the same value at either width.
const WIDENED: &str = "return ((uint64_t)n & 0xffffffff) << 8;";

/// A name both Windows and the C library define is as wide as the file's own
/// system makes it, and one the file's system lacks has no certain width.
///
/// The `clock_t` of Windows is a `long`, which has a sign.
#[test]
fn a_library_s_type_name_is_read_for_the_file_s_system() {
    for (ty, on_pe, on_elf, on_macho) in [
        ("u_long", CAST, MASKED, MASKED),
        ("clock_t", CLEARED, MASKED, MASKED),
        ("u_int", CAST, CAST, MASKED),
        ("ULONG", CAST, MASKED, MASKED),
        ("RVA", CAST, MASKED, MASKED),
    ] {
        for (format, line) in [
            (BinaryFormat::Pe, on_pe),
            (BinaryFormat::Elf, on_elf),
            (BinaryFormat::MachO, on_macho),
        ] {
            let text = shifted_parameter(format, ty);
            assert!(text.contains(line), "{ty} in {format:?}: {text}");
        }
    }
}

/// The user's own definition of a name comes before the file's and the
/// library's, through another name too, and a text follows an edit of it.
///
/// Each edit starts from a kept text: one read a name nothing defined yet, one
/// a definition that changes, one a definition behind another, one a definition
/// that goes.
#[test]
fn a_text_follows_the_user_s_own_type_name() {
    type Step = (&'static [(&'static str, &'static str)], [&'static str; 2]);
    let steps: [Step; 6] = [
        (&[], [CAST, MASKED]),
        (&[("ULONG", "u64")], [MASKED, MASKED]),
        (&[("ULONG", "u32")], [CAST, CAST]),
        (&[("ULONG", "Wide"), ("Wide", "u32")], [CAST, CAST]),
        (&[("ULONG", "Wide"), ("Wide", "u64")], [MASKED, MASKED]),
        (&[], [CAST, MASKED]),
    ];
    for (k, format) in [BinaryFormat::Pe, BinaryFormat::Elf]
        .into_iter()
        .enumerate()
    {
        let p = shifting(format, "ULONG");
        let a = Analysis::compute(&p);
        let mut before = Overlay::default();
        for (types, lines) in steps {
            let mut after = Overlay::default();
            for (name, to) in types {
                let to = parse_type(to).expect("a type the language spells");
                after.types.insert((*name).to_owned(), UserType::Alias(to));
            }
            a.derived.moved(&a, &before, &after);
            let text = decompile_named(&p, &a, &after, super::ENTRY).expect("it decompiles");
            assert!(text.contains(lines[k]), "{types:?} in {format:?}: {text}");
            before = after;
        }
    }
}

/// The user's definition beats one the file states.
#[test]
fn the_user_s_type_name_beats_the_file_s() {
    let p = shifting(BinaryFormat::Elf, "uInt");
    let mut o = Overlay::default();
    let wide = parse_type("u64").expect("a type the language spells");
    o.types.insert("uInt".to_owned(), UserType::Alias(wide));
    let text = decompile_named(&p, &Analysis::compute(&p), &o, super::ENTRY);
    let text = text.expect("it decompiles");
    assert!(text.contains(MASKED), "{text}");
}

/// A parameter the debug information names with a type of 32 bits is cast
/// where the machine shifts it in 64, whatever the type is called.
///
/// `n & 0xffffffff` of an `unsigned int` is one too, so `<< 8` of it dropped
/// the bits the machine keeps.
#[test]
fn a_named_parameter_of_32_bits_is_shifted_in_64() {
    for ty in ["unsigned int", "const unsigned int", "uInt", "const uInt"] {
        let text = shifted_parameter(BinaryFormat::Elf, ty);
        assert!(text.contains(CAST), "{ty}: {text}");
    }
}

/// An `unsigned long` has 32 bits in a Windows file and 64 in an ELF one, so
/// the first is cast and the second keeps the mask that cuts it, under a
/// typedef too.
#[test]
fn a_named_long_is_as_wide_as_its_system_makes_it() {
    for ty in ["unsigned long", "uLong"] {
        let text = shifted_parameter(BinaryFormat::Pe, ty);
        assert!(text.contains(CAST), "{ty}: {text}");
        let text = shifted_parameter(BinaryFormat::Elf, ty);
        assert!(text.contains(MASKED), "{ty}: {text}");
    }
}

/// Returns an ELF file's function that calls the import `Foo`, whose slot is
/// at `0x1_4000_2000`.
fn calls_foo() -> Program {
    let mut code = vec![0x48, 0x83, 0xec, 0x28]; // ASM: sub rsp, 0x28
    call_strlen(&mut code);
    code.extend_from_slice(&[
        0x48, 0x83, 0xc4, 0x28, // ASM: add rsp, 0x28
        0xc3, // ASM: ret
    ]);
    let mut p = with_strlen(&code);
    p.format = BinaryFormat::Elf;
    "Foo".clone_into(&mut p.symbols[0].name);
    p
}

/// Returns the text of [`calls_foo`] with a prototype stated for `Foo`.
///
/// # Arguments
///
/// * `p` - The program.
/// * `proto` - The prototype.
#[expect(
    clippy::expect_used,
    reason = "a test helper: a refusal fails the test"
)]
fn text_with_foo(p: &Program, proto: &str) -> String {
    let mut o = Overlay::default();
    let proto = Proto::parse(proto).expect("a prototype");
    o.prototypes.insert(0x1_4000_2000, proto);
    let text = decompile(p, &Analysis::compute(p), &o, super::ENTRY).expect("it decompiles");
    assert!(text.contains("Foo("), "{text}");
    text
}

/// A library's type name passed by value is declared while the debug
/// information gives it one meaning, and the call goes undeclared once it
/// gives it two.
#[test]
fn a_call_that_passes_a_name_of_two_meanings_is_not_declared() {
    let mut p = calls_foo();
    for (meaning, declared) in [("unsigned long", true), ("unsigned int", false)] {
        p.debug_typedefs.state("u_long", Some(meaning.to_owned()));
        let text = text_with_foo(&p, "int Foo(u_long n)");
        let line = "\nextern int Foo(u_long n);\n";
        assert_eq!(text.contains(line), declared, "{text}");
        assert_eq!(text.contains("#define u_long "), declared, "{text}");
        assert!(!text.contains("struct u_long"), "{text}");
    }
}

/// Reads the typedefs of a file of no more than these two sections.
fn typedefs_of(info: &[u8], abbrev: &[u8]) -> Typedefs {
    let section = |name, from: usize, bytes: &[u8]| {
        let size = |n| u64::try_from(n).expect("fits");
        Section::mapped(name, 0, size(from), size(bytes.len()), false, false)
    };
    let sections = [
        section(".debug_info", 0, info),
        section(".debug_abbrev", info.len(), abbrev),
    ];
    dwarf::read(&sections, &[], &[info, abbrev].concat(), Arch::X86_64).typedefs
}

/// Returns the typedefs of a file whose names the reader cannot reach.
///
/// The names are in the form `DW_FORM_strx1`, which clang writes for DWARF 5:
/// a base type and a typedef of it, after the header of their unit.
fn unread_typedefs() -> Typedefs {
    let abbrev = [
        0x01, 0x24, 0x00, 0x03, 0x25, 0x00, 0x00, 0x02, 0x16, 0x00, 0x03, 0x25, 0x49, 0x13, 0x00,
        0x00, 0x00,
    ];
    let info = [
        0x10, 0, 0, 0, 0x05, 0, 0x01, 0x08, 0, 0, 0, 0, 0x01, 0x00, 0x02, 0x01, 0x0c, 0, 0, 0,
    ];
    typedefs_of(&info, &abbrev)
}

/// A file whose typedefs have names the reader cannot reach keeps the C
/// library's definition of a name, by value and behind a pointer.
#[test]
fn a_library_type_name_is_defined_beside_names_left_unread() {
    let mut p = calls_foo();
    p.debug_typedefs = unread_typedefs();
    for (proto, definition) in [
        ("int Foo(pid_t p)", "#define pid_t int\n"),
        ("int Foo(time_t *t)", "#define time_t long\n"),
    ] {
        let text = text_with_foo(&p, proto);
        assert!(text.contains(&format!("\nextern {proto};\n")), "{text}");
        assert!(text.contains(definition), "{text}");
    }
}

/// A name the file reads as one it left unread does not take the C library's
/// definition, which may be of another width.
///
/// The unit's 100 pointers are more than the heap of so small a file holds, so
/// a name not here may have been left out, and one that is here is certain.
#[test]
fn a_type_name_that_leads_to_an_unread_one_is_not_the_library_s() {
    let mut p = calls_foo();
    let header = [0x6c, 0, 0, 0, 0x05, 0, 0x01, 0x08, 0, 0, 0, 0];
    let info = [&header[..], &[0x01; 100]].concat();
    p.debug_typedefs = typedefs_of(&info, &[0x01, 0x0f, 0x00, 0x00, 0x00, 0x00]);
    p.debug_typedefs.state("u_long", Some("my_u32".to_owned()));
    let text = text_with_foo(&p, "int Foo(u_long n)");
    assert!(!text.contains("#define u_long unsigned long"), "{text}");
}

/// A parameter of a name left unread has no certain width, though the C library
/// has one for the name, so the mask that cuts it stays.
///
/// The text defines the name as the library does, with 32 bits, where C shifts
/// the masked value in `unsigned int` and loses its high byte. So it is widened
/// first.
#[test]
fn a_parameter_of_an_unread_type_name_keeps_its_mask() {
    let mut p = shifting(BinaryFormat::Elf, "u_int");
    p.debug_typedefs = unread_typedefs();
    let text = runs_agree(&p, super::ENTRY);
    assert!(text.contains("(u_int n)"), "{text}");
    assert!(text.contains(WIDENED), "{text}");
}

/// A result whose width the file does not settle is compared whole, so a wrong
/// upper half shows.
///
/// `mov eax,<first>; mov ecx,-5; cdq; idiv ecx; ret` clears the upper half, and
/// the text's `int` quotient is sign-extended to the result. The `long` of raw
/// code and of an ELF whose typedefs did not read may have 64 bits, and a
/// Windows name in an ELF has none a run may count on. An `int` has 32
/// everywhere, whose low half agrees.
#[test]
fn a_result_of_no_certain_width_is_compared_whole() {
    use borer_engine::analysis::render::blame_tsv;
    let (raw, elf) = (BinaryFormat::Raw, BinaryFormat::Elf);
    for (format, ty, wide) in [
        (raw, "long", true),
        (raw, "DWORD", true),
        (raw, "int", false),
        (elf, "long", true),
        (elf, "DWORD", true),
        (elf, "ULONG", true),
        (elf, "wchar_t", true),
        (elf, "int", false),
    ] {
        let first = if format == raw { 0xc8 } else { 0xf8 };
        let mut p = program64(&[
            0x89, first, // ASM: mov eax,<first>
            0xb9, 0xfb, 0xff, 0xff, 0xff, // ASM: mov ecx,-5
            0x99, // ASM: cdq
            0xf7, 0xf9, // ASM: idiv ecx
            0xc3, // ASM: ret
        ]);
        p.format = format;
        if format == elf {
            p.debug_typedefs = unread_typedefs();
        }
        let mut o = Overlay::default();
        let proto = Proto::parse(&format!("{ty} f(int a)")).expect("a prototype");
        o.prototypes.insert(super::ENTRY, proto);
        let spec = format!("{:#x},count=16", super::ENTRY);
        let out = blame_tsv(&p, &Analysis::compute(&p), &o, &spec).expect("blames");
        assert_eq!(
            out.contains("\ndiffers\t"),
            wide,
            "{ty} in {format:?}: {out}"
        );
        assert!(
            wide || out.contains("\nagrees\t"),
            "{ty} in {format:?}: {out}"
        );
    }
}

/// A cast or a mask stays where the file does not make a parameter or the
/// result the 32 bits its type name has on Windows.
///
/// `mov eax,edi; inc rax; ret` carries into bit 32, which a `DWORD` of 64 bits
/// hands back. `lea eax,[rdi+rsi]; ret` clears what two `ULONG` of 64 bits carry
/// there.
#[test]
fn a_cut_stays_where_a_type_of_the_signature_may_have_64_bits() {
    use borer_engine::analysis::render::run_tsv;
    let (carries, wraps): (&[u8], &[u8]) = (
        &[0x89, 0xf8, 0x48, 0xff, 0xc0, 0xc3], // ASM: mov eax,edi; inc rax; ret
        &[0x8d, 0x04, 0x37, 0xc3],             // ASM: lea eax,[rdi+rsi]; ret
    );
    for (code, proto, kept, input) in [
        (carries, "DWORD f(uint32_t)", "(uint64_t)a1", "0xffffffff"),
        (
            wraps,
            "uint64_t f(ULONG, ULONG)",
            "& 0xffffffff",
            "0xffffffff,1",
        ),
    ] {
        let mut p = program64(code);
        p.format = BinaryFormat::Elf;
        let alias = Some("unsigned long".to_owned());
        p.debug_typedefs.state("DWORD", alias);
        let a = Analysis::compute(&p);
        let mut o = Overlay::default();
        let proto = Proto::parse(proto).expect("a prototype");
        o.prototypes.insert(super::ENTRY, proto);
        let text = decompile(&p, &a, &o, super::ENTRY).expect("decompiles");
        assert!(text.contains(kept), "{input}: {text}");
        let spec = format!("{:#x}/{input}", super::ENTRY);
        let out = run_tsv(&p, &a, &o, &spec).expect("runs");
        assert!(out.contains("agrees"), "{out}\n{text}");
    }
}

/// A stated result of 64 bits hands back the bits a 32-bit sum clears, so the
/// text cuts the sum where C computes it in 64 and leaves it where C wraps it.
#[test]
fn a_stated_result_of_64_bits_is_cut_where_c_computes_it_wider() {
    let on_x64 = [0x8d, 0x04, 0x37, 0xc3]; // ASM: lea eax,[rdi+rsi]; ret
    let on_arm64 = [
        0x00, 0x00, 0x01, 0x0b, // ASM: add w0, w0, w1
        0xc0, 0x03, 0x5f, 0xd6, // ASM: ret
    ];
    let arm64 = crate::raw::image(Arch::Arm64, &on_arm64, &[]);
    for (p, entry) in [
        (&super::sysv(&on_x64), super::ENTRY),
        (&arm64, super::RAW_ENTRY),
    ] {
        for (proto, line) in [
            (
                "uint64_t f(uint64_t, uint64_t)",
                "return (a1 + a2) & 0xffffffff;",
            ),
            ("uint64_t f(uint32_t, uint32_t)", "return a1 + a2;"),
        ] {
            let mut o = Overlay::default();
            let stated = Proto::parse(proto).expect("a prototype");
            o.prototypes.insert(entry, stated);
            let text = decompile(p, &Analysis::compute(p), &o, entry).expect("decompiles");
            assert!(text.contains(line), "{proto}: {text}");
        }
    }
}
