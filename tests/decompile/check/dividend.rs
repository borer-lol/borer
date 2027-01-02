//! The high half of a constant dividend in x86 signed division.

use borer_engine::analysis::decompile::verify::{Fact, verify, verify_tsv};
use borer_engine::analysis::render::{Verdict, answered, check_generated_iso, run_tsv};
use borer_engine::analysis::{Analysis, Overlay};
use borer_engine::program::Program;

use crate::{decompiled, program64};

/// A negative dividend below the signed 32-bit range.
const LOW: i64 = -2_166_572_391;

/// The high half of a negative dividend, written without a shift.
const ONES: &[u8] = &[0x48, 0xc7, 0xc2, 0xff, 0xff, 0xff, 0xff]; // ASM: mov rdx,-1

/// All ones in the low word alone.
const DWORD_ONES: &[u8] = &[0xba, 0xff, 0xff, 0xff, 0xff]; // ASM: mov edx,-1

/// Divides the signed register pair by the argument.
const IDIV: &[u8] = &[0x48, 0xf7, 0xf9]; // ASM: idiv rcx

/// Builds a function with a constant low half.
///
/// # Arguments
///
/// * `low` - The initial low half.
/// * `high` - Instructions setting the high half.
/// * `body` - The division and choice of result.
fn divide(low: i64, high: &[u8], body: &[u8]) -> Program {
    let mut code = vec![0x48, 0xb8]; // ASM: mov rax,imm64
    code.extend(low.to_le_bytes());
    code.extend_from_slice(high);
    code.extend_from_slice(body);
    code.push(0xc3); // ASM: ret
    program64(&code)
}

/// The folded sign shift and an explicit all-ones write both permit
/// signed division. The remainder keeps the dividend's sign.
#[test]
fn a_negative_constant_dividend_agrees_with_the_emulator() {
    let spread = [0x48, 0x99]; // ASM: cqo
    let remainder = [
        0x48, 0xf7, 0xf9, // ASM: idiv rcx
        0x48, 0x89, 0xd0, // ASM: mov rax,rdx
    ];
    let entry = 0x1_4000_1000;
    for (high, body, op) in [(&spread[..], IDIV, " / "), (ONES, &remainder[..], " % ")] {
        let p = divide(LOW, high, body);
        let a = Analysis::compute(&p);
        let o = Overlay::default();
        let text = crate::decompile(&p, &a, &o, entry).expect("a signed division");
        assert!(
            text.contains(&format!("-2166572391LL{op}")) && !text.contains("/* asm"),
            "{text}"
        );
        let v = verify(&p, &a, &[entry], 1);
        assert_eq!(v.checked, 1, "{}", verify_tsv(&v));
        assert_eq!(v.facts[&Fact::Register].unreadable, 0, "{}", verify_tsv(&v));
        assert!(v.mismatches.is_empty(), "{}", verify_tsv(&v));
        let divisors = [1i64, 2, -3, 7, -19, -2147483648, 2147483647];
        let args = divisors
            .iter()
            .map(i64::to_string)
            .collect::<Vec<_>>()
            .join(";");
        let spec = format!("{entry:#x}/{args}");
        let runs = run_tsv(&p, &a, &o, &spec).expect("runs on nonzero divisors");
        let rows: Vec<_> = runs.lines().filter(|l| !l.starts_with('#')).collect();
        assert_eq!(rows.len(), divisors.len(), "{runs}");
        for (row, d) in rows.into_iter().zip(divisors) {
            let fields: Vec<_> = row.split('\t').collect();
            assert_eq!(fields[2], "returned", "{runs}");
            assert_eq!(fields[5], "agrees", "{runs}\n{text}");
            let want = if op == " / " { LOW / d } else { LOW % d };
            let got = borer_engine::text::number(fields[1]).expect("integer result");
            assert_eq!(
                got & i128::from(u64::MAX),
                i128::from(want.cast_unsigned()),
                "{row}\n{text}"
            );
        }
    }
}

/// The low half's sign and the high half's ones are at the operand width.
#[test]
fn a_negative_dword_dividend_uses_the_dword_sign() {
    let op = [0xf7, 0xf9]; // ASM: idiv ecx
    let p = divide(0x8000_0007, DWORD_ONES, &op);
    let text = crate::runs_agree(&p, 0x1_4000_1000);
    assert!(text.contains(" / "), "{text}");
}

/// A real high half stays explicit even if one half resembles a sign fill.
#[test]
fn unmatched_halves_do_not_become_a_single_word_dividend() {
    let minus_two = [0x48, 0xc7, 0xc2, 0xfe, 0xff, 0xff, 0xff]; // ASM: mov rdx,-2
    let zero = [0x31, 0xd2]; // ASM: xor edx,edx
    let unsigned = [0x48, 0xf7, 0xf1]; // ASM: div rcx
    let unknown = [
        0x4c, 0x89, 0xc0, // ASM: mov rax,r8
        0x48, 0xf7, 0xf9, // ASM: idiv rcx
    ];
    for p in [
        divide(7, ONES, IDIV),
        divide(LOW, &minus_two, IDIV),
        divide(LOW, DWORD_ONES, IDIV),
        divide(LOW, &zero, IDIV),
        divide(LOW, ONES, &unsigned),
        divide(LOW, ONES, &unknown),
    ] {
        let text = decompiled(&p, 0x1_4000_1000);
        assert!(text.contains("/* asm:"), "{text}");
    }
}

/// A signed quotient in `eax` has the right high half before any repair.
#[test]
fn a_signed_quotient_agrees_with_the_emulator_before_repair() {
    let code = [
        0x89, 0xc8, // ASM: mov eax,ecx
        0xb9, 0xfb, 0xff, 0xff, 0xff, // ASM: mov ecx,0xfffffffb
        0x99, // ASM: cdq
        0xf7, 0xf9, // ASM: idiv ecx
        0xc3, // ASM: ret
    ];
    let entry = 0x1_4000_1000;
    let p = program64(&code);
    let a = Analysis::compute(&p);
    let o = Overlay::default();
    let rows = check_generated_iso(&p, &a, &o, entry, 64, 1, 20_000).expect("the text reads");
    assert_eq!(rows.len(), 64);
    assert!(rows.iter().all(|(_, v)| *v == Verdict::Agrees), "{rows:?}");
    let (same, note) = answered(&p, &a, &o, entry);
    assert!(note.is_none());
    assert_eq!(same.fingerprint(), o.fingerprint());
}
