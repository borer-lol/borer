//! Compares hand-assembled functions and their printed C with Rust on
//! both sides of integer width and ordering boundaries.

use borer_engine::analysis::decompile::decompile_named;
use borer_engine::analysis::render::run_tsv;
use borer_engine::analysis::{Analysis, Overlay};
use borer_engine::num::{lo8, lo16, lo32};
use borer_engine::text::number;

use crate::program64;

/// Values which disagree in signed and unsigned order, or agree in the
/// low word alone.
const WORDS: [u64; 8] = [
    0,
    1,
    0x7fff_ffff,
    0x8000_0000,
    0xffff_ffff,
    0x1_0000_0000,
    0x7fff_ffff_ffff_ffff,
    0x8000_0000_0000_0000,
];

/// Checks every ordered pair against an independent source expression.
///
/// The returned number is the machine's. Each row must also say that
/// running the printed C returned the same number on that input.
///
/// # Arguments
///
/// * `code` - A Windows x64 leaf taking two integers.
/// * `values` - The eight values to pass in each position.
/// * `source` - The function's result in Rust, in the return width.
///
/// # Errors
///
/// When the function cannot be read or a run is missing or unchecked.
///
/// # Panics
///
/// When a row names the wrong arguments or result.
fn compare(code: &[u8], values: &[u64; 8], source: fn(u64, u64) -> u64) -> Result<(), String> {
    let p = program64(code);
    let a = Analysis::compute(&p);
    let o = Overlay::default();
    let entry = 0x1_4000_1000;
    let text = decompile_named(&p, &a, &o, entry).ok_or("no decompiled function")?;
    assert!(
        text.contains("return ") && !text.contains("return;"),
        "{text}"
    );
    let pairs = values
        .iter()
        .flat_map(|&x| values.iter().map(move |&y| (x, y)));
    let args = pairs
        .clone()
        .map(|(x, y)| format!("{x:#x},{y:#x}"))
        .collect::<Vec<_>>()
        .join(";");
    let report = run_tsv(&p, &a, &o, &format!("{entry:#x},steps=128/{args}"))?;
    let mut rows = report.lines().filter(|l| !l.starts_with('#'));
    for (x, y) in pairs {
        let row = rows
            .next()
            .ok_or_else(|| format!("missing ({x}, {y})\n{report}"))?;
        let fields: Vec<_> = row.split('\t').collect();
        let &[args, result, "returned", _, "-", "agrees"] = fields.as_slice() else {
            return Err(format!("failed ({x}, {y})\n{text}\n{report}"));
        };
        let (left, right) = args.split_once(' ').ok_or_else(|| row.to_owned())?;
        assert_eq!(number(left), Some(i128::from(x)), "{row}");
        assert_eq!(number(right), Some(i128::from(y)), "{row}");
        assert_eq!(
            number(result),
            Some(i128::from(source(x, y))),
            "{row}\n{text}"
        );
    }
    assert_eq!(rows.next(), None, "{report}");
    Ok(())
}

/// A signed branch selects the smaller low word even when the high words
/// would order the arguments differently.
#[test]
fn signed_minimum_uses_the_low_words() {
    let code = [
        0x39, 0xd1, // ASM: cmp ecx,edx
        0x7d, 0x03, // ASM: jge right
        0x89, 0xc8, // ASM: mov eax,ecx
        0xc3, // ASM: ret
        0x89, 0xd0, // ASM: right: mov eax,edx
        0xc3, // ASM: ret
    ];
    compare(&code, &WORDS, |x, y| {
        u64::from(
            lo32(x)
                .cast_signed()
                .min(lo32(y).cast_signed())
                .cast_unsigned(),
        )
    })
    .expect("signed minimum");
}

/// Unsigned distance takes both subtraction paths across the sign bit.
#[test]
fn unsigned_distance_keeps_both_high_words() {
    let code = [
        0x48, 0x39, 0xd1, // ASM: cmp rcx,rdx
        0x72, 0x07, // ASM: jb reverse
        0x48, 0x89, 0xc8, // ASM: mov rax,rcx
        0x48, 0x29, 0xd0, // ASM: sub rax,rdx
        0xc3, // ASM: ret
        0x48, 0x89, 0xd0, // ASM: reverse: mov rax,rdx
        0x48, 0x29, 0xc8, // ASM: sub rax,rcx
        0xc3, // ASM: ret
    ];
    compare(&code, &WORDS, u64::abs_diff).expect("unsigned distance");
}

/// Narrowing before the sum extends a signed byte and an unsigned halfword.
#[test]
fn narrow_operands_extend_before_the_sum() {
    let code = [
        0x0f, 0xbe, 0xc1, // ASM: movsx eax,cl
        0x0f, 0xb7, 0xd2, // ASM: movzx edx,dx
        0x01, 0xd0, // ASM: add eax,edx
        0xc3, // ASM: ret
    ];
    let edges = [0, 0x7f, 0x80, 0xff, 0x100, 0x8000, 0xffff, 0x1_0000];
    compare(&code, &edges, |x, y| {
        let sum = i32::from(lo8(x).cast_signed()) + i32::from(lo16(y));
        u64::from(sum.cast_unsigned())
    })
    .expect("mixed widths");
}

/// A scaled sum wraps in the low word even when both inputs are wide.
#[test]
fn a_scaled_sum_wraps_at_32_bits() {
    let code = [
        0x8d, 0x04, 0x51, // ASM: lea eax,[rcx+rdx*2]
        0xc3, // ASM: ret
    ];
    compare(&code, &WORDS, |x, y| {
        u64::from(lo32(x).wrapping_add(lo32(y).wrapping_mul(2)))
    })
    .expect("wrapping sum");
}

/// One path returns all of `rdx`. The other returns a signed quotient or
/// remainder in `eax`, so even its negative results have a zero high half.
#[test]
fn a_dword_division_in_a_wide_return_agrees_with_the_emulator() {
    let code = [
        0xf6, 0xc2, 0x01, // ASM: test dl,1
        0x75, 0x04, // ASM: jnz divide
        0x48, 0x89, 0xd0, 0xc3, // ASM: mov rax,rdx; ret
        0x89, 0xc8, 0x99, // ASM: divide: mov eax,ecx; cdq
        0xb9, 0x07, 0x00, 0x00, 0x00, // ASM: mov ecx,7
        0xf7, 0xf9, // ASM: idiv ecx
    ];
    let quotient = [&code[..], &[0xc3]].concat(); // ASM: ret
    let remainder = [&code[..], &[0x89, 0xd0, 0xc3]].concat(); // ASM: mov eax,edx; ret
    compare(&quotient, &WORDS, |x, y| {
        if y & 1 == 0 {
            y
        } else {
            u64::from((lo32(x).cast_signed() / 7).cast_unsigned())
        }
    })
    .expect("zero-extended quotient");
    compare(&remainder, &WORDS, |x, y| {
        if y & 1 == 0 {
            y
        } else {
            u64::from((lo32(x).cast_signed() % 7).cast_unsigned())
        }
    })
    .expect("zero-extended remainder");
}

/// A byte at offset one and an unaligned word at offset three each
/// extend with their own sign before the signed comparison.
#[test]
fn mixed_width_loads_extend_before_ordering() {
    let cases = [
        (0x7fu8, 0x7eu16),
        (0x7f, 0x7f),
        (0x7f, 0x80),
        (0x80, 0),
        (0xff, 0xff),
        (0xff, 0x100),
        (1, 0x7fff),
        (1, 0x8000),
        (1, 0xffff),
    ];
    let args = cases.map(|(byte, word)| {
        let [lo, hi] = word.to_le_bytes();
        format!("hex:a5{byte:02x}5a{lo:02x}{hi:02x}")
    });
    let spec = format!("0x140001000/{}", args.join(";"));
    let signed_byte = cases.map(|(b, w)| i32::from(b.cast_signed()) < i32::from(w));
    let signed_word = cases.map(|(b, w)| i32::from(b) < i32::from(w.cast_signed()));
    for (byte, word, expected) in [(0xbe, 0xb7, signed_byte), (0xb6, 0xbf, signed_word)] {
        let p = program64(&[
            0x0f, byte, 0x41, 0x01, // ASM: movsx/movzx eax,byte [rcx+1]
            0x0f, word, 0x51, 0x03, // ASM: movzx/movsx edx,word [rcx+3]
            0x39, 0xd0, // ASM: cmp eax,edx
            0x0f, 0x9c, 0xc0, // ASM: setl al
            0x0f, 0xb6, 0xc0, // ASM: movzx eax,al
            0xc3, // ASM: ret
        ]);
        let a = Analysis::compute(&p);
        let report = run_tsv(&p, &a, &Overlay::default(), &spec).expect("buffer runs");
        let mut rows = report.lines().filter(|l| !l.starts_with('#'));
        for (arg, less) in args.iter().zip(expected) {
            let row = rows.next().expect("one row per buffer");
            let prefix = format!("{arg}\t{}\treturned\t", u8::from(less));
            assert!(
                row.starts_with(&prefix) && row.ends_with("\t-\tagrees"),
                "expected {prefix}\n{report}"
            );
        }
        assert_eq!(rows.next(), None, "{report}");
    }
}
