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
/// The machine may print the 64-bit result as a signed decimal. Each row
/// must also say that running the printed C returned the same bits.
///
/// # Arguments
///
/// * `code` - A Windows x64 function taking two integers.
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
fn compare(code: &[u8], values: &[u64; 8], source: impl Fn(u64, u64) -> u64) -> Result<(), String> {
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
            number(result).and_then(|v| {
                u64::try_from(v)
                    .ok()
                    .or_else(|| i64::try_from(v).ok().map(i64::cast_unsigned))
            }),
            Some(source(x, y)),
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

/// Each result bit compares a signed byte or word with a negative immediate.
#[test]
fn narrow_signed_comparisons_use_negative_immediates() {
    let code = [
        0x80, 0xf9, 0xfb, // ASM: cmp cl,-5
        0x0f, 0x9c, 0xc0, // ASM: setl al
        0x0f, 0xb6, 0xc0, // ASM: movzx eax,al
        0x66, 0x81, 0xfa, 0x01, 0x80, // ASM: cmp dx,-32767
        0x0f, 0x9c, 0xc2, // ASM: setl dl
        0x0f, 0xb6, 0xd2, // ASM: movzx edx,dl
        0x8d, 0x04, 0x50, // ASM: lea eax,[rax+rdx*2]
        0xc3, // ASM: ret
    ];
    let edges = [0, 0x7f, 0x80, 0xfa, 0xfb, 0x7fff, 0x8000, 0x8001];
    compare(&code, &edges, |x, y| {
        u64::from(lo8(x).cast_signed() < -5) + 2 * u64::from(lo16(y).cast_signed() < -32767)
    })
    .expect("signed byte and word comparisons");
}

/// A status macro has signed type. Comparing it with a dword read from a
/// wider variable must not sign-extend the macro to the wider type.
#[test]
fn a_named_status_keeps_its_dword_bits_in_an_unsigned_comparison() {
    let mut code = [
        0x48, 0x89, 0x4c, 0x24, 8, // ASM: mov [rsp+8],rcx
        0x81, 0x7c, 0x24, 8, 1, 0, 0, 0x80, // ASM: cmp dword ptr [rsp+8],0x80000001
        0x73, 4, // ASM: jae keep
        0x48, 0x89, 0xd0, 0xc3, // ASM: mov rax,rdx; ret
        0x48, 0x8b, 0x44, 0x24, 8, 0xc3, // ASM: keep: mov rax,[rsp+8]; ret
    ];
    for branch in [0x73, 0x75] {
        code[13] = branch;
        let p = program64(&code);
        let text = crate::decompiled(&p, 0x1_4000_1000);
        assert!(
            text.contains("(uint32_t)STATUS_GUARD_PAGE_VIOLATION"),
            "{text}"
        );
    }
}

/// A dword load clears the high bits. A direct qword comparison instead
/// extends the same immediate with ones.
#[test]
fn wide_status_comparisons_distinguish_zero_and_sign_extension() {
    let zero = [
        0xb8, 1, 0, 0, 0x80, // ASM: mov eax,0x80000001
        0x48, 0x3b, 0xc8, // ASM: cmp rcx,rax
    ];
    let sign = [0x48, 0x81, 0xf9, 1, 0, 0, 0x80]; // ASM: cmp rcx,-2147483647
    for (prefix, cleared) in [(zero.as_slice(), true), (sign.as_slice(), false)] {
        for cond in [0x44, 0x4c, 0x42] {
            let mut code = prefix.to_vec();
            code.extend([
                0x48, 0x0f, cond, 0xca, // ASM: cmove, cmovl or cmovb rcx,rdx
                0x48, 0x8b, 0xc1, 0xc3, // ASM: mov rax,rcx; ret
            ]);
            let text = crate::decompiled(&program64(&code), 0x1_4000_1000);
            assert!(text.contains("STATUS_GUARD_PAGE_VIOLATION"), "{text}");
            assert_eq!(
                text.contains("(uint32_t)STATUS_GUARD_PAGE_VIOLATION"),
                cleared,
                "{text}"
            );
        }
    }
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

/// The sum wraps before a wide product reads its zero or sign extension.
#[test]
fn a_wide_product_extends_the_wrapped_sum() {
    let sum = [0x89, 0xc8, 0x01, 0xd0]; // ASM: mov eax,ecx; add eax,edx
    let scale = [0x48, 0x6b, 0xc0, 7, 0xc3]; // ASM: imul rax,rax,7; ret
    let unsigned = [&sum[..], &scale].concat();
    let signed = [&sum[..], &[0x48, 0x98], &scale].concat(); // ASM: cdqe
    compare(&unsigned, &WORDS, |x, y| {
        u64::from(lo32(x).wrapping_add(lo32(y))) * 7
    })
    .expect("zero-extended product");
    compare(&signed, &WORDS, |x, y| {
        (i64::from(lo32(x).wrapping_add(lo32(y)).cast_signed()) * 7).cast_unsigned()
    })
    .expect("sign-extended product");
}

/// Dividing two signed dwords in a wide register can produce 2^31.
/// Even the remainder needs a wide division for that pair in C.
#[test]
fn a_wide_division_of_signed_dwords_agrees_with_the_emulator() {
    let code = [
        0x48, 0x63, 0xc1, // ASM: movsxd rax,ecx
        0x48, 0x63, 0xca, // ASM: movsxd rcx,edx
        0x48, 0x99, // ASM: cqo
        0x48, 0xf7, 0xf9, // ASM: idiv rcx
    ];
    let quotient = [&code[..], &[0xc3]].concat(); // ASM: ret
    let remainder = [&code[..], &[0x48, 0x89, 0xd0, 0xc3]].concat(); // ASM: mov rax,rdx; ret
    let edges = [
        1,
        2,
        7,
        0x7fff_ffff,
        0x8000_0000,
        0xffff_ffff,
        0xffff_fffe,
        0x1_0000_0001,
    ];
    let signed = |x| i64::from(lo32(x).cast_signed());
    compare(&quotient, &edges, |x, y| {
        (signed(x) / signed(y)).cast_unsigned()
    })
    .expect("wide signed quotient");
    compare(&remainder, &edges, |x, y| {
        (signed(x) % signed(y)).cast_unsigned()
    })
    .expect("wide signed remainder");
    let text = crate::decompiled(&program64(&remainder), 0x1_4000_1000);
    assert!(
        text.contains("(int64_t)") && text.contains(" % ") && !text.contains("(int64_t)(int64_t)"),
        "{text}"
    );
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

/// A divisor saved as a dword is guarded and divided at its narrower width.
#[test]
fn a_divisor_guard_reads_only_the_signed_field() {
    let edges = [
        0,
        1,
        0x80,
        0x100,
        0x8000,
        0x1_0000,
        0x8000_0000,
        0xffff_ffff,
    ];
    for extension in [0xbe, 0xbf] {
        let code = [
            0x89, 0x54, 0x24, 0x10, // ASM: mov [rsp+16],edx
            0x0f, extension, 0x44, 0x24, 0x10, // ASM: movsx eax,byte/word [rsp+16]
            0x85, 0xc0, 0x75, 0x03, // ASM: test eax,eax; jnz divide
            0x31, 0xc0, 0xc3, // ASM: xor eax,eax; ret
            0x48, 0x63, 0xc1, // ASM: divide: movsxd rax,ecx
            0x48, 0x0f, extension, 0x4c, 0x24, 0x10, // ASM: movsx rcx,byte/word [rsp+16]
            0x48, 0x99, 0x48, 0xf7, 0xf9, 0xc3, // ASM: cqo; idiv rcx; ret
        ];
        compare(&code, &edges, |x, y| {
            let divisor = if extension == 0xbe {
                i64::from(lo8(y).cast_signed())
            } else {
                i64::from(lo16(y).cast_signed())
            };
            i64::from(lo32(x).cast_signed())
                .checked_div(divisor)
                .unwrap_or(0)
                .cast_unsigned()
        })
        .expect("narrow divisor guard");
        let text = crate::decompiled(&program64(&code), 0x1_4000_1000);
        let field = if extension == 0xbe {
            "int8_t"
        } else {
            "int16_t"
        };
        assert!(text.contains(&format!("if (({field})")), "{text}");
    }
}

/// The byte controls the branch even when the fallback reads a word.
/// A comparison with 0xffffffff tests for a signed byte of -1.
#[test]
fn a_byte_test_selects_a_wider_result() {
    let read = [
        0x89, 0x4c, 0x24, 0x08, // ASM: mov [rsp+8],ecx
        0x0f, 0xbe, 0x44, 0x24, 0x08, // ASM: movsx eax,byte [rsp+8]
    ];
    let zero = [
        0x85, 0xc0, 0x75, 0x06, // ASM: test eax,eax; jnz other
        0x0f, 0xb7, 0x44, 0x24, 0x08, 0xc3, // ASM: movzx eax,word [rsp+8]; ret
        0x89, 0xd0, 0xc3, // ASM: other: mov eax,edx; ret
    ];
    let minus_one = [
        0x83, 0xf8, 0xff, 0x75, 0x03, // ASM: cmp eax,-1; jne empty
        0x89, 0xd0, 0xc3, // ASM: mov eax,edx; ret
        0x31, 0xc0, 0xc3, // ASM: empty: xor eax,eax; ret
    ];
    let edges = [0, 1, 0x80, 0xff, 0x100, 0xffff, 0x1_ff00, 0xffff_ffff];
    compare(&[&read[..], &zero].concat(), &edges, |x, y| {
        if lo8(x) == 0 { u64::from(lo16(x)) } else { y }
    })
    .expect("byte selects the low word");
    compare(&[&read[..], &minus_one].concat(), &edges, |x, y| {
        if lo8(x) == 0xff { y } else { 0 }
    })
    .expect("signed byte sentinel");
}

/// One call uses the full sum, so the other must test just the low
/// byte, word or dword even when the next higher bit is set.
#[test]
fn a_zero_test_reads_only_part_of_a_call_result() {
    let edges = [
        0,
        1,
        0x80,
        0x100,
        0x8000,
        0x1_0000,
        0x8000_0000,
        0x1_0000_0000,
    ];
    for (test, mask) in [
        (&[0x85, 0xc0][..], 0xffff_ffff), // ASM: test eax,eax
        (&[0x84, 0xc0][..], 0xffu64),     // ASM: test al,al
        (&[0x66, 0x85, 0xc0], 0xffff),    // ASM: test ax,ax
    ] {
        let mut code = vec![
            0x48, 0x83, 0xec, 0x28, // ASM: sub rsp,0x28
            0x48, 0x83, 0xfa, 0x01, 0x75, 0x0d, // ASM: cmp rdx,1; jne narrow
            0xe8, 0x31, 0, 0, 0, // ASM: call sum
            0x48, 0xff, 0xc0, // ASM: inc rax
            0x48, 0x83, 0xc4, 0x28, 0xc3, // ASM: add rsp,0x28; ret
            0xe8, 0x24, 0, 0, 0, // ASM: narrow: call sum
        ];
        code.extend_from_slice(test);
        code.extend([
            0x74, 0x07, // ASM: jz zero
            0x31, 0xc0, // ASM: xor eax,eax
            0x48, 0x83, 0xc4, 0x28, 0xc3, // ASM: add rsp,0x28; ret
            0xb8, 1, 0, 0, 0, // ASM: zero: mov eax,1
            0x48, 0x83, 0xc4, 0x28, 0xc3, // ASM: add rsp,0x28; ret
        ]);
        code.resize(0x40, 0xcc);
        code.extend([0x48, 0x8d, 0x04, 0x11, 0xc3]); // ASM: sum: lea rax,[rcx+rdx]; ret
        compare(&code, &edges, |x, y| {
            if y == 1 {
                x + y + 1
            } else {
                u64::from((x + y) & mask == 0)
            }
        })
        .expect("narrow zero test of a wide sum");
    }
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
