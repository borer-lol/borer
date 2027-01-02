//! Compares optimized Rust functions with their source on both sides of each guard.
//!
//! The instruction bytes come from `rustc 1.100.1 -O --crate-type lib --emit obj`
//! for `x86_64-pc-windows-msvc`, using the Rust ABI. The register layouts below
//! describe these functions only. The tests use no host compiler or debug info.

use std::num::NonZeroU64;

use borer_engine::analysis::{Analysis, Overlay, decompile::decompile_named, render::run_tsv};
use borer_engine::text::number;

use crate::program64;

/// Checks each machine result against the Rust expression and requires the
/// printed function to return that same value.
///
/// # Arguments
///
/// * `code` - The function's bytes.
/// * `cases` - Arguments in register order and the expected return bits.
///
/// # Returns
///
/// The function's text for checks on its readability.
///
/// # Panics
///
/// When either execution fails, is unchecked or gives a different answer.
fn source_answers(code: &[u8], cases: &[(String, u64)]) -> String {
    let p = program64(code);
    let a = Analysis::compute(&p);
    let o = Overlay::default();
    let text = decompile_named(&p, &a, &o, 0x1_4000_1000).unwrap_or_default();
    let args: Vec<_> = cases.iter().map(|(input, _)| input.as_str()).collect();
    let spec = format!("0x140001000/{}", args.join(";"));
    let table = run_tsv(&p, &a, &o, &spec).unwrap_or_else(|why| why);
    let mut rows = table.lines().filter(|line| !line.starts_with('#'));
    for (input, expected) in cases {
        let row = rows.next().unwrap_or_default();
        let bits = row
            .split('\t')
            .nth(1)
            .and_then(number)
            .map(|v| v & i128::from(u64::MAX));
        assert_eq!(
            bits,
            Some(i128::from(*expected)),
            "{input}\n{text}\n{table}"
        );
        assert!(row.ends_with("\tagrees"), "{input}\n{text}\n{table}");
    }
    text
}

/// `Option<u32>` and `Result<u32, ()>` put the payload in `edx` for
/// opposite tag bits. Each `unwrap_or(7)` must ignore a stale payload.
#[test]
fn option_and_result_select_opposite_tags() {
    let mut code = [
        0xf6, 0xc1, 0x01, // ASM: test cl,1
        0xb8, 7, 0, 0, 0, // ASM: mov eax,7
        0x0f, 0x45, 0xc2, // ASM: cmovne eax,edx
        0xc3, // ASM: ret
    ];
    let inputs = [(false, 0), (true, 0), (false, u32::MAX), (true, u32::MAX)];
    let option = inputs.map(|(tag, x)| {
        let value = tag.then_some(x);
        (
            format!("{},{x}", u8::from(tag)),
            u64::from(value.unwrap_or(7)),
        )
    });
    let result = inputs.map(|(tag, x)| {
        let value = if tag { Err(()) } else { Ok(x) };
        (
            format!("{},{x}", u8::from(tag)),
            u64::from(value.unwrap_or(7)),
        )
    });
    let some = source_answers(&code, &option);
    code[9] = 0x44; // ASM: cmove eax,edx
    let ok = source_answers(&code, &result);
    for text in [some, ok] {
        assert!(text.contains(" ? ") && text.contains("return "), "{text}");
    }
}

/// `Option<NonZeroU64>` reserves only zero for `None`. A high bit alone
/// is a payload even when the low word is zero. The Elvis pass uses the
/// tested word itself as the nonzero arm.
#[test]
fn a_nonzero_option_checks_the_whole_word() {
    let code = [
        0x48, 0x89, 0xd0, // ASM: mov rax,rdx
        0x48, 0x85, 0xc9, // ASM: test rcx,rcx
        0x48, 0x0f, 0x45, 0xc1, // ASM: cmovne rax,rcx
        0xc3, // ASM: ret
    ];
    let cases = [(0, 23), (1, 23), (1 << 63, 23), (0, u64::MAX)].map(|(x, fallback)| {
        let value = NonZeroU64::new(x);
        (
            format!("{x},{fallback}"),
            value.map_or(fallback, NonZeroU64::get),
        )
    });
    let text = source_answers(&code, &cases);
    assert!(text.contains("return (a1 ?: a2);"), "{text}");
}

/// `checked_add` uses the overflow flag for `i64` and carry for `u64`.
/// Adding one to the signed and unsigned maxima separates the two.
#[test]
fn checked_add_distinguishes_signed_overflow_from_carry() {
    let mut code = [
        0x48, 0x89, 0xc8, // ASM: mov rax,rcx
        0x48, 0x01, 0xd0, // ASM: add rax,rdx
        0x70, 0x01, // ASM: jo fallback
        0xc3, // ASM: ret
        0xb8, 7, 0, 0, 0,    // ASM: fallback: mov eax,7
        0xc3, // ASM: ret
    ];
    let inputs = [
        (5, 6),
        (i64::MAX - 1, 1),
        (i64::MAX, 1),
        (-1, 1),
        (i64::MIN, -1),
    ];
    let signed = inputs.map(|(x, y)| {
        (
            format!("{x},{y}"),
            x.checked_add(y).unwrap_or(7).cast_unsigned(),
        )
    });
    let unsigned = inputs.map(|(x, y)| {
        (
            format!("{x},{y}"),
            x.cast_unsigned()
                .checked_add(y.cast_unsigned())
                .unwrap_or(7),
        )
    });
    let s = source_answers(&code, &signed);
    assert!(s.contains("saddo64("), "{s}");
    code[6] = 0x72; // ASM: jb fallback
    let u = source_answers(&code, &unsigned);
    assert!(u.contains("uaddo64("), "{u}");
}

/// A slice's `get` checks the element count before a two-byte load.
/// Use the same allocation at three lengths so a read beyond the logical
/// end would produce a real element instead of the fallback.
#[test]
fn slice_get_observes_the_length_and_element_width() {
    let code = [
        0xb8, 7, 0, 0, 0, // ASM: mov eax,7
        0x49, 0x39, 0xd0, // ASM: cmp r8,rdx
        0x73, 0x05, // ASM: jae done
        0x42, 0x0f, 0xb7, 0x04, 0x41, // ASM: movzx eax,word ptr [rcx+r8*2]
        0xc3, // ASM: done: ret
    ];
    let data = [0x0123u16, 0xfedc];
    let cases = [(0, 0), (1, 1), (2, 0), (2, 1), (2, 2), (2, usize::MAX)].map(|(len, i)| {
        let s = &data[..len];
        (
            format!("hex:2301dcfe,{len},{i}"),
            s.get(i).copied().map_or(7, u64::from),
        )
    });
    let text = source_answers(&code, &cases);
    assert!(text.contains("uint16_t") && text.contains("a3"), "{text}");
}
