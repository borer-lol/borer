//! Signed C quotients at the limit of a positive 32-bit divisor.

use borer_engine::analysis::{
    Analysis, Overlay, decompile::decompile_named, parse_addr, render::run_tsv,
};

use crate::program64;

/// Checks `int f(int x) { return x / (1LL << k); }` for `k` of 30 and 31.
///
/// The bias rounds negative fractions toward zero. At 31 the divisor needs
/// the wider type. Only `INT_MIN` gives a nonzero quotient, and it gives -1.
#[test]
fn division_at_the_sign_bit_keeps_the_divisor_positive() {
    let d = 1 << 30;
    let inputs = [
        i32::MIN,
        i32::MIN + 1,
        -d,
        -d + 1,
        -1,
        0,
        d - 1,
        d,
        i32::MAX,
    ];
    let args = inputs.map(|x| x.to_string()).join(";");
    for (shift, high) in [(30, 0x3f), (31, 0x7f)] {
        let p = program64(&[
            0x89, 0xc8, 0x99, // ASM: mov eax,ecx; cdq
            0x81, 0xe2, 0xff, 0xff, 0xff, high, // ASM: and edx,(1 << shift) - 1
            0x01, 0xd0, // ASM: add eax,edx
            0xc1, 0xf8, shift, 0xc3, // ASM: sar eax,shift; ret
        ]);
        let a = Analysis::compute(&p);
        let o = Overlay::default();
        let text = decompile_named(&p, &a, &o, 0x1_4000_1000).expect("decompiles");
        if shift == 30 {
            assert!(text.contains(" / "), "{text}");
        }
        let out = run_tsv(&p, &a, &o, &format!("0x140001000/{args}")).expect("runs");
        let mut rows = out.lines().filter(|line| !line.starts_with('#'));
        for x in inputs {
            let q = i32::try_from(i64::from(x) / (1_i64 << shift)).expect("quotient fits");
            let mut row = rows.next().expect("a row per input").split('\t');
            let result = row.nth(1).and_then(parse_addr);
            assert_eq!(
                result,
                Some(u64::from(q.cast_unsigned())),
                "x={x}\n{text}\n{out}"
            );
            assert_eq!(row.next(), Some("returned"), "{out}");
            assert_eq!(row.next_back(), Some("agrees"), "x={x}\n{text}\n{out}");
        }
        assert_eq!(rows.next(), None, "{out}");
    }
}
