/// A bit scan against the width is a leading-zero count.
///
/// A compiler writes `clz` as `(width - 1) - bsr(x)` and spells the
/// subtraction as an exclusive or, so both forms have to read as the
/// count, and the width has to match the scan's.
#[test]
fn a_bit_scan_against_the_width_is_a_count() {
    let x = Expr::Var(Key::Reg(crate::isa::x86::Register::RAX));
    let scan = |bits| Expr::Un(super::UnOp::Bsr(bits), Box::new(x.clone()));
    let want = Expr::Un(super::UnOp::Lzcnt, Box::new(x.clone()));
    for (width, top, bits) in [(64, 63, 64), (64, 63, 32), (32, 31, 32), (32, 31, 64)] {
        let top = Expr::Const(top);
        for count in [
            super::fold(Op::Xor, scan(width), top.clone(), bits),
            super::fold(Op::Xor, top.clone(), scan(width), bits),
            super::fold(Op::Sub, top, scan(width), bits),
        ] {
            assert_eq!(count, want);
        }
    }
    for (width, against, bits) in [(64, 7, 64), (64, 31, 64), (64, 31, 32), (32, 63, 64)] {
        for op in [Op::Xor, Op::Sub] {
            let kept = super::fold(op, Expr::Const(against), scan(width), bits);
            assert!(
                !matches!(kept, Expr::Un(super::UnOp::Lzcnt, _)),
                "bsr{width} against {against} at {bits}: {kept:?}"
            );
        }
    }
}

/// Two shifts are a rotate at the width of the or only where they are of that
/// width, as a value that fits it shows. The cut that makes it fit is not
/// printed where the other shift has none.
#[test]
fn a_shift_wider_than_the_or_is_no_rotate() {
    let x = Expr::Var(Key::Reg(crate::isa::x86::Register::RCX));
    let shift = |op, by, x: &Expr| Expr::Bin(op, Box::new(x.clone()), Box::new(by));
    let is_rotate = |x: &Expr, left: Expr, right: Expr| {
        let joined = super::fold(Op::Or, shift(Op::Shl, left, x), right, 32);
        matches!(joined, Expr::Bin(Op::Rol(32) | Op::Ror(32), ..))
    };
    let low = super::mask(x.clone(), 0xffff_ffff);
    let by = Expr::Const;
    let n = Expr::Var(Key::Reg(crate::isa::x86::Register::RDX));
    let count = shift(Op::And, by(31), &n);
    let rest = shift(Op::And, by(31), &Expr::Un(super::UnOp::Not, Box::new(n)));
    for (x, narrow) in [(&x, false), (&low, true)] {
        assert_eq!(
            is_rotate(x, by(5), shift(Op::Shr(64), by(27), x)),
            narrow,
            "{x:?}"
        );
        let far = shift(Op::Shr(64), rest.clone(), &shift(Op::Shr(64), by(1), x));
        assert_eq!(is_rotate(x, count.clone(), far), narrow, "{x:?}");
    }
    let cut = shift(Op::Shr(32), by(27), &low);
    assert_eq!(
        super::fold(Op::Or, shift(Op::Shl, by(5), &x), cut, 32),
        shift(Op::Rol(32), by(5), &x)
    );
    let far = shift(Op::Shr(32), rest, &shift(Op::Shr(32), by(1), &low));
    assert!(is_rotate(&x, count, far));
}

/// Every rewritten identity is true for all inputs, checked numerically.
///
/// A rewrite that is merely believed changes what the code does, silently
/// and everywhere. These are the five the folder applies, evaluated over
/// a spread of values including the edges where carries wrap.
#[test]
fn the_rewritten_identities_hold() {
    let values: Vec<u64> = vec![
        0,
        1,
        2,
        3,
        0xff,
        0x100,
        0x7fff_ffff,
        0x8000_0000,
        0xffff_ffff,
        0x7fff_ffff_ffff_ffff,
        0x8000_0000_0000_0000,
        u64::MAX,
        0xdead_beef_cafe_babe,
        0x0123_4567_89ab_cdef,
    ];
    for &x in &values {
        for &y in &values {
            assert_eq!(
                (x ^ y).wrapping_add(2u64.wrapping_mul(x & y)),
                x.wrapping_add(y),
                "(x^y) + 2*(x&y) == x+y at {x:#x}, {y:#x}"
            );
            assert_eq!(
                (x ^ y).wrapping_add((x & y) << 1),
                x.wrapping_add(y),
                "(x^y) + ((x&y)<<1) == x+y at {x:#x}, {y:#x}"
            );
            assert_eq!(
                (x & y).wrapping_add(x | y),
                x.wrapping_add(y),
                "(x&y) + (x|y) == x+y at {x:#x}, {y:#x}"
            );
            assert_eq!(
                (x ^ y).wrapping_add(x & y),
                x | y,
                "(x^y) + (x&y) == x|y at {x:#x}, {y:#x}"
            );
            assert_eq!(
                (x | y).wrapping_sub(x & y),
                x ^ y,
                "(x|y) - (x&y) == x^y at {x:#x}, {y:#x}"
            );
            assert_eq!(
                (x | y).wrapping_sub(x ^ y),
                x & y,
                "(x|y) - (x^y) == x&y at {x:#x}, {y:#x}"
            );
        }
    }
}

/// The folder applies those identities to the expressions it builds.
#[test]
fn an_obfuscated_addition_folds_back() {
    let x = Expr::Var(Key::Reg(crate::isa::x86::Register::RAX));
    let y = Expr::Var(Key::Reg(crate::isa::x86::Register::RCX));
    let bin = |o: Op, a: &Expr, b: &Expr| Expr::Bin(o, Box::new(a.clone()), Box::new(b.clone()));
    let plain = bin(Op::Add, &x, &y);
    let doubled = bin(Op::Mul, &bin(Op::And, &x, &y), &Expr::Const(2));
    assert_eq!(
        super::fold(Op::Add, bin(Op::Xor, &x, &y), doubled, 64),
        plain
    );
    let shifted = bin(Op::Shl, &bin(Op::And, &x, &y), &Expr::Const(1));
    assert_eq!(
        super::fold(Op::Add, bin(Op::Xor, &x, &y), shifted, 64),
        plain
    );
    assert_eq!(
        super::fold(Op::Sub, bin(Op::Or, &x, &y), bin(Op::And, &x, &y), 64),
        bin(Op::Xor, &x, &y)
    );
    let doubled = bin(Op::Mul, &Expr::Const(2), &bin(Op::And, &y, &x));
    assert_eq!(
        super::fold(Op::Add, doubled, bin(Op::Xor, &x, &y), 64),
        plain
    );
}

/// A division by a constant whose bits within the width are all zero
/// is a division by zero, and stays as it is written.
///
/// The divisor `0x100` of an 8-bit division is zero in that width:
/// folding it divides by its low bits, which are zero.
#[test]
fn a_divisor_zero_in_its_width_is_no_constant() {
    for op in [Op::Div, Op::Rem] {
        let folded = super::fold(op, Expr::Const(5), Expr::Const(0x100), 8);
        assert_eq!(
            folded,
            Expr::Bin(op, Box::new(Expr::Const(5)), Box::new(Expr::Const(0x100)))
        );
    }
    assert_eq!(
        super::fold(Op::Div, Expr::Const(0x205), Expr::Const(0x102), 8),
        Expr::Const(2)
    );
}

/// An unsigned quotient or remainder is no larger than its dividend, and a
/// bit count is at most 64, so a cut that keeps those bits says nothing.
#[test]
fn a_quotient_or_a_count_that_fits_takes_no_cut() {
    use crate::isa::x86::Register;
    let by_ten = |op, r| {
        let x = Expr::Var(Key::Reg(r));
        Expr::Bin(op, Box::new(x), Box::new(Expr::Const(10)))
    };
    for op in [Op::Div, Op::Rem] {
        let low = by_ten(op, Register::EAX);
        assert_eq!(super::mask(low.clone(), 0xffff_ffff), low);
        let whole = by_ten(op, Register::RAX);
        assert_ne!(super::mask(whole.clone(), 0xffff_ffff), whole);
    }
    let none = Expr::Bin(
        Op::Div,
        Box::new(Expr::Const(0)),
        Box::new(by_ten(Op::Div, Register::RAX)),
    );
    assert_eq!(super::known_bits(&none), 0);
    for op in [super::UnOp::Popcnt, super::UnOp::Tzcnt, super::UnOp::Lzcnt] {
        let count = Expr::Un(op, Box::new(Expr::Var(Key::Reg(Register::RAX))));
        assert_eq!(super::mask(count.clone(), 0x7f), count);
        assert_ne!(super::mask(count.clone(), 0x3f), count);
    }
}

/// A selector is 16 bits wide, so a cut to them says nothing, but `fs` and
/// `gs` also name a segment's base, which the cut would change.
#[test]
fn a_selector_takes_no_cut_to_its_own_width() {
    use crate::isa::x86::Register;
    for r in [Register::ES, Register::CS, Register::SS, Register::DS] {
        let selector = Expr::Var(Key::Reg(r));
        assert_eq!(super::mask(selector.clone(), 0xffff), selector);
        assert_ne!(super::mask(selector.clone(), 0xff), selector);
    }
    for r in [Register::FS, Register::GS] {
        let base = Expr::Var(Key::Reg(r));
        assert_ne!(super::mask(base.clone(), 0xffff), base);
    }
}

/// A multiply and shift is a division only when it divides every
/// dividend of its width.
///
/// `0x92492493` is `2^34 / 7` rounded up, but a shift of two leaves its
/// error too large: at `0xfffffffb` the high half shifted is
/// `0x24924924`, one more than the quotient by seven. Compilers divide by
/// seven with the 33-bit magic instead; `0xaaaaaaab >> 1`, a third,
/// holds everywhere and still reads as the division, of the 32 bits the
/// multiply read.
#[test]
fn a_magic_that_misses_a_dividend_is_no_division() {
    let x = Expr::Var(Key::Reg(crate::isa::x86::Register::RAX));
    let shifted = |m: u64, s: u64| {
        let hi = Expr::Bin(Op::MulHi(32), Box::new(Expr::Const(m)), Box::new(x.clone()));
        super::fold(Op::Shr(32), hi, Expr::Const(s), 32)
    };
    assert!(
        !matches!(shifted(0x9249_2493, 2), Expr::Bin(Op::Div, ..)),
        "{:?}",
        shifted(0x9249_2493, 2)
    );
    let word = Expr::Bin(
        Op::And,
        Box::new(x.clone()),
        Box::new(Expr::Const(0xffff_ffff)),
    );
    assert_eq!(
        shifted(0xaaaa_aaab, 1),
        Expr::Bin(Op::Div, Box::new(word), Box::new(Expr::Const(3)))
    );
    let wrong = (0x9249_2493u128 * 0xffff_fffb) >> 34;
    assert_eq!((wrong, 0xffff_fffbu128 / 7), (0x2492_4924, 0x2492_4923));
}

/// A quotient times its divisor less the dividend is the remainder's
/// negation, no remainder: `7 * (x / 7) - x` stays as it is.
#[test]
fn a_product_less_its_dividend_is_no_remainder() {
    let x = Expr::Var(Key::Reg(crate::isa::x86::Register::RAX));
    let q = Expr::Bin(Op::SDiv, Box::new(x.clone()), Box::new(Expr::Const(7)));
    let product = Expr::Bin(Op::Mul, Box::new(q), Box::new(Expr::Const(7)));
    for bits in [32, 64] {
        let folded = super::fold(Op::Sub, product.clone(), x.clone(), bits);
        assert!(
            !matches!(folded, Expr::Bin(Op::SRem | Op::Rem, ..)),
            "{folded:?}"
        );
        let rem = super::fold(Op::Sub, x.clone(), product.clone(), bits);
        assert!(matches!(rem, Expr::Bin(Op::SRem, ..)), "{rem:?}");
    }
}

/// A signed magic quotient is a division only when its magic has the
/// sign its shape expects and rounds every negative dividend toward
/// zero.
///
/// `0x92492493` is the negative magic of a division by seven, the one
/// whose shape adds the dividend back; without that, at `x = 7` the
/// product shifted is `-1` and its sign fix makes `0`, not `1`. `2^30`
/// divides by four exactly, so at `x = -4` the high half is already the
/// quotient `-1` and the sign fix makes it `0`. `0x66666667 >> 1` with
/// its fix is a fifth on every dividend and still reads as the division.
#[test]
fn a_signed_magic_that_misses_a_dividend_is_no_division() {
    let x = Expr::Var(Key::Reg(crate::isa::x86::Register::RAX));
    let fixed = |m: u64, s: u64| {
        let hi = Expr::Bin(
            Op::SMulHi(32),
            Box::new(Expr::Const(m)),
            Box::new(x.clone()),
        );
        let q = super::fold(Op::Sar, hi, Expr::Const(s), 32);
        let sign = super::fold(Op::Shr(32), q.clone(), Expr::Const(31), 32);
        super::fold(Op::Add, q, sign, 32)
    };
    for (m, s) in [(0x9249_2493, 2), (0x4000_0000, 0)] {
        let out = fixed(m, s);
        assert!(!matches!(out, Expr::Bin(Op::SDiv, ..)), "{m:#x}: {out:?}");
    }
    let fifth = Expr::Bin(
        Op::SDiv,
        Box::new(Expr::Sext(Box::new(x.clone()), 32)),
        Box::new(Expr::Const(5)),
    );
    assert_eq!(fixed(0x6666_6667, 1), fifth);
    let wrong = |m: i64, s: u32, v: i64| {
        let q = (m * v) >> (32 + s);
        q + i64::from(q < 0)
    };
    let negative = i64::from(0x9249_2493u32.cast_signed());
    assert_eq!((wrong(negative, 2, 7), wrong(0x4000_0000, 0, -4)), (0, 0));
}

/// A halving through a sign is a division only at the sign's width.
///
/// `(x + (x >>> 63)) >> 1` as a 32-bit shift adds a sign bit the 32-bit
/// value does not have: at `x = 0x80000001` it is `0xc0000000`, where
/// the quotient by two is `0xc0000001`. The same shape as a 64-bit shift
/// is the division.
#[test]
fn a_halving_through_another_widths_sign_is_no_division() {
    let x = Expr::Var(Key::Reg(crate::isa::x86::Register::RAX));
    let halved = |bits: u8| {
        let sign = Expr::Bin(Op::Shr(64), Box::new(x.clone()), Box::new(Expr::Const(63)));
        let sum = Expr::Bin(Op::Add, Box::new(x.clone()), Box::new(sign));
        super::fold(Op::Sar, sum, Expr::Const(1), bits)
    };
    assert!(
        !matches!(halved(32), Expr::Bin(Op::SDiv, ..)),
        "{:?}",
        halved(32)
    );
    assert_eq!(
        halved(64),
        Expr::Bin(Op::SDiv, Box::new(x), Box::new(Expr::Const(2)))
    );
}

/// A quotient's logical shift counts only at the quotient's width.
///
/// A 64-bit `x >> 31`, and a 64-bit `(x - hi) >> 1`, move the upper half of
/// `x` into the low 32 bits, so neither rounds a 32-bit quotient. The 32-bit
/// shift does, and so does the 64-bit one of a value cut to 32 bits.
#[test]
fn a_quotient_reads_shifts_of_its_own_width() {
    let x = Expr::Var(Key::Reg(crate::isa::x86::Register::RAX));
    let bin = |op, l: &Expr, r: Expr| Expr::Bin(op, Box::new(l.clone()), Box::new(r));
    let cut = |e: Expr| super::mask(e, 0xffff_ffff);
    let halved = |sign: Expr| super::fold(Op::Sar, bin(Op::Add, &x, sign), Expr::Const(1), 32);
    let fifth = |sign: Expr| {
        let hi = bin(Op::SMulHi(32), &x, Expr::Const(0x6666_6667));
        let q = bin(Op::Sar, &super::sign_extend(hi, 32), Expr::Const(1));
        super::fold(Op::Add, q, sign, 32)
    };
    let hi = bin(Op::MulHi(32), &x, Expr::Const(0x2492_4925));
    let seventh = |half: Expr| {
        super::fold(
            Op::Shr(32),
            bin(Op::Add, &half, hi.clone()),
            Expr::Const(2),
            32,
        )
    };
    let difference = bin(Op::Sub, &x, hi.clone());
    let sign = |width, e: &Expr| bin(Op::Shr(width), e, Expr::Const(31));
    for (width, e, divides) in [
        (64, x.clone(), false),
        (32, x.clone(), true),
        (64, cut(x.clone()), true),
    ] {
        for out in [halved(sign(width, &e)), fifth(sign(width, &e))] {
            assert_eq!(
                matches!(out, Expr::Bin(Op::SDiv, ..)),
                divides,
                "{width}: {out:?}"
            );
        }
    }
    for (width, divides) in [(64, false), (32, true)] {
        let out = seventh(bin(Op::Shr(width), &difference, Expr::Const(1)));
        assert_eq!(
            matches!(out, Expr::Bin(Op::Div, ..)),
            divides,
            "{width}: {out:?}"
        );
    }
}

/// A 32-bit shift by 31 through the sign is no division by `2^31`.
///
/// `(x + ((int32_t)x >> 31 & 0x7fffffff)) >> 31` is `-1` at
/// `x = INT_MIN`; a 32-bit division by `0x80000000` is a division by
/// `INT_MIN`, which gives `1`. A shift by 30 is still a quotient.
#[test]
fn a_shift_by_the_sign_bit_is_no_power_quotient() {
    let x = Expr::Var(Key::Reg(crate::isa::x86::Register::RAX));
    let quotient = |k: u64| {
        let lane = Expr::Sext(Box::new(x.clone()), 32);
        let sign = Expr::Bin(Op::Sar, Box::new(lane), Box::new(Expr::Const(31)));
        let fix = Expr::Bin(Op::And, Box::new(sign), Box::new(Expr::Const((1 << k) - 1)));
        let sum = Expr::Bin(Op::Add, Box::new(x.clone()), Box::new(fix));
        super::fold(Op::Sar, sum, Expr::Const(k), 32)
    };
    assert!(
        !matches!(quotient(31), Expr::Bin(Op::SDiv, ..)),
        "{:?}",
        quotient(31)
    );
    assert!(
        matches!(quotient(30), Expr::Bin(Op::SDiv, ..)),
        "{:?}",
        quotient(30)
    );
}

/// A shift of a sign-extended lane halves through the lane's sign.
///
/// `(int32_t)(x + ((x >> 63) & 1)) >> 1` keeps the low 32 bits of a sum
/// fixed by the 64-bit sign: at `x = 0x80000000` it is `0xc0000000`
/// sign-extended, where `x / 2` is `0x40000000`. Fixed by the lane's own
/// sign it is `(int32_t)x / 2`.
#[test]
fn a_lane_halves_through_its_own_sign() {
    let x = Expr::Var(Key::Reg(crate::isa::x86::Register::RAX));
    let halved = |sign: Expr| {
        let fix = Expr::Bin(Op::And, Box::new(sign), Box::new(Expr::Const(1)));
        let sum = Expr::Bin(Op::Add, Box::new(x.clone()), Box::new(fix));
        super::fold(Op::Sar, Expr::Sext(Box::new(sum), 32), Expr::Const(1), 64)
    };
    let wide = Expr::Bin(Op::Sar, Box::new(x.clone()), Box::new(Expr::Const(63)));
    assert!(
        !matches!(halved(wide.clone()), Expr::Bin(Op::SDiv, ..)),
        "{:?}",
        halved(wide)
    );
    let lane = Expr::Sext(Box::new(x.clone()), 32);
    let own = Expr::Bin(Op::Sar, Box::new(lane.clone()), Box::new(Expr::Const(31)));
    assert_eq!(
        halved(own),
        Expr::Bin(Op::SDiv, Box::new(lane), Box::new(Expr::Const(2)))
    );
}

use super::{Expr, Key, Op};
use crate::analysis::decompile::expr_render::{compact_literal, vector_equality};

/// A float constant renders compactly, never as a 336-character decimal.
///
/// A value with many digits takes an exponent, and the bytes of a wide
/// string moved through `movsd` (or a subnormal) take the exact
/// hexadecimal literal.
#[test]
fn float_constants_render_compactly() {
    use super::Ty;
    use crate::analysis::decompile::expr_render::render_fconst;
    let f64s = |v: f64| render_fconst(v.to_bits(), Ty::F64);
    assert_eq!(f64s(2.0), "2.0");
    assert_eq!(f64s(0.1), "0.1");
    assert_eq!(f64s(-1.5), "-1.5");
    assert_eq!(f64s(1e30), "1e30");
    assert_eq!(f64s(1.25e-25), "1.25e-25");
    assert_eq!(
        render_fconst(0x0073_0074_006e_0065, Ty::F64),
        "0x1.30074006e0065p-1016"
    );
    assert_eq!(render_fconst(1, Ty::F64), "0x0.0000000000001p-1022");
    assert_eq!(render_fconst(0x41, Ty::F32), "0x0.000082p-126f");
    assert_eq!(render_fconst(0x3f80_0000, Ty::F32), "1.0f");
}

/// Each float spelling keeps the original precision and the sign of zero.
/// The minus in `-1e-22` pushes its plain spelling past 24 characters.
#[test]
fn float_literals_keep_their_precision_and_sign() {
    use super::Ty;
    use crate::analysis::decompile::expr_render::render_fconst;
    for (f, want) in [
        (0.1, "0.1f"),
        (-0.0, "-0.0f"),
        (1.234_567e-18, "1.234567e-18f"),
        (f32::MIN, "-0x1.fffffep127f"),
        (f32::INFINITY, "INFINITY"),
        (f32::NAN, "NAN"),
    ] {
        assert_eq!(render_fconst(u64::from(f.to_bits()), Ty::F32), want);
    }
    for (f, want) in [
        (-0.0, "-0.0"),
        (1e-22, "0.0000000000000000000001"),
        (-1e-22, "-1e-22"),
        (f64::MAX, "0x1.fffffffffffffp1023"),
        (f64::NEG_INFINITY, "-INFINITY"),
        (f64::NAN, "NAN"),
    ] {
        assert_eq!(render_fconst(f.to_bits(), Ty::F64), want);
    }
}

/// Builds the gathered-mask expression a fixed string compare produces.
///
/// # Arguments
///
/// * `gather` - The mask-gathering mnemonic.
/// * `lanes` - The lane-comparing mnemonic.
fn mask_of(gather: &str, lanes: &str) -> Expr {
    Expr::Call(
        gather.to_owned(),
        vec![Expr::Call(
            lanes.to_owned(),
            vec![Expr::Const(1), Expr::Const(2)],
        )],
    )
}

/// An all-lanes-equal mask test is the two vectors being equal.
///
/// # Panics
///
/// When the fold does not recognise the idiom.
#[test]
fn a_lane_mask_test_is_a_vector_comparison() {
    let m = mask_of("pmovmskb", "pcmpeqb");
    assert_eq!(
        vector_equality(&m, &Expr::Const(0xffff)),
        Some((&Expr::Const(1), &Expr::Const(2)))
    );
    let v = mask_of("vpmovmskb", "vpcmpeqb");
    assert!(vector_equality(&v, &Expr::Const(0xffff_ffff)).is_some());
}

/// A mask tested against anything but all ones is some other test.
///
/// # Panics
///
/// When the fold claims an idiom that is not there.
#[test]
fn a_partial_lane_mask_test_is_not_a_vector_comparison() {
    let m = mask_of("pmovmskb", "pcmpeqb");
    assert_eq!(vector_equality(&m, &Expr::Const(0x8000)), None);
    assert_eq!(vector_equality(&m, &Expr::Const(0)), None);
    let other = mask_of("pmovmskb", "pcmpgtb");
    assert_eq!(vector_equality(&other, &Expr::Const(0xffff)), None);
}

/// Signature literals become `__FUNCSIG__`, foreign ones keep the name,
/// paths keep two components, prose stays.
///
/// # Panics
///
/// When a rendering disagrees with its expectation.
#[test]
fn literals_compact() {
    let sig = "\"int __cdecl Foo::Bar(void)\"";
    assert_eq!(compact_literal(sig, "Foo::Bar"), "__FUNCSIG__");
    assert_eq!(compact_literal(sig, "Baz"), "__FUNCSIG__(Foo::Bar)");
    let path = "\"C:\\\\ws\\\\code\\\\foundation\\\\util/fourcc.h\"";
    assert_eq!(compact_literal(path, "x"), "\"util/fourcc.h\"");
    assert_eq!(compact_literal("\"f.IsValid()\"", "x"), "\"f.IsValid()\"");
    assert_eq!(compact_literal("\"a/b.h\"", "x"), "\"a/b.h\"");
}

/// A variable points where the value assigned to it does.
///
/// The address stepped back by an index may land anywhere, one frame address
/// less another is a length, even of one that steps down, and one rounded down
/// is still an address.
///
/// # Panics
///
/// When a base or a floor is another.
#[test]
fn a_frame_pointer_stepped_back_has_no_floor() {
    let minus = |l: &Expr, r: &Expr| Expr::Bin(Op::Sub, Box::new(l.clone()), Box::new(r.clone()));
    let (key, start) = (Key::Tmp(1), Expr::Sp(-0x20));
    let p = Expr::Var(key);
    let bit = super::mask(Expr::Var(Key::Param(0)), 1);
    let mut held = super::reach::FramePointers::default();
    held.join(key, held.of(&start));
    assert_eq!(p.frame_base(&held), Some(-0x20));
    assert_eq!(p.frame_floor(&held), Some(-0x20));
    assert_eq!(minus(&start, &bit).frame_floor(&held), Some(-0x21));
    assert_eq!(minus(&p, &start).frame_base(&held), None);
    let masked = |m| Expr::Bin(Op::And, Box::new(p.clone()), Box::new(Expr::Const(m)));
    for rounded in [masked(!15), masked(0xffff_fff0)] {
        assert_eq!(rounded.frame_base(&held), Some(-0x20));
        assert_eq!(rounded.frame_floor(&held), Some(-0x2f));
    }
    assert_eq!(masked(7).frame_base(&held), None);
    held.join(key, held.of(&minus(&p, &bit)));
    assert_eq!(p.frame_base(&held), Some(-0x20));
    assert_eq!(p.frame_floor(&held), None);
    assert_eq!(minus(&start, &p).frame_base(&held), None);
}

/// A slot that holds a frame address points where the address does, read a
/// word at a time.
///
/// Loaded and handed to a callee it adds nothing to what escaped as it was
/// stored, moved it does. Taken off another address it may be a number, in a
/// variable it was copied to as well, and off one from a slot it leaves none.
///
/// # Panics
///
/// When a base, a floor or what escapes is another.
#[test]
fn a_slot_that_holds_a_frame_address_points_there() {
    let bin = |op, l: &Expr, r: &Expr| Expr::Bin(op, Box::new(l.clone()), Box::new(r.clone()));
    let (slot, lowest) = (Key::Slot(-0x10), Some(-0x78));
    let read = |ty| Expr::deref(Expr::Sp(-0x10), ty);
    let (loaded, param) = (read(super::Ty::U64), Expr::Var(Key::Param(0)));
    let mut held = super::reach::FramePointers::default();
    assert_eq!(loaded.frame_base(&held), None);
    held.join(slot, held.of(&Expr::Sp(-0x20)));
    for whole in [&loaded, &read(super::Ty::U32), &Expr::Var(slot)] {
        assert_eq!(whole.frame_base(&held), Some(-0x20), "{whole:?}");
        assert_eq!(whole.frame_floor(&held), Some(-0x20), "{whole:?}");
    }
    assert_eq!(read(super::Ty::U8).frame_base(&held), None);
    let through = Expr::deref(loaded.clone(), super::Ty::U64);
    assert_eq!(through.frame_base(&held), None);
    assert!(through.may_read(Key::Slot(-0x18), &held));
    assert!(!through.may_read(Key::Slot(-0x28), &held));
    let back = bin(Op::Sub, &loaded, &super::mask(param.clone(), 1));
    let distance = bin(Op::Sub, &Expr::Sp(-8), &loaded);
    assert_eq!(distance.frame_base(&held), Some(-8));
    let copy = Key::Tmp(1);
    held.join(copy, held.of(&loaded));
    let from_copy = bin(Op::Sub, &Expr::Sp(-8), &Expr::Var(copy));
    assert_eq!(from_copy.frame_base(&held), Some(-8));
    assert_eq!(bin(Op::Sub, &loaded, &loaded).frame_base(&held), None);
    assert_eq!(loaded.frame_escape(&held, lowest), None);
    assert_eq!(back.frame_escape(&held, lowest), Some(-0x21));
    held.lose_floor(slot);
    assert_eq!(loaded.frame_floor(&held), None);
    assert_eq!(distance.frame_floor(&held), None);
    assert_eq!(distance.frame_escape(&held, lowest), lowest);
    let indexed = bin(Op::Add, &loaded, &param);
    assert_eq!(indexed.frame_escape(&held, lowest), Some(-0x20));
    let up = bin(Op::Add, &loaded, &Expr::Const(8));
    assert_eq!(up.frame_escape(&held, lowest), Some(-0x20));
    let down = bin(Op::Sub, &loaded, &Expr::Const(8));
    assert_eq!(down.frame_escape(&held, lowest), lowest);
    held.forget(slot);
    assert_eq!(loaded.frame_base(&held), None);
}

/// An address one path read from a slot, and another gave itself, has no
/// floor, in a choice and in a variable, whichever comes first.
///
/// # Panics
///
/// When a floor is another.
#[test]
fn an_address_from_a_slot_and_a_direct_one_have_no_floor() {
    let read = |at| Expr::deref(Expr::Sp(at), super::Ty::U64);
    let mut held = super::reach::FramePointers::default();
    for (slot, at) in [(-0x10, -0x20), (-0x18, -0x30)] {
        held.join(Key::Slot(slot), held.of(&Expr::Sp(at)));
    }
    let direct = Expr::Sp(-0x28);
    for (a, b, floor) in [
        (&read(-0x10), &direct, None),
        (&direct, &read(-0x10), None),
        (&read(-0x10), &read(-0x18), Some(-0x30)),
        (&direct, &Expr::Sp(-0x20), Some(-0x28)),
    ] {
        let cond = super::Cond {
            cc: super::Cc(crate::isa::x86::ConditionCode::e),
            flags: super::Flags::Unknown,
        };
        let choice = Expr::Ternary(Box::new(cond), Box::new(a.clone()), Box::new(b.clone()));
        assert_eq!(choice.frame_floor(&held), floor, "{choice:?}");
        let mut met = held.clone();
        let copy = Key::Tmp(1);
        met.join(copy, held.of(a));
        met.join(copy, held.of(b));
        assert_eq!(Expr::Var(copy).frame_floor(&met), floor, "{a:?} {b:?}");
    }
}

/// An index of no known bound has no floor, yet starts at the array it is
/// added to.
///
/// So does the distance to another object. One that steps down, or that reads
/// a variable that holds a frame address, starts nowhere.
///
/// # Panics
///
/// When a start is another.
#[test]
fn an_index_added_to_a_frame_address_starts_at_it() {
    let bin = |op, l: &Expr, r: &Expr| Expr::Bin(op, Box::new(l.clone()), Box::new(r.clone()));
    let (key, array, index) = (
        Key::Tmp(1),
        Expr::Sp(-0x20),
        Expr::Var(Key::Reg(crate::isa::x86::Register::RAX)),
    );
    let mut held = super::reach::FramePointers::default();
    held.join(key, held.of(&array));
    let p = Expr::Var(key);
    for at in [
        bin(Op::Add, &array, &index),
        bin(Op::Add, &index, &p),
        bin(Op::Add, &p, &bin(Op::Sub, &index, &array)),
    ] {
        assert_eq!(at.frame_floor(&held), None, "{at:?}");
        assert_eq!(at.frame_start(&held), Some(-0x20), "{at:?}");
    }
    let un = |op| Expr::Un(op, Box::new(index.clone()));
    let below = |n: u64| Expr::Const(n.wrapping_neg());
    for at in [
        bin(Op::Sub, &array, &index),
        bin(Op::Add, &array, &un(super::UnOp::Neg)),
        bin(Op::Add, &array, &un(super::UnOp::Not)),
        bin(Op::Add, &array, &below(0x10)),
        bin(Op::Add, &array, &bin(Op::Add, &index, &below(1))),
        bin(Op::Add, &array, &bin(Op::Mul, &index, &below(8))),
        bin(Op::Add, &array, &bin(Op::Sub, &Expr::Const(8), &index)),
        bin(Op::Add, &array, &bin(Op::Mul, &p, &index)),
        index,
    ] {
        assert_eq!(at.frame_start(&held), None, "{at:?}");
    }
}

/// A choice lands no lower than its arms do, less a parameter, and anywhere
/// once one has no floor or may hold an address stored earlier.
///
/// A loaded one handed to a callee is not the address of the slot it was loaded from.
///
/// # Panics
///
/// When a floor is another.
#[test]
fn a_choice_of_frame_addresses_lands_no_lower_than_its_arms() {
    let held = super::reach::FramePointers::default();
    let either = |a: Expr, b: Expr| {
        let cond = super::Cond {
            cc: super::Cc(crate::isa::x86::ConditionCode::e),
            flags: super::Flags::Unknown,
        };
        Expr::Ternary(Box::new(cond), Box::new(a), Box::new(b)).frame_floor(&held)
    };
    let param = Expr::Var(Key::Param(0));
    let indexed = Expr::Bin(Op::Add, Box::new(Expr::Sp(-8)), Box::new(param.clone()));
    assert_eq!(either(Expr::Sp(-8), Expr::Sp(-0x20)), Some(-0x20));
    assert_eq!(either(param.clone(), Expr::Sp(-0x18)), Some(-0x18));
    assert_eq!(either(indexed, Expr::Sp(-0x20)), None);
    assert_eq!(either(param.clone(), param.clone()), None);
    let loaded = Expr::Deref(Box::new(param), super::Ty::U64);
    let result = Expr::Var(Key::Reg(crate::isa::x86::Register::RAX));
    let spilled = Expr::Deref(Box::new(Expr::Sp(-0x28)), super::Ty::U64);
    assert_eq!(spilled.frame_escape(&held, Some(-0x78)), None);
    for unknown in [Expr::Var(Key::Slot(-0x28)), spilled, loaded, result] {
        assert_eq!(either(unknown, Expr::Sp(-0x18)), None);
    }
}

/// What a callee may reach starts at the floor of the address it is given.
///
/// An array's own address indexed keeps the array's start. An address less
/// an unbounded index and a variable with no floor may reach the whole
/// frame, or from the base up where the frame's lowest offset is unknown.
///
/// # Panics
///
/// When an offset is another.
#[test]
fn a_callee_reaches_from_the_floor_of_the_address_it_is_given() {
    let bin = |op, l: &Expr, r: &Expr| Expr::Bin(op, Box::new(l.clone()), Box::new(r.clone()));
    let (key, start, param) = (Key::Tmp(1), Expr::Sp(-0x20), Expr::Var(Key::Param(0)));
    let p = Expr::Var(key);
    let bit = super::mask(param.clone(), 1);
    let lowest = Some(-0x78);
    let mut held = super::reach::FramePointers::default();
    held.join(key, held.of(&start));
    assert_eq!(param.frame_escape(&held, lowest), None);
    assert_eq!(p.frame_escape(&held, lowest), Some(-0x20));
    let up = bin(Op::Add, &p, &Expr::Const(8));
    assert_eq!(up.frame_escape(&held, lowest), Some(-0x20));
    let back = bin(Op::Sub, &start, &bit);
    assert_eq!(back.frame_escape(&held, lowest), Some(-0x21));
    let indexed = bin(Op::Add, &start, &param);
    assert_eq!(indexed.frame_escape(&held, lowest), Some(-0x20));
    let scaled = bin(Op::Mul, &param, &Expr::Const(8));
    let negated = Expr::Un(super::UnOp::Neg, Box::new(param));
    let below = bin(Op::Sub, &start, &scaled);
    for down in [
        bin(Op::Add, &below, &bit),
        below,
        bin(Op::Add, &start, &bin(Op::Shl, &negated, &Expr::Const(3))),
    ] {
        assert_eq!(down.frame_escape(&held, lowest), lowest);
    }
    let tagged = bin(Op::Or, &p, &Expr::Const(1));
    assert_eq!(tagged.frame_escape(&held, lowest), Some(-0x20));
    let copy = Key::Tmp(2);
    held.join(copy, held.of(&tagged));
    assert_eq!(Expr::Var(copy).frame_escape(&held, lowest), Some(-0x20));
    let encoded = bin(Op::Xor, &p, &Expr::Var(Key::Param(0)));
    assert_eq!(encoded.frame_escape(&held, lowest), lowest);
    let offset = bin(Op::And, &p, &Expr::Const(7));
    assert_eq!(offset.frame_escape(&held, lowest), None);
    held.join(key, held.of(&bin(Op::Sub, &p, &bit)));
    assert_eq!(p.frame_escape(&held, lowest), lowest);
    assert_eq!(p.frame_escape(&held, None), Some(-0x20));
}

/// A variable two paths give a frame address lands no lower than either,
/// and one only a path gives such an address may land anywhere, whichever
/// path is met first.
///
/// # Panics
///
/// When a floor is another.
#[test]
fn a_frame_address_one_path_gives_has_no_floor() {
    let (both, one) = (Key::Tmp(1), Key::Tmp(2));
    let pointers = |given: &[(Key, i64)]| {
        let mut held = super::reach::FramePointers::default();
        for &(k, at) in given {
            held.join(k, held.of(&Expr::Sp(at)));
        }
        held
    };
    let left = pointers(&[(both, -0x20), (one, -0x20)]);
    let right = pointers(&[(both, -0x30)]);
    for (first, then) in [(&left, &right), (&right, &left)] {
        let mut met = first.clone();
        met.meet(then);
        assert_eq!(Expr::Var(both).frame_floor(&met), Some(-0x30));
        assert_eq!(Expr::Var(one).frame_floor(&met), None);
        assert_eq!(Expr::Var(one).frame_base(&met), Some(-0x20));
    }
}
