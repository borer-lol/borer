//! Shift value and flag semantics shared across single- and double-precision
//! x86 shifts, and the flags of the bit scans and counts.

use super::*;
use crate::analysis::decompile::expr::rotate::rest_of_count;

/// Returns one bit of a value, as 1 or 0.
///
/// # Arguments
///
/// * `v` - The value.
/// * `at` - The bit's index.
/// * `bits` - The value's width.
pub(super) fn bit_at(v: Expr, at: Expr, bits: u8) -> Expr {
    fold(
        Op::And,
        fold(Op::Shr(bits), v, at, bits),
        Expr::Const(1),
        bits,
    )
}

/// Shifts the low `bits` bits of a value right, zeros coming in.
///
/// A register read may hold bits above the operand's width, and a right shift
/// would bring them down into the result, so the value is cut first.
///
/// # Arguments
///
/// * `v` - The value.
/// * `by` - The count under [`count_mask`]. An 8-bit or 16-bit shift may take
///   one at the width or past it (`shr al, cl`), which leaves 0.
/// * `bits` - Operand width in bits.
pub(super) fn shift_right(v: Expr, by: Expr, bits: u8) -> Expr {
    fold(Op::Shr(bits), mask(v, mask_bits(bits)), by, bits)
}

/// Applies an operation, a logical right shift to the low `bits` bits of its
/// operand alone ([`shift_right`]).
///
/// # Arguments
///
/// * `op` - The operation.
/// * `l` - Left operand, the value a shift moves.
/// * `r` - Right operand.
/// * `bits` - Operand width in bits.
pub(super) fn at_width(op: Op, l: Expr, r: Expr, bits: u8) -> Expr {
    if matches!(op, Op::Shr(_)) {
        shift_right(l, r, bits)
    } else {
        fold(op, l, r, bits)
    }
}

/// The bits of its count a shift, a rotate or a double shift takes.
///
/// SPEC: Intel SDM Vol. 2, SAL/SAR/SHL/SHR: the count is masked to five
/// bits, six for a 64-bit operand. C leaves a count at the width or past it
/// undefined, so the text spells the mask wherever the count may not fit.
///
/// # Arguments
///
/// * `bits` - Operand width.
pub(super) fn count_mask(bits: u8) -> u64 {
    if bits == 64 { 0x3f } else { 0x1f }
}

/// Returns the flags a shift leaves.
///
/// SPEC: Intel SDM Vol. 2, SAL/SAR/SHL/SHR and SHLD/SHRD: the count is
/// masked to five bits, six for a 64-bit operand, and a masked count of 0
/// affects no flag, so a constant count masking to 0 (`shl eax, 32`, `shld
/// eax, ebx, 32`) leaves the flags from before. A count below the width
/// sets CF to the last bit shifted out of the destination and ZF, SF and
/// PF from the result. At a count of 1, OF is the change of sign for SHL,
/// SHLD and SHRD, the original top bit for SHR and 0 for SAR; past 1 it is
/// undefined. [`Flags::Shift`] leaves OF undecided, and a one-bit shift
/// other than SAR whose OF may be read lifts to no flags (a one-bit SHL is
/// lifted as `x + x` before it gets here). At the width on a 16-bit SHLD or
/// SHRD, CF is still the last bit shifted out of the destination, and at the
/// width or past it on SAR it is the sign bit, the last one shifted out; at
/// the width or past it on SHL or SHR, ZF, SF and PF follow the lifted
/// result and CF and OF stay undecided. A count that is no constant may
/// mask to 0, so what it leaves is unknown.
///
/// # Arguments
///
/// * `mn` - `shl`, `sal`, `shr`, `sar`, `shld` or `shrd`.
/// * `l` - The shifted operand, as the shift reads it: the destination of
///   a `shld` or `shrd`.
/// * `count` - The count, as the shift reads it.
/// * `v` - The shifted value.
/// * `bits` - Operand width.
/// * `before` - The flags before the shift.
/// * `needed` - The flags read after the shift ([`RflagsBits`]), all of
///   them where they leave the block.
pub(super) fn shift_flags(
    mn: Mnemonic,
    l: Expr,
    count: &Expr,
    v: &Expr,
    bits: u8,
    before: &Flags,
    needed: u32,
) -> Flags {
    let Expr::Const(n) = count else {
        return Flags::Unknown;
    };
    match n & count_mask(bits) {
        0 => before.clone(),
        1 if needed & RflagsBits::OF != 0 && mn != Mnemonic::Sar => Flags::Unknown,
        n if n < u64::from(bits)
            || mn == Mnemonic::Sar
            || (n == u64::from(bits) && matches!(mn, Mnemonic::Shld | Mnemonic::Shrd)) =>
        {
            let pos = if matches!(mn, Mnemonic::Shr | Mnemonic::Sar | Mnemonic::Shrd) {
                (n - 1).min(u64::from(bits) - 1)
            } else {
                u64::from(bits) - n
            };
            Flags::Shift(v.clone(), bits, bit_at(l, Expr::Const(pos), bits))
        }
        _ => Flags::Result(v.clone(), bits),
    }
}

/// Returns the flags a bit scan or count leaves.
///
/// SPEC: Intel SDM Vol. 2, BSF/BSR, TZCNT/LZCNT and POPCNT: BSF, BSR and
/// POPCNT set ZF when the source is 0, TZCNT and LZCNT when the result is 0,
/// and TZCNT and LZCNT set CF when the source is 0. POPCNT clears CF, OF, SF,
/// AF and PF; the others leave OF, SF, AF and PF undefined, and BSF and BSR
/// CF too. So the record is a [`Flags::Truth`] for the one code the readers
/// need: CF where it is defined and read alone, any one flag POPCNT clears
/// where it is read alone, else ZF. Every other code stays undecided.
///
/// # Arguments
///
/// * `mn` - `bsf`, `bsr`, `tzcnt`, `lzcnt` or `popcnt`.
/// * `src` - The source operand.
/// * `v` - The result.
/// * `bits` - Operand width.
/// * `needed` - The flags read after the instruction ([`RflagsBits`]), all
///   of them where they leave the block.
pub(super) fn count_flags(mn: Mnemonic, src: Expr, v: &Expr, bits: u8, needed: u32) -> Flags {
    let only = |f: u32| needed & !f == 0;
    let cleared = [
        (RflagsBits::CF, ConditionCode::b),
        (RflagsBits::SF, ConditionCode::s),
        (RflagsBits::OF, ConditionCode::o),
        (RflagsBits::PF, ConditionCode::p),
    ]
    .into_iter()
    .find(|&(f, _)| only(f));
    let (zero, cc) = match (mn, cleared) {
        (Mnemonic::Popcnt, Some((_, cc))) => return Flags::Truth(Expr::Const(0), Cc(cc)),
        (Mnemonic::Tzcnt | Mnemonic::Lzcnt, _) if only(RflagsBits::CF) => (src, ConditionCode::b),
        (Mnemonic::Tzcnt | Mnemonic::Lzcnt, _) => (v.clone(), ConditionCode::e),
        _ => (src, ConditionCode::e),
    };
    let is_zero = Cond {
        cc: Cc(ConditionCode::e),
        flags: Flags::Test(zero.clone(), zero, bits),
    };
    let truth = match is_zero.eval() {
        Some(b) => Expr::Const(u64::from(b)),
        None => Expr::Cond(Box::new(is_zero)),
    };
    Flags::Truth(truth, Cc(cc))
}

/// Builds the shifted value of a three-operand `shld` or `shrd`.
///
/// SPEC: Intel SDM Vol. 2, SHLD/SHRD: a 16-bit shift at a masked count of 16
/// moves the source into the destination, and a variable 16-bit shift funnels
/// through an unsigned 32-bit word so counts 0 through 16 all evaluate at C
/// width without undefined shifts.
///
/// # Arguments
///
/// * `mn` - `Shld` or `Shrd`.
/// * `dst` - Destination operand.
/// * `src` - Source operand.
/// * `cnt` - Masked shift count.
/// * `bits` - Operand width in bits (16, 32 or 64).
pub(super) fn double_shift_value(
    mn: Mnemonic,
    dst: &Expr,
    src: Expr,
    cnt: &Expr,
    bits: u8,
) -> Expr {
    let left = mn == Mnemonic::Shld;
    let shift = |left: bool, v: Expr, by: Expr| {
        let op = if left { Op::Shl } else { Op::Shr(bits) };
        at_width(op, v, by, bits)
    };
    match (bits, cnt) {
        (_, Expr::Const(0)) => dst.clone(),
        (16, Expr::Const(16)) => mask(src, 0xffff),
        (_, &Expr::Const(n)) => fold(
            Op::Or,
            shift(left, dst.clone(), Expr::Const(n)),
            shift(!left, src, Expr::Const(u64::from(bits).saturating_sub(n))),
            bits,
        ),
        (16, _) => {
            let (hi, lo) = if left {
                (mask(dst.clone(), 0xffff), mask(src, 0xffff))
            } else {
                (mask(src, 0xffff), mask(dst.clone(), 0xffff))
            };
            let wide = fold(Op::Or, fold(Op::Shl, hi, Expr::Const(16), 32), lo, 32);
            let raw = if left {
                let sh = IntCast::Trunc.cast(fold(Op::Shl, wide, cnt.clone(), 32), Ty::U32);
                fold(Op::Shr(32), sh, Expr::Const(16), 32)
            } else {
                fold(
                    Op::Shr(32),
                    IntCast::Trunc.cast(wide, Ty::U32),
                    cnt.clone(),
                    32,
                )
            };
            mask(raw, 0xffff)
        }
        _ => {
            let first = shift(!left, src, Expr::Const(1));
            fold(
                Op::Or,
                shift(left, dst.clone(), cnt.clone()),
                shift(!left, first, rest_of_count(cnt.clone(), bits)),
                bits,
            )
        }
    }
}

/// Returns the flags an instruction writes on every run: those a reader
/// after it never has from before it.
///
/// SPEC: Intel SDM Vol. 2, SAL/SAR/SHL/SHR, RCL/RCR/ROL/ROR and SHLD/SHRD:
/// a count that masks to 0 affects no flag. iced counts a shift or rotate
/// by `cl` as writing every flag it may ([`Instruction::rflags_modified`]),
/// and `cl` may hold 0, so such an instruction writes none for sure and
/// the flags before it stay live across it; an immediate count iced
/// already reads by its masked value.
///
/// # Arguments
///
/// * `instr` - The instruction.
pub(in crate::analysis::decompile) fn flags_always_written(instr: &Instruction) -> u32 {
    let count = instr.op_count().saturating_sub(1);
    let by_cl = matches!(
        instr.mnemonic(),
        Mnemonic::Shl
            | Mnemonic::Sal
            | Mnemonic::Shr
            | Mnemonic::Sar
            | Mnemonic::Rol
            | Mnemonic::Ror
            | Mnemonic::Rcl
            | Mnemonic::Rcr
            | Mnemonic::Shld
            | Mnemonic::Shrd
    ) && instr.op_kind(count) == OpKind::Register
        && instr.op_register(count) == Register::CL;
    if by_cl { 0 } else { instr.rflags_modified() }
}
