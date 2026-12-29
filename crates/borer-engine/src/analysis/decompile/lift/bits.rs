//! The integer instructions past [`Exec::step`]'s own arms: the BMI1 and
//! BMI2 bit manipulations, `crc32`, and a low lane extract to memory.
//!
//! Each model is the instruction's exact value at its width; a form whose
//! value no expression here states (`bextr` with a control no constant
//! gives, an upper lane extract, an EVEX opmask or broadcast) stays
//! unmodeled. What C has no operator for (`pdep`, `pext`,
//! `crc32`) is a [`Helper`] call, whose value the helper defines. The
//! flags the manual leaves undefined after an instruction are never
//! claimed for a reader that needs them.

use super::shifts::at_width;
use super::step::widen64;
use super::*;
use crate::analysis::decompile::conversions::UINT;
use crate::analysis::decompile::expr::{CastKind, ternary};
use crate::analysis::decompile::expr_render::{extended, typed};

/// Returns the operand of a `~` or a `-` at the operation's width: a value
/// of at most 32 bits a 64-bit one reads is widened, and so is one C
/// computes in `unsigned int`.
///
/// The machine complements and negates the whole register, where C leaves
/// the upper half of an `unsigned int` clear. A 32-bit operation's operand
/// stays as it is, and so do a constant, which folds, and a truth value,
/// which C negates in `int`.
///
/// # Arguments
///
/// * `e` - The operand.
/// * `bits` - The operation's width.
pub(in crate::analysis::decompile) fn whole(e: Expr, bits: u8) -> Expr {
    let narrow = match &e {
        Expr::Const(_) | Expr::Cond(_) => false,
        Expr::Cast(_, ty, CastKind::Int(_)) => ty.bits() < 64,
        Expr::Bin(..)
        | Expr::Un(..)
        | Expr::Ternary(..)
        | Expr::Deref(..)
        | Expr::Call(..)
        | Expr::Helper(..)
        | Expr::Cast(..)
        | Expr::Bitcast(..)
        | Expr::Sext(..)
        | Expr::Var(_)
        | Expr::Sp(_)
        | Expr::Str(_)
        | Expr::FConst(..) => known_bits(&e) <= 0xffff_ffff || typed(&e, true, None).ty == UINT,
    };
    if bits == 64 && narrow && !e.is_float() {
        IntCast::Zext.cast(e, Ty::U64)
    } else {
        e
    }
}

/// Returns a bit count, scan or byte swap of an operand at the operation's
/// width ([`extended`]).
///
/// A set bit is counted or found at the same place in any width that holds the
/// value, so `popcnt`, `bsf` and `bsr` take one that is not below zero as it is.
///
/// # Arguments
///
/// * `op` - The operation.
/// * `e` - The operand.
/// * `bits` - The operation's width.
pub(super) fn counted(op: UnOp, e: Expr, bits: u8) -> Expr {
    let any_width = matches!(op, UnOp::Popcnt | UnOp::Bsf | UnOp::Bsr(_));
    let e = if any_width && !typed(&e, true, None).negative {
        e
    } else {
        extended(e, bits)
    };
    unary(op, e, bits)
}

/// Returns the right operand of `l op r`, widened ([`whole`]) where the
/// operation is `0 - r`, which folds to `-r`.
///
/// # Arguments
///
/// * `op` - The operator.
/// * `l` - The left operand.
/// * `r` - The right operand.
/// * `bits` - The operation's width.
pub(in crate::analysis::decompile) fn subtrahend(op: Op, l: &Expr, r: Expr, bits: u8) -> Expr {
    if op == Op::Sub && *l == Expr::Const(0) {
        whole(r, bits)
    } else {
        r
    }
}

impl Exec<'_, '_> {
    /// The width a variable's written-out value renders at: 32 for the
    /// 32-bit write being recorded ([`Exec::low32_write`]), whose upper half
    /// each reader cuts, and the variable's own width otherwise.
    ///
    /// # Arguments
    ///
    /// * `key` - The variable.
    /// * `bits` - Its width.
    pub(super) fn written_bits(&self, key: Key, bits: u8) -> u8 {
        if self.low32_write == Some(key) {
            32
        } else {
            bits
        }
    }

    /// Lifts an instruction [`Exec::step`] has no arm for: one this module
    /// models, else [`Exec::unmodeled`].
    ///
    /// # Arguments
    ///
    /// * `instr` - The instruction.
    pub(super) fn step_more(&mut self, instr: &Instruction) {
        let bits = op_bits(instr);
        let gpr = instr.op0_kind() == OpKind::Register && instr.op0_register().is_gpr();
        let modeled = match instr.mnemonic() {
            Mnemonic::Shlx | Mnemonic::Shrx | Mnemonic::Sarx | Mnemonic::Rorx
                if gpr && instr.op_count() == 3 =>
            {
                self.bmi_shift(instr, bits);
                true
            }
            Mnemonic::Andn | Mnemonic::Bzhi | Mnemonic::Bextr if gpr && instr.op_count() == 3 => {
                self.bmi_select(instr, bits)
            }
            Mnemonic::Blsr | Mnemonic::Blsi | Mnemonic::Blsmsk if gpr && instr.op_count() == 2 => {
                self.lowest_bit(instr, bits);
                true
            }
            Mnemonic::Mulx if gpr && instr.op_count() == 3 => {
                self.mulx(instr, bits);
                true
            }
            Mnemonic::Pdep | Mnemonic::Pext if gpr && instr.op_count() == 3 => {
                let h = if instr.mnemonic() == Mnemonic::Pdep {
                    Helper::Pdep(bits)
                } else {
                    Helper::Pext(bits)
                };
                let args = vec![self.val(instr, 1), self.val(instr, 2)];
                self.write_op0(instr, Expr::Helper(h, args));
                true
            }
            Mnemonic::Crc32 if gpr && instr.op_count() == 2 => {
                let bytes = match instr.op1_kind() {
                    OpKind::Register => instr.op1_register().size(),
                    _ => instr.memory_size().size(),
                };
                let width = u8::try_from(bytes * 8).unwrap_or(64);
                let args = vec![self.val(instr, 0), self.val(instr, 1)];
                self.write_op0(instr, Expr::Helper(Helper::Crc32c(width), args));
                true
            }
            Mnemonic::Vextracti128 | Mnemonic::Vextractf128
                if instr.op0_kind() == OpKind::Memory
                    && instr.op_count() == 3
                    && instr.immediate8() & 1 == 0 =>
            {
                let low = self.val(instr, 1);
                self.store(instr, low);
                true
            }
            _ => false,
        };
        if !modeled {
            self.unmodeled(instr);
        }
    }

    /// Lifts `shlx`, `shrx`, `sarx` and `rorx`: a shift by operand 2
    /// taken modulo the width, or a rotate right by it, flags untouched.
    ///
    /// # Arguments
    ///
    /// * `instr` - The instruction.
    /// * `bits` - The operand width, 32 or 64.
    fn bmi_shift(&mut self, instr: &Instruction, bits: u8) {
        let l = self.val(instr, 1);
        let count = fold(
            Op::And,
            self.val(instr, 2),
            Expr::Const(u64::from(bits) - 1),
            bits,
        );
        let (op, l) = match instr.mnemonic() {
            Mnemonic::Shrx => (Op::Shr(bits), l),
            Mnemonic::Sarx if bits < 64 => (Op::Sar, sign_extend(l, bits)),
            Mnemonic::Sarx => (Op::Sar, l),
            Mnemonic::Rorx => (Op::Ror(bits), l),
            _ => (Op::Shl, l),
        };
        let (l, count) = if bits == 64 && self.bitness() == 64 {
            (widen64(l), widen64(count))
        } else {
            (l, count)
        };
        self.write_op0(instr, at_width(op, l, count, bits));
    }

    /// Lifts `andn`, `bzhi` and `bextr`.
    ///
    /// SPEC: Intel SDM Vol. 2: `andn` is `~src1 & src2`; `bzhi` clears the
    /// bits of `src` from the index in the low byte of operand 2 up, and
    /// keeps `src` whole for an index at or past the width, CF saying so;
    /// `bextr` takes the field of `src` starting at the low byte of its
    /// control and as long as the next byte, zero past the operand's top.
    /// `andn` and `bextr` clear CF and OF, `bzhi` clears OF.
    ///
    /// # Arguments
    ///
    /// * `instr` - The instruction.
    /// * `bits` - The operand width, 32 or 64.
    ///
    /// # Returns
    ///
    /// Whether it was lifted: a `bextr` whose control is no constant is not.
    fn bmi_select(&mut self, instr: &Instruction, bits: u8) -> bool {
        let (a, b) = (self.bmi_val(instr, 1, bits), self.bmi_val(instr, 2, bits));
        let width = Expr::Const(u64::from(bits));
        let (v, carry, undefined) = match instr.mnemonic() {
            Mnemonic::Andn => (
                fold(Op::And, unary(UnOp::Not, whole(a, bits), bits), b, bits),
                Expr::Const(0),
                RflagsBits::PF | RflagsBits::AF,
            ),
            Mnemonic::Bzhi => {
                let n = fold(Op::And, b, Expr::Const(0xff), bits);
                let one = fold(Op::Shl, Expr::Const(1), n.clone(), bits);
                let low = fold(Op::Sub, one, Expr::Const(1), bits);
                let below = |cc| Cond {
                    cc: Cc(cc),
                    flags: Flags::Cmp(n.clone(), width.clone(), bits),
                };
                let kept = fold(Op::And, a.clone(), low, bits);
                (
                    ternary(below(ConditionCode::b), kept, a),
                    ternary(below(ConditionCode::ae), Expr::Const(1), Expr::Const(0)),
                    RflagsBits::PF | RflagsBits::AF,
                )
            }
            _ => {
                let Expr::Const(control) = b else {
                    return false;
                };
                let (start, len) = (control & 0xff, control >> 8 & 0xff);
                let field = if start >= u64::from(bits) {
                    Expr::Const(0)
                } else {
                    let shifted = shift_right(a, Expr::Const(start), bits);
                    let len = u8::try_from(len).unwrap_or(u8::MAX);
                    if len >= bits {
                        shifted
                    } else {
                        mask(shifted, mask_bits(len))
                    }
                };
                (
                    field,
                    Expr::Const(0),
                    RflagsBits::SF | RflagsBits::PF | RflagsBits::AF,
                )
            }
        };
        self.flags = self.bmi_flags(&v, carry, undefined, bits);
        self.write_op0(instr, v);
        true
    }

    /// Lifts `blsr` (`x & (x - 1)`), `blsi` (`x & -x`) and `blsmsk`
    /// (`x ^ (x - 1)`).
    ///
    /// SPEC: Intel SDM Vol. 2, BLSR/BLSI/BLSMSK: CF is set for a zero
    /// source by `blsr` and `blsmsk` and for a nonzero one by `blsi`, OF is
    /// cleared, and AF and PF are undefined; `blsmsk` clears ZF, which its
    /// never-zero result says too.
    ///
    /// # Arguments
    ///
    /// * `instr` - The instruction.
    /// * `bits` - The operand width, 32 or 64.
    fn lowest_bit(&mut self, instr: &Instruction, bits: u8) {
        let x = self.bmi_val(instr, 1, bits);
        let less = || fold(Op::Sub, x.clone(), Expr::Const(1), bits);
        let (v, carry_cc) = match instr.mnemonic() {
            Mnemonic::Blsr => (fold(Op::And, x.clone(), less(), bits), ConditionCode::e),
            Mnemonic::Blsi => (
                fold(
                    Op::And,
                    x.clone(),
                    unary(UnOp::Neg, whole(x.clone(), bits), bits),
                    bits,
                ),
                ConditionCode::ne,
            ),
            _ => (fold(Op::Xor, x.clone(), less(), bits), ConditionCode::e),
        };
        let zero = Cond {
            cc: Cc(carry_cc),
            flags: Flags::Test(x.clone(), x, bits),
        };
        let carry = ternary(zero, Expr::Const(1), Expr::Const(0));
        self.flags = self.bmi_flags(&v, carry, RflagsBits::PF | RflagsBits::AF, bits);
        self.write_op0(instr, v);
    }

    /// Returns operand `n` at the operation's width: in 64-bit code a
    /// 32-bit value a 64-bit operation reads is widened ([`widen64`]), so
    /// the `~` and `-` of C act on all 64 bits.
    ///
    /// # Arguments
    ///
    /// * `instr` - The instruction.
    /// * `n` - The operand index.
    /// * `bits` - The operand width, 32 or 64.
    fn bmi_val(&mut self, instr: &Instruction, n: u32, bits: u8) -> Expr {
        let v = self.val(instr, n);
        self.at_width(v, bits)
    }

    /// Returns `v` widened ([`widen64`]) when a 64-bit operation in 64-bit
    /// code reads it, else `v` itself.
    ///
    /// # Arguments
    ///
    /// * `v` - The value.
    /// * `bits` - The operand width, 32 or 64.
    fn at_width(&self, v: Expr, bits: u8) -> Expr {
        if bits == 64 && self.bitness() == 64 {
            widen64(v)
        } else {
            v
        }
    }

    /// Lifts `not`, which leaves the flags as they were. A locked one is an
    /// atomic exclusive or with every bit set.
    ///
    /// # Arguments
    ///
    /// * `instr` - The instruction.
    /// * `bits` - Operand width.
    pub(super) fn complement(&mut self, instr: &Instruction, bits: u8) {
        if self.is_atomic(instr) {
            self.locked_not(instr, bits);
            return;
        }
        let v = unary(UnOp::Not, whole(self.val(instr, 0), bits), bits);
        self.write_op0(instr, v);
    }

    /// Lifts `bts`, `btr` and `btc`: one bit set, cleared or flipped, the
    /// carry what it was before.
    ///
    /// # Arguments
    ///
    /// * `instr` - The instruction.
    /// * `bits` - Operand width, 16, 32 or 64.
    pub(super) fn bit_change(&mut self, instr: &Instruction, bits: u8) {
        let atomic = self.is_atomic(instr);
        if atomic && instr.op1_kind() == OpKind::Register {
            let index = self.canon(instr.op1_register());
            if self.env.vals.get(&index).is_some_and(Expr::mem_dependent) {
                self.park(index);
            }
        }
        let (addr, n) = match self.bit_string(instr, bits) {
            Some((addr, n)) => (Some(addr), n),
            None => {
                let last = Expr::Const(u64::from(bits - 1));
                (None, fold(Op::And, self.val(instr, 1), last, bits))
            }
        };
        let bit = fold(Op::Shl, Expr::Const(1), n.clone(), bits);
        let (op, name, operand) = match instr.mnemonic() {
            Mnemonic::Bts => (Op::Or, "or", bit),
            Mnemonic::Btr => (Op::And, "and", unary(UnOp::Not, bit, bits)),
            _ => (Op::Xor, "xor", bit),
        };
        if atomic {
            let addr = addr.unwrap_or_else(|| self.addr(instr, 0));
            let place = (addr, Self::mem_ty(instr));
            self.locked_bit(name, place, operand, n);
            return;
        }
        let v = match &addr {
            Some(addr) => self.read_at(addr.clone(), Self::mem_ty(instr)),
            None => self.val(instr, 0),
        };
        self.bit_flags(bit_at(v.clone(), n, bits));
        let result = fold(op, v, operand, bits);
        match addr {
            Some(addr) => self.store_at(addr, Self::mem_ty(instr), result),
            None => self.write_op0(instr, result),
        }
    }

    /// Sets the flags `bt`, `bts`, `btr` and `btc` leave: the carry is the
    /// bit from before.
    ///
    /// SPEC: Intel SDM Vol. 2, BT/BTC/BTR/BTS: the zero flag is unaffected, so
    /// where only that is read the flags from before stay. The overflow is
    /// undefined, so where it may be read the record answers the carry alone.
    ///
    /// # Arguments
    ///
    /// * `bit` - The bit, 0 or 1.
    pub(super) fn bit_flags(&mut self, bit: Expr) {
        let needed = self.flags_needed;
        if needed & !RflagsBits::ZF != 0 {
            self.flags = if needed & RflagsBits::OF == 0 {
                Flags::Carry(bit)
            } else {
                Flags::Truth(bit, Cc(ConditionCode::b))
            };
        }
    }

    /// Marks an EVEX instruction with an opmask, zeroing or an embedded
    /// broadcast unmodeled: no model here reads them.
    ///
    /// # Arguments
    ///
    /// * `instr` - The instruction.
    ///
    /// # Returns
    ///
    /// Whether it was one, so the caller lifts nothing more of it.
    pub(super) fn evex_masked(&mut self, instr: &Instruction) -> bool {
        let masked =
            instr.op_mask() != Register::None || instr.zeroing_masking() || instr.is_broadcast();
        if masked {
            self.unmodeled(instr);
        }
        masked
    }

    /// Lifts `mulx hi, lo, src`: the unsigned product of rdx (edx) and
    /// `src`, its high half to operand 0 and low half to operand 1, flags
    /// untouched. One register named twice gets the high half.
    ///
    /// # Arguments
    ///
    /// * `instr` - The instruction.
    /// * `bits` - The operand width, 32 or 64.
    fn mulx(&mut self, instr: &Instruction, bits: u8) {
        let a = self.reg_read(sized_register(self.rdx(), bits));
        let a = self.at_width(a, bits);
        let b = self.bmi_val(instr, 2, bits);
        let lo = fold(Op::Mul, a.clone(), b.clone(), bits);
        let hi = fold(Op::MulHi(bits), a, b, bits);
        self.reg_write_all(vec![(instr.op1_register(), lo), (instr.op0_register(), hi)]);
    }

    /// Lifts `adc` or `sbb` over flags that say the carry in.
    ///
    /// The flags left state the carry out, or the signed overflow where that
    /// alone is read: the two differ, and every other code stays undecided.
    ///
    /// # Arguments
    ///
    /// * `instr` - The instruction.
    /// * `mn` - `adc` or `sbb`.
    /// * `bits` - Operand width.
    pub(super) fn add_with_carry(&mut self, instr: &Instruction, mn: Mnemonic, bits: u8) {
        let carry = Cond {
            cc: Cc(ConditionCode::b),
            flags: self.flags.clone(),
        };
        let cf = match carry.eval() {
            Some(b) => Expr::Const(u64::from(b)),
            None => Expr::Cond(Box::new(carry)),
        };
        let (kind, op, ovf) = if mn == Mnemonic::Adc {
            (Sum::Add, Op::Add, Op::UAddO(bits))
        } else {
            (Sum::Sub, Op::Sub, Op::USubO(bits))
        };
        let l = self.val(instr, 0);
        let r = self.val(instr, 1);
        let sum = fold(op, l.clone(), r.clone(), bits);
        let v = fold(op, sum.clone(), cf.clone(), bits);
        let read = RflagsBits::CF | RflagsBits::ZF | RflagsBits::SF | RflagsBits::PF;
        let needed = self.flags_needed & (read | RflagsBits::OF);
        self.flags = if needed == RflagsBits::OF {
            let (l, r) = (self.at_width(l, bits), self.at_width(r, bits));
            let overflow = signed_overflow(kind, &l, &r, v.clone(), bits, bits);
            Flags::Truth(overflow, Cc(ConditionCode::o))
        } else {
            let first = fold(ovf, l, r, bits);
            let carry = fold(Op::Or, first, fold(ovf, sum, cf, bits), bits);
            Flags::Truth(carry, Cc(ConditionCode::b))
        };
        self.write_op0(instr, v);
    }

    /// Returns the flags a BMI1 instruction leaves for the readers after it.
    ///
    /// Each one sets ZF and SF from its result and clears OF, as
    /// [`Flags::Test`] of the result states, and sets CF its own way. Where
    /// no reader needs CF unless it is clear, nor a flag the instruction
    /// leaves undefined, that is the record; where CF alone is read, a
    /// [`Flags::Truth`] of the carry; else a truth of ZF alone, every other
    /// code undecided.
    ///
    /// # Arguments
    ///
    /// * `v` - The result.
    /// * `carry` - CF as a 0 or 1 value.
    /// * `undefined` - The flags the manual leaves undefined ([`RflagsBits`]).
    /// * `bits` - The operand width.
    fn bmi_flags(&self, v: &Expr, carry: Expr, undefined: u32, bits: u8) -> Flags {
        let needed = self.flags_needed;
        let carry_clear = carry == Expr::Const(0);
        if needed & undefined == 0 && (needed & RflagsBits::CF == 0 || carry_clear) {
            return Flags::Test(v.clone(), v.clone(), bits);
        }
        if needed & !RflagsBits::CF == 0 {
            return Flags::Truth(carry, Cc(ConditionCode::b));
        }
        let zero = Cond {
            cc: Cc(ConditionCode::e),
            flags: Flags::Test(v.clone(), v.clone(), bits),
        };
        Flags::Truth(
            ternary(zero, Expr::Const(1), Expr::Const(0)),
            Cc(ConditionCode::e),
        )
    }
}

/// Which of the two operations [`signed_overflow`] reads.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::analysis::decompile) enum Sum {
    /// `l + r`, with a carry in or without.
    Add,
    /// `l - r`, with a borrow in or without.
    Sub,
}

/// Returns the signed overflow of an addition or a subtraction, 0 or 1.
///
/// A subtraction overflows where the operands differ in sign and the result
/// differs from the first, an addition where the operands have one sign and
/// the result the other. A carry in moves the result by one and changes
/// neither rule.
///
/// # Arguments
///
/// * `sum` - Which of the two it is.
/// * `l` - The first operand.
/// * `r` - The second operand.
/// * `v` - The result.
/// * `width` - The width the operation has; only the low `width` bits of
///   each value count.
/// * `bits` - The width the text computes in, no less than `width`.
pub(in crate::analysis::decompile) fn signed_overflow(
    sum: Sum,
    l: &Expr,
    r: &Expr,
    v: Expr,
    width: u8,
    bits: u8,
) -> Expr {
    let differ = fold(Op::Xor, l.clone(), r.clone(), bits);
    let signs = match sum {
        Sum::Add => fold(Op::Xor, differ, Expr::Const(mask_bits(bits)), bits),
        Sum::Sub => differ,
    };
    let moved = fold(Op::Xor, l.clone(), v, bits);
    let top = Expr::Const(u64::from(width.saturating_sub(1)));
    bit_at(fold(Op::And, signs, moved, bits), top, bits)
}
