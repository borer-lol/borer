//! The C type and the range of the text an expression prints as.
//!
//! The types follow [`Expr::render_in`] step by step: each operand is typed
//! with the bits the printer has it read, and [`widen_to`] tells both which
//! operand the text casts.

use super::super::conversions::{
    ALL_BITS, COUNT_BITS, INT, Typed, UINT, agreeing, bit_length, computed_in, fits, result,
};
use super::super::ctext::{Base, Bin, CTy, literal_type};
use super::super::globals;
use super::super::helper::Yields;
use super::super::line::is_ident;
use super::cleared::clears_as_int;
use super::*;

/// C's signed 64-bit type, which the text casts a signed operand to.
const INT64: CTy = CTy::int(64, true);

impl Names<'_> {
    /// Returns the machine word in bits.
    pub(super) fn word_bits(&self) -> u8 {
        if self.word == 4 { 32 } else { 64 }
    }

    /// Tells whether the text says at which type it reads a global: it
    /// declares the name, or casts the read.
    ///
    /// It declares no name that is no identifier (`ns::flag`) and no
    /// import's.
    ///
    /// # Arguments
    ///
    /// * `addr` - The global's address.
    /// * `ty` - The access type.
    fn types_global(&self, addr: u64, ty: Ty) -> bool {
        let (name, prec) = self.global(addr, ty);
        prec < ATOM
            || globals::table_at(self.program, addr, ty).is_some()
            || is_ident(&name) && self.import_at(addr).is_none_or(|import| import != name)
    }
}

impl Expr {
    /// Tells whether C computes the value in `unsigned int`, and so wraps it
    /// at 32 bits as a 32-bit write of the machine does, where only 32 bits
    /// of it are read ([`Expr::render_at`] renders it there).
    ///
    /// One in `int` sign-extends below zero where the machine
    /// zero-extends, and a 64-bit one keeps the bits the machine clears.
    ///
    /// # Arguments
    ///
    /// * `n` - Name resolution.
    pub(in crate::analysis::decompile) fn computes_uint32(&self, n: &Names<'_>) -> bool {
        typed(self, false, Some(n)).ty == UINT
    }

    /// Tells whether the value is a 32-bit mask of one C computes in
    /// `unsigned int` whatever type the text gives its names, so the text
    /// drops the mask.
    fn loses_mask(&self) -> bool {
        matches!(self, Expr::Bin(Op::And, l, r)
            if matches!(**r, Expr::Const(0xffff_ffff)) && typed(l, false, None).ty == UINT)
    }

    /// Tells whether the text of the value has more than `limit` nodes, a mask
    /// it drops left out.
    ///
    /// A value of over three times as many is taken to, so the masks of a large
    /// one are never typed.
    ///
    /// # Arguments
    ///
    /// * `limit` - The nodes.
    pub(in crate::analysis::decompile) fn shows_more_than(&self, limit: usize) -> bool {
        let size = self.size();
        size > limit && (size > limit.saturating_mul(3) || self.shown_size() > limit)
    }

    /// Returns the node count of the text, a mask it drops
    /// ([`Expr::loses_mask`]) left out.
    ///
    /// One in an argument or a condition still counts. Each mask types what is
    /// under it, so [`Expr::shows_more_than`] bounds the size first.
    fn shown_size(&self) -> usize {
        match self {
            Expr::Bin(_, l, _) if self.loses_mask() => l.shown_size(),
            Expr::Bin(_, l, r) => 1 + l.shown_size() + r.shown_size(),
            Expr::Ternary(c, a, b) => 1 + c.size() + a.shown_size() + b.shown_size(),
            Expr::Un(_, e)
            | Expr::Deref(e, _)
            | Expr::Sext(e, _)
            | Expr::Cast(e, ..)
            | Expr::Bitcast(e, _) => 1 + e.shown_size(),
            Expr::Const(_)
            | Expr::Var(_)
            | Expr::Str(_)
            | Expr::Sp(_)
            | Expr::FConst(..)
            | Expr::Call(..)
            | Expr::Helper(..)
            | Expr::Cond(_) => self.size(),
        }
    }

    /// Tells whether C computes the value in 64 bits without a sign, and so
    /// keeps the bits a 32-bit write of the machine clears.
    ///
    /// # Arguments
    ///
    /// * `n` - Name resolution.
    pub(in crate::analysis::decompile) fn computes_uint64(&self, n: &Names<'_>) -> bool {
        typed(self, true, Some(n)).ty == CTy::int(64, false)
    }
}

/// Returns the type and the range of the text [`Expr::render_in`] prints.
///
/// A name is a machine word, whatever the text declares it later: who
/// narrows a declaration repairs the lines that name it. So is a global the
/// text does not declare ([`Names::types_global`]). A load, a slot and any
/// other global have their width, a helper what [`Helper::yields`] says.
///
/// # Arguments
///
/// * `e` - The expression.
/// * `wide` - The bits above the low 32 of the value are read.
/// * `n` - Name resolution, or `None` before there is any: the text is of a
///   64-bit machine and declares every global.
pub(in crate::analysis::decompile) fn typed(e: &Expr, wide: bool, n: Option<&Names<'_>>) -> Typed {
    let word = n.map_or(64, Names::word_bits);
    match e {
        Expr::Const(v) => literal(*v, word),
        Expr::Var(Key::Global(addr, ty))
            if ty.bits() == word || n.is_none_or(|n| n.types_global(*addr, *ty)) =>
        {
            stored(*ty)
        }
        Expr::Var(_) | Expr::Str(_) | Expr::Sp(_) | Expr::Call(..) => unsigned(word),
        Expr::FConst(_, ty) | Expr::Deref(_, ty) | Expr::Bitcast(_, ty) => stored(*ty),
        Expr::Cond(_) => Typed::ranged(INT, 1, false),
        Expr::Cast(x, ty, CastKind::Int(IntCast::Zext | IntCast::Trunc)) => {
            typed(x, ty.bits() > 32, n).convert(stored(*ty).ty)
        }
        Expr::Cast(_, ty, CastKind::Int(IntCast::FromFloat(_))) => {
            Typed::whole(CTy::int(ty.bits(), true))
        }
        Expr::Cast(_, ty, CastKind::Float(_)) => stored(*ty),
        Expr::Sext(_, bits) => {
            let ty = signed_load(e).map_or(INT64, |(_, ty)| CTy::int(ty.bits(), true));
            Typed::ranged(ty, (*bits).clamp(1, 64) - 1, true)
        }
        Expr::Ternary(_, a, b) => {
            let (a, b) = (typed(a, wide, n), typed(b, wide, n));
            let a = widen_to(Op::Or, a, b, wide, word).map_or(a, |ty| a.convert(stored(ty).ty));
            result(Bin::Or, a, b, word)
        }
        Expr::Un(op, x) => {
            let x_typed = typed(x, true, n);
            let x_typed = negated_as(*op, x_typed, wide, word)
                .map_or(x_typed, |ty| x_typed.convert(stored(ty).ty));
            match (op.helper(), op) {
                (None, _) => Typed::ranged(
                    x_typed.ty.promote(word),
                    x_typed.bits + u8::from(*op == UnOp::Neg),
                    true,
                ),
                (Some(_), UnOp::Popcnt | UnOp::Tzcnt | UnOp::Lzcnt | UnOp::Bsf | UnOp::Bsr(_)) => {
                    Typed::ranged(unsigned_cast(x, x_typed), COUNT_BITS, false)
                }
                (Some(_), _) => Typed::whole(unsigned_cast(x, x_typed)),
            }
        }
        Expr::Helper(h, args) => {
            let first = || args.first().map(|a| typed(a, true, n).ty);
            Typed::whole(h.yields().ty(word, first))
        }
        Expr::Bin(op, l, r) => {
            let Some(bin) = spelled(*op) else {
                return match op.helper().map(Helper::yields) {
                    Some(Yields::Unsigned(bits)) => unsigned(bits),
                    Some(Yields::Word { .. } | Yields::Arg) => unsigned(word),
                    None if op.is_float() => stored(Ty::F64),
                    None if let (Op::Sar, Expr::Sext(_, bits)) = (op, &**l) => {
                        let extended = Typed::ranged(INT64, (*bits).clamp(1, 64) - 1, true);
                        result(Bin::Shr, extended, typed(r, true, n), word)
                    }
                    None if *op == Op::SDiv => signed_quotient(Bin::Div, l, r, word),
                    None if *op == Op::SRem => signed_quotient(Bin::Rem, l, r, word),
                    None => Typed::whole(INT64),
                };
            };
            let (left, right) = operands(*op, l, r, wide, false, n);
            let left = match widen_to(*op, left, right, wide, word) {
                Some(ty) => left.convert(stored(ty).ty),
                None => left,
            };
            result(bin, left, right, word)
        }
    }
}

/// Returns the operand of a helper C picks by its argument's type, cast to the
/// operation's width where that type is narrower.
///
/// `tzcnt` of a zero `uint8_t` is 8, where the machine that extended the byte
/// counts 32.
///
/// # Arguments
///
/// * `e` - The operand.
/// * `bits` - The operation's width.
pub(in crate::analysis::decompile) fn extended(e: Expr, bits: u8) -> Expr {
    let ty = typed(&e, true, None).ty;
    let narrow = ty.bits(bits).is_some_and(|width| width < bits);
    if narrow && !e.is_float() && !matches!(e, Expr::Const(_)) {
        IntCast::Zext.cast(e, Ty::from_bits(bits))
    } else {
        e
    }
}

/// Returns any unsigned integer of a width.
///
/// # Arguments
///
/// * `bits` - The width.
fn unsigned(bits: u8) -> Typed {
    Typed::whole(CTy::int(bits, false))
}

/// Returns any value of an access type.
///
/// # Arguments
///
/// * `ty` - The access type.
fn stored(ty: Ty) -> Typed {
    match ty {
        Ty::U8 | Ty::U16 | Ty::U32 | Ty::U64 => unsigned(ty.bits()),
        Ty::F32 | Ty::F64 => Typed::whole(CTy::of(Base::Float(ty.bits()))),
        Ty::U128 => Typed::whole(CTy::of(Base::Wide)),
    }
}

/// Returns the type of a helper's operand, which prints unsigned where its
/// own text is a cast to a signed type ([`signed_cast`]).
///
/// # Arguments
///
/// * `e` - The operand.
/// * `was` - The type and range of its text.
fn unsigned_cast(e: &Expr, was: Typed) -> CTy {
    signed_cast(e).map_or(was.ty, |ty| stored(ty).ty)
}

/// Returns the type and the range of a signed quotient or remainder.
///
/// The text prints a sign extension as the signed type it extends and a
/// constant as a decimal, so `(int32_t)a / (int32_t)b` is an `int`. It casts
/// any other operand to `int64_t`.
///
/// # Arguments
///
/// * `op` - The C operator.
/// * `l` - The left operand.
/// * `r` - The right operand.
/// * `word` - The machine word in bits.
fn signed_quotient(op: Bin, l: &Expr, r: &Expr, word: u8) -> Typed {
    let side = |e: &Expr| match e {
        Expr::Sext(_, bits @ (8 | 16 | 32)) => Typed::whole(CTy::int(*bits, true)),
        Expr::Const(v) if v.cast_signed() < 0 => below_zero(v.wrapping_neg()),
        Expr::Const(v) => Typed::literal(*v, literal_type(*v, false, "")),
        _ => Typed::whole(INT64),
    };
    result(op, side(l), side(r), word)
}

/// Returns a negated decimal literal.
///
/// # Arguments
///
/// * `magnitude` - The literal under the `-`.
fn below_zero(magnitude: u64) -> Typed {
    let ty = literal_type(magnitude, false, "");
    Typed::ranged(ty, bit_length(magnitude), true)
}

/// Returns a constant as [`render_number`] spells it outside a bitwise
/// operation.
///
/// # Arguments
///
/// * `v` - The constant.
/// * `word` - The machine word in bits.
fn literal(v: u64, word: u8) -> Typed {
    match negative_magnitude(v, i64::from(word / 8)) {
        Some(m) => below_zero(m),
        None => Typed::literal(v, literal_type(v, true, "")),
    }
}

/// Returns the address and the type of the load a sign extension prints as:
/// a load of the signed type, with no cast to 64 bits.
///
/// # Arguments
///
/// * `e` - The sign extension.
///
/// # Returns
///
/// The load's address and access type, or `None` where a cast is printed.
pub(super) fn signed_load(e: &Expr) -> Option<(&Expr, Ty)> {
    let Expr::Sext(x, bits) = e else {
        return None;
    };
    match x.as_ref() {
        Expr::Deref(a, ty @ (Ty::U8 | Ty::U16 | Ty::U32))
            if ty.bits() == *bits && !matches!(**a, Expr::Sp(_)) =>
        {
            Some((a, *ty))
        }
        _ => None,
    }
}

/// Tells whether an operand is a sign extension the text casts to 64 bits,
/// because the operation reads it above the low 32.
///
/// # Arguments
///
/// * `op` - The operator.
/// * `e` - The operand.
/// * `wide` - The bits above the low 32 of the result are read.
fn extends(op: Op, e: &Expr, wide: bool) -> bool {
    wide && matches!(op, Op::Add | Op::Sub | Op::Mul | Op::Shl)
        && matches!(e, Expr::Sext(_, bits) if *bits < 64)
}

/// Tells whether an operation reads its operands above their low 32 bits.
///
/// # Arguments
///
/// * `op` - The operator.
/// * `r` - The right operand.
/// * `wide` - The bits above the low 32 of the result are read.
pub(super) fn reads_upper(op: Op, r: &Expr, wide: bool) -> bool {
    match (op, r) {
        (Op::And, Expr::Const(mask)) if *mask <= 0xffff_ffff => false,
        (Op::Add | Op::Sub | Op::Mul | Op::Shl | Op::And | Op::Or | Op::Xor, _) => wide,
        _ => true,
    }
}

/// Returns the C operator the text spells an operation by, `None` for one
/// it calls a helper for, computes in floats, or casts to `int64_t`.
///
/// # Arguments
///
/// * `op` - The operation.
fn spelled(op: Op) -> Option<Bin> {
    match op {
        Op::Add => Some(Bin::Add),
        Op::Sub => Some(Bin::Sub),
        Op::Mul => Some(Bin::Mul),
        Op::Div => Some(Bin::Div),
        Op::Rem => Some(Bin::Rem),
        Op::And => Some(Bin::And),
        Op::Or => Some(Bin::Or),
        Op::Xor => Some(Bin::Xor),
        Op::Shl => Some(Bin::Shl),
        Op::Shr(_) => Some(Bin::Shr),
        Op::Sar | Op::SDiv | Op::SRem => None,
        Op::FAdd | Op::FSub | Op::FMul | Op::FDiv | Op::FMin | Op::FMax => None,
        Op::Rol(_)
        | Op::Ror(_)
        | Op::MulHi(_)
        | Op::SMulHi(_)
        | Op::SMulO(_)
        | Op::UAddO(_)
        | Op::USubO(_) => None,
    }
}

/// Returns both operands as the text of `l op r` spells them, before
/// [`widen_to`] casts the left one.
///
/// A bitwise operation spells a constant in hex, a logical shift its left
/// one, and `/` and `%` their right one in decimal. A sum prints a small
/// negative one as `- m` everywhere. The left operand has the type
/// [`unsigned_type`] gives it.
///
/// # Arguments
///
/// * `op` - The operator.
/// * `l` - The left operand.
/// * `r` - The right operand.
/// * `wide` - The bits above the low 32 of the result are read.
/// * `hex` - The text spells constants in hex, as inside a bitwise operation.
/// * `n` - Name resolution, as for [`typed()`].
fn operands(
    op: Op,
    l: &Expr,
    r: &Expr,
    wide: bool,
    hex: bool,
    n: Option<&Names<'_>>,
) -> (Typed, Typed) {
    let (left, right) = sides(op, l, r, wide, hex, n);
    match unsigned_type(op, l, left, right, n.map_or(64, Names::word_bits)) {
        Some(ty) => (left.convert(stored(ty).ty), right),
        None => (left, right),
    }
}

/// Returns both operands as [`operands`] does, the left one before any cast.
///
/// # Arguments
///
/// * `op` - The operator.
/// * `l` - The left operand.
/// * `r` - The right operand.
/// * `wide` - The bits above the low 32 of the result are read.
/// * `hex` - The text spells constants in hex.
/// * `n` - Name resolution, as for [`typed()`].
fn sides(
    op: Op,
    l: &Expr,
    r: &Expr,
    wide: bool,
    hex: bool,
    n: Option<&Names<'_>>,
) -> (Typed, Typed) {
    let inner = reads_upper(op, r, wide);
    let hex = hex || op.hex_operands() || matches!(op, Op::Shr(_));
    let operand = |e: &Expr| match e {
        Expr::Const(v) if hex => {
            let cut = |n: &Names<'_>| operand_mask(*v, [l, r], n);
            let v = n.filter(|_| op.hex_operands()).map_or(*v, cut);
            Typed::literal(v, literal_type(v, true, ""))
        }
        Expr::Sext(_, bits) if extends(op, e, wide) => {
            Typed::ranged(INT64, (*bits).max(1) - 1, true)
        }
        _ => typed(e, inner, n),
    };
    let word = n.map_or(8, |n| n.word);
    let right = match (op, r) {
        (Op::Add, Expr::Const(v)) if let Some(m) = negative_magnitude(*v, word) => below_zero(m),
        (Op::And, Expr::Const(v)) if clears_as_int(*v, word) => {
            Typed::ranged(INT, bit_length(!*v), true)
        }
        (Op::Div | Op::Rem, Expr::Const(v)) => Typed::literal(*v, literal_type(*v, false, "")),
        _ => operand(r),
    };
    (operand(l), right)
}

/// Returns the unsigned type the text casts the left operand of a logical
/// shift, quotient or remainder to where C would compute a signed one.
///
/// C's `>>`, `/` and `%` are the signed ones on an operand that may be below
/// zero. A float truncated to a narrower integer goes to that width's
/// unsigned type, unless a divisor below zero has to convert to the word.
///
/// # Arguments
///
/// * `op` - The operator.
/// * `l` - The left operand.
/// * `left` - Its type and range, as [`sides`] gives them.
/// * `right` - The right operand's.
/// * `word` - The machine word in bits.
fn unsigned_type(op: Op, l: &Expr, left: Typed, right: Typed, word: u8) -> Option<Ty> {
    let divides = matches!(op, Op::Div | Op::Rem);
    let by_signed = divides && right.negative;
    if !by_signed && !(left.negative && (divides || matches!(op, Op::Shr(_)))) {
        return None;
    }
    let own = signed_cast(l).filter(|_| !by_signed);
    Some(own.unwrap_or(Ty::from_bits(word)))
}

/// Returns the type the left operand of `l op r` is cast to where C
/// computes it narrower than the machine ([`agreeing`]).
///
/// That is `uint64_t` where fewer bits are right than are read: all 64, or
/// the low 32 of a shift whose count may pass the narrower type. Where 32
/// are read, as always on a 32-bit machine, it is `unsigned int` for a
/// computation in `int` whose result may not fit it: C leaves signed
/// overflow undefined.
///
/// # Arguments
///
/// * `op` - The operator, [`Op::Or`] for the arms of a `?:`.
/// * `l` - The left operand, as [`operands`] types it.
/// * `r` - The right operand.
/// * `wide` - Whether the upper 32 bits are read.
/// * `word` - The machine word in bits.
fn widen_to(op: Op, l: Typed, r: Typed, wide: bool, word: u8) -> Option<Ty> {
    let bin = spelled(op)?;
    let read = if wide { ALL_BITS } else { 32 };
    if word == 64 && agreeing(bin, CTy::int(word, false), l, r, word) < read {
        return Some(Ty::U64);
    }
    let overflows = computed_in(bin, l, r, word) == INT && !fits(bin, INT, l, r);
    ((!wide || word == 32) && overflows).then_some(Ty::U32)
}

/// Tells whether an operand that is a whole unsigned word by its kind alone
/// has C compute `l op r` in that word, so that no cast is due.
///
/// A shift computes in its left operand's type. A quotient or a remainder
/// may still have to convert a divisor below zero.
///
/// # Arguments
///
/// * `op` - The operator, one [`spelled`] names.
/// * `l` - The left operand.
/// * `r` - The right operand.
fn meets_in_word(op: Op, l: &Expr, r: &Expr) -> bool {
    let whole = |e: &Expr| match e {
        Expr::Var(key) => !matches!(key, Key::Global(..)),
        _ => matches!(e, Expr::Call(..) | Expr::Str(_) | Expr::Sp(_)),
    };
    !matches!(op, Op::Div | Op::Rem)
        && (whole(l) || !matches!(op, Op::Shl | Op::Shr(_)) && whole(r))
}

/// Returns the type the text of `l op r` casts its left operand to: the one
/// [`widen_to`] or else the one [`unsigned_type`] gives.
///
/// # Arguments
///
/// * `op` - The operator.
/// * `l` - The left operand.
/// * `r` - The right operand.
/// * `wide` - The bits above the low 32 of the result are read.
/// * `hex` - The text spells constants in hex, as inside a bitwise operation.
/// * `n` - Name resolution.
fn left_cast(op: Op, l: &Expr, r: &Expr, wide: bool, hex: bool, n: &Names<'_>) -> Option<Ty> {
    spelled(op)?;
    if meets_in_word(op, l, r) {
        return None;
    }
    let (left, right) = sides(op, l, r, wide, hex, Some(n));
    let word = n.word_bits();
    let unsigned = unsigned_type(op, l, left, right, word);
    let left = unsigned.map_or(left, |ty| left.convert(stored(ty).ty));
    widen_to(op, left, right, wide, word).or(unsigned)
}

/// Where the text of an expression stands.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Place {
    /// Anywhere but in the sum of an address.
    Value,
    /// It is the address a load or store goes through, or a term of its sum
    /// with no 64-bit term on its left.
    Address,
    /// It is a term of such a sum after a 64-bit one, which C adds it to first:
    /// `p + q` in `a1 + p + q`.
    Joined,
}

/// How the text of `l op r` spells its operands.
#[derive(Debug, Clone, Copy)]
pub(super) struct Terms {
    /// The type the left one is cast to ([`left_cast`]).
    pub(super) cast: Option<Ty>,
    /// Whether a sign extension is cast to 64 bits ([`extends`]).
    extended: bool,
    /// Where the left one stands.
    pub(super) left: Place,
    /// Where the right one stands.
    pub(super) right: Place,
}

impl Terms {
    /// Returns the type the left operand is cast to before the text joins it to
    /// the right one, `None` for an operation that spells its own cast.
    ///
    /// # Arguments
    ///
    /// * `op` - The operator.
    pub(super) fn widened(self, op: Op) -> Option<Ty> {
        (self.cast).filter(|_| !matches!(op, Op::Shr(_) | Op::Div | Op::Rem))
    }

    /// Tells whether the text casts an operand to 64 bits as a sign extension
    /// ([`extends`]).
    ///
    /// # Arguments
    ///
    /// * `op` - The operator.
    /// * `e` - The operand.
    /// * `wide` - The bits above the low 32 of the result are read.
    pub(super) fn extends(self, op: Op, e: &Expr, wide: bool) -> bool {
        self.extended && extends(op, e, wide)
    }
}

/// Returns how the text of `l op r` spells its operands.
///
/// C adds the terms of a sum from the left, so in an address one 64-bit term
/// has it add every later one in 64 bits, with no cast. The terms before it are
/// added in their own type, and cast as those of a value are. On a 32-bit
/// machine a sum in an address takes no cast.
///
/// # Arguments
///
/// * `op` - The operator.
/// * `l` - The left operand.
/// * `r` - The right operand.
/// * `wide` - The bits above the low 32 of the result are read.
/// * `hex` - The text spells constants in hex, as inside a bitwise operation.
/// * `place` - Where the text of the operation stands.
/// * `n` - Name resolution.
pub(super) fn terms(
    op: Op,
    l: &Expr,
    r: &Expr,
    wide: bool,
    hex: bool,
    place: Place,
    n: &Names<'_>,
) -> Terms {
    if place == Place::Value || !matches!(op, Op::Add | Op::Sub) {
        return Terms {
            cast: left_cast(op, l, r, wide, hex, n),
            extended: true,
            left: Place::Value,
            right: Place::Value,
        };
    }
    let after = |word: bool| {
        if word && op == Op::Add {
            Place::Joined
        } else {
            Place::Address
        }
    };
    let uncast = |word: bool| Terms {
        cast: None,
        extended: false,
        left: place,
        right: after(word),
    };
    if place == Place::Joined || n.word_bits() == 32 {
        return uncast(true);
    }
    let first = if op == Op::Add { first_term(r) } else { r };
    let word = is_word(l, n);
    if word || is_word(first, n) {
        return uncast(word);
    }
    let extended = extends(op, l, wide);
    let regrouped = !std::ptr::eq(first, r) && is_word(r, n);
    let cast = if regrouped {
        (!extended).then_some(Ty::U64)
    } else {
        left_cast(op, l, r, wide, hex, n)
    };
    Terms {
        cast,
        extended: true,
        left: place,
        right: after(extended || cast.is_some()),
    }
}

/// Returns the term a sum's text starts with, the expression itself where it is
/// no sum: one on the right of a `+` prints without parentheses.
///
/// # Arguments
///
/// * `e` - The expression.
fn first_term(mut e: &Expr) -> &Expr {
    while let Expr::Bin(Op::Add | Op::Sub, l, _) = e {
        e = l;
    }
    e
}

/// Tells whether the text of a term of an address has a 64-bit type: an integer
/// of that width, or a pointer, as a string literal and the name of an address
/// are.
///
/// `&g64_4040` is one however small the address, while a Windows constant's name
/// (`STATUS_ACCESS_VIOLATION`) is the number it stands for. An address in the
/// top 2 GB prints as a number subtracted, whatever its name
/// ([`negative_magnitude`]).
///
/// # Arguments
///
/// * `e` - The term.
/// * `n` - Name resolution.
fn is_word(e: &Expr, n: &Names<'_>) -> bool {
    if let Expr::Const(v) = e
        && let Some(name) = n.const_name(*v, !n.empty_literal(*v))
        && crate::winconst::name(*v) != Some(name.as_str())
        && negative_magnitude(*v, n.word).is_none()
    {
        return true;
    }
    let ty = typed(e, true, Some(n)).ty;
    ty.is_ptr() || matches!(ty.base, Base::Int(64, _))
}

/// Returns the type one arm of a `?:` is cast to where C would give the
/// other's upper half away ([`widen_to`]).
///
/// # Arguments
///
/// * `a` - The value when true.
/// * `b` - The value when false.
/// * `wide` - The bits above the low 32 of the value are read.
/// * `n` - Name resolution.
pub(super) fn arm_cast(a: &Expr, b: &Expr, wide: bool, n: &Names<'_>) -> Option<Ty> {
    if meets_in_word(Op::Or, a, b) {
        return None;
    }
    let (a, b) = (typed(a, wide, Some(n)), typed(b, wide, Some(n)));
    widen_to(Op::Or, a, b, wide, n.word_bits())
}

/// Returns the type the operand of a `-` is cast to where its negation in
/// `int` may overflow: that of `INT_MIN` does.
///
/// An `unsigned int` operand is widened by the lifter.
///
/// # Arguments
///
/// * `op` - The operator.
/// * `x` - The operand.
/// * `wide` - The bits above the low 32 of the result are read.
/// * `word` - The machine word in bits.
fn negated_as(op: UnOp, x: Typed, wide: bool, word: u8) -> Option<Ty> {
    (op == UnOp::Neg && wide && x.negative && x.ty.promote(word) == INT)
        .then(|| widen_to(Op::Sub, Typed::literal(0, INT), x, wide, word))
        .flatten()
}

/// Returns the type the text of `-x` or `~x` casts its operand to
/// ([`negated_as`]).
///
/// # Arguments
///
/// * `op` - The operator.
/// * `x` - The operand.
/// * `wide` - The bits above the low 32 of the result are read.
/// * `n` - Name resolution.
pub(super) fn operand_cast(op: UnOp, x: &Expr, wide: bool, n: &Names<'_>) -> Option<Ty> {
    if op != UnOp::Neg || !wide {
        return None;
    }
    negated_as(op, typed(x, true, Some(n)), wide, n.word_bits())
}

/// Returns which sides of a compare of two words the text casts to the
/// unsigned word for C to compare them as the machine does ([`agreeing`]).
///
/// C does not where a side holds more than the word, where an `unsigned int`
/// takes an `int` below zero into 32 of 64 bits, or where both sides are an
/// `int` and a constant is below zero.
///
/// # Arguments
///
/// * `rel` - The relation.
/// * `l` - The left value.
/// * `r` - The right value.
/// * `cuts` - The sides the text casts in any case.
/// * `word` - The machine word in bits.
///
/// # Returns
///
/// `cuts` and the fewest sides beside them, the left one before the right.
pub(super) fn word_casts(
    rel: Bin,
    l: Typed,
    r: Typed,
    cuts: (bool, bool),
    word: u8,
) -> (bool, bool) {
    let unsigned = CTy::int(word, false);
    let side = |value: Typed, cut: bool| if cut { value.convert(unsigned) } else { value };
    [(false, false), (true, false), (false, true)]
        .map(|(left, right)| (left || cuts.0, right || cuts.1))
        .into_iter()
        .find(|&(left, right)| {
            agreeing(rel, unsigned, side(l, left), side(r, right), word) == ALL_BITS
        })
        .unwrap_or((true, true))
}

/// Tells whether a value compared with zero is cast to the width its flags
/// were set at: C may find bits above it that the machine does not read.
///
/// # Arguments
///
/// * `e` - The value.
/// * `bits` - The width.
/// * `n` - Name resolution.
pub(super) fn zero_cut(e: &Expr, bits: u8, n: &Names<'_>) -> bool {
    if bits >= ALL_BITS {
        return false;
    }
    let (value, word) = (typed(e, false, Some(n)), n.word_bits());
    if bits < word {
        return value.past(bits);
    }
    let zero = Typed::literal(0, INT);
    word_casts(Bin::Eq, value, zero, (false, false), word).0
}
