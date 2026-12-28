//! What C's conversions do to a value.
//!
//! They decide the type an operation computes in, the range its result may
//! take there, and on how many of its low bits the result is the one the
//! same operation gives in another type.
//!
//! The type rules themselves are [`CTy::promote`] and [`CTy::common`],
//! which the checker reads a text by too.

use super::ctext::{Ast, Base, Bin, CTy, Un};
use super::expr::mask_bits;

/// The bits of C's `int`.
pub(super) const INT_BITS: u8 = 32;
/// C's `int`.
pub(super) const INT: CTy = CTy::int(INT_BITS, true);
/// C's `unsigned int`.
pub(super) const UINT: CTy = CTy::int(32, false);
/// The bits two results agree on when every bit is the same.
pub(super) const ALL_BITS: u8 = 64;
/// The most bits a count or a position of the bits of a 64-bit value takes.
pub(super) const COUNT_BITS: u8 = 7;

/// A value of the text: the type C gives it, and the range it may take.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct Typed {
    /// Its type, before any promotion.
    pub(super) ty: CTy,
    /// It may be below zero, though not below `-2^bits`.
    pub(super) negative: bool,
    /// It is below `2^bits`.
    pub(super) bits: u8,
    /// The value itself, for a literal that is not negated.
    pub(super) constant: Option<u64>,
}

impl Typed {
    /// Returns any value of a type.
    ///
    /// # Arguments
    ///
    /// * `ty` - The type; one that is no integer has 64 unknown bits, and a
    ///   float those of its encoding.
    pub(super) fn whole(ty: CTy) -> Self {
        let (bits, negative) = match (ty.is_ptr(), ty.base) {
            (false, Base::Int(bits, signed)) => (bits - u8::from(signed), signed),
            (false, Base::Float(bits)) => (bits, false),
            (true, _) | (false, Base::Void | Base::Opaque | Base::Wide) => (64, false),
        };
        Self {
            ty,
            negative,
            bits,
            constant: None,
        }
    }

    /// Returns a value of a type in a range, or any value of the type when
    /// the range does not fit it: the result wrapped.
    ///
    /// # Arguments
    ///
    /// * `ty` - The type.
    /// * `bits` - The value is below `2^bits`.
    /// * `negative` - It may be below zero.
    pub(super) fn ranged(ty: CTy, bits: u8, negative: bool) -> Self {
        let whole = Self::whole(ty);
        let fits = matches!(ty.base, Base::Int(..))
            && !ty.is_ptr()
            && bits <= whole.bits
            && (whole.negative || !negative);
        if fits {
            Self {
                negative,
                bits,
                ..whole
            }
        } else {
            whole
        }
    }

    /// Returns a literal.
    ///
    /// # Arguments
    ///
    /// * `value` - Its value.
    /// * `ty` - The type C gives it.
    pub(super) fn literal(value: u64, ty: CTy) -> Self {
        Self {
            constant: Some(value),
            ..Self::ranged(ty, bit_length(value), false)
        }
    }

    /// Returns the value converted to a type.
    ///
    /// # Arguments
    ///
    /// * `ty` - The type.
    pub(super) fn convert(self, ty: CTy) -> Self {
        Self::ranged(ty, self.bits, self.negative)
    }

    /// Tells whether the value may have bits set above a width, as every
    /// negative one does.
    ///
    /// # Arguments
    ///
    /// * `bits` - The width.
    pub(super) fn past(self, bits: u8) -> bool {
        self.negative || self.bits > bits
    }

    /// Returns the largest value a shift count may have.
    fn count(self) -> u64 {
        match self.constant {
            _ if self.negative => u64::MAX,
            Some(value) => value,
            None => mask_bits(self.bits),
        }
    }
}

/// Returns how many bits a value takes, 0 for zero.
///
/// # Arguments
///
/// * `value` - The value.
pub(super) fn bit_length(value: u64) -> u8 {
    u8::try_from(value.bit_width()).unwrap_or(ALL_BITS)
}

/// Returns the type C computes `l op r` in: a shift in its promoted left
/// operand's, any other operation, a compare included, in the common one.
///
/// # Arguments
///
/// * `op` - The operator.
/// * `l` - The left operand.
/// * `r` - The right operand.
/// * `word` - The machine word in bits.
pub(super) fn computed_in(op: Bin, l: Typed, r: Typed, word: u8) -> CTy {
    match op {
        Bin::Shl | Bin::Shr => l.ty.promote(word),
        Bin::Mul
        | Bin::Div
        | Bin::Rem
        | Bin::Add
        | Bin::Sub
        | Bin::Lt
        | Bin::Le
        | Bin::Gt
        | Bin::Ge
        | Bin::Eq
        | Bin::Ne
        | Bin::And
        | Bin::Xor
        | Bin::Or => l.ty.common(r.ty, word),
    }
}

/// Returns the range of `l op r` before any type cuts it, as
/// [`Typed::bits`] and [`Typed::negative`] state one.
///
/// A product by a literal `2^k` is the shift by `k`, one bit shorter than a
/// product by the other values of its length.
///
/// A remainder by a value below zero is bounded by the left operand alone:
/// an unsigned type reads such a divisor as a large one.
///
/// # Arguments
///
/// * `op` - The operator.
/// * `l` - The left operand.
/// * `r` - The right operand.
pub(super) fn exact(op: Bin, l: Typed, r: Typed) -> (u8, bool) {
    let longer = l.bits.max(r.bits);
    let either = l.negative || r.negative;
    let both = l.negative && r.negative;
    match op {
        Bin::Add => (longer + 1, either),
        Bin::Sub => (longer + 1, true),
        Bin::Mul => {
            let power = |side: Typed| side.constant.is_some_and(u64::is_power_of_two);
            let spare = u8::from(power(l) || power(r));
            (l.bits + r.bits + u8::from(both) - spare, either)
        }
        Bin::And => match (l.negative, r.negative) {
            (false, false) => (l.bits.min(r.bits), false),
            (false, true) => (l.bits, false),
            (true, false) => (r.bits, false),
            (true, true) => (longer, true),
        },
        Bin::Or | Bin::Xor => (longer, either),
        Bin::Shl => {
            let count = u8::try_from(r.count()).unwrap_or(u8::MAX);
            (l.bits.saturating_add(count), l.negative)
        }
        Bin::Shr => {
            let count = r.constant.unwrap_or(0);
            let count = u8::try_from(count).unwrap_or(u8::MAX);
            (l.bits.saturating_sub(count), l.negative)
        }
        Bin::Div => {
            let shorter = r.constant.map_or(0, |by| bit_length(by).saturating_sub(1));
            (
                l.bits.saturating_sub(shorter) + u8::from(r.negative),
                either,
            )
        }
        Bin::Rem if r.negative && !l.negative => (l.bits, false),
        Bin::Rem => (l.bits.min(r.bits), l.negative),
        Bin::Lt | Bin::Le | Bin::Gt | Bin::Ge | Bin::Eq | Bin::Ne => (1, false),
    }
}

/// Returns the type and the range of `l op r`. The arms of a `?:` meet as
/// the operands of `|` do.
///
/// # Arguments
///
/// * `op` - The operator.
/// * `l` - The left operand.
/// * `r` - The right operand.
/// * `word` - The machine word in bits.
pub(super) fn result(op: Bin, l: Typed, r: Typed, word: u8) -> Typed {
    let ty = if op.compares() {
        INT
    } else {
        computed_in(op, l, r, word)
    };
    let (bits, negative) = exact(op, l, r);
    Typed::ranged(ty, bits, negative)
}

/// Tells whether a type holds every value of a range, a 64-bit one any: the
/// machine's own arithmetic wraps there.
///
/// # Arguments
///
/// * `ty` - The type.
/// * `range` - The range, as [`exact`] returns one.
fn holds(ty: CTy, (bits, negative): (u8, bool)) -> bool {
    match ty.base {
        Base::Int(64, _) => true,
        Base::Int(width, true) => bits < width,
        Base::Int(width, false) => bits <= width && !negative,
        Base::Float(_) | Base::Void | Base::Opaque | Base::Wide => false,
    }
}

/// Tells whether the exact result of `l op r` fits a type ([`holds`]).
///
/// # Arguments
///
/// * `op` - The operator.
/// * `ty` - The type.
/// * `l` - The left operand.
/// * `r` - The right operand.
pub(super) fn fits(op: Bin, ty: CTy, l: Typed, r: Typed) -> bool {
    holds(ty, exact(op, l, r))
}

/// Tells whether `l op r` may leave the range of a signed type, which C
/// leaves undefined.
///
/// # Arguments
///
/// * `op` - The operator.
/// * `ty` - The type it is computed in.
/// * `l` - The left operand.
/// * `r` - The right operand.
pub(super) fn overflows(op: Bin, ty: CTy, l: Typed, r: Typed) -> bool {
    let (bits, _) = exact(op, l, r);
    !ty.is_ptr() && matches!(ty.base, Base::Int(width, true) if bits >= width)
}

/// Returns the type of a sum or a difference with a pointer in it: the
/// pointer's, or the signed word between two.
///
/// # Arguments
///
/// * `op` - The operator.
/// * `l` - The left operand's type, if known.
/// * `r` - The right operand's.
/// * `word` - The machine word in bits.
///
/// # Returns
///
/// The type, or `None` for any other operation.
pub(super) fn moved(op: Bin, l: Option<CTy>, r: Option<CTy>, word: u8) -> Option<CTy> {
    let pointer = |ty: Option<CTy>| ty.filter(|ty| ty.is_ptr());
    match (op, pointer(l), pointer(r)) {
        (Bin::Sub, Some(_), Some(_)) => Some(CTy::int(word, true)),
        (Bin::Add | Bin::Sub, Some(ty), None) | (Bin::Add, None, Some(ty)) => Some(ty),
        _ => None,
    }
}

/// Returns on how many low bits `l op r` is what it is in the type `was`.
///
/// That is [`ALL_BITS`] when both are the same value, and 0 when nothing is
/// known of the result. An operation that reads its operands whole (`>>`, a
/// compare, `/`, `%`) agrees with one in a narrower type only where that
/// type held them. Two values in the signed range of both types are equal in
/// one exactly where they are in the other.
///
/// Results wrap: that signed overflow is undefined in C is the caller's to
/// care for. An operation on floats is not judged.
///
/// # Arguments
///
/// * `op` - The operator.
/// * `was` - The other type.
/// * `l` - The left operand.
/// * `r` - The right operand.
/// * `word` - The machine word in bits.
pub(super) fn agreeing(op: Bin, was: CTy, l: Typed, r: Typed, word: u8) -> u8 {
    let now = computed_in(op, l, r, word);
    let (Base::Int(from, was_signed), Base::Int(to, signed)) = (was.base, now.base) else {
        return ALL_BITS;
    };
    if now == was {
        return ALL_BITS;
    }
    let both_fit = |op: Bin| fits(op, now, l, r) && fits(op, was, l, r);
    let shifted_out = to < from && r.count() >= u64::from(to);
    let negative = l.negative || r.negative;
    let ordered = !negative || (was_signed && signed);
    let held = |side: Typed| from >= to || holds(was, (side.bits, side.negative));
    let narrower = from.min(to);
    let both_signed = l.bits < narrower && r.bits < narrower;
    let agrees = match op {
        Bin::Shl | Bin::Shr if shifted_out => false,
        Bin::Add | Bin::Sub | Bin::Mul | Bin::And | Bin::Or | Bin::Xor | Bin::Shl => {
            return if both_fit(op) { ALL_BITS } else { narrower };
        }
        Bin::Shr => held(l) && (!l.negative || was_signed == signed),
        Bin::Eq | Bin::Ne => both_signed || held(l) && held(r) && (!negative || now != UINT),
        Bin::Lt | Bin::Le | Bin::Gt | Bin::Ge => held(l) && held(r) && ordered,
        Bin::Div | Bin::Rem => held(l) && held(r) && ordered && both_fit(Bin::Div),
    };
    if agrees { ALL_BITS } else { 0 }
}

/// Returns the type C gives an expression, read off the text without running
/// it.
///
/// Beside a pointer an operand of no known type counts as an integer. A
/// call gives the unsigned word, whatever its callee.
///
/// # Arguments
///
/// * `e` - The expression.
/// * `word` - The machine word in bits.
/// * `declared` - Returns the type of a name, or of the field given beside
///   it that is read through the name.
///
/// # Returns
///
/// The type, or `None` when the text does not say: a name or a field
/// `declared` does not know, a dereference of no pointer.
pub(super) fn type_of(
    e: &Ast,
    word: u8,
    declared: &impl Fn(&str, Option<&str>) -> Option<CTy>,
) -> Option<CTy> {
    let of = |e: &Ast| type_of(e, word, declared);
    Some(match e {
        Ast::Int(_, ty) | Ast::Float(_, ty) | Ast::Cast(ty, _) | Ast::Un(Un::Bitcast(ty), _) => *ty,
        Ast::Str(_) => CTy::int(8, true).to(),
        Ast::Name(name) => declared(name, None)?,
        Ast::Arrow(_, field) if field == "vtable" => CTy::of(Base::Void).to().to(),
        Ast::Arrow(base, field) => match &**base {
            Ast::Name(base) => declared(base, Some(field))?,
            _ => return None,
        },
        Ast::Un(Un::Deref, x) | Ast::Index(x, _) => of(x)?.pointee()?,
        Ast::Un(Un::Addr, x) => of(x)?.to(),
        Ast::Un(Un::LogNot, _) | Ast::Logic(..) => INT,
        Ast::Un(Un::Neg | Un::Not | Un::Plus, x) => of(x)?.promote(word),
        Ast::Bin(op, ..) if op.compares() => INT,
        Ast::Bin(Bin::Shl | Bin::Shr, x, _) => of(x)?.promote(word),
        Ast::Bin(op, l, r) => {
            let (l, r) = (of(l), of(r));
            moved(*op, l, r, word).or_else(|| Some(l?.common(r?, word)))?
        }
        Ast::Pick(c, middle, other) => {
            let (l, r) = (of(middle.as_deref().unwrap_or(c))?, of(other)?);
            let pointer = [l, r].into_iter().find(|ty| ty.is_ptr());
            pointer.unwrap_or_else(|| l.common(r, word))
        }
        Ast::Call(..) => CTy::int(word, false),
        Ast::Assign(_, place, _) | Ast::Step(_, _, place) => of(place)?,
    })
}

#[cfg(test)]
mod tests {
    use super::super::ctext::{expression, tokens};
    use super::{Base, Bin, CTy, INT, Typed, UINT, agreeing, exact, result, type_of};

    /// The eight integer types, the signed one of each width first.
    const TYPES: [CTy; 8] = [
        CTy::int(8, true),
        CTy::int(8, false),
        CTy::int(16, true),
        CTy::int(16, false),
        INT,
        UINT,
        CTy::int(64, true),
        CTy::int(64, false),
    ];
    /// `int64_t`.
    const I64: CTy = CTy::int(64, true);
    /// `uint64_t`.
    const U64: CTy = CTy::int(64, false);

    /// Returns any value of an integer type.
    ///
    /// # Arguments
    ///
    /// * `bits` - The type's width.
    /// * `signed` - Whether it is signed.
    fn any(bits: u8, signed: bool) -> Typed {
        Typed::whole(CTy::int(bits, signed))
    }

    /// A product by a power of two takes as many bits as the shift, and one by
    /// another literal of its length one more.
    ///
    /// # Panics
    ///
    /// When a range is wrong.
    #[test]
    fn a_product_by_a_power_of_two_has_the_range_of_a_shift() {
        let value = Typed::ranged(UINT, 29, false);
        let signed = Typed::ranged(INT, 28, true);
        let by = |factor| Typed::literal(factor, INT);
        for (l, r, expected) in [
            (value, by(8), (32, false)),
            (by(8), value, (32, false)),
            (value, by(9), (33, false)),
            (value, by(7), (32, false)),
            (value, by(1), (29, false)),
            (value, by(0), (29, false)),
            (signed, by(8), (31, true)),
            (by(4), by(8), (6, false)),
        ] {
            assert_eq!(exact(Bin::Mul, l, r), expected, "{l:?} * {r:?}");
        }
    }

    /// Every pair of integer types meets in the type the C standard gives.
    ///
    /// # Panics
    ///
    /// When a type is wrong.
    #[test]
    fn integers_convert_to_the_common_type() {
        let narrow = [INT, INT, INT, INT, INT, UINT, I64, U64];
        let expected = [
            narrow,
            narrow,
            narrow,
            narrow,
            narrow,
            [UINT, UINT, UINT, UINT, UINT, UINT, I64, U64],
            [I64, I64, I64, I64, I64, I64, I64, U64],
            [U64; 8],
        ];
        for (a, row) in TYPES.into_iter().zip(expected) {
            for (b, ty) in TYPES.into_iter().zip(row) {
                assert_eq!(a.common(b, 64), ty, "{a:?} {b:?}");
            }
        }
        for (ty, promoted) in TYPES
            .into_iter()
            .zip([INT, INT, INT, INT, INT, UINT, I64, U64])
        {
            assert_eq!(ty.promote(64), promoted, "{ty:?}");
        }
    }

    /// A pointer meets another operand as the unsigned word, and a float
    /// takes any other operand to its own type.
    ///
    /// # Panics
    ///
    /// When a type is wrong.
    #[test]
    fn a_pointer_meets_as_the_word_and_a_float_wins() {
        let pointer = INT.to();
        let [single, double] = [32, 64].map(|bits| CTy::of(Base::Float(bits)));
        for (a, b, in_64, in_32) in [
            (pointer, INT, U64, UINT),
            (pointer, I64, U64, I64),
            (pointer, pointer, U64, UINT),
            (pointer, double, double, double),
            (single, U64, single, single),
            (single, double, double, double),
        ] {
            for (word, ty) in [(64, in_64), (32, in_32)] {
                assert_eq!(a.common(b, word), ty, "{a:?} {b:?} {word}");
                assert_eq!(b.common(a, word), ty, "{b:?} {a:?} {word}");
            }
        }
    }

    /// An operation agrees with itself in another type on the bits the C
    /// standard gives it, each case worked by hand.
    ///
    /// # Panics
    ///
    /// When a count is wrong.
    #[test]
    fn an_operation_in_another_type_agrees_on_its_low_bits() {
        let (byte, word, dword) = (any(8, false), any(16, false), any(32, false));
        let (int, qword) = (any(32, true), any(64, false));
        let four = Typed::literal(4, INT);
        let past = Typed::literal(32, INT);
        let short = Typed::ranged(U64, 32, false);
        let extended = Typed::ranged(I64, 7, true);
        for (op, was, l, r, bits) in [
            (Bin::Add, U64, qword, dword, 64),
            (Bin::Add, U64, word, word, 64),
            (Bin::Add, U64, dword, dword, 32),
            (Bin::Add, U64, int, int, 32),
            (Bin::Sub, U64, word, word, 64),
            (Bin::Sub, U64, dword, dword, 32),
            (Bin::Mul, U64, byte, byte, 64),
            (Bin::Mul, U64, word, word, 32),
            (Bin::Mul, U64, dword, dword, 32),
            (Bin::And, U64, dword, int, 64),
            (Bin::Or, U64, dword, int, 32),
            (Bin::Xor, U64, dword, dword, 64),
            (Bin::Shl, U64, byte, four, 64),
            (Bin::Shl, U64, dword, four, 32),
            (Bin::Shl, U64, dword, past, 0),
            (Bin::Shl, UINT, qword, four, 32),
            (Bin::Shr, U64, dword, four, 64),
            (Bin::Shr, U64, dword, past, 0),
            (Bin::Shr, U64, int, four, 0),
            (Bin::Shr, I64, int, four, 64),
            (Bin::Eq, U64, dword, dword, 64),
            (Bin::Eq, U64, int, int, 64),
            (Bin::Ne, U64, int, dword, 0),
            (Bin::Lt, I64, int, int, 64),
            (Bin::Le, U64, int, int, 0),
            (Bin::Gt, I64, dword, dword, 64),
            (Bin::Ge, I64, int, dword, 0),
            (Bin::Div, U64, dword, dword, 64),
            (Bin::Div, I64, int, int, 0),
            (Bin::Rem, I64, int, byte, 64),
            (Bin::Rem, U64, int, byte, 0),
            (Bin::Shr, UINT, qword, four, 0),
            (Bin::Shr, UINT, short, four, 64),
            (Bin::Eq, UINT, qword, dword, 0),
            (Bin::Ne, UINT, short, dword, 64),
            (Bin::Eq, UINT, extended, four, 64),
            (Bin::Eq, UINT, extended, dword, 0),
            (Bin::Lt, UINT, extended, four, 0),
            (Bin::Lt, INT, any(64, true), int, 0),
            (Bin::Ge, UINT, qword, dword, 0),
            (Bin::Div, UINT, qword, four, 0),
            (Bin::Rem, UINT, qword, four, 0),
            (Bin::Rem, UINT, short, four, 64),
        ] {
            assert_eq!(
                [64, 32].map(|word| agreeing(op, was, l, r, word)),
                [bits; 2],
                "{op:?} {was:?} {l:?} {r:?}"
            );
        }
    }

    /// A result keeps the exact range where its type holds it, and has the
    /// type's whole range where it wraps.
    ///
    /// # Panics
    ///
    /// When a type or a range is wrong.
    #[test]
    fn a_result_has_the_range_its_type_holds() {
        let (byte, dword, int) = (any(8, false), any(32, false), any(32, true));
        let four = Typed::literal(4, INT);
        for (op, l, r, ty, bits, negative) in [
            (Bin::Add, byte, byte, INT, 9, false),
            (Bin::Sub, byte, byte, INT, 9, true),
            (Bin::Sub, dword, byte, UINT, 32, false),
            (Bin::Mul, byte, byte, INT, 16, false),
            (Bin::Shl, byte, four, INT, 12, false),
            (Bin::Shr, dword, four, UINT, 28, false),
            (Bin::And, dword, byte, UINT, 8, false),
            (Bin::Rem, dword, byte, UINT, 8, false),
            (Bin::Rem, dword, int, UINT, 32, false),
            (Bin::Rem, int, byte, INT, 8, true),
            (Bin::Div, int, four, INT, 29, true),
            (Bin::Div, int, int, INT, 31, true),
            (Bin::Ne, dword, byte, INT, 1, false),
        ] {
            let got = result(op, l, r, 64);
            assert_eq!(
                (got.ty, got.bits, got.negative),
                (ty, bits, negative),
                "{op:?}"
            );
        }
        let difference = result(Bin::Sub, byte, byte, 64).convert(U64);
        assert_eq!((difference.bits, difference.negative), (64, false));
    }

    /// A parsed expression has the type C gives it, and none where a name or
    /// a field it needs is unknown.
    ///
    /// # Panics
    ///
    /// When a type is wrong.
    #[test]
    fn a_parsed_expression_has_its_c_type() {
        let bytes = CTy::int(8, false).to();
        let declared = |name: &str, field: Option<&str>| match (name, field) {
            ("p", None) => Some(bytes),
            ("d", None) => Some(CTy::of(Base::Float(64))),
            ("u", None) => Some(UINT),
            ("p", Some("field_0x8")) => Some(I64),
            _ => None,
        };
        for (text, ty) in [
            ("p[1]", Some(CTy::int(8, false))),
            ("-p[1]", Some(INT)),
            ("p + u", Some(bytes)),
            ("p + other", Some(bytes)),
            ("p - p", Some(I64)),
            ("u + 1", Some(UINT)),
            ("u * d", Some(CTy::of(Base::Float(64)))),
            ("p[0] << u", Some(INT)),
            ("u < d", Some(INT)),
            ("u ? p : 0", Some(bytes)),
            ("p->field_0x8", Some(I64)),
            ("f(u)", Some(U64)),
            ("p->field_0x10", None),
            ("other * u", None),
            ("*u", None),
        ] {
            let toks = tokens(text).unwrap();
            let e = expression(&toks, &|_| true, 64).unwrap();
            assert_eq!(type_of(&e, 64, &declared), ty, "{text}");
        }
    }
}
