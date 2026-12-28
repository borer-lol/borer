//! Shifts as C defines them, and what a run notes of one C does not define.
//!
//! C leaves a signed left shift undefined too where the result does not fit
//! (`1 << 31`) or the value is negative (`-1 << 2`). The usual compilers wrap
//! both, so they wrap here and are not noted.

use super::*;

/// What a shift C does not define is called wherever one is told.
pub(crate) const UNDEFINED_SHIFT: &str = "an undefined shift";

/// A shift by a negative count, or by the width of its type or more.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct UndefinedShift {
    /// The count, as its own type reads it.
    pub(crate) by: i128,
    /// The width of the shifted value's promoted type, in bits.
    pub(crate) bits: u8,
    /// The 1-based line that shifts.
    pub(crate) line: usize,
}

impl std::fmt::Display for UndefinedShift {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let Self { by, bits, line } = self;
        write!(
            f,
            "{UNDEFINED_SHIFT} by {by} of a {bits} bit value at line {line}"
        )
    }
}

impl Running<'_, '_> {
    /// Shifts one value by another in the left operand's promoted type.
    ///
    /// C defines a count from 0 to one below that type's width. The first
    /// other one is noted, since the text is wrong however it is read, and the
    /// run goes on with the count's low bits, five for a 32 bit value and six
    /// for a 64 bit one, as compiled C does on x86 and arm64. So a later
    /// difference shows too.
    ///
    /// # Arguments
    ///
    /// * `op` - [`Bin::Shl`] or [`Bin::Shr`].
    /// * `x` - The value shifted.
    /// * `y` - The count.
    ///
    /// # Errors
    ///
    /// Unchecked for a float.
    pub(super) fn shift(&mut self, op: Bin, x: Val, y: Val) -> Eval<Val> {
        if x.ty.float().is_some() || y.ty.float().is_some() {
            return unchecked("a shift of a float");
        }
        let word = self.word();
        let ty = if x.ty.is_ptr() {
            CTy::int(word, false)
        } else {
            x.ty.promote(word)
        };
        let a = self.convert(x, ty)?;
        let count = self.convert(y, CTy::int(64, y.ty.signed()))?.bits;
        let bits = ty.bits(word).unwrap_or(64);
        if count >= u64::from(bits) {
            let by = if y.ty.signed() {
                i128::from(count.cast_signed())
            } else {
                i128::from(count)
            };
            let line = self.line;
            self.undefined
                .get_or_insert(UndefinedShift { by, bits, line });
        }
        let lop = match (op, ty.signed()) {
            (Bin::Shl, _) => Op::Shl,
            (_, true) => Op::Sar,
            (_, false) => Op::Shr(bits),
        };
        match fold(
            lop,
            Expr::Const(a.bits),
            Expr::Const(count & u64::from(bits - 1)),
            bits,
        ) {
            Expr::Const(c) => Ok(self.int(c, ty)),
            _ => unchecked("a shift the lifter does not fold"),
        }
    }
}
