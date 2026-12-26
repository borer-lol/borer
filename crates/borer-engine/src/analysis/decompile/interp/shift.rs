//! Shifts as C defines them, and how a run ends at what C leaves undefined.

use super::*;

impl Running<'_, '_> {
    /// Shifts one value by another in the left operand's promoted type.
    ///
    /// C defines a count from 0 to one below that type's width. The machine
    /// takes a few low bits of any count, and so does [`fold`], which stands
    /// for the machine in the lifted IR: a count past the width is caught
    /// here before it gets there.
    ///
    /// # Arguments
    ///
    /// * `op` - [`Bin::Shl`] or [`Bin::Shr`].
    /// * `x` - The value shifted.
    /// * `y` - The count.
    ///
    /// # Errors
    ///
    /// [`End::Refused`] in either mode for a count C does not define, since
    /// the text is wrong however it is read, and unchecked for a float.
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
            return Err(End::Refused(Undefined::Shift { by, bits }));
        }
        let lop = match (op, ty.signed()) {
            (Bin::Shl, _) => Op::Shl,
            (_, true) => Op::Sar,
            (_, false) => Op::Shr,
        };
        match fold(lop, Expr::Const(a.bits), Expr::Const(count), bits) {
            Expr::Const(c) => Ok(self.int(c, ty)),
            _ => unchecked("a shift the lifter does not fold"),
        }
    }
}
