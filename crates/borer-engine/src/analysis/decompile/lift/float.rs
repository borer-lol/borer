//! x87 and vector instructions: the floating-point stack, float writes and
//! masks.

use super::*;
use crate::analysis::decompile::expr::CastKind;
use crate::analysis::decompile::header::float_at;
use crate::analysis::decompile::params::Shape;
use crate::analysis::prototypes::Prototype;
use crate::isa::x86::EncodingKind;

/// Evaluates a four-lane mask as the four bits `movmskps` would gather.
/// Each lane must be known to be exactly zero or all ones. The latter is a
/// NaN in a floating comparison, even against itself.
///
/// # Arguments
///
/// * `e` - The vector feeding the gather.
/// * `depth` - Remaining levels of nested mask operations.
///
/// # Returns
///
/// The mask, or `None` for an unknown lane or an exhausted depth bound.
fn known_ps_mask(e: &Expr, depth: u8) -> Option<u64> {
    if e == &Expr::Const(0) {
        return Some(0);
    }
    let Expr::Call(name, args) = e else {
        return None;
    };
    let next = depth.checked_sub(1)?;
    match (name.as_str(), args.as_slice()) {
        ("pcmpeqb" | "pcmpeqw" | "pcmpeqd" | "pcmpeqq", [Expr::Const(0), Expr::Const(0)]) => {
            Some(15)
        }
        ("movss" | "movsd", [a, Expr::FConst(bits, _)]) => {
            let (low, width) = if name == "movsd" { (3, 64) } else { (1, 32) };
            let mask = known_ps_mask(a, next)? & !low;
            match *bits {
                0 => Some(mask),
                n if n == mask_bits(width) => Some(mask | low),
                _ => None,
            }
        }
        ("blendps", [a, b, Expr::Const(select)]) => {
            Some((known_ps_mask(a, next)? & !select) | (known_ps_mask(b, next)? & select))
        }
        ("cmpps", [a, b, Expr::Const(imm)]) => {
            let unordered = known_ps_mask(a, next)? | known_ps_mask(b, next)?;
            let pred = FPred::sse(crate::num::lo8(*imm) & 7)?;
            let equal = if pred.holds(0.0, 0.0) { 15 } else { 0 };
            Some(if pred.holds(f64::NAN, 0.0) {
                equal | unordered
            } else {
                equal & !unordered
            })
        }
        _ => None,
    }
}

/// Bytes of an x87 extended-precision value in memory (`tword`).
const EXTENDED_BYTES: u32 = 10;

/// The value a float `return` hands back from xmm0.
///
/// A scalar single that kept the bits above its lane leaves a merged
/// value, of which the caller reads only the low lane.
///
/// # Arguments
///
/// * `v` - The register's value at the `ret`.
pub(super) fn float_result(v: Expr) -> Expr {
    match merged_parts(&v) {
        Some((_, low)) => merged_low(low),
        None => v,
    }
}

/// The `float` in the low half of a `double`: what a reader of the low four
/// bytes takes, where C would convert the number.
///
/// # Arguments
///
/// * `v` - The `double`.
fn low_half(v: Expr) -> Expr {
    match v {
        Expr::Deref(at, Ty::F64) => Expr::deref(*at, Ty::F32),
        v => bitcast(mask(bitcast(v, Ty::U64), mask_bits(32)), Ty::F32),
    }
}

impl Expr {
    /// Reads an integer load as the float of its own width, for a vector register
    /// an argument is passed in: nothing certain says the parameter's width.
    ///
    /// Any other value is itself.
    pub(in crate::analysis::decompile) fn float_load(self) -> Expr {
        self.float_load_at(Ty::F32).float_load_at(Ty::F64)
    }

    /// Reads an integer load as the float a reader takes it for: the reader
    /// takes the bits, where C would convert the number.
    ///
    /// Any other value is itself, and so is a load of another width.
    ///
    /// # Arguments
    ///
    /// * `ty` - The type read; an integer one changes nothing.
    pub(in crate::analysis::decompile) fn float_load_at(self, ty: Ty) -> Expr {
        let same_width = self.load_ty().is_some_and(|from| from.bits() == ty.bits());
        if ty.is_float() && same_width {
            self.load_as(ty)
        } else {
            self
        }
    }

    /// Reads an integer load as the float a reader of the whole lane takes: of
    /// the lane's width the float load ([`Expr::float_load_at`]), and of fewer
    /// bits the float its zero extension encodes.
    ///
    /// # Arguments
    ///
    /// * `ty` - The type read; an integer one changes nothing.
    pub(in crate::analysis::decompile) fn float_lane_at(self, ty: Ty) -> Expr {
        let narrower = |from: Ty| !from.is_float() && from.bits() < ty.bits();
        if ty.is_float() && self.load_ty().is_some_and(narrower) {
            bitcast(self, ty)
        } else {
            self.float_load_at(ty)
        }
    }
}

impl Env {
    /// Notes the width and the type a slot is stored at.
    ///
    /// # Arguments
    ///
    /// * `o` - The slot's offset.
    /// * `ty` - The store's type.
    pub(super) fn note_store(&mut self, o: i64, ty: Ty) {
        self.slot_bits.insert(o, ty.bits());
        if ty.is_float() {
            self.float_stores.insert(o, Some(ty));
        } else {
            self.float_stores.remove(&o);
        }
    }

    /// Meets the types last stored to the slots both sides hold: a float stays
    /// where the other side stored the same one, and is unknown otherwise.
    ///
    /// # Arguments
    ///
    /// * `other` - The other side's [`Env::float_stores`].
    pub(super) fn meet_float_stores(&mut self, other: &BTreeMap<i64, Option<Ty>>) {
        for (o, ty) in &mut self.float_stores {
            if other.get(o) != Some(&*ty) {
                *ty = None;
            }
        }
        for o in other.keys() {
            self.float_stores.entry(*o).or_insert(None);
        }
        self.float_stores
            .retain(|o, _| self.slot_bits.contains_key(o));
    }

    /// The type last stored to a slot, where every path here agrees.
    ///
    /// # Arguments
    ///
    /// * `o` - The slot's offset.
    pub(super) fn stored_ty(&self, o: i64) -> Option<Ty> {
        let bits = *self.slot_bits.get(&o)?;
        let float = self.float_stores.get(&o).copied();
        float.unwrap_or(Some(Ty::from_bits(bits)))
    }
}

/// Tells whether a value is a packed operation the text spells as vector code
/// ([`crate::analysis::decompile::vector::packs`]), a lane read of one left
/// out.
///
/// # Arguments
///
/// * `v` - The value.
pub(super) fn spelled_vector(v: &Expr) -> bool {
    matches!(v, Expr::Call(name, _)
        if !name.starts_with("__lane_") && crate::analysis::decompile::vector::packs(name))
}

/// Whether `v` may still hold lanes above the low qword.
///
/// A 128-bit load, a vector register this function has not narrowed, or a
/// packed result, or a copy of one still has bits a scalar write must not
/// drop. A scalar load, a merged lane, or float arithmetic does not.
///
/// # Arguments
///
/// * `v` - The register's value.
fn keeps_vector(v: &Expr) -> bool {
    match v {
        Expr::Deref(_, ty) => *ty == Ty::U128,
        Expr::Var(Key::Reg(r)) => r.is_vector_register(),
        Expr::Var(Key::Param(_)) => true,
        Expr::Call(name, _) => {
            spelled_vector(v)
                || matches!(
                    name.strip_prefix('v').unwrap_or(name),
                    "movss"
                        | "movsd"
                        | "movups"
                        | "movaps"
                        | "movupd"
                        | "movapd"
                        | "movdqa"
                        | "movdqu"
                )
        }
        Expr::Const(_)
        | Expr::FConst(_, _)
        | Expr::Var(_)
        | Expr::Str(_)
        | Expr::Sp(_)
        | Expr::Bin(..)
        | Expr::Un(..)
        | Expr::Cond(_)
        | Expr::Ternary(..)
        | Expr::Sext(..)
        | Expr::Cast(..)
        | Expr::Bitcast(..)
        | Expr::Helper(..) => false,
    }
}

/// Tells whether a value is a vector of floats the text names by its
/// instruction, `sqrtps(v)`.
///
/// It is a 128-bit integer in C, where one the text spells as vector code
/// ([`crate::analysis::decompile::vector::packs`]) is not. A merge of a quadword
/// from memory (`movlps(v, m)`) is left out: it computes no floats.
///
/// # Arguments
///
/// * `v` - The value.
fn named_floats(v: &Expr) -> bool {
    let Expr::Call(name, _) = v else {
        return false;
    };
    let merges = matches!(
        name.strip_prefix('v').unwrap_or(name),
        "movlps" | "movlpd" | "movhps" | "movhpd"
    );
    (name.ends_with("ps") || name.ends_with("pd"))
        && !merges
        && !crate::analysis::decompile::vector::packs(name)
}

/// Returns the lane a scalar move put into a register, of a value that names
/// the move for the bits above it: `x` of `movsd(v, x)`, for a read no wider
/// than the lane.
///
/// A single read of a double lane is its low 32 bits ([`low_single`]).
///
/// # Arguments
///
/// * `v` - The register's value.
/// * `bits` - The width read.
pub(super) fn moved_lane(v: &Expr, bits: u8) -> Option<Expr> {
    let (lane, moved) = moved_into(v).filter(|(_, moved)| bits <= *moved)?;
    Some(if bits < moved {
        low_single(lane.clone())
    } else {
        lane.clone()
    })
}

/// Returns the lane a value names a scalar move of, and its width: `x` and 64
/// of `movsd(v, x)`.
///
/// # Arguments
///
/// * `v` - The register's value.
pub(super) fn moved_into(v: &Expr) -> Option<(&Expr, u8)> {
    let Expr::Call(name, args) = v else {
        return None;
    };
    let moved = match name.as_str() {
        "movss" | "vmovss" => 32,
        "movsd" | "vmovsd" => 64,
        _ => return None,
    };
    Some((args.last()?, moved))
}

/// Returns the value whose bits above a lane a scalar result keeps, without the
/// scalar moves into that lane it replaces: `v` of `movsd(v, x)`.
///
/// # Arguments
///
/// * `v` - The register's value before.
/// * `bits` - The lane's width, 32 or 64.
fn above_lane(v: &Expr, bits: u8) -> &Expr {
    match v {
        Expr::Call(name, args)
            if matches!(name.as_str(), "movss" | "vmovss")
                || bits == 64 && matches!(name.as_str(), "movsd" | "vmovsd") =>
        {
            args.first().map_or(v, |kept| above_lane(kept, bits))
        }
        _ => v,
    }
}

/// Returns the lowest lane of a whole vector register as the float a scalar
/// instruction reads there.
///
/// # Arguments
///
/// * `v` - The register's value.
/// * `bits` - The lane's width, 32 or 64.
pub(super) fn first_lane(v: Expr, bits: u8) -> Expr {
    let name = if bits <= 32 {
        "__lane_f32"
    } else {
        "__lane_f64"
    };
    Expr::Call(name.to_owned(), vec![v])
}

impl Exec<'_, '_> {
    /// Returns what a store of `ty` writes of a value: of a float stored over
    /// 128 bits its bits, which C would convert to an integer.
    ///
    /// A float whose width nothing says stays as it is.
    ///
    /// # Arguments
    ///
    /// * `ty` - The store type.
    /// * `v` - The stored value.
    pub(super) fn stored_whole(&self, ty: Ty, v: Expr) -> Expr {
        match self.float_width(&v).filter(|_| ty == Ty::U128) {
            Some(bits) => bitcast(v, Ty::from_bits(bits)),
            None => v,
        }
    }

    /// Returns the type noted for a register so far.
    ///
    /// # Arguments
    ///
    /// * `key` - The register.
    pub(super) fn reg_type(&self, key: Key) -> Option<Ty> {
        self.ctx.reg_ty.get(&key).copied()
    }

    /// Tells whether a value is a register the text declares as a whole
    /// vector.
    ///
    /// # Arguments
    ///
    /// * `v` - The value.
    pub(super) fn declared_whole(&self, v: &Expr) -> bool {
        matches!(v, Expr::Var(key) if self.reg_type(*key) == Some(Ty::U128))
    }

    /// Reads the lane a scalar instruction takes of a register the text
    /// declares as a whole vector, whose name alone is an integer in C.
    ///
    /// # Arguments
    ///
    /// * `v` - The operand's value.
    /// * `bits` - The lane's width, 32 or 64.
    pub(super) fn whole_lane(&self, v: Expr, bits: u8) -> Expr {
        if self.declared_whole(&v) {
            first_lane(v, bits)
        } else {
            v
        }
    }

    /// Returns the lane a `movss` or `movsd` stores of a register.
    ///
    /// Of a parameter the text declares `double` a `movss` stores the low half,
    /// where C would round the number to a `float`.
    ///
    /// # Arguments
    ///
    /// * `v` - The register's value.
    /// * `bits` - The width stored, 32 or 64.
    pub(super) fn stored_lane(&self, v: Expr, bits: u8) -> Expr {
        let double =
            matches!(v, Expr::Var(Key::Param(_))) && self.float_width(&v) == Some(Ty::F64.bits());
        if double && bits == Ty::F32.bits() {
            low_single(v)
        } else {
            self.whole_lane(v, bits)
        }
    }

    /// Reads a float written to a register the text declares as a whole
    /// vector as its bits, as a store of one does ([`Exec::stored_whole`]).
    ///
    /// # Arguments
    ///
    /// * `key` - The register written.
    /// * `v` - Its value.
    pub(super) fn whole_bits(&self, key: Key, v: Expr) -> Expr {
        if self.reg_type(key) != Some(Ty::U128) {
            return v;
        }
        self.stored_whole(Ty::U128, v)
    }

    /// Returns what reads a value back from the variable it was written to: the
    /// first lane of one that took a float as its bits ([`Exec::whole_bits`],
    /// [`Exec::stored_whole`]), whose name alone is an integer in C, else the
    /// variable.
    ///
    /// # Arguments
    ///
    /// * `key` - The variable.
    /// * `bits` - The width it is declared and written at.
    /// * `value` - The value.
    pub(super) fn written_lane(&self, key: Key, bits: u8, value: &Expr) -> Expr {
        let whole = match key {
            Key::Reg(_) => self.reg_type(key) == Some(Ty::U128),
            Key::Slot(_) => bits == Ty::U128.bits(),
            Key::Global(..)
            | Key::Tmp(_)
            | Key::Param(_)
            | Key::A64(_)
            | Key::A32(_)
            | Key::Rv(_) => false,
        };
        match self.float_width(value).filter(|_| whole) {
            Some(lane) => first_lane(Expr::Var(key), lane),
            None => Expr::Var(key),
        }
    }

    /// Records the scalar float type a vector register holds after `instr`.
    ///
    /// The first type seen becomes the register's declaration type.
    ///
    /// # Arguments
    ///
    /// * `instr` - An instruction whose operand 0 may be a vector register.
    /// * `ty` - [`Ty::F32`] or [`Ty::F64`], or [`Ty::U128`] where the register
    ///   is read whole ([`Exec::note_whole`]).
    pub(super) fn note_reg_ty(&mut self, instr: &Instruction, ty: Ty) {
        if instr.op0_kind() == OpKind::Register && instr.op0_register().is_vector_register() {
            let key = self.canon(instr.op0_register());
            self.ctx.reg_ty.entry(key).or_insert(ty);
        }
    }

    /// Records that a register is read whole after a scalar is written to its
    /// low lane, and the scalar's type ([`Ctx::moved_ty`]).
    ///
    /// # Arguments
    ///
    /// * `instr` - The scalar instruction, its operand 0 the register.
    /// * `ty` - [`Ty::F32`] or [`Ty::F64`].
    pub(super) fn note_whole(&mut self, instr: &Instruction, ty: Ty) {
        let key = self.canon(instr.op0_register());
        if self.reg_type(key).is_none() {
            self.ctx.moved_ty.insert(key, ty);
        }
        self.note_reg_ty(instr, Ty::U128);
    }

    /// Records the scalar float type a call's result gives its register.
    ///
    /// The text assigns the call to the register, so a type noted for a whole
    /// read gives way: C would convert the result to an integer.
    ///
    /// # Arguments
    ///
    /// * `key` - The result register.
    /// * `ty` - [`Ty::F32`] or [`Ty::F64`].
    pub(super) fn note_float_result(&mut self, key: Key, ty: Ty) {
        if self.reg_type(key).is_none_or(|noted| noted == Ty::U128) {
            self.ctx.reg_ty.insert(key, ty);
        }
    }

    /// Tells whether a vector register's value is a float, so that a move
    /// of it into a general register reads its bits.
    ///
    /// A value built by float operations is one. A bare register is one
    /// only when the function moved a scalar float into it: vector
    /// registers carry integer lanes as well.
    ///
    /// # Arguments
    ///
    /// * `r` - The vector register.
    /// * `v` - Its value.
    pub(super) fn holds_float(&self, r: Register, v: &Expr) -> bool {
        self.float_param(v)
            || v.is_float()
                && (!matches!(v, Expr::Var(_))
                    || self
                        .ctx
                        .reg_ty
                        .get(&self.canon(r))
                        .is_some_and(|ty| matches!(ty, Ty::F32 | Ty::F64)))
    }

    /// The value a plain move of `v` leaves in operand 0: `v`, but only
    /// its low qword for a `movq` between vector registers of an integer
    /// value that may be wider ([`keeps_vector`]), as the move clears the bits
    /// above it. A result only [`Exec::packed`] knows is cut where something
    /// may read those bits. A `movq` of a 128-bit load to a general register is
    /// the load of its low qword.
    ///
    /// # Arguments
    ///
    /// * `instr` - The move.
    /// * `v` - The value of its source.
    pub(super) fn vector_qword(&self, instr: &Instruction, v: Expr) -> Expr {
        let vector = |op: u32| {
            instr.op_kind(op) == OpKind::Register && instr.op_register(op).is_vector_register()
        };
        if !matches!(instr.mnemonic(), Mnemonic::Movq | Mnemonic::Vmovq) || !vector(1) {
            return v;
        }
        if !vector(0)
            && let Expr::Deref(at, Ty::U128) = v
        {
            return Expr::Deref(at, Ty::U64);
        }
        let wider =
            keeps_vector(&v) || self.packed(&v) && self.ctx.lanes.reads_upper(instr.op0_register());
        if vector(0) && wider && !self.holds_float(instr.op1_register(), &v) {
            IntCast::Trunc.cast(v, Ty::U64)
        } else {
            v
        }
    }

    /// Reads the low lane of each float parameter in a value a `movd`
    /// moves to a general register as its bits: `movss` merged it into
    /// the lane as `a1 & 0xffffffff`, so the value is not the bare
    /// parameter [`Exec::holds_float`] finds. A float use of it (`fabs`)
    /// keeps its value.
    ///
    /// # Arguments
    ///
    /// * `v` - The value moved.
    pub(super) fn param_bits(&self, v: Expr) -> Expr {
        (0..self.ctx.params.len())
            .filter_map(|i| u8::try_from(i).ok())
            .map(|i| Expr::Var(Key::Param(i)))
            .filter(|p| self.float_param(p))
            .fold(v, |v, p| {
                v.subst(&mask(p.clone(), 0xffff_ffff), &bitcast(p, Ty::U32))
            })
    }

    /// The low 32 bits a `movd` moves out of a vector register: to memory the
    /// `float` the text knows the value as ([`Exec::memory_ty`]), else the bits,
    /// those of a float parameter included ([`Exec::param_bits`]).
    ///
    /// # Arguments
    ///
    /// * `instr` - The move.
    /// * `v` - The value of its source.
    pub(super) fn moved_dword(&self, instr: &Instruction, v: Expr) -> Expr {
        if instr.op0_kind() == OpKind::Memory && self.text_ty(&v, 32) == Some(Ty::F32) {
            v
        } else {
            mask(self.param_bits(v), 0xffff_ffff)
        }
    }

    /// Tells whether a value is a parameter the convention passes in a
    /// vector register: a float.
    ///
    /// # Arguments
    ///
    /// * `v` - The value.
    pub(super) fn float_param(&self, v: &Expr) -> bool {
        let Expr::Var(Key::Param(i)) = v else {
            return false;
        };
        self.ctx.params.iter().any(|r| {
            r.is_vector_register()
                && self.ctx.conv.param_pos(*r, &self.ctx.params) == Some(usize::from(*i))
        })
    }

    /// Writes what a sign or magnitude mask from memory leaves in operand 0.
    ///
    /// A mask over a float the text declares is its negation or magnitude
    /// ([`masked_lanes`]). A register the text declares as an integer holds
    /// the bits, where C's `-` would negate the integer, so the mask is
    /// applied as the bit operation it is ([`lane_mask`]), over a float
    /// expression's bits at its own width, since `^` over a float would not
    /// be C.
    ///
    /// # Arguments
    ///
    /// * `instr` - The `xorps`, `xorpd`, `andps` or `andpd` with the mask.
    pub(super) fn mask_write(&mut self, instr: &Instruction) {
        let Some((abs, ty, broadcast)) = self.float_mask(instr) else {
            return;
        };
        let x = self.val(instr, 0);
        self.note_float_read(instr, 0, &x);
        let bits = lane_mask(abs, ty, broadcast)
            .filter(|_| self.ctx.bitness == 64 && !self.mask_negates(instr, ty));
        let operand = match &x {
            Expr::Var(k) if !matches!(k, Key::Global(..)) => Some(x.clone()),
            e if e.is_float() => float_lane(e).map(|w| bitcast(x.clone(), Ty::from_bits(w))),
            _ => Some(x.clone()),
        };
        let v = masked_lanes(abs, ty, broadcast, x);
        if let (Expr::Un(..), Some((op, mask)), Some(operand)) = (&v, bits, operand) {
            self.stamp_reg_ty(instr, Ty::U64);
            self.write_op0(
                instr,
                Expr::Bin(op, Box::new(operand), Box::new(Expr::Const(mask))),
            );
        } else if matches!(v, Expr::Un(..)) {
            self.float_write(instr, v, ty);
        } else {
            self.stamp_reg_ty(instr, Ty::U64);
            self.write_op0(instr, v);
        }
    }

    /// Tells whether a sign or magnitude mask is one the lifter applies
    /// ([`Exec::mask_write`]): one from memory, or one loaded into another
    /// register that negates or clears a float the text declares at the
    /// mask's own width, every lane the register is known to hold of one
    /// shape. A single under a double's mask is vector work; a double under
    /// a single's mask is the bits [`masked_lanes`] spells when the mask's
    /// later lanes are of one shape, and vector work when they mix. So is any
    /// mask over a register the text declares as a whole vector, whose upper
    /// lane it masks too.
    ///
    /// # Arguments
    ///
    /// * `instr` - A two-operand `xorps`, `xorpd`, `andps` or `andpd`.
    pub(super) fn mask_applies(&self, instr: &Instruction) -> bool {
        let key = self.canon(instr.op0_register());
        let held = self.env.get(key);
        if self.declared_whole(&held) {
            return false;
        }
        let lane = float_lane(&held);
        self.float_mask(instr).is_some_and(|(_, ty, broadcast)| {
            lane.is_none_or(|w| w == ty.bits() || (w > ty.bits() && broadcast.is_some()))
                && (instr.op1_kind() == OpKind::Memory
                    || ((ty == Ty::F64 || broadcast.is_some()) && self.mask_negates(instr, ty)))
        })
    }

    /// Tells whether a mask's destination holds a float the text declares
    /// at the mask's width, so the mask is that float's negation or
    /// magnitude, not bits.
    ///
    /// # Arguments
    ///
    /// * `instr` - The masking instruction.
    /// * `ty` - The float width the mask is for.
    fn mask_negates(&self, instr: &Instruction, ty: Ty) -> bool {
        let key = self.canon(instr.op0_register());
        let x = self.env.vals.get(&key).cloned().unwrap_or(Expr::Var(key));
        self.float_value(&x) && self.declared_ty(key) == ty
    }

    /// Tells whether a value is a float in the text: a float expression, a
    /// float parameter or a variable the text declares a float. An integer
    /// bit operation over one would not be C.
    ///
    /// # Arguments
    ///
    /// * `x` - The value.
    fn float_value(&self, x: &Expr) -> bool {
        match x {
            Expr::Var(k) => self.float_param(x) || self.declared_float(*k),
            e => e.is_float(),
        }
    }

    /// Writes what a move copies into operand 0, remembering the slot a
    /// vector register is copied from ([`Exec::copied`]).
    ///
    /// # Arguments
    ///
    /// * `instr` - The move.
    /// * `v` - The value it copies.
    pub(super) fn copy_write(&mut self, instr: &Instruction, v: Expr) {
        if instr.op0_kind() == OpKind::Register
            && instr.op0_register().is_vector_register()
            && instr.op1_kind() == OpKind::Memory
            && let Expr::Sp(k) = self.addr(instr, 1)
        {
            let key = self.canon(instr.op0_register());
            self.copied.insert(key, (k, v.clone()));
        }
        self.write_op0(instr, v);
    }

    /// Records that a float operation reads operand `k`, holding `v`.
    ///
    /// An operation, unlike a copy, shows that the bits are a float: a slot
    /// it reads, directly or through a register a move copied the slot into
    /// and that still holds the copy, holds one
    /// ([`crate::analysis::decompile::frame::Frame::note_float_use`]).
    ///
    /// # Arguments
    ///
    /// * `instr` - The operation.
    /// * `k` - The operand.
    /// * `v` - Its value.
    pub(super) fn note_float_read(&mut self, instr: &Instruction, k: u32, v: &Expr) {
        let slot = if instr.op_kind(k) == OpKind::Register {
            let key = self.canon(instr.op_register(k));
            self.copied
                .get(&key)
                .filter(|(_, c)| c == v)
                .map(|&(s, _)| s)
        } else if instr.op_kind(k) == OpKind::Memory
            && let Expr::Sp(s) = self.addr(instr, k)
        {
            Some(s)
        } else {
            None
        };
        if let Some(s) = slot {
            self.ctx.frame.note_float_use(s);
        }
    }

    /// Records that a float operation reads a value a move copied from a
    /// slot into any register that still holds it ([`Exec::copied`]): the
    /// slot holds a float.
    ///
    /// # Arguments
    ///
    /// * `v` - The value.
    fn note_copied(&mut self, v: &Expr) {
        let slots: Vec<i64> = self
            .copied
            .values()
            .filter(|(_, c)| c == v)
            .map(|&(s, _)| s)
            .collect();
        for s in slots {
            self.ctx.frame.note_float_use(s);
        }
    }

    /// Returns operand `k` of a scalar float operation, holding `v`, in
    /// the lane it reads ([`scalar_lane`]), an integer by its bits
    /// ([`Exec::float_read`]), and records the read
    /// ([`Exec::note_float_read`]).
    ///
    /// The lane of a vector a `movq` cut ([`Exec::vector_qword`]) is the
    /// vector's own. That of a 128-bit load is read out of it, an integer
    /// in C.
    ///
    /// # Arguments
    ///
    /// * `instr` - The operation.
    /// * `k` - The operand.
    /// * `v` - Its value.
    /// * `ty` - The lane, [`Ty::F32`] or [`Ty::F64`].
    pub(super) fn read_float_operand(
        &mut self,
        instr: &Instruction,
        k: u32,
        v: Expr,
        ty: Ty,
    ) -> Expr {
        self.note_float_read(instr, k, &v);
        let v = match v {
            Expr::Cast(whole, Ty::U64, CastKind::Int(IntCast::Trunc))
                if named_floats(&whole) || spelled_vector(&whole) =>
            {
                *whole
            }
            v => v,
        };
        let lane = if named_floats(&v) || matches!(v, Expr::Deref(_, Ty::U128)) {
            first_lane(v, ty.bits())
        } else {
            self.whole_lane(v, ty.bits())
        };
        self.float_read(scalar_lane(lane, ty), ty)
    }

    /// Returns operand `k` of a scalar float operation in the lane it
    /// reads ([`Exec::read_float_operand`]).
    ///
    /// # Arguments
    ///
    /// * `instr` - The operation.
    /// * `k` - The operand.
    /// * `ty` - The lane, [`Ty::F32`] or [`Ty::F64`].
    pub(super) fn operand_lane(&mut self, instr: &Instruction, k: u32, ty: Ty) -> Expr {
        let v = self.val(instr, k);
        self.read_float_operand(instr, k, v, ty)
    }

    /// The float a conversion reads from operand `k`, at width `from`.
    ///
    /// A conversion reads its source's bits as a float. A register the text
    /// declares as an integer (a sign mask's bits, [`Exec::stamp_reg_ty`],
    /// then the declaration the register keeps for every value it holds)
    /// would convert as that integer in C, so its bits are reinterpreted.
    /// A float operation whose operands carry no width of their own (a
    /// `mulsd` of two registers) is held at the width it read in a cast:
    /// a cast over a bare operation otherwise names the operation's own
    /// width, so `(float)(xmm0 * xmm1)` would read as the single product
    /// and not the conversion of the double one.
    ///
    /// # Arguments
    ///
    /// * `instr` - The conversion.
    /// * `k` - The operand it reads.
    /// * `from` - The float width it reads, [`Ty::F32`] or [`Ty::F64`].
    pub(super) fn float_source(&mut self, instr: &Instruction, k: u32, from: Ty) -> Expr {
        let lane = self.operand_lane(instr, k, from);
        if matches!(&lane, Expr::Bin(op, ..) if op.is_float()) && float_lane(&lane).is_none() {
            return FloatCast::Resize.cast(lane, from);
        }
        let Expr::Var(key) = lane else {
            return lane;
        };
        let integral = instr.op_kind(k) == OpKind::Register
            && instr.op_register(k).is_vector_register()
            && !self.float_param(&lane)
            && !self.declared_float(key);
        if integral { bitcast(lane, from) } else { lane }
    }

    /// Tells whether the text declares a variable as a float: the type it
    /// was first declared with, else the one it would be declared with now.
    ///
    /// A register keeps one declaration for every value it holds, so a value
    /// the text must spell as bits is one whose register is declared an
    /// integer.
    ///
    /// # Arguments
    ///
    /// * `key` - The variable.
    pub(super) fn declared_float(&self, key: Key) -> bool {
        matches!(self.declared_ty(key), Ty::F32 | Ty::F64)
    }

    /// The type the text declares a variable with: the first declaration,
    /// else the one it would be declared with now.
    ///
    /// # Arguments
    ///
    /// * `key` - The variable.
    fn declared_ty(&self, key: Key) -> Ty {
        self.ctx
            .declared
            .get(&key)
            .copied()
            .unwrap_or_else(|| self.ty_of(key))
    }

    /// Returns the width of the float a value is in C, a variable at the type
    /// the text declares it.
    ///
    /// A float operation is as wide as either operand says, since the
    /// instruction it comes from reads both at one width.
    ///
    /// # Arguments
    ///
    /// * `v` - The value.
    ///
    /// # Returns
    ///
    /// 32 or 64, or `None` for an integer and for a float no operand of which
    /// has a declared width.
    fn float_width(&self, v: &Expr) -> Option<u8> {
        match v {
            Expr::Var(Key::Param(i)) => self.ctx.float_params.get(i).map(|ty| ty.bits()),
            Expr::Var(key) if v.load_ty().is_none() => self
                .declared_float(*key)
                .then(|| self.declared_ty(*key).bits()),
            Expr::Bin(op, l, r) if op.is_float() => self.float_width(l).max(self.float_width(r)),
            Expr::Un(UnOp::Sqrt | UnOp::Fabs | UnOp::Neg, x) => self.float_width(x),
            Expr::Ternary(_, a, b) => self.float_width(a).max(self.float_width(b)),
            Expr::Helper(Helper::Fabs, args) => args.first().and_then(|x| self.float_width(x)),
            _ => float_lane(v),
        }
    }

    /// The bits a `movd` or `movq` moves of a float into a general register: of a
    /// computed `double` a `movd` takes the low half, which no `float` holds.
    /// Of a computed single a `movq` takes the 32 bits and the zeros above them
    /// ([`Exec::single_alone`]).
    ///
    /// # Arguments
    ///
    /// * `v` - The float.
    /// * `ty` - The type the register takes, [`Ty::U32`] or [`Ty::U64`].
    pub(super) fn float_as_bits(&self, v: Expr, ty: Ty) -> Expr {
        let computed = !matches!(v, Expr::Var(_)) && v.load_ty().is_none();
        if ty == Ty::U32 && computed && self.float_width(&v) == Some(64) {
            mask(bitcast(v, Ty::U64), 0xffff_ffff)
        } else if ty == Ty::U64 && computed && self.single_alone(&v) {
            self.stored_quadword(v, ty)
        } else {
            bitcast(v, ty)
        }
    }

    /// Tells whether a value is a single with zeros above it, as far as the value
    /// shows: a loaded one, or a scalar operation on one.
    ///
    /// The bits above a result are those of the register it replaces. That is the
    /// first operand of a sum or a product, and most often that of a square root.
    /// A square root taken from another register and a fused multiply-add may keep
    /// other bits, which the value does not show: its low half is right then, the
    /// zeros are a guess.
    ///
    /// # Arguments
    ///
    /// * `v` - The value.
    fn single_alone(&self, v: &Expr) -> bool {
        let mut first = v;
        loop {
            first = match first {
                Expr::Bin(op, l, _) if op.is_float() => l,
                Expr::Un(UnOp::Sqrt, x) => x,
                _ => break,
            };
        }
        lane_zeros_above(first) && self.float_width(v) == Some(32)
    }

    /// The value a store of an integer type writes: the bits of a single and the
    /// zeros above them, where a `movq` stores one as a quadword
    /// ([`Exec::single_alone`]). Any other value is itself.
    ///
    /// # Arguments
    ///
    /// * `v` - The stored value.
    /// * `ty` - The type of the instruction's store.
    pub(super) fn stored_quadword(&self, v: Expr, ty: Ty) -> Expr {
        if ty == Ty::U64 && self.single_alone(&v) {
            IntCast::Zext.cast(bitcast(v, Ty::U32), ty)
        } else {
            v
        }
    }

    /// The type of a width the text gives a value: `float` or `double` where C
    /// reads it as a number, else the unsigned integer.
    ///
    /// # Arguments
    ///
    /// * `v` - The value.
    /// * `bits` - The width it is stored at.
    ///
    /// # Returns
    ///
    /// `None` where the store converts nothing whatever the types (zero), or
    /// where the type is not certain: a float of another width or of one no
    /// operand says, a register that held a float but is declared an integer.
    pub(super) fn text_ty(&self, v: &Expr, bits: u8) -> Option<Ty> {
        let integer = Ty::from_bits(bits);
        let ty = match v {
            Expr::Const(0) => return None,
            Expr::Var(Key::Global(_, ty)) => *ty,
            Expr::Var(Key::Param(i)) => self.ctx.float_params.get(i).copied().unwrap_or(integer),
            Expr::Var(k) if self.declared_float(*k) => self.declared_ty(*k),
            Expr::Var(k) if self.ctx.reg_ty.get(k).is_some_and(|ty| ty.is_float()) => return None,
            Expr::Var(_) => integer,
            _ if v.is_float() => Ty::from_size(usize::from(self.float_width(v)? / 8), true),
            Expr::Un(_, x) => return self.text_ty(x, bits),
            Expr::Ternary(_, a, b) => {
                let ty = self.text_ty(a, bits)?;
                return (self.text_ty(b, bits) == Some(ty)).then_some(ty);
            }
            _ if integer_bits(v) => integer,
            _ => return None,
        };
        (ty.bits() == bits).then_some(ty)
    }

    /// The type a store to memory is spelled at: the float an integer store
    /// (`movq`, `movlps`) moves the bits of, or the integer a float store does,
    /// either of which C would convert. An integer store of an integer is spelled
    /// as it is, whether or not a float may be among the operands.
    ///
    /// # Arguments
    ///
    /// * `v` - The stored value.
    /// * `ty` - The type of the instruction's store.
    pub(super) fn memory_ty(&self, v: &Expr, ty: Ty) -> Ty {
        match self.text_ty(v, ty.bits()) {
            Some(own) if own.is_float() || ty.is_float() && self.integer_text(v) => own,
            Some(_) | None => ty,
        }
    }

    /// The type a store to a stack slot is spelled at: the value's
    /// ([`Exec::text_ty`]), so that C converts nothing, and the slot's own
    /// where the value's is not certain.
    ///
    /// # Arguments
    ///
    /// * `o` - The slot's offset.
    /// * `val` - The stored value.
    /// * `bits` - The store's width.
    /// * `n` - Name resolution, which knows the stack parameters.
    pub(super) fn slot_write_ty(&self, o: i64, val: &Expr, bits: u8, n: &Names<'_>) -> Ty {
        self.text_ty(val, bits)
            .or_else(|| {
                let own = n.slot_types.get(&o).copied();
                own.filter(|ty| ty.bits() == bits && n.stack_param(o).is_none())
            })
            .unwrap_or_else(|| Ty::from_size(usize::from(bits / 8), val.is_float()))
    }

    /// The value a slot was just stored, as a read of the same width takes it:
    /// a float read as an integer is its bits, an integer read as a float the
    /// float they are.
    ///
    /// # Arguments
    ///
    /// * `v` - The stored value.
    /// * `ty` - The type read.
    pub(super) fn stored_as(&self, v: &Expr, ty: Ty) -> Expr {
        match ty {
            Ty::U32 | Ty::U64 if v.is_float() || self.float_param(v) => bitcast(v.clone(), ty),
            Ty::F32 | Ty::F64 if matches!(v, Expr::Bitcast(..)) => bitcast(v.clone(), ty),
            Ty::F32 | Ty::F64 => v.clone().float_lane_at(ty),
            Ty::U8 | Ty::U16 | Ty::U32 | Ty::U64 | Ty::U128 => v.clone(),
        }
    }

    /// The value written to a variable declared a float, an integer read as the
    /// float its bits are ([`Exec::float_read`]): the write moves the bits, as
    /// `local_30 = local_18;` does. A slot takes only a load of its width so,
    /// since it may be stored in part and its store is spelled at the value's
    /// type ([`Exec::slot_write_ty`]).
    ///
    /// Any other value is itself, and so is one written to a stack parameter,
    /// whose declaration is the signature's.
    ///
    /// # Arguments
    ///
    /// * `key` - The variable.
    /// * `val` - The value.
    pub(super) fn written_float(&self, key: Key, val: Expr) -> Expr {
        let ty = self.declared_ty(key);
        if !ty.is_float() {
            return val;
        }
        match key {
            Key::Slot(o) if self.names().stack_param(o).is_some() => val,
            Key::Slot(_) => val.float_load_at(ty),
            Key::Reg(_)
            | Key::Tmp(_)
            | Key::Param(_)
            | Key::Global(..)
            | Key::A64(_)
            | Key::A32(_)
            | Key::Rv(_) => self.float_read(val, ty),
        }
    }

    /// The type a callee takes a stack word at, which C converts the argument to:
    /// what the header of a function of the program prints
    /// ([`Shape::passed_types`]), else what the import's prototype states
    /// ([`Exec::declared_word`]).
    ///
    /// Only the Microsoft x64 convention gives a parameter the same position in
    /// the prototype and among the words. A structure returned by value moves
    /// them by one only when it is too large for `rax`, which the prototype does
    /// not say, so a word then has a type only where both positions agree on it.
    ///
    /// [`Shape::passed_types`]: crate::analysis::decompile::params::Shape::passed_types
    ///
    /// # Arguments
    ///
    /// * `callee` - What the callee takes ([`Exec::printing_shape`]).
    /// * `prototype` - What declares the callee, if anything does.
    /// * `word` - The word's index past the first one passed on the stack, and the
    ///   offset of its slot.
    ///
    /// # Returns
    ///
    /// The type, or `None` where nothing tells it.
    pub(super) fn word_taken(
        &self,
        callee: Option<&Shape>,
        prototype: Option<Prototype>,
        (word, o): (i64, i64),
    ) -> Option<Ty> {
        let printed = callee.and_then(|shape| {
            let at = shape.conv.args.len() + usize::try_from(word).ok()?;
            let ty = shape.passed_types.by_position.get(&at).copied()?;
            (!float_at(shape.header_floats(), at)).then_some(ty)
        });
        printed.or_else(|| {
            let p = prototype.filter(|_| self.ctx.conv.lone_params)?;
            let at = self.ctx.conv.reg_args() + usize::try_from(word).ok()?;
            let ty = self.declared_word(p, at, o)?;
            let moved = || self.declared_word(p, at.checked_sub(1)?, o);
            (!p.hidden_return || moved() == Some(ty)).then_some(ty)
        })
    }

    /// The shape of the function a call reaches, where its header prints a type
    /// C converts an argument to ([`Shape::passed_types`]).
    ///
    /// # Arguments
    ///
    /// * `target` - The function's entry, when the call is direct.
    ///
    /// # Returns
    ///
    /// The shape, or `None` where it tells no type.
    pub(super) fn printing_shape(&self, target: Option<u64>) -> Option<std::sync::Arc<Shape>> {
        callee_shape(self.ctx, abi::reached(self.ctx.analysis, target?))
            .filter(|shape| !shape.passed_types.by_position.is_empty())
    }

    /// The value a call passes in a register: in a vector one, an integer read as
    /// the float the callee's header prints ([`Exec::float_read`]). A header calls a
    /// float of unknown width a `float`, so a value that may be wider than the type
    /// is not cut to it: a load is then the float of its own width
    /// ([`Expr::float_load`]), as where the type is not known.
    ///
    /// # Arguments
    ///
    /// * `target` - The callee's entry, when the call is direct.
    /// * `e` - The register's value.
    /// * `r` - The register, canonical.
    pub(super) fn register_argument(&self, target: Option<u64>, e: &Expr, r: Register) -> Expr {
        let e = strip_own_merge(e, r);
        if !r.is_vector_register() || e.is_float() {
            return e;
        }
        let taken = self.printing_shape(target).and_then(|shape| {
            let at = shape.conv.param_pos(r, &shape.params)?;
            shape.passed_types.by_position.get(&at).copied()
        });
        let held = match &e {
            Expr::Var(key) if let Some(ty) = self.ctx.declared.get(key) => mask_bits(ty.bits()),
            e => known_bits(e),
        };
        let fits = |ty: &Ty| held <= mask_bits(ty.bits());
        match taken.filter(|ty| ty.is_float() && fits(ty)) {
            Some(ty) => self.float_read(e, ty),
            None => e.float_load(),
        }
    }

    /// The type a prototype states at a position: the integer word, or a float,
    /// of the width last stored where the prototype does not tell `float` from
    /// `double`.
    ///
    /// # Arguments
    ///
    /// * `p` - The prototype.
    /// * `at` - The position, `this` counted.
    /// * `o` - The offset of the slot passed there.
    ///
    /// # Returns
    ///
    /// The type, or `None` past the parameters and where the width is not known.
    fn declared_word(&self, p: Prototype, at: usize, o: i64) -> Option<Ty> {
        let (count, floats) = p.positions();
        let bit = 1u8.checked_shl(u32::try_from(at).ok()?)?;
        if floats & bit == 0 {
            return (at < count).then(|| self.word_ty());
        }
        let single = p.singles.checked_shl(u32::from(p.this)).unwrap_or(0) & bit != 0;
        let width = if single {
            32
        } else {
            *self.env.slot_bits.get(&o)?
        };
        matches!(width, 32 | 64).then(|| Ty::from_size(usize::from(width / 8), true))
    }

    /// Spells a word a call passes on the stack so that C hands on its bits.
    ///
    /// A slot is read at the type the callee takes, or where that is not known at
    /// the one it was last stored at ([`Env::stored_ty`]), and by its name
    /// where neither is known.
    ///
    /// # Arguments
    ///
    /// * `taken` - The type the callee takes ([`Exec::word_taken`]).
    /// * `e` - The word.
    pub(in crate::analysis::decompile) fn stack_word(&self, taken: Option<Ty>, e: Expr) -> Expr {
        let slot = match &e {
            Expr::Var(Key::Slot(o)) => Some((*o, self.declared_ty(Key::Slot(*o)).bits())),
            Expr::Deref(from, ty) => match **from {
                Expr::Sp(o) => Some((o, ty.bits())),
                _ => None,
            },
            _ => None,
        };
        let Some((o, bits)) = slot else {
            return match taken {
                Some(ty) => self.word_as(e, ty),
                None => e,
            };
        };
        let own = self.declared_ty(Key::Slot(o));
        let stored = self.env.stored_ty(o).filter(|ty| ty.bits() == bits);
        let taken = taken.map(|ty| {
            if ty.is_float() || ty.bits() <= bits {
                ty
            } else {
                Ty::from_bits(bits)
            }
        });
        match taken.or(stored) {
            Some(ty) if ty != own && (ty.is_float() || own.is_float()) && ty.bits() <= bits => {
                Expr::deref(Expr::Sp(o), ty)
            }
            _ if own.is_float() && own.bits() == bits => Expr::Var(Key::Slot(o)),
            _ => e,
        }
    }

    /// Reads a value at the type its reader takes: a float as its bits, an
    /// integer as the float they are, or a `double` as the `float` its low half
    /// is ([`low_half`]).
    ///
    /// A value whose own type is not certain ([`Exec::text_ty`]) is itself.
    ///
    /// # Arguments
    ///
    /// * `e` - The value.
    /// * `ty` - The type taken.
    fn word_as(&self, e: Expr, ty: Ty) -> Expr {
        let e = e.float_lane_at(ty);
        match self.text_ty(&e, ty.bits()) {
            Some(from) if ty.is_float() && !from.is_float() => {
                bitcast(mask(e, mask_bits(ty.bits())), ty)
            }
            Some(from) if from.is_float() && !ty.is_float() => bitcast(e, ty),
            None if ty == Ty::F32 && self.text_ty(&e, 64) == Some(Ty::F64) => low_half(e),
            Some(_) | None => e,
        }
    }

    /// Reads a value a vector register holds as the float an instruction, a call
    /// or a `return` takes it for: an integer by its bits ([`Exec::word_as`]),
    /// where C would convert the number.
    ///
    /// A value that may be a float ([`Exec::integer_text`]) is itself.
    ///
    /// # Arguments
    ///
    /// * `v` - The value.
    /// * `ty` - The type read, an integer one changes nothing.
    pub(super) fn float_read(&self, v: Expr, ty: Ty) -> Expr {
        let v = v.float_lane_at(ty);
        if ty.is_float() && self.integer_text(&v) {
            self.word_as(v, ty)
        } else {
            v
        }
    }

    /// Tells whether a value is certainly an integer in the text, with no float
    /// among the operands of its operations: `movss` merges one into the bits it
    /// keeps, and a register or a temporary no declaration types may hold one.
    ///
    /// # Arguments
    ///
    /// * `v` - The value.
    pub(super) fn integer_text(&self, v: &Expr) -> bool {
        match v {
            Expr::Var(key @ (Key::Slot(_) | Key::Tmp(_))) => {
                let own = !matches!(key, Key::Slot(o) if self.names().stack_param(*o).is_some());
                own && self.ctx.declared.get(key).is_some_and(|ty| !ty.is_float())
            }
            Expr::Un(_, x) => !v.is_float() && self.integer_text(x),
            Expr::Ternary(_, a, b) => self.integer_text(a) && self.integer_text(b),
            Expr::Bin(op, l, r) => {
                !op.is_float()
                    && [l, r].into_iter().all(|x| match x.as_ref() {
                        Expr::Bin(..)
                        | Expr::Un(..)
                        | Expr::Ternary(..)
                        | Expr::Var(Key::Param(_)) => self.integer_text(x),
                        x => !self.float_value(x),
                    })
            }
            Expr::Helper(..) => false,
            _ => self.integral(v),
        }
    }

    /// The value a float `return` hands back, an integer read as the float the
    /// function returns ([`Ctx::ret_width`]).
    ///
    /// [`Ctx::ret_width`]: crate::analysis::decompile::Ctx::ret_width
    ///
    /// # Arguments
    ///
    /// * `v` - The value of the result register.
    pub(in crate::analysis::decompile) fn returned_load(&self, v: Expr) -> Expr {
        match self.ctx.ret_width {
            Some(bits) => self.float_read(v, Ty::from_size(usize::from(bits / 8), true)),
            None => v,
        }
    }

    /// The read of a stack slot that is the value just stored there: the slot's
    /// name, or its bits where the slot is declared a float and the value is an
    /// integer, or the other way round. A float in a sixteen byte slot is its
    /// first lane ([`Exec::written_lane`]).
    ///
    /// # Arguments
    ///
    /// * `o` - The slot's offset.
    /// * `value` - The stored value.
    /// * `bits` - The width of the store and of the slot's declaration.
    pub(super) fn slot_read_back(&self, o: i64, value: &Expr, bits: u8) -> Expr {
        let key = Key::Slot(o);
        let float = self.declared_float(key);
        match self.text_ty(value, bits) {
            Some(ty) if ty.is_float() != float => Expr::deref(Expr::Sp(o), ty),
            Some(_) | None => self.written_lane(key, bits, value),
        }
    }

    /// Sets the scalar type a vector register holds, replacing one already noted.
    ///
    /// A sign or magnitude mask leaves integer bits, not the float the
    /// register held before the mask. The first type would declare that
    /// float and a later store would convert the bits.
    ///
    /// # Arguments
    ///
    /// * `instr` - An instruction whose operand 0 may be a vector register.
    /// * `ty` - The type the result has, [`Ty::U64`] for a mask's bits.
    pub(super) fn stamp_reg_ty(&mut self, instr: &Instruction, ty: Ty) {
        if instr.op0_kind() == OpKind::Register && instr.op0_register().is_vector_register() {
            let key = self.canon(instr.op0_register());
            self.ctx.reg_ty.insert(key, ty);
        }
    }

    /// Writes a scalar float result to operand 0 and types the destination register.
    ///
    /// # Arguments
    ///
    /// * `instr` - The instruction.
    /// * `v` - The value.
    /// * `ty` - Its type.
    pub(super) fn float_write(&mut self, instr: &Instruction, v: Expr, ty: Ty) {
        self.note_reg_ty(instr, ty);
        self.write_op0(instr, v);
    }

    /// Tells whether nothing in the function reads the destination of a
    /// scalar instruction above its low single ([`Ctx::lanes`]), so the
    /// single it writes is the register's whole value.
    ///
    /// # Arguments
    ///
    /// * `instr` - The scalar instruction.
    fn single_lane(&self, instr: &Instruction) -> bool {
        instr.op0_kind() == OpKind::Register
            && u32::try_from(instr.op0_register().number())
                .ok()
                .and_then(|n| self.ctx.lanes.read.checked_shr(n))
                .is_some_and(|m| m & 1 == 1)
    }

    /// Tells whether a scalar result keeps bits above its low quadword that the
    /// text has to hold: a packed value's ([`Exec::set_whole`]), which something
    /// reads after the instruction ([`Ctx::read_above`]).
    ///
    /// Not over a register a call left behind, nor in one the text declares a
    /// float, the one a float is returned in among them: C would convert the
    /// 128 bits.
    ///
    /// # Arguments
    ///
    /// * `instr` - The scalar instruction.
    /// * `upper` - The value whose upper bits it keeps.
    fn keeps_upper(&self, instr: &Instruction, upper: &Expr) -> bool {
        if instr.op0_kind() != OpKind::Register || !self.ctx.read_above.contains(&instr.ip()) {
            return false;
        }
        let to = self.canon(instr.op0_register());
        let left = matches!(upper, Expr::Var(key) if self.env.clobbered.contains(key));
        let scalar = self.reg_type(to).is_some_and(|ty| ty != Ty::U128)
            || self.ctx.ret_float && to == Key::Reg(Register::XMM0);
        !left && !scalar && self.set_whole(upper)
    }

    /// Writes a scalar float, keeping bit 63 when `upper` still has it.
    ///
    /// Over a vector whose upper half something still reads, the result is
    /// spelled as the move of the lane into it, `movsd(v, x)`
    /// ([`Exec::keeps_upper`]).
    ///
    /// A scalar single replaces the low lane and leaves the bits above it.
    /// When nothing reads those bits ([`Exec::single_lane`]), the single is
    /// the whole value.
    /// A broadcast sign mask set bit 63 of a zero-extended single, so the
    /// result keeps that bit. Any other value whose bits above the lane
    /// this function did not clear, including a double, keeps bits 63:32
    /// beside the new lane. The wrapped value is integer bits: a 32-bit
    /// store is the new lane, and a 64-bit store still has the half above
    /// it. A double lane is the whole low qword, so this does not wrap it.
    ///
    /// # Arguments
    ///
    /// * `instr` - The scalar instruction.
    /// * `low` - The low lane it computed.
    /// * `ty` - That lane's type.
    /// * `upper` - The register whose bits above the lane survive. The
    ///   destination for a legacy opcode, the first source for AVX.
    pub(super) fn write_scalar_lane(
        &mut self,
        instr: &Instruction,
        low: Expr,
        ty: Ty,
        upper: &Expr,
    ) {
        if self.keeps_upper(instr, upper) {
            self.note_whole(instr, ty);
            let vex = instr.encoding() != EncodingKind::Legacy;
            let name = match (vex, ty == Ty::F32) {
                (false, false) => "movsd",
                (false, true) => "movss",
                (true, false) => "vmovsd",
                (true, true) => "vmovss",
            };
            let args = vec![above_lane(upper, ty.bits()).clone(), low];
            self.write_op0(instr, Expr::Call(name.to_owned(), args));
            return;
        }
        if ty == Ty::F32 && !lane_zeros_above(upper) && !self.single_lane(instr) {
            self.stamp_reg_ty(instr, Ty::U64);
            let kept = if sign_above_low(upper).is_some() {
                with_sign_above(low)
            } else if let Some((high, _)) = merged_parts(upper) {
                merge_low_lane(high.clone(), low)
            } else {
                merge_low_lane(upper.clone(), low)
            };
            self.write_op0(instr, kept);
            return;
        }
        self.float_write(instr, low, ty);
    }

    /// Lifts a scalar move between vector registers, `movsd xmm1, xmm2` or
    /// `vmovsd xmm1, xmm3, xmm2`.
    ///
    /// The bits above the lane are the destination's own for the legacy form and
    /// the first source's for the VEX one, which clears those above bit 127.
    /// Where something reads the destination above its low quadword and the
    /// register they come from may hold bits there, the move is a call that names
    /// both ([`Exec::reads_above`]), and the text declares the register whole
    /// if those bits are a packed value ([`Exec::set_whole`]) or another
    /// parameter's that may be a vector. Else the lane is
    /// the value, and always over a register a call left behind
    /// ([`Env::clobbered`]), whose bits are nothing the function computed. A
    /// move of one register's lane over that register's own bits is a copy.
    ///
    /// A register the function returns a float in keeps the float's type, as a
    /// `return` names the register.
    ///
    /// # Arguments
    ///
    /// * `instr` - The move, its last operand a register.
    pub(super) fn scalar_move(&mut self, instr: &Instruction) {
        let mn = instr.mnemonic();
        let ty = match mn {
            Mnemonic::Movss | Mnemonic::Vmovss => Ty::F32,
            _ => Ty::F64,
        };
        let from = instr.op_count() - 2;
        let (kept, moved) = (instr.op_register(from), instr.op_register(from + 1));
        let upper = self.val(instr, from);
        let src = self.val(instr, from + 1);
        let left = matches!(&upper, Expr::Var(key) if self.env.clobbered.contains(key));
        let read = !left && self.reads_above(instr.op0_register(), kept, &upper);
        if !read && (left || from != 0 || !keeps_vector(&upper)) {
            let lane = scalar_lane(self.whole_lane(src, ty.bits()), ty);
            if left {
                self.float_write(instr, lane, ty);
            } else {
                self.write_scalar_lane(instr, lane, ty, &upper);
            }
            return;
        }
        let returned =
            self.ctx.ret_float && self.canon(instr.op0_register()) == Key::Reg(Register::XMM0);
        let merged = kept != moved
            && !self.ctx.conv.lone_params
            && matches!(upper, Expr::Var(Key::Param(_)));
        let whole = read && !returned && (merged || self.set_whole(&upper));
        if whole {
            self.note_whole(instr, ty);
        } else {
            self.note_reg_ty(instr, ty);
        }
        if kept == moved {
            self.write_op0(instr, upper);
            return;
        }
        let name = format!("{mn:?}").to_lowercase();
        self.write_op0(instr, Expr::Call(name, vec![upper, float_bits(src, ty)]));
    }

    /// Tells whether something reads the bits a scalar move keeps above its
    /// lane.
    ///
    /// Of a packed value a call may take them ([`Lanes::reads_upper`]). Of one
    /// that only may be packed, a call is no proof, as most take a scalar
    /// there: an instruction must read them ([`Lanes::uses_upper`]). A
    /// parameter is a scalar only under a convention that passes no vector in
    /// a register ([`Conv::lone_params`]).
    ///
    /// [`Lanes::reads_upper`]: crate::analysis::decompile::lanes::Lanes::reads_upper
    /// [`Lanes::uses_upper`]: crate::analysis::decompile::lanes::Lanes::uses_upper
    ///
    /// # Arguments
    ///
    /// * `to` - The register the move writes.
    /// * `kept` - The register the bits come from.
    /// * `v` - Its value.
    fn reads_above(&self, to: Register, kept: Register, v: &Expr) -> bool {
        if self.callers_own(v) {
            return false;
        }
        if self.packed(v) {
            return self.ctx.lanes.reads_upper(to);
        }
        let scalar = self.holds_float(kept, v)
            && (self.ctx.conv.lone_params || !matches!(v, Expr::Var(Key::Param(_))));
        keeps_vector(v) && !scalar && self.ctx.lanes.uses_upper(to)
    }

    /// Tells whether a value is known to have a packed value's bits above its
    /// low quadword.
    ///
    /// It is one when a 128-bit load, a constant that wide or the result of a
    /// vector instruction the text names, which wrote the register whole. A
    /// scalar move has the bits of the value it names first.
    ///
    /// # Arguments
    ///
    /// * `v` - The value.
    fn packed(&self, v: &Expr) -> bool {
        match v {
            Expr::Deref(_, ty) => *ty == Ty::U128,
            Expr::Var(Key::Global(_, ty)) => ty.bits() > 64,
            Expr::Call(name, args) => match name.strip_prefix('v').unwrap_or(name) {
                "movss" | "movsd" => args.first().is_some_and(|kept| self.packed(kept)),
                "__hi32" => false,
                _ => !v.is_float(),
            },
            _ => self.declared_whole(v),
        }
    }

    /// Tells whether the function set the whole of the register a value was
    /// read from: it is packed ([`Exec::packed`]), or a register the function
    /// wrote and noted no scalar type for.
    ///
    /// # Arguments
    ///
    /// * `v` - The value.
    fn set_whole(&self, v: &Expr) -> bool {
        self.packed(v)
            || matches!(v, Expr::Var(key @ Key::Reg(_))
                if self.env.touched.contains(key) && self.reg_type(*key).is_none())
    }

    /// Tells whether a value is a register the function preserves for its
    /// caller, still as the caller left it ([`Env::touched`]): no bits of it
    /// are the function's own.
    ///
    /// # Arguments
    ///
    /// * `v` - The value.
    fn callers_own(&self, v: &Expr) -> bool {
        matches!(v, Expr::Var(key)
            if abi::saved(self.ctx.conv, *key, Ty::U128.bits()) && !self.env.touched.contains(key))
    }

    /// Lifts an x87 instruction against a modelled register stack.
    ///
    /// The eight registers are held as `st0` to `st7`, a load pushes the
    /// others down, a store with `p` pops them back up, and arithmetic
    /// rewrites `st0` or the register named. A single is widened first, so
    /// `fld dword [a]; fmul dword [a+4]; fstp dword [a+8]` is
    /// `(double)*(float*)a * (double)*(float*)(a + 4)` stored as a float:
    /// the product is the double one, and the single store rounds it once.
    /// A store that pops pops before it writes: the
    /// value leaves the stack with the instruction, so it is stored, never
    /// first written out to the register it leaves. Integer loads and
    /// stores carry the casts. `fxch` swaps `st0` with its last operand:
    /// the decoder lists `st0` first, bare `fxch` as `st0, st1` included. A
    /// compare that writes the flags (`fcomi`) sets them as `comisd` does
    /// and `fcmovcc` selects on them; one that writes the status word
    /// (`fcom`, `fcompp`) is remembered for the `fnstsw ax; sahf` that moves
    /// it into the flags, and the stack is kept right either way. `frndint`
    /// is `rint`, which rounds to nearest, ties to even, as the default
    /// control word says. `fist` and `fistp` store a cast of that rounding;
    /// `fisttp` truncates toward zero. A value the width cannot hold is the
    /// indefinite integer, the most negative value of that width. `fsincos` leaves
    /// the sine in place and pushes the cosine, `fptan` the tangent and a
    /// `1.0`, as both do for any operand below 2^63, the one they take. A
    /// control-word instruction or another transcendental one is left to
    /// the general path. A ten-byte extended value has no C type here, so its load and
    /// store are the calls `x87_load80(p)` and `x87_store80(p, v)`, never a
    /// `double` that would drop two of its bytes.
    ///
    /// # Arguments
    ///
    /// * `instr` - The instruction.
    ///
    /// # Returns
    ///
    /// Whether the instruction was an x87 one this method handled.
    pub(super) fn x87(&mut self, instr: &Instruction) -> bool {
        use Mnemonic as M;
        let mn = instr.mnemonic();
        let reg_of = |instr: &Instruction, op: u32| st_depth(instr.op_register(op));
        let extended = instr.op_count() > 0
            && instr.op0_kind() == OpKind::Memory
            && instr.memory_size() == MemorySize::Float80;
        self.entered_loaded(instr);
        match mn {
            M::Fld if extended => {
                let addr = self.addr(instr, 0);
                self.settle_load(&addr, Some(EXTENDED_BYTES));
                self.push_st(Expr::Helper(Helper::X87Load80, vec![addr]));
                self.materialize(Key::Reg(st_register(0)), &mut Vec::new(), None);
            }
            M::Fstp if extended => {
                let mut addr = self.addr(instr, 0);
                let mut v = self.st(0);
                self.pop_st();
                let len = Expr::Const(EXTENDED_BYTES.into());
                self.settle_write_around(&mut addr, Some(&len), false, &mut [(&mut v, Ty::F64)]);
                let word = self.word_ty();
                self.protect_memory_around(&mut [(&mut addr, word), (&mut v, Ty::F64)]);
                if let Some(p) = &mut self.ctx.probe {
                    p.asm();
                }
                emit_line!(self, {
                    let n = self.names();
                    format!("x87_store80({}, {});", addr.render(&n), v.render(&n))
                });
                self.record(EffectKind::Unmodeled);
            }
            M::Fld => {
                let v = self.x87_operand(instr, 0, false);
                self.push_st(v);
            }
            M::Fld1 => self.push_st(Expr::FConst(1.0f64.to_bits(), Ty::F64)),
            M::Fldz => self.push_st(Expr::FConst(0, Ty::F64)),
            M::Fldpi => self.push_st(Expr::FConst(std::f64::consts::PI.to_bits(), Ty::F64)),
            M::Fild => {
                let v = self.x87_operand(instr, 0, true);
                self.push_st(v);
            }
            M::Fst | M::Fstp if instr.op0_kind() == OpKind::Memory => {
                let v = self.st(0);
                let v = if Self::mem_ty(instr) == Ty::F32 {
                    self.single(instr, v)
                } else {
                    v
                };
                if mn == M::Fstp {
                    self.pop_st();
                }
                self.store(instr, v);
            }
            M::Fst | M::Fstp => {
                let v = self.st(0);
                if let Some(i) = reg_of(instr, 0) {
                    self.set_st(i, v);
                }
                if mn == M::Fstp {
                    self.pop_st();
                }
            }
            M::Fist | M::Fistp | M::Fisttp if instr.op0_kind() == OpKind::Memory => {
                let mut st = self.st(0);
                let ty = Self::mem_ty(instr);
                if mn != M::Fisttp {
                    st = Expr::Helper(Helper::Rint, vec![st]);
                }
                let v = IntCast::FromFloat(FloatWidth::Double).cast(st, ty);
                if mn != M::Fist {
                    self.pop_st();
                }
                self.store(instr, v);
            }
            M::Fadd
            | M::Fsub
            | M::Fsubr
            | M::Fmul
            | M::Fdiv
            | M::Fdivr
            | M::Faddp
            | M::Fsubp
            | M::Fsubrp
            | M::Fmulp
            | M::Fdivp
            | M::Fdivrp
            | M::Fiadd
            | M::Fisub
            | M::Fisubr
            | M::Fimul
            | M::Fidiv
            | M::Fidivr => {
                let op = match mn {
                    M::Fadd | M::Faddp | M::Fiadd => Op::FAdd,
                    M::Fmul | M::Fmulp | M::Fimul => Op::FMul,
                    M::Fdiv | M::Fdivr | M::Fdivp | M::Fdivrp | M::Fidiv | M::Fidivr => Op::FDiv,
                    _ => Op::FSub,
                };
                let reversed = matches!(
                    mn,
                    M::Fsubr | M::Fsubrp | M::Fdivr | M::Fdivrp | M::Fisubr | M::Fidivr
                );
                let integer = matches!(
                    mn,
                    M::Fiadd | M::Fisub | M::Fisubr | M::Fimul | M::Fidiv | M::Fidivr
                );
                let pops = matches!(
                    mn,
                    M::Faddp | M::Fsubp | M::Fsubrp | M::Fmulp | M::Fdivp | M::Fdivrp
                );
                let (dest, src) = if instr.op_count() == 0 {
                    (1, self.st(0))
                } else if instr.op0_kind() == OpKind::Memory {
                    (0, self.x87_operand(instr, 0, integer))
                } else {
                    let Some(d) = reg_of(instr, 0) else {
                        return false;
                    };
                    let s = if instr.op_count() > 1 {
                        reg_of(instr, 1).map_or(Expr::Var(Key::Reg(Register::ST0)), |i| self.st(i))
                    } else {
                        self.st(0)
                    };
                    (d, s)
                };
                let d = Self::widened(self.st(dest));
                let src = Self::widened(src);
                let v = if reversed {
                    fold(op, src, d, 64)
                } else {
                    fold(op, d, src, 64)
                };
                self.set_st(dest, v);
                if pops {
                    self.pop_st();
                }
            }
            M::Fchs => {
                let v = Expr::Un(UnOp::Neg, Box::new(self.st(0)));
                self.set_st(0, v);
            }
            M::Fabs => {
                let v = Expr::Helper(Helper::Fabs, vec![self.st(0)]);
                self.set_st(0, v);
            }
            M::Fsqrt => {
                let v = Expr::Un(UnOp::Sqrt, Box::new(Self::widened(self.st(0))));
                self.set_st(0, v);
            }
            M::Frndint => {
                let v = Expr::Helper(Helper::Rint, vec![self.st(0)]);
                self.set_st(0, v);
            }
            M::Fsincos | M::Fptan => {
                let x = self.st(0);
                let (below, top) = if mn == M::Fsincos {
                    (
                        Expr::Helper(Helper::Sin, vec![x.clone()]),
                        Expr::Helper(Helper::Cos, vec![x]),
                    )
                } else {
                    (
                        Expr::Helper(Helper::Tan, vec![x]),
                        Expr::FConst(1.0f64.to_bits(), Ty::F64),
                    )
                };
                self.set_st(0, below);
                self.push_st(top);
            }
            M::Fxch => {
                let i = match instr.op_count() {
                    0 => Some(1),
                    n => reg_of(instr, n - 1),
                };
                let Some(i) = i else {
                    return false;
                };
                let (a, b) = (self.st(0), self.st(i));
                self.set_st(0, b);
                self.set_st(i, a);
            }
            M::Fcom
            | M::Fcomp
            | M::Fcompp
            | M::Fucom
            | M::Fucomp
            | M::Fucompp
            | M::Ficom
            | M::Ficomp
            | M::Fcomi
            | M::Fcomip
            | M::Fucomi
            | M::Fucomip => {
                let integer = matches!(mn, M::Ficom | M::Ficomp);
                let src = if instr.op_count() == 0 {
                    self.st(1)
                } else if instr.op0_kind() == OpKind::Memory {
                    self.x87_operand(instr, 0, integer)
                } else {
                    let last = instr.op_count() - 1;
                    reg_of(instr, last).map_or_else(|| self.st(1), |i| self.st(i))
                };
                let st0 = self.st(0);
                if matches!(mn, M::Fcomi | M::Fcomip | M::Fucomi | M::Fucomip) {
                    self.flags = Flags::Float(st0, src, 64);
                } else {
                    self.env.fpu_cmp = Some((st0, src));
                }
                let pops = match mn {
                    M::Fcompp | M::Fucompp => 2,
                    M::Fcomp | M::Fucomp | M::Ficomp | M::Fcomip | M::Fucomip => 1,
                    _ => 0,
                };
                for _ in 0..pops {
                    self.pop_st();
                }
            }
            M::Fcmovb
            | M::Fcmove
            | M::Fcmovbe
            | M::Fcmovu
            | M::Fcmovnb
            | M::Fcmovne
            | M::Fcmovnbe
            | M::Fcmovnu => {
                if self.flags == Flags::Unknown {
                    return false;
                }
                let Some(i) = reg_of(instr, instr.op_count() - 1) else {
                    return false;
                };
                let cc = match mn {
                    M::Fcmovb => ConditionCode::b,
                    M::Fcmove => ConditionCode::e,
                    M::Fcmovbe => ConditionCode::be,
                    M::Fcmovu => ConditionCode::p,
                    M::Fcmovnb => ConditionCode::ae,
                    M::Fcmovne => ConditionCode::ne,
                    M::Fcmovnbe => ConditionCode::a,
                    _ => ConditionCode::np,
                };
                let cond = Cond {
                    cc: Cc(cc),
                    flags: self.flags.clone(),
                };
                let (taken, kept) = (self.st(i), self.st(0));
                let v = crate::analysis::decompile::expr::ternary(cond, taken, kept);
                self.set_st(0, v);
            }
            _ => return false,
        }
        true
    }

    /// The value `fst dword [m]` stores: the register rounded to single
    /// precision.
    ///
    /// A constant is rounded here, so a slot that holds it holds the
    /// single's bits (a `movsd` copying the slot as a dword copies
    /// `0x3f800000` for 1.0, not the low half of the double); any other
    /// value bound for a slot carries the conversion as a cast. A store
    /// through a pointer prints as an assignment to a `float`, which C
    /// rounds the same way.
    ///
    /// # Arguments
    ///
    /// * `instr` - The store, whose operand 0 is a dword in memory.
    /// * `v` - The register's value.
    pub(super) fn single(&self, instr: &Instruction, v: Expr) -> Expr {
        match v {
            #[expect(
                clippy::cast_possible_truncation,
                reason = "rounding to single precision is what the store does"
            )]
            Expr::FConst(bits, Ty::F64) => {
                Expr::FConst(u64::from((f64::from_bits(bits) as f32).to_bits()), Ty::F32)
            }
            Expr::FConst(..) => v,
            other if matches!(self.addr(instr, 0), Expr::Sp(_)) => {
                FloatCast::Resize.cast(other, Ty::F32)
            }
            other => other,
        }
    }

    /// Reads an x87 instruction's operand: a stack register or a memory
    /// operand, an integer one sign-extended and cast to `double`.
    ///
    /// A float operand forwarded as integer bits (a store of the
    /// constant, then `fld` of the slot) is the float with those bits, as
    /// an SSE operation reads it, and a slot read so holds a float
    /// ([`crate::analysis::decompile::frame::Frame::note_float_use`]).
    ///
    /// `fild` and the `fi` arithmetic read a signed integer. An unsigned
    /// cast of `0xffffffff` is not `-1.0`. A writable single is not left as
    /// the named global: that name carries no lane, so two of them would
    /// multiply at single precision. It is the `float` at that address,
    /// which an operation then widens.
    ///
    /// # Arguments
    ///
    /// * `instr` - The instruction.
    /// * `op` - The operand.
    /// * `integer` - The memory operand holds an integer the instruction converts.
    pub(super) fn x87_operand(&mut self, instr: &Instruction, op: u32, integer: bool) -> Expr {
        if instr.op_kind(op) == OpKind::Register {
            let i = st_depth(instr.op_register(op)).unwrap_or(0);
            return self.st(i);
        }
        if let (false, Expr::Sp(k)) = (integer, self.addr(instr, op)) {
            self.ctx.frame.note_float_use(k);
        }
        let v = self.mem_read(instr, op);
        if integer {
            let bits = Self::mem_ty(instr).bits();
            return FloatCast::FromInt(Sign::Signed).cast(sign_extend(v, bits), Ty::F64);
        }
        if let Expr::Var(Key::Global(addr, _)) = v
            && Self::mem_ty(instr) == Ty::F32
            && self.ctx.program.section_at(addr).is_some()
        {
            return Expr::deref(Expr::Const(addr), Ty::F32);
        }
        match (v, Self::mem_ty(instr)) {
            (Expr::Const(bits), ty @ (Ty::F32 | Ty::F64)) => Expr::FConst(bits, ty),
            (v, ty) => self.float_read(v, ty),
        }
    }

    /// A single widened to the precision an x87 operation uses.
    ///
    /// The stack holds a double. Multiplying two singles at single
    /// precision, then keeping the product as a double, is a different
    /// number. A later store to a single rounds this result once.
    ///
    /// # Arguments
    ///
    /// * `v` - The operand.
    fn widened(v: Expr) -> Expr {
        if float_lane(&v) == Some(32) {
            FloatCast::Resize.cast(v, Ty::F64)
        } else {
            v
        }
    }

    /// The value in x87 register `st(i)`, or the register itself when
    /// nothing was loaded there.
    ///
    /// # Arguments
    ///
    /// * `i` - The register's depth from the top.
    pub(super) fn st(&self, i: usize) -> Expr {
        let k = Key::Reg(st_register(i));
        self.env.vals.get(&k).cloned().unwrap_or(Expr::Var(k))
    }

    /// Sets x87 register `st(i)`.
    ///
    /// # Arguments
    ///
    /// * `i` - The register's depth from the top.
    /// * `v` - The value.
    pub(super) fn set_st(&mut self, i: usize, v: Expr) {
        let key = Key::Reg(st_register(i));
        self.written_here.insert(key);
        self.set(key, v);
    }

    /// Marks every x87 register the entry block has not loaded as empty.
    ///
    /// A function is entered with the x87 stack empty (both conventions
    /// require it at a call), so in the entry block a register no x87
    /// instruction of the block wrote, and holding no value, holds nothing
    /// ([`Env::unset`]). Run before each instruction of the entry block, so
    /// the block's successors inherit the empty registers it left alone.
    pub(super) fn empty_x87_at_entry(&mut self) {
        for i in 0..8 {
            let key = Key::Reg(st_register(i));
            if !self.written_here.contains(&key) && !self.env.vals.contains_key(&key) {
                self.env.unset.insert(key);
            }
        }
    }

    /// Forgets which x87 registers are empty.
    ///
    /// An instruction without a model that moves the stack's top
    /// (`fpatan`, `fninit`) leaves the positions where
    /// the model cannot follow; each one then reads as its own text
    /// variable, as a register of unknown content does.
    pub(super) fn forget_empty_x87(&mut self) {
        for i in 0..8 {
            self.env.unset.remove(&Key::Reg(st_register(i)));
        }
    }

    /// Loads the x87 registers an instruction of the entry block reads
    /// while they count as empty, and every register above them.
    ///
    /// Such a function was entered with values on the stack (`_ftol` takes
    /// its operand in `st0`, `_CIpow` two), not with the empty stack a call
    /// leaves; the registers below the deepest one read stay empty.
    ///
    /// # Arguments
    ///
    /// * `instr` - The x87 instruction about to run.
    fn entered_loaded(&mut self, instr: &Instruction) {
        if !self.entry {
            return;
        }
        let Some(deepest) = self
            .info
            .info(instr)
            .used_registers()
            .iter()
            .filter(|u| {
                matches!(
                    u.access(),
                    OpAccess::Read
                        | OpAccess::CondRead
                        | OpAccess::ReadWrite
                        | OpAccess::ReadCondWrite
                ) && self.env.unset.contains(&Key::Reg(u.register()))
            })
            .filter_map(|u| st_depth(u.register()))
            .max()
        else {
            return;
        };
        for i in 0..=deepest {
            let key = Key::Reg(st_register(i));
            self.written_here.insert(key);
            self.env.unset.remove(&key);
        }
    }

    /// What x87 register `st(i)` holds for a push or pop to move, `None`
    /// when it is empty.
    ///
    /// # Arguments
    ///
    /// * `i` - The register's depth from the top.
    fn st_held(&self, i: usize) -> Option<Expr> {
        let key = Key::Reg(st_register(i));
        (!self.env.unset.contains(&key)).then(|| self.st(i))
    }

    /// Pushes a value onto the x87 stack: every register moves one down.
    ///
    /// The registers are positional text variables, so a register with no
    /// pending value moves as its text variable: after a push `st1` holds
    /// what the text's `st0` holds, never the text's own `st1`. An empty
    /// register moves as empty, so a push never makes a deeper register
    /// read a text variable no instruction wrote.
    ///
    /// # Arguments
    ///
    /// * `v` - The new `st0`.
    pub(super) fn push_st(&mut self, v: Expr) {
        for i in (0..7).rev() {
            let moved = self.st_held(i);
            self.move_st(i + 1, moved);
        }
        self.set_st(0, v);
    }

    /// Pops the x87 stack: every register moves one up, and the bottom one
    /// is empty.
    pub(super) fn pop_st(&mut self) {
        for i in 0..7 {
            let moved = self.st_held(i + 1);
            self.move_st(i, moved);
        }
        self.move_st(7, None);
    }

    /// Sets `st(i)` to what a push or pop moves into it: nothing pending
    /// when it is the register's own text variable, and empty
    /// ([`Env::unset`]) when the register it came from was.
    ///
    /// # Arguments
    ///
    /// * `i` - The register's depth from the top.
    /// * `v` - The value moved in, `None` for an empty register.
    fn move_st(&mut self, i: usize, v: Option<Expr>) {
        let key = Key::Reg(st_register(i));
        self.written_here.insert(key);
        match v {
            None => {
                self.env.vals.remove(&key);
                self.env.unset.insert(key);
            }
            Some(v) if v == Expr::Var(key) => {
                self.env.vals.remove(&key);
                self.env.unset.remove(&key);
            }
            Some(v) => self.set(key, v),
        }
    }

    /// Recognizes the sign and magnitude masks scalar float code applies with
    /// `xorps`/`andps` on a constant: in memory, or loaded into another
    /// register first (`tanf` keeps its sign mask in `xmm5`), where only the
    /// lanes the register is known to hold count; a scalar load
    /// (`movss`, `movsd`) cleared the lanes above it.
    ///
    /// # Arguments
    ///
    /// * `instr` - A two-operand `xorps`, `xorpd`, `andps` or `andpd`.
    ///
    /// # Returns
    ///
    /// `(absolute, ty, broadcast)`. `absolute` is the magnitude mask
    /// (`0x7fff...`); a sign mask (`0x8000...`) is `false`. `ty` follows the
    /// lane width. `broadcast` is `Some(true)` when every later lane repeats
    /// the mask, `Some(false)` when every later lane is zero, and `None` when
    /// the lanes mix the two. A mixed mask still negates or clears lane zero;
    /// the bits above it are not one shape. `None` for the whole option is any
    /// other constant or a non-constant address.
    pub(super) fn float_mask(&self, instr: &Instruction) -> Option<(bool, Ty, Option<bool>)> {
        let loaded = |a: &Expr, n: usize| match a {
            Expr::Const(a) => self.ctx.program.read_va(*a, n).map(<[u8]>::to_vec),
            _ => None,
        };
        let bytes = match instr.op1_kind() {
            OpKind::Memory => loaded(&self.addr(instr, 1), 16)?,
            OpKind::Register
                if instr.op1_register().is_vector_register()
                    && instr.op1_register() != instr.op0_register() =>
            {
                match self.env.vals.get(&self.canon(instr.op1_register()))? {
                    Expr::Const(c) => c.to_le_bytes().to_vec(),
                    Expr::Deref(a, ty) => {
                        let mut b = loaded(a, usize::from(ty.bits() / 8))?;
                        b.resize(16, 0);
                        b
                    }
                    _ => return None,
                }
            }
            _ => return None,
        };
        if bytes.len() < 8 {
            return None;
        }
        let lanes32: Vec<u32> = bytes
            .as_chunks::<4>()
            .0
            .iter()
            .map(|c| u32::from_le_bytes([c[0], c[1], c[2], c[3]]))
            .collect();
        let lanes64: Vec<u64> = bytes
            .as_chunks::<8>()
            .0
            .iter()
            .map(|c| u64::from_le_bytes([c[0], c[1], c[2], c[3], c[4], c[5], c[6], c[7]]))
            .collect();
        let fill = |same: bool, zero: bool| {
            if same {
                Some(true)
            } else if zero {
                Some(false)
            } else {
                None
            }
        };
        let later32 = |m: u32| {
            let rest = &lanes32[1..];
            lanes32[0] == m && rest.iter().all(|l| *l == m || *l == 0)
        };
        let later64 = |m: u64| {
            let rest = &lanes64[1..];
            lanes64[0] == m && rest.iter().all(|l| *l == m || *l == 0)
        };
        let xor = matches!(instr.mnemonic(), Mnemonic::Xorps | Mnemonic::Xorpd);
        if later32(0x8000_0000) && xor {
            let rest = &lanes32[1..];
            let kind = fill(
                rest.iter().all(|l| *l == 0x8000_0000),
                rest.iter().all(|l| *l == 0),
            );
            return Some((false, Ty::F32, kind));
        }
        if later32(0x7fff_ffff) && !xor {
            let rest = &lanes32[1..];
            let kind = fill(
                rest.iter().all(|l| *l == 0x7fff_ffff),
                rest.iter().all(|l| *l == 0),
            );
            return Some((true, Ty::F32, kind));
        }
        if later64(0x8000_0000_0000_0000) && xor {
            let rest = &lanes64[1..];
            let kind = fill(
                rest.iter().all(|l| *l == 0x8000_0000_0000_0000),
                rest.iter().all(|l| *l == 0),
            );
            return Some((false, Ty::F64, kind));
        }
        if later64(0x7fff_ffff_ffff_ffff) && !xor {
            let rest = &lanes64[1..];
            let kind = fill(
                rest.iter().all(|l| *l == 0x7fff_ffff_ffff_ffff),
                rest.iter().all(|l| *l == 0),
            );
            return Some((true, Ty::F64, kind));
        }
        None
    }

    /// Tells whether an otherwise unmodeled instruction is a vector operation
    /// that can be lifted as an intrinsic call.
    ///
    /// The destination must be a register, some operand a vector register,
    /// no flags may change, no memory may be written, and the instruction
    /// must not be a conditional form.
    ///
    /// # Arguments
    ///
    /// * `instr` - The instruction.
    pub(super) fn is_vector_op(&mut self, instr: &Instruction) -> bool {
        if instr.op_count() < 2
            || instr.op0_kind() != OpKind::Register
            || instr.rflags_modified() != 0
            || instr.condition_code() != ConditionCode::None
        {
            return false;
        }
        let any_vector = (0..instr.op_count()).any(|i| {
            instr.op_kind(i) == OpKind::Register && instr.op_register(i).is_vector_register()
        });
        if !any_vector {
            return false;
        }
        let info = self.info.info(instr);
        !info.used_memory().iter().any(|m| {
            matches!(
                m.access(),
                OpAccess::Write
                    | OpAccess::CondWrite
                    | OpAccess::ReadWrite
                    | OpAccess::ReadCondWrite
            )
        })
    }

    /// Compares the low lanes, preserving the rest of a known packed mask.
    ///
    /// Each lane of a packed mask is zero or all ones. A double reads two
    /// such lanes together, so its low half alone can be all ones without
    /// the double being a NaN.
    ///
    /// # Arguments
    ///
    /// * `instr` - The scalar comparison, including the predicate immediate.
    /// * `ty` - The lane type, `F32` or `F64`.
    pub(super) fn compare_scalar(&mut self, instr: &Instruction, ty: Ty) {
        let left = u32::from(instr.op_count() == 4);
        let upper = self.val(instr, left);
        let right = self.val(instr, left + 1);
        let Some(p) = FPred::sse(crate::isa::x86::float_predicate(instr)) else {
            self.vector_op(instr);
            return;
        };
        let bits = ty.bits();
        if matches!(upper, Expr::Call(..))
            && let Some(a) = known_ps_mask(&upper, 8)
            && let Some(b) = known_ps_mask(&right, 8)
        {
            let lane = |mask: u64| {
                let lo = if mask & 1 == 0 { 0 } else { 0xffff_ffff };
                let hi = if mask & 2 == 0 {
                    0
                } else {
                    0xffff_ffff_0000_0000
                };
                crate::analysis::decompile::ctext::float_of(lo | hi, bits)
            };
            let low = if p.holds(lane(a), lane(b)) {
                mask_bits(bits)
            } else {
                0
            };
            let name = if ty == Ty::F32 { "movss" } else { "movsd" };
            self.write_op0(
                instr,
                Expr::Call(name.to_owned(), vec![upper, Expr::FConst(low, ty)]),
            );
            return;
        }
        let l = self.read_float_operand(instr, left, upper.clone(), ty);
        let r = self.read_float_operand(instr, left + 1, right, ty);
        let truth = Expr::Cond(Box::new(Cond {
            cc: Cc(ConditionCode::ne),
            flags: Flags::FCmp(p, l, r, bits),
        }));
        let low = mask(unary(UnOp::Neg, truth, bits), mask_bits(bits));
        self.write_scalar_lane(instr, low, ty, &upper);
    }

    /// The unsigned 64-bit integer an `addsd` converts, when it ends the
    /// compilers' conversion of one to a double without a native
    /// instruction for it.
    ///
    /// `movq x, n; punpckldq x, [k1]; subpd x, [k2]` puts the low and high
    /// halves of `n` in the mantissas of two doubles whose exponents
    /// `k1` (`0x43300000`, `0x45300000`) supplies, and `k2` subtracts the
    /// two biases (`2^52`, `2^84`) back out, leaving the halves' exact
    /// values. The high lane added to the low one (`unpckhpd`, then
    /// `addsd`) rounds once, which is `(double)n`. Both constants must be
    /// read-only data holding exactly those lanes.
    ///
    /// # Arguments
    ///
    /// * `l` - The left operand of the add.
    /// * `r` - The right.
    ///
    /// # Returns
    ///
    /// `(double)n`, or `None` for any other add.
    pub(super) fn unsigned_to_double(&self, l: &Expr, r: &Expr) -> Option<Expr> {
        const EXPONENTS: u128 = 0x4530_0000_4330_0000;
        const BIASES: u128 = 0x4530_0000_0000_0000_4330_0000_0000_0000;
        let constant = |e: &Expr, want: u128| {
            let Expr::Var(Key::Global(a, Ty::U128)) = e else {
                return None;
            };
            let readonly = self
                .ctx
                .program
                .section_at(*a)
                .is_some_and(|s| s.readable && !s.writable && !s.executable);
            let bytes: [u8; 16] = self.ctx.program.read_va(*a, 16)?.try_into().ok()?;
            (readonly && u128::from_le_bytes(bytes) == want).then_some(())
        };
        let split = |e: &Expr| {
            let Expr::Call(name, args) = e else {
                return None;
            };
            let [joined, biases] = args.as_slice() else {
                return None;
            };
            let Expr::Call(join, halves) = joined else {
                return None;
            };
            let [n, exponents] = halves.as_slice() else {
                return None;
            };
            (name == "subpd" && join == "punpckldq").then_some(())?;
            constant(biases, BIASES)?;
            constant(exponents, EXPONENTS)?;
            Some(n.clone())
        };
        let high_of = |hi: &Expr, lo: &Expr| match hi {
            Expr::Call(name, args) if name == "unpckhpd" => {
                (args.first() == Some(lo)).then(|| split(lo)).flatten()
            }
            _ => None,
        };
        let lane = |e: &Expr| match e {
            Expr::Call(name, args) if name == "__lane_f64" => args.first().cloned(),
            _ => None,
        };
        let (l, r) = (&lane(l)?, &lane(r)?);
        let n = high_of(l, r).or_else(|| high_of(r, l))?;
        Some(FloatCast::FromInt(Sign::Unsigned).cast(n, Ty::F64))
    }

    /// Lifts a vector instruction as `dst = mnemonic(sources...)`.
    ///
    /// The destination is a source too when the instruction reads it
    /// (two-operand SSE forms); AVX three-operand forms list their sources only.
    ///
    /// # Arguments
    ///
    /// * `instr` - The instruction ([`Exec::is_vector_op`] holds).
    pub(super) fn vector_op(&mut self, instr: &Instruction) {
        let reads_dst = matches!(
            self.info.info(instr).op0_access(),
            OpAccess::Read | OpAccess::CondRead | OpAccess::ReadWrite | OpAccess::ReadCondWrite
        );
        let first = u32::from(!reads_dst);
        let args: Vec<Expr> = if sets_without_reading(instr) {
            vec![Expr::Const(0); 2]
        } else {
            (first..instr.op_count())
                .map(|i| self.val(instr, i))
                .collect()
        };
        if instr.mnemonic() == Mnemonic::Movmskps
            && let [v] = args.as_slice()
            && let Some(mask) = known_ps_mask(v, 8)
        {
            self.write_op0(instr, Expr::Const(mask));
            return;
        }
        let name = format!("{:?}", instr.mnemonic()).to_lowercase();
        if let (Some((select, ty)), Some(upper)) = (blend_select(&name, &args), args.first())
            && (ty == Ty::F64 || self.single_lane(instr))
            && let Expr::Ternary(_, b, a) = &select
            && ![b, a]
                .iter()
                .any(|v| matches!(***v, Expr::Var(Key::Param(_))) && !self.float_param(v))
        {
            for arg in &args {
                if let Expr::Call(_, inner) = arg {
                    inner.iter().for_each(|v| self.note_copied(v));
                }
            }
            let upper = upper.clone();
            self.write_scalar_lane(instr, select, ty, &upper);
            return;
        }
        self.write_op0(instr, Expr::Call(name, args));
    }

    /// Writes `v` to operand 0, a register or memory destination.
    ///
    /// # Arguments
    ///
    /// * `instr` - The instruction.
    /// * `v` - The value.
    pub(super) fn write_op0(&mut self, instr: &Instruction, v: Expr) {
        match instr.op0_kind() {
            OpKind::Register => self.reg_write(instr.op0_register(), v),
            OpKind::Memory => self.store(instr, v),
            _ => self.unmodeled(instr),
        }
    }
}

#[cfg(test)]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
mod tests {
    use super::{Env, Ty};

    /// A slot's stored type survives a join where both sides stored the same one,
    /// and is unknown where they differ, whichever side the float is on and
    /// through a second join.
    #[test]
    fn a_join_keeps_the_type_both_sides_stored() {
        let stored = |ty: Ty| {
            let mut env = Env::entry();
            env.note_store(-8, ty);
            env
        };
        let met = |a: Ty, b: Ty| stored(a).meet(&stored(b));
        assert_eq!(met(Ty::U32, Ty::U32).stored_ty(-8), Some(Ty::U32));
        assert_eq!(met(Ty::F32, Ty::F32).stored_ty(-8), Some(Ty::F32));
        assert_eq!(met(Ty::F32, Ty::U32).stored_ty(-8), None);
        assert_eq!(met(Ty::U32, Ty::F32).stored_ty(-8), None);
        assert_eq!(met(Ty::F32, Ty::F64).stored_ty(-8), None);
        let mixed = met(Ty::F32, Ty::U32);
        assert_eq!(mixed.clone().meet(&stored(Ty::U32)).stored_ty(-8), None);
        assert_eq!(stored(Ty::F32).meet(&mixed).stored_ty(-8), None);
        assert_eq!(stored(Ty::F32).meet(&Env::entry()).stored_ty(-8), None);
        assert!(met(Ty::U32, Ty::U32).float_stores.is_empty());
    }
}
