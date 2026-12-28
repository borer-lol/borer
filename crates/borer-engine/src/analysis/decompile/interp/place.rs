//! The lvalues of a text: a C variable, a stack slot, a global, a field, or what
//! a pointer names, and the reads and writes of them.

use super::*;
use crate::analysis::decompile::expr::TEB_FIELDS;

/// Tells whether an expression is the call `NtCurrentTeb()`, whose fields
/// the text names.
///
/// # Arguments
///
/// * `e` - The expression.
fn is_teb(e: &Ast) -> bool {
    matches!(e, Ast::Call(f, args) if args.is_empty() && matches!(&**f, Ast::Name(n) if n == "NtCurrentTeb"))
}

/// An lvalue: where an assignment writes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Place {
    /// A C variable, by index, and its type.
    Var(usize, CTy),
    /// Memory at an address, of a type.
    Mem(u64, CTy),
}

/// Splits a read of a variable at another type, `*(T*)&v`, into the variable's
/// name and `T`.
///
/// # Arguments
///
/// * `e` - The expression.
///
/// # Returns
///
/// The name expression and the type, or `None` for any other expression.
fn viewed(e: &Ast) -> Option<(&Ast, CTy)> {
    let Ast::Un(Un::Deref, pointer) = e else {
        return None;
    };
    let Ast::Cast(to, address) = &**pointer else {
        return None;
    };
    match &**address {
        Ast::Un(Un::Addr, name) if matches!(**name, Ast::Name(_)) => Some((name, to.pointee()?)),
        _ => None,
    }
}

/// Returns the variable `*(T*)&v` reads or writes, any other expression as it is.
///
/// # Arguments
///
/// * `e` - The expression.
pub(super) fn behind_view(e: &Ast) -> &Ast {
    viewed(e).map_or(e, |(name, _)| name)
}

impl Running<'_, '_> {
    /// The place a variable's value is.
    ///
    /// # Arguments
    ///
    /// * `v` - The variable.
    pub(super) fn slot_place(v: Variable) -> Place {
        match v.slot {
            Slot::Var(k) => Place::Var(k, v.ty),
            Slot::Mem(at) => Place::Mem(at, v.ty),
        }
    }

    /// Reads a place, its address wrapping at the machine word as the
    /// machine's addresses do.
    ///
    /// # Arguments
    ///
    /// * `p` - The place.
    ///
    /// # Errors
    ///
    /// A fault for memory nothing backs; unchecked for a type without a
    /// value.
    pub(super) fn read(&mut self, p: Place) -> Eval<Val> {
        match p {
            Place::Var(k, ty) => {
                if self.s.mode == Mode::Iso
                    && self.set_at.get(k) == Some(&0)
                    && self.s.inputs.get(k) == Some(&false)
                {
                    let name = self.s.cells.get(k).map_or("?", |c| c.0.as_str());
                    return Err(End::Refused(Undefined::Variable(name.to_owned())));
                }
                Ok(Val {
                    bits: self.vals.get(k).copied().unwrap_or(0) & self.lane(ty),
                    ty,
                })
            }
            Place::Mem(at, ty) => {
                let Some(n) = ty.bits(self.word()).map(|b| b / 8) else {
                    return unchecked("a load of a type without a value");
                };
                let mut v = 0u64;
                for k in 0..n {
                    let a = at.wrapping_add(u64::from(k)) & mask(self.word());
                    let b = match self.emu.byte_stated(a) {
                        Some(b) => b,
                        None => {
                            if let Some(why) = self.unfilled_by(a) {
                                return unchecked(format!("a read of {why}"));
                            }
                            if a >= self.s.objects.0 && a < self.s.objects.1 {
                                return Err(End::Refused(Undefined::Local(a)));
                            }
                            if self.handed.is_some_and(|h| a >= h && a < self.s.entry_sp) {
                                return unchecked(
                                    "a read of memory the text handed to an import, which the emulator does not fill",
                                );
                            }
                            if a >= self.s.frame_low && a < self.s.entry_sp {
                                0
                            } else {
                                return Err(End::Fault(a));
                            }
                        }
                    };
                    v |= u64::from(b).unbounded_shl(8 * u32::from(k));
                }
                Ok(Val { bits: v, ty })
            }
        }
    }

    /// Writes a value to a place, converted to the place's type, its
    /// address wrapping at the machine word.
    ///
    /// # Arguments
    ///
    /// * `p` - The place.
    /// * `v` - The value.
    ///
    /// # Returns
    ///
    /// The value as written. A variable written at a narrower type keeps its
    /// other bytes, and one no line set before stays unset: C does not say what
    /// those bytes are.
    ///
    /// # Errors
    ///
    /// Unchecked for a type without a value.
    pub(super) fn write(&mut self, p: Place, v: Val) -> Eval<Val> {
        match p {
            Place::Var(k, ty) => {
                let w = self.convert(v, ty)?;
                let lane = self.lane(ty);
                if let Some(slot) = self.vals.get_mut(k) {
                    *slot = (*slot & !lane) | w.bits;
                }
                let cell = self.s.cells.get(k);
                let whole = cell.is_some_and(|(_, _, own)| self.lane(*own) & !lane == 0);
                let given = self.s.inputs.get(k) == Some(&true);
                if let Some(slot) = self.set_at.get_mut(k)
                    && (whole || given || *slot > 0)
                {
                    *slot = self.line;
                }
                Ok(w)
            }
            Place::Mem(at, ty) => {
                let w = self.convert(v, ty)?;
                let Some(n) = ty.bits(self.word()).map(|b| u64::from(b / 8)) else {
                    return unchecked("a store of a type without a value");
                };
                let at = at & mask(self.word());
                poke_word(&mut self.emu, at, w.bits, n);
                for k in 0..n {
                    self.writers.insert(at.wrapping_add(k), self.line);
                }
                Ok(w)
            }
        }
    }

    /// The place an lvalue names.
    ///
    /// # Arguments
    ///
    /// * `e` - The lvalue.
    ///
    /// # Errors
    ///
    /// Unchecked for an expression that is no place this models.
    pub(super) fn place(&mut self, e: &Ast) -> Eval<Place> {
        match e {
            Ast::Name(n) => match self.s.vars.get(n).copied() {
                Some(v) => Ok(Self::slot_place(v)),
                None => match global_name(n) {
                    Some((at, ty)) => Ok(Place::Mem(at, ty)),
                    None => match n
                        .strip_prefix('a')
                        .and_then(|d| d.parse::<usize>().ok())
                        .and_then(|k| k.checked_sub(1))
                    {
                        Some(i) if i >= self.s.passing.conv.args.len() => Ok(Place::Mem(
                            self.s.entry_sp.wrapping_add(self.s.passing.stack_offset(i)),
                            CTy::int(self.word(), false),
                        )),
                        _ => unchecked(format!("`{n}` is no place this can write")),
                    },
                },
            },
            Ast::Un(Un::Deref, a) => {
                if let Some(view) = self.variable_view(e) {
                    return Ok(view);
                }
                let p = self.value(a)?;
                let Some(ty) = p.ty.pointee() else {
                    return unchecked("a dereference of a value that is no pointer");
                };
                Ok(Place::Mem(p.bits, ty))
            }
            Ast::Index(a, i) => {
                let base = match self.data_symbol(a) {
                    Some(at) => self.int(at, CTy::of(Base::Void).to()),
                    None => self.value(a)?,
                };
                let index = self.value(i)?;
                let Some(ty) = base.ty.pointee() else {
                    return unchecked("an index into a value that is no pointer");
                };
                let ty = if ty == CTy::of(Base::Void) {
                    CTy::int(8, false)
                } else {
                    ty
                };
                let Some(size) = ty.size(self.word()) else {
                    return unchecked("an index into a type of no known size");
                };
                let i = self.convert(index, CTy::int(64, true))?;
                Ok(Place::Mem(
                    base.bits.wrapping_add(i.bits.wrapping_mul(size)),
                    ty,
                ))
            }
            Ast::Arrow(a, field) if is_teb(a) => {
                let wide = self.word() == 64;
                let Some(&(_, at32, at64)) = TEB_FIELDS.iter().find(|(n, ..)| n == field) else {
                    return unchecked(format!("the thread block field `{field}`"));
                };
                let ty = if field == "LastErrorValue" {
                    CTy::int(32, false)
                } else {
                    CTy::int(self.word(), false)
                };
                Ok(Place::Mem(
                    self.s.teb.wrapping_add(if wide { at64 } else { at32 }),
                    ty,
                ))
            }
            Ast::Arrow(a, field) => {
                let Some(off) = field
                    .strip_prefix("field_0x")
                    .and_then(|h| u64::from_str_radix(h, 16).ok())
                else {
                    return unchecked(format!(
                        "the field `{field}`, whose offset the text does not give"
                    ));
                };
                let base_name = match &**a {
                    Ast::Name(n) => Some(n.as_str()),
                    _ => None,
                };
                let Some(ty) = base_name
                    .and_then(|n| self.s.layouts.get(n))
                    .and_then(|l| l.get(&off))
                    .copied()
                else {
                    return unchecked(format!(
                        "the field `{field}`, whose width no layout line gives"
                    ));
                };
                let base = self.value(a)?;
                Ok(Place::Mem(base.bits.wrapping_add(off), ty))
            }
            _ => unchecked("an assignment to something that is no place"),
        }
    }

    /// The bits a value of a type takes in the variable that holds it.
    ///
    /// # Arguments
    ///
    /// * `ty` - The type.
    fn lane(&self, ty: CTy) -> u64 {
        mask(ty.bits(self.word()).unwrap_or(64))
    }

    /// The place of a C variable named at another type: `*(double*)&a1` is the
    /// bytes of `a1`, the first of them its low ones.
    ///
    /// # Arguments
    ///
    /// * `e` - The lvalue.
    ///
    /// # Returns
    ///
    /// The place, or `None` for any other lvalue and for a type wider than the
    /// variable, which reads bytes that are none of it.
    fn variable_view(&self, e: &Ast) -> Option<Place> {
        let (Ast::Name(name), ty) = viewed(e)? else {
            return None;
        };
        let Variable { ty: own, slot } = self.s.vars.get(name)?;
        match slot {
            Slot::Var(k) if ty.bits(self.word())? <= own.bits(self.word())? => {
                Some(Place::Var(*k, ty))
            }
            Slot::Var(_) | Slot::Mem(_) => None,
        }
    }
}
