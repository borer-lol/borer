//! The class of the object a value points at.
//!
//! [`Env::classes`] is about text variables: the class a variable has is
//! the one of the value a statement last assigned it, and a value still
//! pending for it changes nothing about the reads of the variable already
//! in other values. The class of a pending value is read off the value.

use super::*;
use crate::analysis::sdk;

/// What a block leaves over the edge to a join.
pub(in crate::analysis::decompile) struct Edge<'e> {
    /// The state the block ends in.
    pub(in crate::analysis::decompile) out: &'e Env,
    /// The variables the block assigns at its end, each with the value it
    /// writes; every other pending value leaves its variable as it was.
    pub(in crate::analysis::decompile) assigned: BTreeMap<Key, &'e Expr>,
}

impl Edge<'_> {
    /// Returns the class variable `k` has past the edge: the one of the
    /// value assigned to it there, or the one it had.
    ///
    /// # Arguments
    ///
    /// * `ctx` - Per-function state.
    /// * `k` - The variable.
    fn class(&self, ctx: &Ctx<'_>, k: Key) -> Option<String> {
        match self.assigned.get(&k) {
            Some(v) => self.out.class_of_expr(ctx, v),
            None => self.out.classes.get(&k).cloned(),
        }
    }
}

impl Env {
    /// Returns the class of the object a value points at: a variable's class
    /// ([`Env::class_of_key`]), for a local's address the type of the object
    /// stored there and for the local's word the pointee of that smart
    /// pointer, for the word a smart-pointer variable holds
    /// (`*(word*)ptr` with `ptr` a `Core::Ptr<T>`) the class `T`, for the
    /// address of a field of a class-typed variable the embedded object's
    /// type, or for a word loaded from such a field the field's hinted class
    /// (the pointee of an embedded smart pointer included).
    ///
    /// # Arguments
    ///
    /// * `ctx` - Per-function state.
    /// * `e` - The value.
    pub(super) fn class_of_expr(&self, ctx: &Ctx<'_>, e: &Expr) -> Option<String> {
        match e {
            Expr::Var(k) => self.class_of_key(ctx, *k).or_else(|| match k {
                Key::Slot(o) => self.held_class(*o),
                _ => None,
            }),
            Expr::Sp(k) => self.slot_types.get(k).cloned(),
            Expr::Bin(Op::Add, a, b) => match (&**a, &**b) {
                (Expr::Var(k), Expr::Const(off)) => {
                    let c = self.class_of_key(ctx, *k)?;
                    ctx.analysis.classes.field_types.get(&(c, *off)).cloned()
                }
                _ => None,
            },
            Expr::Deref(inner, _) => match &**inner {
                Expr::Sp(k) => self.held_class(*k),
                Expr::Var(k) => {
                    let c = self.class_of_key(ctx, *k)?;
                    smart_pointee(&c)
                        .map(str::to_owned)
                        .or_else(|| ctx.analysis.classes.field_hints.get(&(c, 0)).cloned())
                }
                Expr::Bin(Op::Add, a, b) => match (&**a, &**b) {
                    (Expr::Var(k), Expr::Const(off)) => {
                        let c = self.class_of_key(ctx, *k)?;
                        let key = (c, *off);
                        ctx.analysis
                            .classes
                            .field_hints
                            .get(&key)
                            .cloned()
                            .or_else(|| {
                                smart_pointee(ctx.analysis.classes.field_types.get(&key)?)
                                    .map(str::to_owned)
                            })
                    }
                    _ => None,
                },
                _ => None,
            },
            _ => None,
        }
    }

    /// Returns the class of the object variable `key` points at: a declared
    /// parameter class, a class carried from a call result, or the class a
    /// constructor registered at a TLS slot or global.
    ///
    /// # Arguments
    ///
    /// * `ctx` - Per-function state.
    /// * `key` - The variable.
    fn class_of_key(&self, ctx: &Ctx<'_>, key: Key) -> Option<String> {
        match key {
            Key::Param(i) => ctx.param_class.get(&i).cloned(),
            Key::Reg(_) | Key::Slot(_) | Key::A64(_) | Key::A32(_) | Key::Rv(_) => {
                self.classes.get(&key).cloned()
            }
            Key::Global(addr, _) => match crate::analysis::decompile::expr::tls_slot(addr) {
                Some(off) => ctx.analysis.classes.tls_slots.get(&off).cloned(),
                None => ctx.analysis.classes.global_hints.get(&addr).cloned(),
            },
            Key::Tmp(_) => None,
        }
    }

    /// Returns the class of the object the word stack slot `slot` holds
    /// points at, from the type the slot's object was given
    /// ([`Env::slot_types`]): `T` for a smart pointer `X<T>`, `Iface` for
    /// an `Iface *`.
    ///
    /// # Arguments
    ///
    /// * `slot` - The slot's offset.
    fn held_class(&self, slot: i64) -> Option<String> {
        let ty = self.slot_types.get(&slot)?;
        smart_pointee(ty)
            .or_else(|| sdk::pointed_interface(ty, 1).map(|i| i.name))
            .map(str::to_owned)
    }

    /// Tells whether the class of any object is known: of one a variable
    /// points at, or of one a pending value does.
    ///
    /// # Arguments
    ///
    /// * `ctx` - Per-function state.
    pub(in crate::analysis::decompile) fn knows_class(&self, ctx: &Ctx<'_>) -> bool {
        !self.classes.is_empty()
            || self
                .vals
                .values()
                .any(|v| self.class_of_expr(ctx, v).is_some())
    }

    /// Sets the class each variable has past a join: the one every edge
    /// leaves it with ([`Edge::class`]).
    ///
    /// A null points at no object, so an edge that assigns one says nothing
    /// against the class the others agree on.
    ///
    /// # Arguments
    ///
    /// * `ctx` - Per-function state.
    /// * `edges` - What each predecessor leaves.
    /// * `last` - The state the join had when it was last met, once it may
    ///   lose a class and never gain one, so that the dataflow ends.
    pub(in crate::analysis::decompile) fn join_classes(
        &mut self,
        ctx: &Ctx<'_>,
        edges: &[Edge<'_>],
        last: Option<&Env>,
    ) {
        let Some(first) = edges.first() else { return };
        self.classes = first
            .out
            .classes
            .keys()
            .chain(first.assigned.keys())
            .filter_map(|&k| {
                let mut classes = edges
                    .iter()
                    .filter(|edge| edge.assigned.get(&k) != Some(&&Expr::Const(0)))
                    .map(|edge| edge.class(ctx, k));
                let class = classes.next()??;
                classes
                    .all(|other| other.as_ref() == Some(&class))
                    .then_some((k, class))
            })
            .filter(|(k, class)| last.is_none_or(|l| l.classes.get(k) == Some(class)))
            .collect();
    }
}
