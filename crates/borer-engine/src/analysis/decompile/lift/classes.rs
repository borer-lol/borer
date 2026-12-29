//! What a value points at: an object of a class, the thread's TLS array,
//! this module's TLS block or the stack frame.
//!
//! [`Env::classes`], the TLS marks and [`Env::pointers`] are about text
//! variables: a variable points at what the value a statement last assigned
//! it does, and a value still pending for it changes nothing about the reads
//! of the variable already in other values. What a pending value points at is
//! read off the value.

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
    /// Tells whether variable `k` may hold an address into the stack frame
    /// past the edge that nothing says is one, as a value read back from
    /// memory may.
    ///
    /// # Arguments
    ///
    /// * `k` - The variable.
    fn may_hide_pointer(&self, k: Key) -> bool {
        let held = &self.out.pointers;
        match self.assigned.get(&k) {
            Some(v) => held.of(v).is_none() && !v.never_frame(),
            None => !held.holds(k),
        }
    }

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
            None => self.out.classes.get(&k).map(|c| str::to_owned(c)),
        }
    }

    /// Tells whether variable `k` holds past the edge what `marks` lists
    /// the variables of: the value assigned to it there is one, or the
    /// variable held one.
    ///
    /// # Arguments
    ///
    /// * `k` - The variable.
    /// * `marks` - The variables of a state that hold one.
    /// * `is` - Tells whether a value is one.
    fn holds(
        &self,
        k: Key,
        marks: fn(&Env) -> &SharedMap<Key, ()>,
        is: fn(&Env, &Expr) -> bool,
    ) -> bool {
        match self.assigned.get(&k) {
            Some(v) => is(self.out, v),
            None => marks(self.out).contains_key(&k),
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
            Expr::Sp(k) => self.slot_types.get(k).map(|c| str::to_owned(c)),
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
                self.classes.get(&key).map(|c| str::to_owned(c))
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

    /// Forgets the class of the object a text variable points at and that it
    /// holds the TLS array or block.
    ///
    /// # Arguments
    ///
    /// * `k` - The variable.
    pub(super) fn forget_marks(&mut self, k: Key) {
        self.classes.remove(&k);
        self.tls_arrays.remove(&k);
        self.tls_blocks.remove(&k);
    }

    /// Tells whether anything is known of what a variable points at, or a
    /// pending value does: an object's class, the TLS array or the TLS
    /// block.
    ///
    /// # Arguments
    ///
    /// * `ctx` - Per-function state.
    pub(in crate::analysis::decompile) fn knows_object(&self, ctx: &Ctx<'_>) -> bool {
        !(self.classes.is_empty() && self.tls_arrays.is_empty() && self.tls_blocks.is_empty())
            || self.vals.values().any(|v| {
                self.class_of_expr(ctx, v).is_some() || self.is_tls_array(v) || self.is_tls_block(v)
            })
    }

    /// Sets what each variable points at past a join, which is what every
    /// edge leaves it pointing at: an object of a class ([`Edge::class`]),
    /// the TLS array or the TLS block ([`Edge::holds`]).
    ///
    /// A null points at no object, so an edge that assigns one says nothing
    /// against the class the others agree on.
    ///
    /// PERF: the state already holds what every edge leaves a variable none
    /// assigns ([`Env::meet`]), so only the assigned ones are set, and the
    /// maps stay shared with the block before.
    ///
    /// # Arguments
    ///
    /// * `ctx` - Per-function state.
    /// * `edges` - What each predecessor leaves.
    /// * `last` - The state the join had when it was last met, once it may
    ///   lose a fact and never gain one, so that the dataflow ends.
    pub(in crate::analysis::decompile) fn join_objects(
        &mut self,
        ctx: &Ctx<'_>,
        edges: &[Edge<'_>],
        last: Option<&Env>,
    ) {
        let assigned: BTreeSet<Key> = edges
            .iter()
            .flat_map(|edge| edge.assigned.keys().copied())
            .collect();
        for k in assigned {
            let mut classes = edges
                .iter()
                .filter(|edge| edge.assigned.get(&k) != Some(&&Expr::Const(0)))
                .map(|edge| edge.class(ctx, k));
            let class = classes
                .next()
                .flatten()
                .filter(|class| classes.all(|other| other.as_ref() == Some(class)));
            self.forget_marks(k);
            if let Some(class) = class {
                self.classes.insert(k, class.into());
            }
            let every = |marks: fn(&Env) -> &SharedMap<Key, ()>, is: fn(&Env, &Expr) -> bool| {
                edges.iter().all(|edge| edge.holds(k, marks, is))
            };
            if every(|env| &env.tls_arrays, Env::is_tls_array) {
                self.tls_arrays.insert(k, ());
            }
            if every(|env| &env.tls_blocks, Env::is_tls_block) {
                self.tls_blocks.insert(k, ());
            }
        }
        if let Some(last) = last {
            self.classes.meet(&last.classes);
            self.tls_arrays.meet(&last.tls_arrays);
            self.tls_blocks.meet(&last.tls_blocks);
        }
    }

    /// Tells whether the end of the block may change which variables point
    /// into the stack frame, or where: a value the join does not carry is
    /// such an address, or is for a variable that holds one on some path.
    ///
    /// # Arguments
    ///
    /// * `join` - The state at the join.
    pub(in crate::analysis::decompile) fn moves_pointer(&self, join: &Env) -> bool {
        let points = |e: &Expr| e.frame_base(&self.pointers).is_some();
        self.vals.iter().any(|(k, v)| {
            (points(v) || self.pointers.holds(*k) || join.pointers.holds(*k))
                && join.vals.get(k) != Some(v)
        })
    }

    /// Sets which variables point into the stack frame past a join: each one
    /// some edge leaves pointing there, since a store it may read must be
    /// written before the read on that path. One that another edge leaves
    /// something unknown in ([`Edge::may_hide_pointer`]) may land anywhere.
    ///
    /// A block's own temporaries mean nothing past it, and point nowhere.
    ///
    /// # Arguments
    ///
    /// * `edges` - What each predecessor leaves, or `None` when none moves a
    ///   pointer at its end ([`Env::moves_pointer`]), which leaves what
    ///   [`Env::meet`] joined.
    /// * `last` - The state the join had when it was last met, once it may
    ///   gain a pointer and never lose one, so that the dataflow ends.
    pub(in crate::analysis::decompile) fn join_pointers(
        &mut self,
        edges: Option<&[Edge<'_>]>,
        last: Option<&Env>,
    ) {
        if edges.is_some() {
            self.pointers = FramePointers::default();
        }
        for edge in edges.into_iter().flatten() {
            let held = &edge.out.pointers;
            for (k, at) in held.entries() {
                if !edge.assigned.contains_key(&k) {
                    self.pointers.join(k, Some(at));
                }
            }
            for (&k, v) in &edge.assigned {
                self.pointers.join(k, held.of(v));
            }
        }
        let open: Vec<Key> = self
            .pointers
            .entries()
            .map(|(k, _)| k)
            .filter(|&k| edges.into_iter().flatten().any(|e| e.may_hide_pointer(k)))
            .collect();
        for k in open {
            self.pointers.lose_floor(k);
        }
        if let Some(last) = last {
            for (k, at) in last.pointers.entries() {
                self.pointers.join(k, Some(at));
            }
            self.escapes = self.escapes.join(last.escapes);
        }
        let own = |k: &Key| matches!(k, Key::Tmp(id) if *id >= BLOCK_TMP);
        let left: Vec<Key> = self
            .pointers
            .entries()
            .map(|(k, _)| k)
            .filter(own)
            .collect();
        for k in left {
            self.pointers.forget(k);
        }
    }

    /// Tells whether a value is the thread's TLS array: `*(gs + 0x58)` or a
    /// variable holding it.
    ///
    /// # Arguments
    ///
    /// * `e` - The value.
    pub(super) fn is_tls_array(&self, e: &Expr) -> bool {
        is_tls_array_expr(e, &self.tls_arrays)
    }

    /// Tells whether a value is this module's TLS block: the TLS array
    /// indexed by anything, or a variable holding that.
    ///
    /// # Arguments
    ///
    /// * `e` - The value.
    pub(super) fn is_tls_block(&self, e: &Expr) -> bool {
        is_tls_block_expr(e, &self.tls_arrays, &self.tls_blocks)
    }
}

#[cfg(test)]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
mod tests {
    use super::super::{BlockFacts, Pass};
    use super::{Edge, Env, Expr, Key, SharedMap};
    use crate::analysis::decompile::arch::{A32, A64, Lifter, Rv};
    use crate::analysis::decompile::verify::{Rng, function_ctx};
    use crate::analysis::decompile::verify_testing::{AT, image};
    use crate::analysis::{Analysis, Overlay};
    use crate::isa::{a32, a64, rv};
    use crate::program::Arch;

    /// Checks that a call leaves a class to the variables of the registers
    /// the callee preserves and to no other.
    ///
    /// Every register of `changed` and `preserved` holds a `Foo` before the
    /// call.
    ///
    /// # Arguments
    ///
    /// * `arch` - The instruction set.
    /// * `words` - A call, a return, and the callee, a return.
    /// * `changed` - Registers the callee may change.
    /// * `preserved` - Registers it may not.
    fn call_leaves<L: Lifter>(arch: Arch, words: &[u32], changed: &[Key], preserved: &[Key]) {
        let p = image(arch, words);
        let a = Analysis::compute(&p);
        let overlay = Overlay::default();
        let f = a.function(AT).expect("function");
        let mut ctx = function_ctx(&p, &a, &overlay, f);
        let code = L::decode_blocks(&ctx, f);
        let first = f.blocks.iter().position(|b| b.start == AT).expect("block");
        let foo = |keys: &[Key]| {
            let mut held = SharedMap::default();
            for &k in keys {
                held.insert(k, "Foo".into());
            }
            held
        };
        let mut env = Env::unknown();
        env.classes = foo(&[changed, preserved].concat());
        let facts = BlockFacts::default();
        L::exec_block(
            &mut ctx,
            &code[first],
            None,
            &mut env,
            Pass::Dataflow,
            None,
            facts,
        );
        assert_eq!(env.classes, foo(preserved), "{arch:?}");
    }

    /// A join leaves a variable the class and the TLS marks every edge
    /// leaves it, an edge that assigns a null saying nothing of the class,
    /// and once widened none it lacked before.
    #[test]
    fn a_join_keeps_what_every_edge_leaves_a_variable() {
        let p = image(Arch::Arm64, &[0xd65f_03c0]); // ASM: ret
        let a = Analysis::compute(&p);
        let overlay = Overlay::default();
        let f = a.function(AT).expect("function");
        let ctx = function_ctx(&p, &a, &overlay, f);
        let keys = [1, 2, 3, 4].map(|n| Key::A64(a64::Reg::X(n)));
        let mut values = keys.map(Expr::Var).to_vec();
        values.extend([Expr::Const(0), Expr::Const(5)]);
        let mut draw = Rng(0x2545_f491_4f6c_dd1d);
        let mut kept = 0;
        for _ in 0..2000 {
            let [one, two, before] = [(); 3].map(|()| {
                let mut env = Env::unknown();
                for k in keys {
                    match draw.below(4) {
                        0 => env.classes.insert(k, "Bar".into()),
                        1 => env.tls_arrays.insert(k, ()),
                        2 => env.tls_blocks.insert(k, ()),
                        _ => env.classes.insert(k, "Foo".into()),
                    }
                }
                env
            });
            let edges = [&one, &two].map(|out| {
                let assigned = keys.iter().filter_map(|&k| {
                    let v = values.get(draw.below(2 * values.len()))?;
                    Some((k, v))
                });
                let assigned = assigned.collect();
                Edge { out, assigned }
            });
            let last = (draw.below(2) == 0).then_some(&before);
            let mut met = one.clone().meet(&two);
            met.join_objects(&ctx, &edges, last);
            for k in keys {
                let from = |edge: &Edge<'_>| match edge.assigned.get(&k) {
                    Some(Expr::Var(from)) => Some(*from),
                    Some(_) => None,
                    None => Some(k),
                };
                let every = |marks: fn(&Env) -> &SharedMap<Key, ()>| {
                    let marked = |edge: &Edge<'_>| {
                        from(edge).is_some_and(|k| marks(edge.out).contains_key(&k))
                    };
                    edges.iter().all(marked) && last.is_none_or(|l| marks(l).contains_key(&k))
                };
                let marked = [every(|env| &env.tls_arrays), every(|env| &env.tls_blocks)];
                let held = [&met.tls_arrays, &met.tls_blocks].map(|m| m.contains_key(&k));
                assert_eq!(held, marked);
                let null = |edge: &Edge<'_>| edge.assigned.get(&k) == Some(&&Expr::Const(0));
                let mut classes: Vec<_> = edges
                    .iter()
                    .filter(|&edge| !null(edge))
                    .map(|edge| edge.out.classes.get(&from(edge)?))
                    .chain(last.map(|l| l.classes.get(&k)))
                    .collect();
                classes.dedup();
                let agreed = classes.len() == 1 && !edges.iter().all(null);
                let class = classes.first().copied().flatten().filter(|_| agreed);
                assert_eq!(met.classes.get(&k), class);
                kept += usize::from(class.is_some());
            }
        }
        assert!(kept > 100, "{kept} classes kept");
    }

    /// An arm64 call leaves no class to a register it may change.
    #[test]
    fn an_arm64_call_forgets_the_classes_of_the_registers_it_changes() {
        let x = |n| Key::A64(a64::Reg::X(n));
        // ASM: bl 0x1008 ; ret ; ret
        let words = [0x9400_0002, 0xd65f_03c0, 0xd65f_03c0];
        call_leaves::<A64>(Arch::Arm64, &words, &[x(1), x(9)], &[x(19)]);
    }

    /// An A32 call leaves no class to a register it may change.
    #[test]
    fn an_a32_call_forgets_the_classes_of_the_registers_it_changes() {
        let r = |n| Key::A32(a32::Reg::R(n));
        // ASM: bl 0x1008 ; bx lr ; bx lr
        let words = [0xeb00_0000, 0xe12f_ff1e, 0xe12f_ff1e];
        call_leaves::<A32>(Arch::Arm, &words, &[r(1), r(12)], &[r(4)]);
    }

    /// A RISC-V call leaves no class to a register it may change.
    #[test]
    fn a_riscv_call_forgets_the_classes_of_the_registers_it_changes() {
        let x = |n| Key::Rv(rv::Reg::X(n));
        // ASM: jal ra, 0x1008 ; ret ; ret
        let words = [0x0080_00ef, 0x0000_8067, 0x0000_8067];
        call_leaves::<Rv>(Arch::RiscV64, &words, &[x(5), x(11)], &[x(9)]);
    }
}
