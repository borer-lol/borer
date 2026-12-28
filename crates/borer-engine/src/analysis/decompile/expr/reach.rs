//! What a computed frame address may reach: the slots a read through it
//! may read, and the lowest it may land on.

use std::collections::BTreeMap;
use std::sync::Arc;

use super::{Expr, Flags, Key, Op, Ty, UnOp, known_bits, min_opt};
use crate::analysis::decompile::line::ARG_AFTER_CALL;
use crate::isa::x86::Register;

/// One read of the stack frame ([`Expr::reads_frame`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::analysis::decompile) enum FrameRead {
    /// Of the slot at an offset, at a type.
    At(i64, Ty),
    /// Of the slot at an offset, by its name alone.
    Named(i64),
    /// Through a computed address: any slot from an offset up.
    From(i64),
}

/// Where a value may have an address into the stack frame from, the least
/// first ([`Expr::frame_source`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(in crate::analysis::decompile) enum FrameSource {
    /// Nowhere: it is made of parameters, constants, strings, truth values and
    /// the bases of a thread's segments alone.
    Never,
    /// Memory outside the frame, or an argument word a callee changed
    /// ([`ARG_AFTER_CALL`]), which holds such an address only once one was
    /// stored there or handed to a callee.
    Memory,
    /// The frame itself: one of its slots, a register, or its own address.
    Frame,
}

/// Where in the stack frame an address points.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::analysis::decompile) struct FramePointer {
    /// The offset it is based on ([`Expr::frame_base`]).
    base: i64,
    /// The lowest offset it may land on ([`Expr::frame_floor`]), `None` when
    /// it may land anywhere.
    floor: Option<i64>,
    /// The highest offset it may be based on: on one path the address of a
    /// local, on another that of a parameter.
    top: i64,
    /// It was read from a slot on some path, where a callee or a store may
    /// have left a number instead ([`Expr::may_be_number`]).
    from_slot: bool,
}

/// The registers, temporaries and stack slots whose text value is an address
/// into the stack frame, once a statement assigned it: the name alone does not
/// say so.
///
/// A slot is read as a load of a word at its offset ([`Expr::holder`]).
///
/// PERF: the state that holds this is copied for every block, so a copy
/// shares each map until one of the two changes it. The slots, of which a
/// large frame has thousands, are kept apart from the registers and
/// temporaries, which change in every block.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(in crate::analysis::decompile) struct FramePointers {
    /// The registers and temporaries.
    values: Held,
    /// The slots.
    slots: Held,
}

/// Variables, each with where it points.
type Held = Arc<BTreeMap<Key, FramePointer>>;

impl FramePointers {
    /// Returns the variables that hold one, each with where it points.
    pub(in crate::analysis::decompile) fn entries(
        &self,
    ) -> impl Iterator<Item = (Key, FramePointer)> {
        self.values
            .iter()
            .chain(self.slots.iter())
            .map(|(&k, &at)| (k, at))
    }

    /// Returns the slots that hold one, lowest first.
    ///
    /// # Arguments
    ///
    /// * `from` - The offset to look from.
    pub(in crate::analysis::decompile) fn slots(&self, from: i64) -> impl Iterator<Item = i64> {
        self.slots
            .range(Key::Slot(from)..)
            .map_while(|(&k, _)| match k {
                Key::Slot(o) => Some(o),
                Key::Reg(_)
                | Key::Global(..)
                | Key::Tmp(_)
                | Key::Param(_)
                | Key::A64(_)
                | Key::A32(_)
                | Key::Rv(_) => None,
            })
    }

    /// Returns where a value points, `None` when it is no address into the
    /// frame.
    ///
    /// An address below the floor of the one it is computed from may land
    /// anywhere: a loop that steps down would otherwise find a lower floor
    /// on every pass.
    ///
    /// # Arguments
    ///
    /// * `v` - The value.
    pub(in crate::analysis::decompile) fn of(&self, v: &Expr) -> Option<FramePointer> {
        let base = v.frame_base(self)?;
        let steps_below = |lo: i64| {
            v.any_var(&|k| {
                self.get(k)
                    .and_then(|from| from.floor)
                    .is_some_and(|from| lo < from)
            })
        };
        let floor = v.frame_floor(self).filter(|&lo| !steps_below(lo));
        let top = v.frame_ends(self).map_or(base, |(_, top)| top);
        Some(FramePointer {
            base,
            floor,
            top,
            from_slot: v.may_be_number(self),
        })
    }

    /// Tells whether a value may be an address into the frame that nothing
    /// says is one, as one read back from memory may.
    ///
    /// # Arguments
    ///
    /// * `v` - The value.
    pub(in crate::analysis::decompile) fn may_hide(&self, v: &Expr) -> bool {
        self.of(v).is_none() && !v.never_frame()
    }

    /// Tells whether a variable holds one.
    ///
    /// # Arguments
    ///
    /// * `k` - The variable.
    pub(in crate::analysis::decompile) fn holds(&self, k: Key) -> bool {
        self.get(k).is_some()
    }

    /// Returns where the variable an expression reads whole points, `None`
    /// when it is no such read or holds no address into the frame.
    ///
    /// # Arguments
    ///
    /// * `v` - The expression.
    fn held_in(&self, v: &Expr) -> Option<FramePointer> {
        self.get(v.holder()?)
    }

    /// Returns how many variables hold one.
    pub(in crate::analysis::decompile) fn count(&self) -> usize {
        self.values.len() + self.slots.len()
    }

    /// Returns where a variable points.
    ///
    /// # Arguments
    ///
    /// * `k` - The variable.
    fn get(&self, k: Key) -> Option<FramePointer> {
        let part = if matches!(k, Key::Slot(_)) {
            &self.slots
        } else {
            &self.values
        };
        part.get(&k).copied()
    }

    /// Returns the map a variable's address is kept in, to change it.
    ///
    /// # Arguments
    ///
    /// * `k` - The variable.
    fn part_mut(&mut self, k: Key) -> &mut BTreeMap<Key, FramePointer> {
        Arc::make_mut(if matches!(k, Key::Slot(_)) {
            &mut self.slots
        } else {
            &mut self.values
        })
    }

    /// Returns both maps, each beside another state's.
    ///
    /// # Arguments
    ///
    /// * `other` - The other state.
    fn beside<'p>(&'p self, other: &'p FramePointers) -> [(&'p Held, &'p Held); 2] {
        [(&self.values, &other.values), (&self.slots, &other.slots)]
    }

    /// Adds what the variables hold on one more path to a join.
    ///
    /// Of a variable only one path says it points into the frame, the other
    /// may leave an address of the frame it read back from memory, so it may
    /// land anywhere.
    ///
    /// # Arguments
    ///
    /// * `other` - What they hold there.
    pub(in crate::analysis::decompile) fn meet(&mut self, other: &FramePointers) {
        let mut open: Vec<Key> = Vec::new();
        for (mine, theirs) in self.beside(other) {
            if mine != theirs {
                let gone = mine.keys().filter(|k| !theirs.contains_key(k));
                let new = theirs.keys().filter(|k| !mine.contains_key(k));
                open.extend(gone.chain(new));
            }
        }
        self.unite(other);
        for k in open {
            self.lose_floor(k);
        }
    }

    /// Adds where the variables may point on another path
    /// ([`FramePointers::join`]).
    ///
    /// PERF: maps the two share stay shared, and the first path's are taken as
    /// they are.
    ///
    /// # Arguments
    ///
    /// * `other` - What they hold there.
    pub(in crate::analysis::decompile) fn unite(&mut self, other: &FramePointers) {
        if self.count() == 0 {
            self.clone_from(other);
            return;
        }
        let new: Vec<(Key, FramePointer)> = self
            .beside(other)
            .into_iter()
            .filter(|(mine, theirs)| !Arc::ptr_eq(mine, theirs))
            .flat_map(|(_, theirs)| theirs.iter().map(|(&k, &at)| (k, at)))
            .collect();
        for (k, at) in new {
            self.join(k, Some(at));
        }
    }

    /// Lets the address a variable holds land anywhere in the frame.
    ///
    /// # Arguments
    ///
    /// * `k` - The variable.
    pub(in crate::analysis::decompile) fn lose_floor(&mut self, k: Key) {
        if self.get(k).is_some_and(|at| at.floor.is_some())
            && let Some(at) = self.part_mut(k).get_mut(&k)
        {
            at.floor = None;
        }
    }

    /// Adds where a variable may point: on one more path, or at all once
    /// nothing is known of it ([`FramePointers::forget`]).
    ///
    /// A register or a temporary one path read from a slot, and another gave an
    /// address itself, may land anywhere: the slot may hold another address by
    /// then.
    ///
    /// # Arguments
    ///
    /// * `k` - The variable.
    /// * `at` - Where it points there ([`FramePointers::of`]), `None` for no
    ///   address into the frame.
    pub(in crate::analysis::decompile) fn join(&mut self, k: Key, at: Option<FramePointer>) {
        let Some(at) = at else {
            return;
        };
        match k {
            Key::Global(..) | Key::Param(_) => return,
            Key::Reg(_) | Key::Tmp(_) | Key::Slot(_) | Key::A64(_) | Key::A32(_) | Key::Rv(_) => {}
        }
        let held = self.get(k);
        let alike =
            |held: FramePointer| held.from_slot == at.from_slot || matches!(k, Key::Slot(_));
        let joined = held.map_or(at, |held| FramePointer {
            base: held.base.min(at.base),
            floor: (held.floor.zip(at.floor))
                .filter(|_| alike(held))
                .map(|(a, b)| a.min(b)),
            top: held.top.max(at.top),
            from_slot: held.from_slot || at.from_slot,
        });
        if held != Some(joined) {
            self.part_mut(k).insert(k, joined);
        }
    }

    /// Sets where a variable points, once a statement assigned it. One that
    /// points there already changes nothing, and copies no shared map.
    ///
    /// # Arguments
    ///
    /// * `k` - The variable.
    /// * `at` - Where its value points ([`FramePointers::of`]).
    pub(in crate::analysis::decompile) fn set(&mut self, k: Key, at: Option<FramePointer>) {
        if self.get(k) != at {
            self.forget(k);
            self.join(k, at);
        }
    }

    /// Forgets where a variable points, once its text value is another.
    ///
    /// # Arguments
    ///
    /// * `k` - The variable.
    pub(in crate::analysis::decompile) fn forget(&mut self, k: Key) {
        if self.holds(k) {
            self.part_mut(k).remove(&k);
        }
    }

    /// Lets the addresses some slots hold land anywhere in the frame
    /// ([`FramePointers::lose_floor`]).
    ///
    /// # Arguments
    ///
    /// * `written` - Tells whether the slot at an offset is one.
    pub(in crate::analysis::decompile) fn lose_slot_floors(
        &mut self,
        written: impl Fn(i64) -> bool,
    ) {
        let slots: Vec<i64> = self.slots(i64::MIN).filter(|&o| written(o)).collect();
        for o in slots {
            self.lose_floor(Key::Slot(o));
        }
    }

    /// Forgets where the slots point that a store of the frame writes over.
    ///
    /// # Arguments
    ///
    /// * `start` - The offset the store starts at.
    /// * `end` - The offset it ends before.
    /// * `word` - The bytes an address takes.
    /// * `kept` - The offset of the slot it stores by name, which stays as it
    ///   is.
    pub(in crate::analysis::decompile) fn forget_span(
        &mut self,
        start: i64,
        end: i64,
        word: i64,
        kept: Option<i64>,
    ) {
        let written: Vec<Key> = self
            .slots(start.saturating_sub(word - 1))
            .take_while(|&o| o < end)
            .filter(|&o| Some(o) != kept)
            .map(Key::Slot)
            .collect();
        for slot in written {
            self.forget(slot);
        }
    }
}

impl Flags {
    /// Tells whether any operand may read text variable `k`
    /// ([`Expr::may_read`]).
    ///
    /// # Arguments
    ///
    /// * `k` - The variable.
    /// * `held` - The variables that hold a frame address.
    pub(in crate::analysis::decompile) fn may_read(&self, k: Key, held: &FramePointers) -> bool {
        self.any_operand(&|e| e.may_read(k, held))
    }
}

impl Expr {
    /// Returns the variable an expression reads whole: the one it names, or
    /// the slot it loads a word of.
    fn holder(&self) -> Option<Key> {
        match self {
            Expr::Var(k) => Some(*k),
            Expr::Deref(at, Ty::U32 | Ty::U64) => match **at {
                Expr::Sp(o) => Some(Key::Slot(o)),
                _ => None,
            },
            _ => None,
        }
    }

    /// Tells whether the expression may read text variable `k`: it reads
    /// it, or, for a stack slot, reads through a computed frame address at
    /// or below the slot (`*(&local_14 + ebx * 4)` may read any slot from
    /// `local_14` up), which a write of the slot changes as well.
    ///
    /// Only a slot asks for the walk to the base, so a register costs one
    /// walk of the expression.
    ///
    /// # Arguments
    ///
    /// * `k` - The variable.
    /// * `held` - The variables that hold a frame address.
    pub(in crate::analysis::decompile) fn may_read(&self, k: Key, held: &FramePointers) -> bool {
        self.mentions(k)
            || (Expr::base_reads(i64::MIN, k)
                && self
                    .frame_read_base(held)
                    .is_some_and(|b| Expr::base_reads(b, k)))
    }

    /// Returns what the expression may read ([`Expr::may_read`]), for a
    /// caller that asks once and keeps the answer.
    ///
    /// The variables it names are appended to `keys`, in the order
    /// [`Expr::any_var`] visits them and as often; the return is the lowest frame offset it
    /// reads through a computed address from, whose slots
    /// [`Expr::base_reads`] says it may read as well.
    ///
    /// # Arguments
    ///
    /// * `keys` - Where the variables named go.
    /// * `held` - The variables that hold a frame address.
    pub(in crate::analysis::decompile) fn reads(
        &self,
        keys: &mut Vec<Key>,
        held: &FramePointers,
    ) -> Option<i64> {
        let named = std::cell::RefCell::new(std::mem::take(keys));
        self.any_var(&|v| {
            named.borrow_mut().push(v);
            false
        });
        *keys = named.into_inner();
        self.frame_read_base(held)
    }

    /// Tells whether a read through a computed frame address from `base`
    /// up may read variable `k`: a slot at or above the base.
    ///
    /// # Arguments
    ///
    /// * `base` - The lowest frame offset the read starts from.
    /// * `k` - The variable.
    pub(in crate::analysis::decompile) fn base_reads(base: i64, k: Key) -> bool {
        matches!(k, Key::Slot(o) if base <= o)
    }

    /// Tells whether one of the reads the expression makes of the stack
    /// frame satisfies `pred`, in one walk.
    ///
    /// # Arguments
    ///
    /// * `held` - The variables that hold a frame address.
    /// * `pred` - Predicate over a read.
    pub(in crate::analysis::decompile) fn reads_frame(
        &self,
        held: &FramePointers,
        pred: &dyn Fn(FrameRead) -> bool,
    ) -> bool {
        self.any_read(&|read| {
            let Expr::Deref(a, ty) = read else {
                return matches!(read, Expr::Var(Key::Slot(o)) if pred(FrameRead::Named(*o)));
            };
            match **a {
                Expr::Sp(o) => pred(FrameRead::At(o, *ty)),
                _ => a
                    .frame_read_from(held)
                    .is_some_and(|b| pred(FrameRead::From(b))),
            }
        })
    }

    /// Tells whether a load or a variable the expression reads satisfies
    /// `pred`, in one walk.
    ///
    /// # Arguments
    ///
    /// * `pred` - Predicate over the load or the variable.
    pub(in crate::analysis::decompile) fn any_read(&self, pred: &dyn Fn(&Expr) -> bool) -> bool {
        match self {
            Expr::Deref(a, _) => pred(self) || a.any_read(pred),
            Expr::Var(_) => pred(self),
            Expr::Const(_) | Expr::Str(_) | Expr::Sp(_) | Expr::FConst(..) => false,
            Expr::Bin(_, l, r) => l.any_read(pred) || r.any_read(pred),
            Expr::Un(_, e) | Expr::Sext(e, _) | Expr::Cast(e, ..) | Expr::Bitcast(e, _) => {
                e.any_read(pred)
            }
            Expr::Call(_, args) | Expr::Helper(_, args) => args.iter().any(|a| a.any_read(pred)),
            Expr::Cond(c) => c.flags.any_operand(&|e| e.any_read(pred)),
            Expr::Ternary(c, a, b) => {
                c.flags.any_operand(&|e| e.any_read(pred)) || a.any_read(pred) || b.any_read(pred)
            }
        }
    }

    /// The lowest frame offset the expression reads through a computed
    /// address from ([`Expr::frame_floor`]): `k` for `*(&local + x)`, never
    /// for a slot read whole.
    ///
    /// # Arguments
    ///
    /// * `held` - The variables that hold a frame address.
    pub(in crate::analysis::decompile) fn frame_read_base(
        &self,
        held: &FramePointers,
    ) -> Option<i64> {
        match self {
            Expr::Deref(a, _) => match **a {
                Expr::Sp(_) => None,
                _ => min_opt(a.frame_read_from(held), a.frame_read_base(held)),
            },
            Expr::Const(_) | Expr::Str(_) | Expr::Sp(_) | Expr::Var(_) | Expr::FConst(..) => None,
            Expr::Bin(_, l, r) => min_opt(l.frame_read_base(held), r.frame_read_base(held)),
            Expr::Un(_, e) | Expr::Sext(e, _) | Expr::Cast(e, ..) | Expr::Bitcast(e, _) => {
                e.frame_read_base(held)
            }
            Expr::Call(_, args) | Expr::Helper(_, args) => {
                args.iter().filter_map(|a| a.frame_read_base(held)).min()
            }
            Expr::Cond(c) => c.frame_read_base(held),
            Expr::Ternary(c, a, b) => min_opt(
                c.frame_read_base(held),
                min_opt(a.frame_read_base(held), b.frame_read_base(held)),
            ),
        }
    }

    /// The frame offset a computed address is based on: `Sp(k)` alone or a
    /// variable that holds a frame address, plus other terms (`&local_28 +
    /// (eax >> 5) * 4`) or less one (`&local_8 - r2 * 4`), or the lower of a
    /// choice's two arms (`a2 ?: &local_58`, which is the slot when `a2` is
    /// null), or an address with a tag set in its low bits (`&local_28 | 1`)
    /// or rounded down (`&local_28 & ~15`), or a slot that holds one, never
    /// one read out of other memory.
    ///
    /// The address may land below it ([`Expr::frame_floor`]). One frame
    /// address less another is a length (`p - &local_28`), and no address,
    /// unless the other may be a number ([`Expr::may_be_number`]).
    ///
    /// # Arguments
    ///
    /// * `held` - The variables that hold a frame address.
    pub(in crate::analysis::decompile) fn frame_base(&self, held: &FramePointers) -> Option<i64> {
        match self {
            Expr::Sp(k) => Some(*k),
            Expr::Var(_) | Expr::Deref(..) => held.held_in(self).map(|at| at.base),
            Expr::Bin(Op::Add | Op::Or, l, r) => min_opt(l.frame_base(held), r.frame_base(held)),
            Expr::Bin(Op::Sub, l, r) if r.frame_base(held).is_none() || l.outlives(r, held) => {
                l.frame_base(held)
            }
            Expr::Bin(Op::And, l, r) => rounded_down(l, r)?.0.frame_base(held),
            Expr::Ternary(_, a, b) => min_opt(a.frame_base(held), b.frame_base(held)),
            _ => None,
        }
    }

    /// Tells whether a frame address may be a number instead: it was read from
    /// a slot, which a callee or a store may have written unseen.
    ///
    /// # Arguments
    ///
    /// * `held` - The variables that hold a frame address.
    fn may_be_number(&self, held: &FramePointers) -> bool {
        self.any_var(&|k| {
            held.get(k)
                .is_some_and(|at| at.from_slot || matches!(k, Key::Slot(_)))
        })
    }

    /// Tells whether a frame address less another may be an address still, the
    /// other being a number. Of two read from slots nothing says so.
    ///
    /// # Arguments
    ///
    /// * `other` - The one taken off.
    /// * `held` - The variables that hold a frame address.
    fn outlives(&self, other: &Expr, held: &FramePointers) -> bool {
        other.may_be_number(held) && !matches!(self.holder(), Some(Key::Slot(_)))
    }

    /// Returns the lowest frame offset a callee handed the value may reach:
    /// the address it is based on, or the floor of one that steps down.
    ///
    /// An index added to an array's own address (`&local_40 + a1 * 8`)
    /// stays in the array, where one of no known bound taken off it
    /// (`&local_40 - a1 * 8`) may reach any slot. A variable that holds a
    /// frame address with no floor ([`Expr::frame_floor`]) says of no object
    /// it stays in: a loop may have stepped it down past the one it started
    /// from. Nor does an address in a variable once it is encoded
    /// ([`Expr::frame_address`]): the callee may take it apart again. A value
    /// too small to be an address (`p & 7`) hands none on.
    ///
    /// An address loaded from a slot escaped when it was stored there, so the
    /// load alone hands none on. A slot's missing floor says nothing more, as a
    /// callee may have moved the address, until an index steps it down
    /// (`p - 8` in a loop).
    ///
    /// PERF: a value with no frame address has no floor either, so the walk
    /// for one is left out: most values a call or a store names are such.
    ///
    /// # Arguments
    ///
    /// * `held` - The variables that hold a frame address.
    /// * `lowest` - The frame's lowest offset, the stack pointer's, when
    ///   known.
    ///
    /// # Returns
    ///
    /// `None` when the value names no frame address.
    pub(in crate::analysis::decompile) fn frame_escape(
        &self,
        held: &FramePointers,
        lowest: Option<i64>,
    ) -> Option<i64> {
        if matches!(self, Expr::Deref(..)) {
            return None;
        }
        let Some(at) = self.frame_address(held) else {
            return self.min_sp();
        };
        let base = (bound(self) > SMALL).then_some(at);
        let sinks = || {
            let down = counts_down(self, held);
            let named = |k: Key| held.holds(k) && (down || !matches!(k, Key::Slot(_)));
            self.steps_down(held) || self.any_var(&named)
        };
        let floor = match self.frame_floor(held) {
            None if base.is_some() && sinks() => lowest,
            floor => floor,
        };
        min_opt(self.min_sp(), min_opt(base, floor))
    }

    /// Tells whether the address, or one a choice or a path may take, is based
    /// in the caller's part of the frame.
    ///
    /// # Arguments
    ///
    /// * `held` - The variables that hold a frame address.
    /// * `from` - The offset that part starts at.
    pub(in crate::analysis::decompile) fn names_caller(
        &self,
        held: &FramePointers,
        from: i64,
    ) -> bool {
        self.frame_ends(held).is_some_and(|(_, top)| top >= from)
    }

    /// Tells whether an index of no known bound is taken off the frame
    /// address the expression is based on ([`Expr::frame_base`]).
    ///
    /// # Arguments
    ///
    /// * `held` - The variables that hold a frame address.
    fn steps_down(&self, held: &FramePointers) -> bool {
        let based = |e: &Expr| e.frame_base(held).is_some();
        match self {
            Expr::Bin(Op::Sub, l, r) => {
                based(l)
                    && (!based(r) || l.outlives(r, held))
                    && (index(r, held).is_none() || l.steps_down(held))
            }
            Expr::Bin(Op::Add | Op::Or, l, r) => [(l, r), (r, l)]
                .into_iter()
                .any(|(at, by)| based(at) && (negated(by) || at.steps_down(held))),
            Expr::Bin(Op::And, l, r) => {
                rounded_down(l, r).is_some_and(|(at, _)| at.steps_down(held))
            }
            Expr::Ternary(_, a, b) => a.steps_down(held) || b.steps_down(held),
            _ => false,
        }
    }

    /// The lowest frame offset the expression's value can point at, as an
    /// address: `k` for `&local_k + x`, never through a value loaded from
    /// memory other than a slot that holds one.
    ///
    /// # Arguments
    ///
    /// * `held` - The variables that hold a frame address.
    fn frame_address(&self, held: &FramePointers) -> Option<i64> {
        self.frame_ends(held).map(|(lowest, _)| lowest)
    }

    /// The lowest and the highest frame offset the expression's value is based
    /// on as an address ([`Expr::frame_address`]), two where it is a choice.
    ///
    /// # Arguments
    ///
    /// * `held` - The variables that hold a frame address.
    fn frame_ends(&self, held: &FramePointers) -> Option<(i64, i64)> {
        let either = |a: Option<(i64, i64)>, b: Option<(i64, i64)>| {
            a.into_iter()
                .chain(b)
                .reduce(|a, b| (a.0.min(b.0), a.1.max(b.1)))
        };
        match self {
            Expr::Sp(k) => Some((*k, *k)),
            Expr::Var(_) | Expr::Deref(..) => held.held_in(self).map(|at| (at.base, at.top)),
            Expr::Bin(op, l, r) => match (op, l.frame_ends(held), r.frame_ends(held)) {
                (Op::Sub, ends, Some(_)) if ends.is_some() => ends.filter(|_| l.outlives(r, held)),
                (_, l, r) => either(l, r),
            },
            Expr::Un(_, e) | Expr::Sext(e, _) | Expr::Cast(e, ..) | Expr::Bitcast(e, _) => {
                e.frame_ends(held)
            }
            Expr::Ternary(_, a, b) => either(a.frame_ends(held), b.frame_ends(held)),
            Expr::Const(_)
            | Expr::Str(_)
            | Expr::FConst(..)
            | Expr::Call(..)
            | Expr::Helper(..)
            | Expr::Cond(_) => None,
        }
    }

    /// The lowest frame offset a read through the expression as a computed
    /// address reads: any where it has no floor, `None` when it is no frame
    /// address.
    ///
    /// # Arguments
    ///
    /// * `held` - The variables that hold a frame address.
    fn frame_read_from(&self, held: &FramePointers) -> Option<i64> {
        self.frame_address(held)
            .map(|_| self.frame_floor(held).unwrap_or(i64::MIN))
    }

    /// Tells whether the value is no address into this frame, whatever ran
    /// before ([`FrameSource::Never`]).
    pub(in crate::analysis::decompile) fn never_frame(&self) -> bool {
        self.frame_source(&|_| false) == FrameSource::Never
    }

    /// Returns where the value may have an address into this frame from.
    ///
    /// # Arguments
    ///
    /// * `passed` - Tells whether the slot at an offset holds what the caller
    ///   passed there still, or a value that is no such address either.
    pub(in crate::analysis::decompile) fn frame_source(
        &self,
        passed: &dyn Fn(i64) -> bool,
    ) -> FrameSource {
        match self {
            Expr::Const(_)
            | Expr::Str(_)
            | Expr::FConst(..)
            | Expr::Cond(_)
            | Expr::Var(Key::Param(_) | Key::Reg(Register::FS | Register::GS)) => {
                FrameSource::Never
            }
            Expr::Var(Key::Slot(o)) if passed(*o) => FrameSource::Never,
            Expr::Var(_) | Expr::Sp(_) => FrameSource::Frame,
            Expr::Deref(a, _) => match **a {
                Expr::Sp(o) if passed(o) => FrameSource::Never,
                _ => a.frame_source(passed).max(FrameSource::Memory),
            },
            Expr::Bin(_, a, b) | Expr::Ternary(_, a, b) => {
                a.frame_source(passed).max(b.frame_source(passed))
            }
            Expr::Un(_, e) | Expr::Sext(e, _) | Expr::Cast(e, ..) | Expr::Bitcast(e, _) => {
                e.frame_source(passed)
            }
            Expr::Call(name, _) if name == ARG_AFTER_CALL => FrameSource::Memory,
            Expr::Call(_, args) | Expr::Helper(_, args) => args
                .iter()
                .map(|e| e.frame_source(passed))
                .max()
                .unwrap_or(FrameSource::Never),
        }
    }

    /// Tells whether a frame address is a choice, alone or with an index:
    /// the arm taken may be another address, which no floor bounds.
    ///
    /// # Arguments
    ///
    /// * `held` - The variables that hold a frame address.
    pub(in crate::analysis::decompile) fn chooses_frame(&self, held: &FramePointers) -> bool {
        match self {
            Expr::Ternary(..) => self.frame_address(held).is_some(),
            Expr::Bin(Op::Add | Op::Or | Op::Sub | Op::And, l, r) => {
                l.chooses_frame(held) || r.chooses_frame(held)
            }
            _ => false,
        }
    }

    /// Returns the lowest frame offset an address reaches where an index added
    /// to it only steps up: an array's own address stays in the array, however
    /// large the index (`&local_40 + a1 * 8`).
    ///
    /// The index is taken so although nothing says it is not negative, which
    /// [`Expr::frame_floor`] does not do; one that takes a frame address off
    /// is the distance to some other object. One whose shape says it may step
    /// down ([`counts_down`]), or that reads a variable that holds a frame
    /// address, may reach anywhere. A variable that counts up from below zero
    /// (`v[i + 1]` from `i = -1`) does not show it: its reads start lower
    /// than this says, so only a slot known to be no part of the array may be
    /// told apart by it.
    ///
    /// # Arguments
    ///
    /// * `held` - The variables that hold a frame address.
    ///
    /// # Returns
    ///
    /// `None` when the address may land anywhere or is no frame address.
    pub(in crate::analysis::decompile) fn frame_start(&self, held: &FramePointers) -> Option<i64> {
        let up = |by: &Expr| !counts_down(by, held) && !by.any_var(&|k| held.holds(k));
        match self {
            Expr::Bin(Op::Add | Op::Or, l, r) => match (l.frame_base(held), r.frame_base(held)) {
                (Some(_), None) if up(r) => l.frame_start(held),
                (None, Some(_)) if up(l) => r.frame_start(held),
                (Some(_) | None, Some(_) | None) => None,
            },
            _ => self.frame_floor(held),
        }
    }

    /// Returns the lowest frame offset a frame address may land on: its base,
    /// less an index subtracted from it.
    ///
    /// An index whose bits are bounded below `2^31` (a byte loaded, masked,
    /// scaled by a constant) only reaches up from the base it is added to,
    /// and no further down than its bound from one it is subtracted from
    /// (`&local_8 - (a3 & 1) * 4`), and rounding takes at most the bits it
    /// clears off (`&local_8 & ~15`). A choice lands no lower than its
    /// arms do, less one that is no frame address (`a2 ?: &local_58`), unless
    /// one arm alone was read from a slot ([`FramePointers::join`]).
    ///
    /// # Arguments
    ///
    /// * `held` - The variables that hold a frame address.
    ///
    /// # Returns
    ///
    /// `None` when the address may land anywhere: its index is not provably
    /// small, so it may be negative (`&local_88 + (int64_t)a4 * 16`) or wrap
    /// the address space (`&local_418 + rcx * 8` for an `rcx` near `2^61`),
    /// or it is no frame address.
    pub(in crate::analysis::decompile) fn frame_floor(&self, held: &FramePointers) -> Option<i64> {
        match self {
            Expr::Sp(k) => Some(*k),
            Expr::Var(_) | Expr::Deref(..) => held.held_in(self)?.floor,
            Expr::Bin(Op::Add | Op::Or, l, r) => match (index(l, held), index(r, held)) {
                (None, Some(_)) => l.frame_floor(held),
                (Some(_), None) => r.frame_floor(held),
                (Some(_), Some(_)) | (None, None) => None,
            },
            Expr::Bin(Op::Sub, l, r) => l.frame_floor(held)?.checked_sub(index(r, held)?),
            Expr::Bin(Op::And, l, r) => {
                let (at, cleared) = rounded_down(l, r)?;
                at.frame_floor(held)?.checked_sub(cleared)
            }
            Expr::Ternary(_, a, b) => {
                let read =
                    [a, b].map(|arm| arm.frame_address(held).map(|_| arm.may_be_number(held)));
                if matches!(read, [Some(a), Some(b)] if a != b) {
                    return None;
                }
                let low = |arm: &Expr| {
                    if arm.never_frame() {
                        Some(None)
                    } else {
                        arm.frame_floor(held).map(Some)
                    }
                };
                min_opt(low(a)?, low(b)?)
            }
            Expr::Const(_)
            | Expr::Str(_)
            | Expr::FConst(..)
            | Expr::Bin(..)
            | Expr::Un(..)
            | Expr::Sext(..)
            | Expr::Cast(..)
            | Expr::Bitcast(..)
            | Expr::Call(..)
            | Expr::Helper(..)
            | Expr::Cond(_) => None,
        }
    }
}

/// Largest index that cannot wrap an address around.
const SMALL: u64 = 1 << 31;

/// Returns an upper bound of an expression's unsigned value, all ones when
/// none is known.
///
/// # Arguments
///
/// * `e` - The expression.
fn bound(e: &Expr) -> u64 {
    match e {
        Expr::Bin(Op::Mul, l, r) => match (&**l, &**r) {
            (x, Expr::Const(c)) | (Expr::Const(c), x) => bound(x).saturating_mul(*c),
            _ => u64::MAX,
        },
        Expr::Bin(Op::Shl, x, s) => match **s {
            Expr::Const(s) if s < 64 => bound(x).saturating_mul(1 << s),
            _ => u64::MAX,
        },
        Expr::Bin(Op::Add, l, r) => bound(l).saturating_add(bound(r)),
        _ => known_bits(e),
    }
}

/// Returns the bound of an index, when it is small and no frame address.
///
/// # Arguments
///
/// * `e` - The index.
/// * `held` - The variables that hold a frame address.
fn index(e: &Expr, held: &FramePointers) -> Option<i64> {
    if e.frame_address(held).is_some() {
        return None;
    }
    i64::try_from(bound(e).min(SMALL + 1))
        .ok()
        .filter(|b| b.unsigned_abs() <= SMALL)
}

/// Returns what a mask rounds down, with the most it takes off: the low bits
/// it clears, of a 32-bit address or a 64-bit one.
///
/// # Arguments
///
/// * `l` - The mask's left operand.
/// * `r` - Its right operand.
///
/// # Returns
///
/// `None` when neither operand is a constant that keeps an address's high
/// bits: such a mask gives an offset (`p & 7`), and no address.
fn rounded_down<'e>(l: &'e Expr, r: &'e Expr) -> Option<(&'e Expr, i64)> {
    let ((e, Expr::Const(m)) | (Expr::Const(m), e)) = (l, r) else {
        return None;
    };
    let width = if *m >> 32 == 0 { 32 } else { 64 };
    let cleared = !m & super::mask_bits(width);
    i64::try_from(cleared)
        .ok()
        .filter(|_| cleared < SMALL)
        .map(|cleared| (e, cleared))
}

/// Tells whether an index may be below zero by its shape: a constant that
/// wraps, a complement, a difference (`8 - i`), or a sum or product with one
/// of those.
///
/// What a frame address is taken off is no index but a distance, unless it may
/// be a number.
///
/// # Arguments
///
/// * `e` - The index.
/// * `held` - The variables that hold a frame address.
fn counts_down(e: &Expr, held: &FramePointers) -> bool {
    match e {
        Expr::Const(c) => *c > SMALL,
        Expr::Bin(Op::Sub, _, r) => r.frame_address(held).is_none() || r.may_be_number(held),
        Expr::Un(UnOp::Neg | UnOp::Not, _) => true,
        Expr::Bin(Op::Add | Op::Or | Op::Mul | Op::Shl, l, r) | Expr::Ternary(_, l, r) => {
            counts_down(l, held) || counts_down(r, held)
        }
        Expr::Sext(e, _) | Expr::Cast(e, ..) | Expr::Bitcast(e, _) => counts_down(e, held),
        Expr::Bin(..)
        | Expr::Un(..)
        | Expr::Var(_)
        | Expr::Sp(_)
        | Expr::Str(_)
        | Expr::FConst(..)
        | Expr::Deref(..)
        | Expr::Call(..)
        | Expr::Helper(..)
        | Expr::Cond(_) => false,
    }
}

/// Tells whether an index is a negated value, scaled or not: added to an
/// address, it only takes it down.
///
/// # Arguments
///
/// * `e` - The index.
fn negated(e: &Expr) -> bool {
    match e {
        Expr::Un(UnOp::Neg, _) => true,
        Expr::Bin(Op::Mul | Op::Shl, x, by) => matches!(**by, Expr::Const(_)) && negated(x),
        _ => false,
    }
}

#[cfg(test)]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
mod tests {
    use super::{ARG_AFTER_CALL, Expr, FramePointer, FramePointers, Key, Op, Ty, UnOp};
    use crate::analysis::decompile::expr::{CastKind, Cc, Cond, Flags, IntCast};
    use crate::analysis::decompile::helper::Helper;
    use crate::isa::x86::ConditionCode;

    /// What a call left in a stack word may be a frame address the callee was
    /// passed, though the name's own arguments are constants.
    #[test]
    fn a_word_a_callee_changed_may_be_a_frame_address() {
        let call = |name: &str| Expr::Call(name.to_owned(), vec![Expr::Const(0x40_1009)]);
        assert!(call("f").never_frame());
        assert!(!call(ARG_AFTER_CALL).never_frame());
    }

    /// A value with no frame address has no floor, whatever its operators:
    /// [`Expr::frame_escape`] asks for none there.
    #[test]
    fn a_value_with_no_frame_address_has_no_floor() {
        /// The operators joined with: those [`Expr::frame_floor`] reads
        /// through, and others.
        const OPS: [Op; 9] = [
            Op::Add,
            Op::Or,
            Op::Sub,
            Op::And,
            Op::Mul,
            Op::Shl,
            Op::Shr(64),
            Op::Sar,
            Op::Xor,
        ];
        let mut held = FramePointers::default();
        for (n, floor) in [(1, Some(-40)), (2, None)] {
            let at = FramePointer {
                base: -32,
                floor,
                top: -32,
                from_slot: false,
            };
            held.join(Key::Tmp(n), Some(at));
        }
        let leaves = [
            Expr::Sp(-16),
            Expr::Var(Key::Tmp(1)),
            Expr::Var(Key::Tmp(2)),
            Expr::Var(Key::Param(0)),
            Expr::Const(4),
            Expr::Const(!15),
            Expr::deref(Expr::Sp(-16), Ty::U64),
        ];
        let joined = |l: &Expr, r: &Expr| -> Vec<Expr> {
            let (l, r) = (Box::new(l.clone()), Box::new(r.clone()));
            let cond = Cond {
                cc: Cc(ConditionCode::e),
                flags: Flags::Unknown,
            };
            let compared = Cond {
                cc: Cc(ConditionCode::e),
                flags: Flags::Cmp((*l).clone(), (*r).clone(), 64),
            };
            let args = vec![(*l).clone(), (*r).clone()];
            let mut all = vec![
                Expr::Un(UnOp::Neg, l.clone()),
                Expr::Sext(l.clone(), 32),
                Expr::Cast(l.clone(), Ty::U32, CastKind::Int(IntCast::Trunc)),
                Expr::Bitcast(l.clone(), Ty::F64),
                Expr::Deref(l.clone(), Ty::U64),
                Expr::Cond(Box::new(compared)),
                Expr::Call("pshufb".to_owned(), args.clone()),
                Expr::Helper(Helper::UMin, args),
                Expr::Ternary(Box::new(cond), l.clone(), r.clone()),
            ];
            all.extend(OPS.map(|op| Expr::Bin(op, l.clone(), r.clone())));
            all
        };
        let pairs = |ls: &[Expr], rs: &[Expr]| -> Vec<Expr> {
            let each = ls.iter().flat_map(|l| rs.iter().map(move |r| (l, r)));
            each.flat_map(|(l, r)| joined(l, r)).collect()
        };
        let small = pairs(&leaves, &leaves);
        let mut without = 0;
        let mut check = |all: &[Expr]| {
            for e in all.iter().filter(|e| e.frame_address(&held).is_none()) {
                without += 1;
                assert_eq!(e.frame_floor(&held), None, "{e:?}");
            }
        };
        check(&leaves);
        check(&small);
        for (s, l) in small
            .iter()
            .flat_map(|s| leaves.iter().map(move |l| (s, l)))
        {
            check(&joined(s, l));
            check(&joined(l, s));
        }
        assert!(without > 1000, "{without}");
    }
}
