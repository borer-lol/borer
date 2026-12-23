//! Accesses to the stack frame that reach past one slot: through a computed
//! address, or over the bytes of slots at other offsets.
//!
//! Such an access may touch many slots at once, so the values still pending
//! for them are written out before it.

use std::ops::Bound;

use super::*;

/// Returns how many bytes an access of `bits` bits spans, at least one.
///
/// # Arguments
///
/// * `bits` - The width in bits.
pub(super) fn bytes_of(bits: u8) -> i64 {
    i64::from(bits / 8).max(1)
}

/// Tells whether two stack accesses overlap.
///
/// # Arguments
///
/// * `a` - Offset of the first access.
/// * `a_bytes` - Its length in bytes.
/// * `b` - Offset of the second access.
/// * `b_bytes` - Its length in bytes.
pub(super) fn ranges_overlap(a: i64, a_bytes: i64, b: i64, b_bytes: i64) -> bool {
    a < b.saturating_add(b_bytes) && b < a.saturating_add(a_bytes)
}

impl Exec<'_, '_> {
    /// Accounts for the bytes a load of a slot reads past the
    /// [`SLOT_BYTES_MAX`] its value says: the stores pending there are
    /// written out, slot liveness sees them read, and the load's length is
    /// kept for a store that overwrites them ([`Env::wide_reads`]).
    ///
    /// # Arguments
    ///
    /// * `k` - The slot's offset.
    /// * `bytes` - The load's length, more than [`SLOT_BYTES_MAX`].
    pub(super) fn read_past_slot(&mut self, k: i64, bytes: i64) {
        let past = Expr::Sp(k.saturating_add(SLOT_BYTES_MAX));
        let len = Expr::Const((bytes - SLOT_BYTES_MAX).cast_unsigned());
        self.settle_frame_region(&past, Some(&len), false, false);
        let widest = self.env.wide_reads.entry(k).or_default();
        *widest = bytes.max(*widest);
    }

    /// Writes out every value that reads bytes a store to a slot is about
    /// to overwrite through another offset than the slot's.
    ///
    /// The store stays pending, and writing it out protects the readers of
    /// the slot it names ([`Exec::protect_readers`]), not a read of its
    /// bytes at another offset: `mov eax, [rsp+0xc]` before `mov [rsp+8],
    /// rcx` would read the new bytes.
    ///
    /// # Arguments
    ///
    /// * `k` - The slot's offset.
    /// * `bytes` - The store's length.
    /// * `writes_out` - Whether the store writes other pending stores out.
    /// * `stored` - The stored value, where it has a model, and its type:
    ///   copied into a temporary when it reads a variable that may be
    ///   written out, or bytes it overwrites.
    pub(super) fn settle_overwritten(
        &mut self,
        k: i64,
        bytes: i64,
        writes_out: bool,
        stored: Option<(&mut Expr, Ty)>,
    ) {
        let wide = self.env.wide_reads.clone();
        let word = self.ctx.conv.word;
        let length = |o: i64, ty: Option<Ty>| match ty {
            Some(Ty::U128) => wide.get(&o).copied().unwrap_or(SLOT_BYTES_MAX),
            Some(ty) => bytes_of(ty.bits()),
            None => word,
        };
        let reads = |e: &Expr| {
            e.reads_slot(&|o, ty| o != k && ranges_overlap(o, length(o, ty), k, bytes))
                || e.frame_read_base()
                    .is_some_and(|b| b > k && b < k.saturating_add(bytes))
        };
        let settles = !self.ctx.symbolic_only;
        let readers: Vec<Key> = self
            .env
            .vals
            .iter()
            .filter(|(r, e)| settles && **r != Key::Slot(k) && reads(e))
            .map(|(r, _)| *r)
            .collect();
        let pending = self.pending(writes_out || !readers.is_empty());
        if let Some((v, ty)) = stored
            && (pending.iter().any(|r| v.may_read(*r)) || (settles && reads(v)))
        {
            *v = self.tmp_of(v, ty);
        }
        self.write_out_readers(readers);
        if settles {
            self.protect_flags(&reads);
        }
    }

    /// The frame offset a computed address is based on: `Sp(k)` alone or
    /// plus other terms (`&local_28 + (eax >> 5) * 4`), or the lower of a
    /// choice's two arms (`a2 ?: &local_58`, which is the slot when `a2` is
    /// null), never a stack address read out of memory.
    ///
    /// # Arguments
    ///
    /// * `addr` - The address.
    pub(super) fn frame_base(addr: &Expr) -> Option<i64> {
        match addr {
            Expr::Sp(k) => Some(*k),
            Expr::Bin(Op::Add, l, r) => Self::frame_base(l).or_else(|| Self::frame_base(r)),
            Expr::Ternary(_, a, b) => match (Self::frame_base(a), Self::frame_base(b)) {
                (Some(x), Some(y)) => Some(x.min(y)),
                (x, y) => x.or(y),
            },
            _ => None,
        }
    }

    /// Writes out the pending stores of the frame slots an access through
    /// a computed address may touch, and, for a write, every value that
    /// reads one, forgetting what the slots held.
    ///
    /// The slots are text variables while such an access reads or writes
    /// the frame's bytes: a store still pending in the environment would
    /// print after a copy over it and undo the copy (`memcpy(&local_74, p,
    /// 112); local_34 = 0.0;`), a read through the address would miss it,
    /// and a value that reads a slot would read what the write left. A
    /// region at a known slot with a known length covers what it spans; any
    /// other may cover every slot from its base up, or, copying backward,
    /// any slot at all. An address whose index may reach below its base
    /// ([`Expr::reaches_below`]) may cover any slot as well: arm64
    /// `va_arg` reads the register save area below the `__gr_top` it adds
    /// a negative offset to, an x64 `movsxd` index may be negative, and a
    /// word-wide index may wrap. The
    /// verifier's symbolic pass writes nothing out; it forgets what the
    /// written slots held.
    ///
    /// # Arguments
    ///
    /// * `addr` - The access's address: the region's start, or its end when
    ///   copying backward.
    /// * `len` - Its length in bytes, when known.
    /// * `backward` - The direction flag is set: the region ends at `addr`.
    /// * `writes` - The access writes the region.
    pub(in crate::analysis::decompile) fn settle_frame_region(
        &mut self,
        addr: &Expr,
        len: Option<&Expr>,
        backward: bool,
        writes: bool,
    ) {
        let Some(lo) = Self::frame_base(addr) else {
            return;
        };
        let span = match (addr, len, backward) {
            (Expr::Sp(k), Some(Expr::Const(n)), false) => {
                i64::try_from(*n).ok().map(|n| (*k, k.saturating_add(n)))
            }
            _ => None,
        };
        let below = backward || addr.reaches_below();
        if !writes {
            let seen = match span {
                Some((a, b)) => SlotUse::Window(a, b),
                None if below => SlotUse::All,
                None => SlotUse::Window(lo, i64::MAX),
            };
            self.note_frame_read(seen);
        }
        let covers = |o: i64, end: i64| match span {
            Some((a, b)) => o < b && a < end,
            None => below || end > lo,
        };
        let stored = |o: i64, bits: u8| covers(o, o.saturating_add(bytes_of(bits)));
        let first = match span {
            None if below => i64::MIN,
            _ => lo.saturating_sub(bytes_of(u8::MAX)),
        };
        let end = span.map_or(Bound::Included(i64::MAX), |(_, b)| Bound::Excluded(b));
        let range = (Bound::Included(first), end);
        if writes {
            let word = self.ctx.conv.word;
            let held: Vec<i64> = self
                .env
                .slot_types
                .range(range)
                .filter_map(|(&o, _)| covers(o, o.saturating_add(word)).then_some(o))
                .collect();
            for o in held {
                self.forget_interface(o);
            }
        }
        self.write_out_slots(first, end, &stored);
        if !writes {
            return;
        }
        let stores: Vec<i64> = self
            .env
            .slot_bits
            .range(range)
            .filter(|(o, bits)| stored(**o, **bits))
            .map(|(o, _)| *o)
            .collect();
        if self.ctx.symbolic_only {
            for o in stores {
                self.env.vals.remove(&Key::Slot(o));
                self.env.slot_bits.remove(&o);
            }
            return;
        }
        let wide = self.env.wide_reads.clone();
        let length = |o: i64| wide.get(&o).copied().unwrap_or(SLOT_BYTES_MAX);
        let reads = |e: &Expr| {
            e.any_var(&|k| matches!(k, Key::Slot(o) if covers(o, o.saturating_add(length(o)))))
        };
        let readers: Vec<Key> = self
            .env
            .vals
            .iter()
            .filter(|(k, v)| {
                !matches!(k, Key::Slot(o) if stores.binary_search(o).is_ok()) && reads(v)
            })
            .map(|(k, _)| *k)
            .collect();
        self.write_out_readers(readers);
        self.protect_flags(&reads);
        for o in stores {
            self.env.vals.remove(&Key::Slot(o));
            self.env.classes.remove(&Key::Slot(o));
            self.env.slot_bits.remove(&o);
        }
    }

    /// Writes out each stored slot from `first` up to `end` that still
    /// holds a value not written, lowest first.
    ///
    /// Writing one slot out may leave or settle the value of another, so
    /// the next is looked up after each. A slot already written out costs
    /// nothing, and the look-ups pass only the pending slots between `first`
    /// and `end`, so reads of one frame cost its stores once, not once each,
    /// and a pending slot further below an access's base than the widest
    /// store, or at or past its end, costs that access nothing.
    ///
    /// # Arguments
    ///
    /// * `first` - The lowest offset a stored slot may start at: `stored`
    ///   keeps no slot below it, whatever the slot's width.
    /// * `end` - The end of the offsets a stored slot may start at, past
    ///   which `stored` keeps none either.
    /// * `stored` - Which slots, by offset and the width in bits stored.
    fn write_out_slots(&mut self, first: i64, end: Bound<i64>, stored: &impl Fn(i64, u8) -> bool) {
        if self.ctx.symbolic_only {
            return;
        }
        let end = end.map(Key::Slot);
        let mut from = Some(first);
        while let Some(at) = from {
            let pending = self
                .env
                .vals
                .range((Bound::Included(Key::Slot(at)), end))
                .find_map(|(k, _)| {
                    let Key::Slot(o) = *k else { return None };
                    let bits = *self.env.slot_bits.get(&o)?;
                    stored(o, bits).then_some(o)
                });
            if let Some(o) = pending {
                self.materialize(Key::Slot(o), &mut Vec::new(), None);
            }
            from = pending.and_then(|o| o.checked_add(1));
        }
    }
}
