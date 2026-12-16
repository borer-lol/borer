//! Accesses to the stack frame through a computed address.
//!
//! Such an access may touch many slots at once, so the values still pending
//! for them are written out before it.

use super::*;

impl Exec<'_, '_> {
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
        if writes {
            let word = self.ctx.conv.word;
            let held: Vec<i64> = self.env.slot_types.keys().copied().collect();
            for o in held
                .into_iter()
                .filter(|o| covers(*o, o.saturating_add(word)))
            {
                self.forget_interface(o);
            }
        }
        let stores: Vec<i64> = self
            .env
            .slot_bits
            .iter()
            .filter(|(o, bits)| covers(**o, **o + i64::from(**bits / 8).max(1)))
            .map(|(o, _)| *o)
            .collect();
        if self.ctx.symbolic_only {
            if writes {
                for o in stores {
                    self.env.vals.remove(&Key::Slot(o));
                    self.env.slot_bits.remove(&o);
                }
            }
            return;
        }
        for &o in &stores {
            self.materialize(Key::Slot(o), &mut Vec::new(), None);
        }
        if !writes {
            return;
        }
        let reads =
            |e: &Expr| e.any_var(&|k| matches!(k, Key::Slot(o) if covers(o, o + SLOT_BYTES_MAX)));
        let readers: Vec<Key> = self
            .env
            .vals
            .iter()
            .filter(|(k, v)| !matches!(k, Key::Slot(o) if stores.contains(o)) && reads(v))
            .map(|(k, _)| *k)
            .collect();
        for r in readers {
            if self.dead_reg(r) {
                self.forget_dead(r);
            } else {
                self.materialize(r, &mut Vec::new(), None);
            }
        }
        self.protect_flags(&reads);
        for o in stores {
            self.env.vals.remove(&Key::Slot(o));
            self.env.slot_bits.remove(&o);
        }
    }
}
