//! What the statements of the text do to a byte of the frame, and which
//! bytes of it a successor compares.

use super::super::expr::reach::FramePointers;
use super::super::expr::{Expr, Key};
use super::super::lift::region::Touch;
use super::super::lift::{Callee, Effect, EffectKind};
use super::super::verify::low;
use super::{Function, Replay, cond_exprs, covering, overwritten_first};

/// The addresses a set of bytes lies at, in order, so whether a range holds
/// one of them takes one search.
#[derive(Default)]
pub(super) struct Near(Vec<u64>);

impl Near {
    /// Collects the addresses.
    ///
    /// # Arguments
    ///
    /// * `addresses` - The addresses, in any order, repeats allowed.
    /// * `mask` - The highest address there is.
    pub(super) fn of<'a>(addresses: impl Iterator<Item = &'a u64>, mask: u64) -> Self {
        let mut at: Vec<u64> = addresses.copied().filter(|&x| x <= mask).collect();
        at.sort_unstable();
        Self(at)
    }

    /// Tells whether one of the `n` bytes from `a` on is in the set, the
    /// range running on from zero past the highest address.
    ///
    /// # Arguments
    ///
    /// * `a` - The first byte's address.
    /// * `n` - How many bytes.
    /// * `mask` - The highest address there is.
    fn within(&self, a: u64, n: u64, mask: u64) -> bool {
        let next = self.0.partition_point(|&x| x < a);
        self.0
            .get(next)
            .or_else(|| self.0.first())
            .is_some_and(|x| x.wrapping_sub(a) & mask < n)
    }
}

/// Which bytes of memory each side of a check holds of its own where a
/// block ends, by address.
pub(super) struct Held<'a> {
    /// Tells whether the text wrote a byte.
    pub(super) text: &'a dyn Fn(u64) -> bool,
    /// Tells whether a value pending at the block's start covers a byte.
    pub(super) pending: &'a dyn Fn(u64) -> bool,
    /// Tells whether the machine wrote a byte.
    pub(super) machine: &'a dyn Fn(u64) -> bool,
    /// Every byte one of the three answers for.
    pub(super) near: &'a Near,
}

/// Returns what a statement does to the frame byte at `off`, `None` when it
/// leaves it alone.
///
/// A read of a slot or of a computed frame address that may cover the byte
/// reads it. What a callee or an unmodeled instruction does is not told.
///
/// # Arguments
///
/// * `effect` - The statement.
/// * `off` - The byte's frame offset.
/// * `held` - The variables that hold a frame address at the block's entry.
pub(super) fn touched(effect: &Effect, off: i64, held: &FramePointers) -> Option<Touch> {
    let covers = |o: i64, n: u64| off >= o && off.abs_diff(o) < n;
    let mut open: Vec<&Expr> = Vec::new();
    let mut wrote = false;
    match &effect.kind {
        EffectKind::Assign(k, v, bits) => {
            open.push(v);
            if let Key::Slot(o) = k {
                wrote = covers(*o, u64::from(*bits / 8).max(1));
            }
        }
        EffectKind::Store(st) => open.extend([&st.0, &st.2]),
        EffectKind::Branch(c) => cond_exprs(c, &mut open),
        EffectKind::Switch(v) | EffectKind::Jump(v) | EffectKind::Return(Some(v)) => open.push(v),
        EffectKind::Call(c) => {
            if let Callee::Through(t) = &c.callee {
                open.push(t);
            }
            open.extend(c.args.iter().map(|(_, e)| e));
        }
        EffectKind::Return(None) | EffectKind::Unmodeled => {}
    }
    let mut read = false;
    while let Some(e) = open.pop() {
        match e {
            Expr::Deref(a, ty) => {
                read |= match **a {
                    Expr::Sp(o) => covers(o, u64::from(ty.bits() / 8).max(1)),
                    _ => a.frame_base(held).is_some(),
                };
                open.push(a);
            }
            Expr::Var(Key::Slot(o)) => read |= covers(*o, 8),
            Expr::Bin(_, l, r) => open.extend([&**l, &**r]),
            Expr::Un(_, x) | Expr::Sext(x, _) | Expr::Cast(x, ..) | Expr::Bitcast(x, _) => {
                open.push(x);
            }
            Expr::Cond(c) => cond_exprs(c, &mut open),
            Expr::Ternary(c, a, b) => {
                cond_exprs(c, &mut open);
                open.extend([&**a, &**b]);
            }
            Expr::Call(_, args) | Expr::Helper(_, args) => open.extend(args.iter()),
            Expr::Const(_) | Expr::Var(_) | Expr::Str(_) | Expr::Sp(_) | Expr::FConst(..) => {}
        }
    }
    match (read, wrote) {
        (true, true) => Some(Touch::Update),
        (true, false) => Some(Touch::Read),
        (false, true) => Some(Touch::Write),
        (false, false) => None,
    }
}

impl<L: Replay> Function<'_, '_, L> {
    /// Tells whether a statement of the text reads the frame byte at `off`
    /// on some path from the start of a block, before one writes it.
    ///
    /// # Arguments
    ///
    /// * `b` - The block's index.
    /// * `off` - The byte's frame offset.
    pub(super) fn reads_from(&self, b: usize, off: i64) -> bool {
        let mut seen = vec![false; self.succs.len()];
        let mut open = vec![b];
        while let Some(b) = open.pop() {
            if seen.get_mut(b).is_none_or(|s| std::mem::replace(s, true)) {
                continue;
            }
            let (Some(env), Some(effects)) = (self.w.ins.get(b), self.effects.get(b)) else {
                continue;
            };
            match effects.iter().find_map(|e| touched(e, off, &env.pointers)) {
                Some(Touch::Read | Touch::Update) => return true,
                Some(Touch::Write) => {}
                None => open.extend(self.succs.get(b).into_iter().flatten()),
            }
        }
        false
    }
    /// The bytes to compare at a successor of each slot the text names.
    ///
    /// A byte counts where the successor may read it from the slot and a
    /// side holds one of its own: the text wrote it, it was pending and the
    /// successor reads it before writing it, or the machine wrote it over
    /// a store of the block's that is still read.
    ///
    /// # Arguments
    ///
    /// * `(b, s)` - The block's index and the successor's.
    /// * `sp0` - The stack pointer at the function's entry.
    /// * `covered` - The bytes the successor holds a pending value for, as
    ///   addresses and lengths, compared already.
    /// * `held` - What each side holds at the block's end.
    ///
    /// # Returns
    ///
    /// Each slot with any such byte, by offset, with their addresses in
    /// order.
    pub(super) fn slot_bytes(
        &self,
        (b, s): (usize, usize),
        sp0: u64,
        covered: &[(u64, u64)],
        held: &Held<'_>,
    ) -> Vec<(i64, Vec<u64>)> {
        let w = self.w;
        let (Some(inn), Some(sin)) = (w.ins.get(b), w.ins.get(s)) else {
            return Vec::new();
        };
        let mask = low(self.width);
        let defs = w.defs.get(b);
        let defined = |off: i64| {
            defs.is_some_and(|d| covering(d, off).any(|d| w.live.is_live(s, Key::Slot(d))))
        };
        let next = self.effects.get(s).map_or(&[][..], Vec::as_slice);
        let pending_live = |x: u64| {
            inn.slot_bits.iter().any(|(&p, &bits)| {
                let lo = sp0.wrapping_add_signed(p) & mask;
                x.wrapping_sub(lo) & mask < u64::from(bits / 8).max(1)
                    && inn.vals.contains_key(&Key::Slot(p))
                    && w.live.is_live(s, Key::Slot(p))
            })
        };
        let floor = sin.sp.unwrap_or(i64::MIN);
        let mut out = Vec::new();
        for (&o, &n) in self.named {
            if !w.live.is_live(s, Key::Slot(o)) {
                continue;
            }
            let a = sp0.wrapping_add_signed(o) & mask;
            if !held.near.within(a, n, mask) {
                continue;
            }
            let bytes: Vec<u64> = (0i64..)
                .zip(0..n)
                .map(|(i, _)| (o + i, a.wrapping_add_signed(i) & mask))
                .filter(|&(off, x)| {
                    off >= floor
                        && !covered
                            .iter()
                            .any(|&(c, len)| x.wrapping_sub(c) & mask < len)
                        && ((held.text)(x)
                            || ((held.pending)(x)
                                && pending_live(x)
                                && !overwritten_first(next, off, &sin.pointers))
                            || ((held.machine)(x) && defined(off)))
                })
                .map(|(_, x)| x)
                .collect();
            if !bytes.is_empty() {
                out.push((o, bytes));
            }
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::{Near, low};

    /// A range holds an address of the set exactly when one of its bytes
    /// does, over drawn sets and ranges at both widths, the end of the
    /// address space among them.
    ///
    /// # Panics
    ///
    /// When a range near an address leaves it out.
    #[test]
    fn a_range_near_an_address_holds_it() {
        let mut state = 0x9e37_79b9_7f4a_7c15u64;
        let mut draw = |below: u64| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state % below
        };
        let (mut inside, mut outside) = (0, 0);
        for mask in [low(32), low(64)] {
            for _ in 0..4000 {
                let start = mask - 31;
                let mut place = || start.wrapping_add(draw(64)) & mask;
                let a = place();
                let set: Vec<u64> = std::iter::repeat_with(&mut place).take(4).collect();
                let set = &set[..usize::try_from(draw(5)).expect("below five")];
                let n = draw(17);
                let holds = (0..n).any(|i| set.contains(&(a.wrapping_add(i) & mask)));
                assert_eq!(
                    Near::of(set.iter(), mask).within(a, n, mask),
                    holds,
                    "{n} from {a:#x} in {set:x?}"
                );
                if holds {
                    inside += 1;
                } else {
                    outside += 1;
                }
            }
        }
        assert!(inside > 500 && outside > 500, "{inside} {outside}");
        assert!(!Near::of([1 << 32].iter(), low(32)).within(0, 8, low(32)));
    }
}
