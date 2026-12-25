//! What the statements of the text do to one byte of the frame.

use super::super::expr::reach::FramePointers;
use super::super::expr::{Expr, Key};
use super::super::lift::region::Touch;
use super::super::lift::{Callee, Effect, EffectKind};
use super::{Function, Replay, cond_exprs};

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
}
