//! The variables a block writes out for its successors, held to a question
//! per value.

use std::sync::Arc;

use super::super::{Env, Expr, Key, Live, SlotLive, forget_assigned, phi_keys};
use super::{KEYS, drawn_env, drawn_value, forget_assigned_plain};
use crate::analysis::decompile::lanes::Lanes;
use crate::analysis::decompile::verify::Rng;

/// Draws a state another holds most of: it, a write to it, or one of its
/// own.
///
/// # Arguments
///
/// * `draw` - The generator.
/// * `env` - The other state.
fn drawn_near(draw: &mut Rng, env: &Env) -> Env {
    let mut near = env.clone();
    match draw.below(3) {
        0 => near.vals.insert(draw.pick(&KEYS), drawn_value(draw, 1)),
        1 => near = drawn_env(draw),
        _ => {}
    }
    near
}

/// The phis are the values some successor that has run reads and does not
/// hold, each once and in order, the state being met standing in for its
/// block's own; and what that state forgets for them is what the plain
/// scans forget, where the two states share entries as well.
#[test]
fn phi_keys_agree_with_asking_each_value() {
    let mut draw = Rng(0x2545_f491_4f6c_dd1d);
    for _ in 0..2000 {
        let out = drawn_env(&mut draw);
        let ins: Vec<Env> = (0..3).map(|_| drawn_near(&mut draw, &out)).collect();
        let met = drawn_near(&mut draw, &out);
        let current = (draw.below(2) == 0).then_some((draw.below(3), &met));
        let processed: Vec<bool> = (0..3).map(|_| draw.below(4) > 0).collect();
        let succs = [draw.below(3), draw.below(3)];
        let live = Live {
            regs: Vec::new(),
            need: Vec::new(),
            slots: Some(Arc::new(SlotLive {
                universe: Arc::new([-48, -40, -32, -24, -16, -8, 8]),
                words: 1,
                live: (0..3).map(|_| draw.next()).collect(),
            })),
            past_calls: None,
            lanes: Lanes::default(),
        };
        let written = |k: Key, v: &Expr| {
            succs.iter().any(|&s| {
                let held = match current {
                    Some((b, m)) if b == s => Some(m),
                    _ => processed[s].then_some(&ins[s]),
                };
                live.is_live(s, k) && held.is_some_and(|held| held.vals.get(&k) != Some(v))
            })
        };
        let plain: Vec<Key> = out
            .vals
            .iter()
            .filter(|&(&k, v)| written(k, v))
            .map(|(&k, _)| k)
            .collect();
        let phis = phi_keys(&out, &succs, &ins, &live, &processed, current);
        assert_eq!(phis, plain);
        let (mut left, mut scanned) = (met.clone(), met);
        assert_eq!(
            forget_assigned(&mut left, &out, phis.clone()),
            forget_assigned_plain(&mut scanned, &out, phis)
        );
        assert_eq!(left, scanned);
    }
}
