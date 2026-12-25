//! What the structurer reads off a function's shared exits before it writes
//! any text, on copies of the state.

use super::*;

/// Finds the terminal blocks a shared differing return makes copyable
/// though their self-zeroing epilogue is long ([`Emit::varying`]).
///
/// A block with no successor, ending in `ret`, whose statements without the
/// zeroing render at most [`DUP_MAX_INSTRS`] ([`Lifter::return_len`]), and
/// that returns a register the block's entry state knows no single value
/// for, so each path reaches it with its own value. A shared return of one
/// value, a frame slot or nothing stays shared, written once.
///
/// The blocks are read on a copy of the state, changing nothing the
/// emission records later.
///
/// # Arguments
///
/// * `ctx` - Per-function state, for the blocks' text.
/// * `st` - Emission state.
pub(in crate::analysis::decompile) fn varying_exits<L: Lifter>(
    ctx: &Ctx<'_>,
    st: &Emit<'_, L>,
) -> BTreeSet<usize> {
    let mut probe: Option<Ctx<'_>> = None;
    let mut varying = BTreeSet::new();
    for (b, succs) in st.succs.iter().enumerate() {
        if !succs.is_empty()
            || st.blocks[b].term != BlockTerm::Ret
            || L::body_len(&st.code[b]) <= DUP_MAX_INSTRS
            || L::return_len(&st.code[b]) > DUP_MAX_INSTRS
        {
            continue;
        }
        let probe = probe.get_or_insert_with(|| ctx.clone());
        if returns_varying(probe, st, b) {
            varying.insert(b);
        }
    }
    varying
}

/// Tells whether block `b` returns a register whose value differs by the
/// path into it, so each path reaches it with its own value.
///
/// Its last statement is `return k;` for a variable `k` the block's entry
/// state knows no single value for (the paths in disagree). A return of one
/// known value, a frame slot the paths agree on, or nothing is not varying,
/// and a shared copy of it reads better written once.
///
/// # Arguments
///
/// * `ctx` - Per-function state (a copy, read only), for the block's text.
/// * `st` - Emission state.
/// * `b` - The block.
fn returns_varying<L: Lifter>(ctx: &mut Ctx<'_>, st: &Emit<'_, L>, b: usize) -> bool {
    run_block(ctx, st, b).effects.last().is_some_and(|e| {
        matches!(&e.kind, lift::EffectKind::Return(Some(Expr::Var(k)))
            if !st.in_envs[b].vals.contains_key(k))
    })
}

/// Finds the stack protector's checks a shared exit may be copied with.
///
/// A check ends in a branch whose failing side is a block that only calls
/// `__stack_chk_fail` and has no way on, and whose condition on that side
/// compares the guard with its slot as [`canary::fold`] reads one. Its copy
/// writes the failing call under the condition and goes on one way
/// ([`onward`]), and every copy leaves the text with the fold. Only a
/// check whose other side returns a register the check's state knows no
/// single value for, so the paths in disagree, is one: there each copy
/// returns its own path's value, where a shared `return` of one value, of
/// a frame slot or of nothing reads better written once.
///
/// The blocks are read on a copy of the state, so reading them here
/// changes nothing the emission records later.
///
/// # Arguments
///
/// * `ctx` - Per-function state, for the blocks' text.
/// * `st` - Emission state.
///
/// # Returns
///
/// Each check's block mapped to the block it fails into.
pub(in crate::analysis::decompile) fn guard_checks<L: Lifter>(
    ctx: &Ctx<'_>,
    st: &Emit<'_, L>,
) -> BTreeMap<usize, usize> {
    let ends = |f: usize| st.blocks[f].term == BlockTerm::Call && st.succs[f].is_empty();
    let forks: Vec<(usize, usize, usize)> = st
        .succs
        .iter()
        .enumerate()
        .filter_map(|(b, succs)| match *succs.as_slice() {
            [x, y] if ends(x) && !ends(y) => Some((b, x, y)),
            [x, y] if ends(y) && !ends(x) => Some((b, y, x)),
            _ => None,
        })
        .collect();
    let mut guards = BTreeMap::new();
    if !any_fails(ctx, st, &forks.iter().map(|&(_, fail, _)| fail).collect()) {
        return guards;
    }
    let mut probe = ctx.clone();
    for (b, fail, ok) in forks {
        let fails = matches!(run_block(&mut probe, st, fail).lines.as_slice(),
            [l] if canary::fail_callee(l).is_some());
        let differs = returns_varying(&mut probe, st, ok);
        let Some(br) = run_block(&mut probe, st, b)
            .branch
            .filter(|_| fails && differs)
        else {
            continue;
        };
        let cond = br
            .cond
            .render(&probe.names(), st.index_of(br.target) != Some(fail));
        if canary::compared(&cond, " != ").is_some() {
            guards.insert(b, fail);
        }
    }
    guards
}

/// Tells whether any of some blocks calls `__stack_chk_fail`.
///
/// PERF: few functions have a stack protector, and without one no fork is a
/// check, so [`guard_checks`] lifts the forks' other blocks only after this.
/// The callee's name hangs on nothing an earlier lift declares, so a block
/// that spells none here spells none there either.
///
/// # Arguments
///
/// * `ctx` - Per-function state, for the blocks' text.
/// * `st` - Emission state.
/// * `blocks` - The blocks.
fn any_fails<L: Lifter>(ctx: &Ctx<'_>, st: &Emit<'_, L>, blocks: &BTreeSet<usize>) -> bool {
    if blocks.is_empty() {
        return false;
    }
    let mut probe = ctx.clone();
    blocks.iter().any(|&b| {
        let out = run_block(&mut probe, st, b);
        out.lines.iter().any(|l| l.contains(canary::FAIL))
    })
}
