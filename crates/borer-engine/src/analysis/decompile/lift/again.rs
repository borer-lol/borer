//! Lifting a block once more to hold a lift that was kept to the fresh one it
//! stands for.

use super::Ctx;

/// Lifts a block again on a copy of the function's state, in a build with
/// debug assertions, and checks that this notes nothing new in it.
///
/// The lift notes no read, and takes what the lift learnt once
/// ([`Memo`](super::Memo)) along, as a lift in place would find it.
///
/// # Arguments
///
/// * `ctx` - Per-function state.
/// * `at` - The block's address, for the message.
/// * `lift` - Lifts the block.
///
/// # Returns
///
/// What `lift` returned; `None` in any other build, and once the request is
/// cancelled, when an answer may be cut short.
pub(in crate::analysis::decompile) fn lifted_again<'a, T>(
    ctx: &mut Ctx<'a>,
    at: u64,
    lift: impl FnOnce(&mut Ctx<'a>) -> T,
) -> Option<T> {
    if !cfg!(debug_assertions) {
        return None;
    }
    let memo = std::mem::take(&mut ctx.memo);
    let mut copy = ctx.clone();
    copy.memo = memo;
    let fresh = crate::analysis::reads::unnoted(|| lift(&mut copy));
    ctx.memo = std::mem::take(&mut copy.memo);
    if crate::cancel::Cancel::raised() {
        return None;
    }
    let noted = noted_apart(&copy, ctx);
    debug_assert!(
        noted.is_empty(),
        "block {at:#x} kept a lift whose repetition changes {noted:?}"
    );
    Some(fresh)
}

/// Returns what a lift may note in a function's state and differs between two
/// states.
///
/// That is its votes on the frame, the temporaries it numbered, the ways it
/// gave flags and what it says of calls and results.
///
/// # Arguments
///
/// * `a` - One state.
/// * `b` - The other.
///
/// # Returns
///
/// The names of the fields of [`Ctx`] that differ.
fn noted_apart(a: &Ctx<'_>, b: &Ctx<'_>) -> Vec<&'static str> {
    [
        ("frame", a.frame == b.frame),
        ("escape_floor", a.escape_floor == b.escape_floor),
        ("tmp_count", a.tmp_count == b.tmp_count),
        ("rebase_flags", a.rebase_flags == b.rebase_flags),
        ("reg_ty", a.reg_ty == b.reg_ty),
        ("moved_ty", a.moved_ty == b.moved_ty),
        ("declared", a.declared == b.declared),
        ("global_types", a.global_types == b.global_types),
        ("globals", a.globals == b.globals),
        ("realigned", a.realigned == b.realigned),
        ("ret_bits", a.ret_bits == b.ret_bits),
        ("x87_ret", a.x87_ret == b.x87_ret),
        ("sites", a.sites == b.sites),
        ("vcalls", a.vcalls == b.vcalls),
        ("empty_calls", a.empty_calls == b.empty_calls),
        ("read_in_place", a.read_in_place == b.read_in_place),
        ("dispatches", a.dispatches == b.dispatches),
        (
            "pointer_dispatches",
            a.pointer_dispatches == b.pointer_dispatches,
        ),
        ("result_types", a.result_types == b.result_types),
        ("result_groups", a.result_groups == b.result_groups),
        ("effects", a.effects == b.effects),
    ]
    .into_iter()
    .filter_map(|(name, same)| (!same).then_some(name))
    .collect()
}
