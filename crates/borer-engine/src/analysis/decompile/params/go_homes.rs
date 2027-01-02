//! Register arguments saved above the return address by Go on amd64.

use super::*;

/// Counts incoming stack words after discounting Go register homes.
///
/// The frame scan counts stores too, and a later block can reload a
/// register saved at entry. Neither shows a stack argument when the
/// entry overwrites every candidate word with the corresponding incoming
/// register before any other access, on both arms of a stack check if
/// there is one. Go places these saves
/// after any stack arguments, so even one skipped word rules this out.
///
/// # Arguments
///
/// * `ctx` - The function's calling convention and decoder.
/// * `f` - Its frame scan and stack cleanup.
/// * `code` - Decoded instructions by block.
/// * `succs` - Successors in the same index space.
/// * `loaded` - Words read before a write in the same block.
///
/// # Returns
///
/// The count from both scans and the count from loads alone.
pub(super) fn counts(
    ctx: &Ctx<'_>,
    f: &Function,
    code: &[Vec<Instruction>],
    succs: &[Vec<usize>],
    loaded: u32,
) -> (u32, u32) {
    let words = f.stack_args.max(loaded);
    let keep = (words, loaded);
    if words == 0 || f.stack_pop != 0 || *ctx.conv != abi::GO_X64 {
        return keep;
    }
    let Some(args) = usize::try_from(words)
        .ok()
        .and_then(|n| ctx.conv.args.get(..n))
    else {
        return keep;
    };
    let Some(entry) = code.get(ctx.entry_block) else {
        return keep;
    };
    let saved = |insns: &[Instruction]| saves(ctx, insns, args);
    if saved(entry) {
        return (0, 0);
    }
    let Some((_, branch)) = go::guard_branch(entry, false) else {
        return keep;
    };
    let Some(target) = lift::near_target(branch) else {
        return keep;
    };
    let next = branch.next_ip();
    let Some([a, b]) = succs.get(ctx.entry_block).map(Vec::as_slice) else {
        return keep;
    };
    let path = |i| {
        code.get(i).and_then(|block: &Vec<Instruction>| {
            let start = block.first()?.ip();
            saved(block).then_some(start)
        })
    };
    if target != next
        && let (Some(a), Some(b)) = (path(*a), path(*b))
        && ((a, b) == (target, next) || (a, b) == (next, target))
    {
        return (0, 0);
    }
    keep
}

/// Checks a complete run of register saves before any possible read.
///
/// # Arguments
///
/// * `ctx` - The calling convention and decoder.
/// * `code` - Block opening with an optional frame setup.
/// * `args` - The ordered prefix covering every candidate stack word.
fn saves(ctx: &Ctx<'_>, mut code: &[Instruction], args: &[Register]) -> bool {
    let mut offset = 0i64;
    if let [push, set, tail @ ..] = code
        && push.mnemonic() == Mnemonic::Push
        && push.op0_kind() == OpKind::Register
        && push.op0_register() == Register::RBP
        && set.mnemonic() == Mnemonic::Mov
        && set.op0_kind() == OpKind::Register
        && set.op1_kind() == OpKind::Register
        && set.op0_register() == Register::RBP
        && set.op1_register() == Register::RSP
    {
        offset = ctx.conv.word;
        code = tail;
    }
    if let [sub, tail @ ..] = code
        && sub.mnemonic() == Mnemonic::Sub
        && sub.op0_kind() == OpKind::Register
        && sub.op0_register() == Register::RSP
    {
        let Some(delta) = sp_move(ctx, &mut InstructionInfoFactory::new(), sub).filter(|n| *n < 0)
        else {
            return false;
        };
        offset = offset.saturating_sub(delta);
        code = tail;
    }
    let Some(stores) = code.get(..args.len()) else {
        return false;
    };
    for (store, &arg) in stores.iter().zip(args) {
        offset = offset.saturating_add(ctx.conv.word);
        if store.mnemonic() != Mnemonic::Mov
            || store.op0_kind() != OpKind::Memory
            || store.op1_kind() != OpKind::Register
            || store.op1_register() != arg
            || store.segment_prefix() != Register::None
            || store.memory_base() != Register::RSP
            || store.memory_index() != Register::None
            || crate::disasm::displacement(store, ctx.bitness) != offset
        {
            return false;
        }
    }
    true
}
