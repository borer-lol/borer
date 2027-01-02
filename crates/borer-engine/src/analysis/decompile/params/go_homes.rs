//! Register arguments saved above the return address by Go on amd64.

use super::*;

/// Counts incoming stack words after discounting Go register homes.
///
/// The frame scan counts stores too, and a later block can reload a
/// register saved at entry. Neither shows a stack argument when the
/// entry overwrites every candidate word with the corresponding incoming
/// register before any other access or branch. Go places these saves
/// after any stack arguments, so even one skipped word rules this out.
///
/// # Arguments
///
/// * `ctx` - The function's calling convention and decoder.
/// * `f` - Its frame scan and stack cleanup.
/// * `entry` - Instructions of the entry block, if decoded.
/// * `loaded` - Words read before a write in the same block.
///
/// # Returns
///
/// The count from both scans and the count from loads alone.
pub(super) fn counts(
    ctx: &Ctx<'_>,
    f: &Function,
    entry: Option<&[Instruction]>,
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
    let Some(mut code) = entry else { return keep };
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
        let Some(delta) = sp_move(ctx, &mut InstructionInfoFactory::new(), sub) else {
            return keep;
        };
        offset = offset.saturating_sub(delta);
        code = tail;
    }
    let Some(stores) = code.get(..args.len()) else {
        return keep;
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
            return keep;
        }
    }
    (0, 0)
}
