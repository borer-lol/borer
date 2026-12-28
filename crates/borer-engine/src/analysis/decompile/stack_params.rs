//! The stack words a caller passes a function, as its body reads them.

use super::*;

/// Returns how far a System V function's frame pointer stands from where the
/// stack pointer stood at the entry.
///
/// # Arguments
///
/// * `ctx` - The function's context, for the convention and the callees.
/// * `code` - Decoded instructions per block.
/// * `entry` - Index of the entry block.
///
/// # Returns
///
/// The bytes, or `None` where `rbp` is not set once, by a copy of the stack
/// pointer in the entry block, or the convention is another.
fn frame_pointer(ctx: &Ctx<'_>, code: &[Vec<Instruction>], entry: usize) -> Option<i64> {
    if *ctx.conv != abi::SYSV_X64 {
        return None;
    }
    let sets = |i: &&Instruction| {
        i.op0_kind() == OpKind::Register
            && i.op0_register().full_register() == Register::RBP
            && !matches!(
                i.mnemonic(),
                Mnemonic::Push | Mnemonic::Pop | Mnemonic::Cmp | Mnemonic::Test
            )
    };
    let mut set = code.iter().flatten().filter(sets);
    let copy = set.next().filter(|i| {
        i.mnemonic() == Mnemonic::Mov
            && i.op1_kind() == OpKind::Register
            && i.op1_register() == Register::RSP
    })?;
    if set.next().is_some() {
        return None;
    }
    let mut factory = InstructionInfoFactory::new();
    let block = code.get(entry)?;
    let at = block.iter().position(|i| i.ip() == copy.ip())?;
    block
        .iter()
        .take(at)
        .try_fold(0, |sp, i| Some(sp + sp_move(ctx, &mut factory, i)?))
}

/// Counts the stack-passed arguments the body reads through the stack
/// pointer, followed from the entry, or a frame pointer copied from it.
///
/// The frame scan at discovery places each read against the pushes and
/// pops before it in the image, and misses an argument read after a
/// callee popped what was pushed for it. Here the stack pointer is
/// followed through the blocks while every move of it is known
/// ([`block_depths`]), and what follows a move nothing states is read through
/// the frame pointer alone ([`frame_pointer`]). A slot
/// read above the return address and the shadow space before its
/// block writes it is an argument; the highest one within
/// [`STACK_PARAMS_MAX`] sets the count, and a read beyond that is no
/// argument.
///
/// # Arguments
///
/// * `ctx` - The function's context, for the convention and the callees.
/// * `code` - Decoded instructions per block.
/// * `succs` - Successor block indices per block.
/// * `entry` - Index of the entry block.
///
/// # Returns
///
/// The number of stack arguments read, zero when none is.
pub(super) fn stack_params_read(
    ctx: &Ctx<'_>,
    code: &[Vec<Instruction>],
    succs: &[Vec<usize>],
    entry: usize,
) -> u32 {
    let mut factory = InstructionInfoFactory::new();
    let depths = block_depths(ctx, code, succs, entry, None);
    let frame = frame_pointer(ctx, code, entry);
    let word = ctx.conv.word;
    let first = word + ctx.conv.shadow;
    let mut most = 0u32;
    for (block, at) in code.iter().zip(&depths) {
        let mut sp = *at;
        let mut written: BTreeSet<i64> = BTreeSet::new();
        for i in block {
            let operand = (0..i.op_count()).find(|k| i.op_kind(*k) == OpKind::Memory);
            let base = match i.memory_base().full_register() {
                Register::RSP => sp,
                Register::RBP => frame,
                _ => None,
            };
            if let Some(k) = operand
                && let Some(base) = base
                && i.memory_index() == Register::None
            {
                let o = base + crate::disasm::displacement(i, ctx.bitness);
                match factory.info(i).op_access(k) {
                    OpAccess::Write | OpAccess::CondWrite => {
                        written.insert(o);
                    }
                    OpAccess::Read
                    | OpAccess::CondRead
                    | OpAccess::ReadWrite
                    | OpAccess::ReadCondWrite
                        if o >= first && (o - first) % word == 0 && !written.contains(&o) =>
                    {
                        let n = u32::try_from((o - first) / word + 1).unwrap_or(u32::MAX);
                        if n <= STACK_PARAMS_MAX {
                            most = most.max(n);
                        }
                    }
                    _ => {}
                }
            }
            sp = sp.and_then(|sp| Some(sp + sp_move(ctx, &mut factory, i)?));
        }
    }
    most
}
