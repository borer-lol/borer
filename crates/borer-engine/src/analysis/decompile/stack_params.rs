//! The stack words a caller passes a function: how many its body reads and
//! which it changes.

use super::lift::region::ranges_overlap;
use super::*;

/// What a function's body does to the stack words its caller passes.
#[derive(Debug, Clone, Copy, Default)]
pub(super) struct StackParams {
    /// How many it reads, up to the highest one.
    pub(super) loaded: u32,
    /// A bit per word one of its stores writes, from the first word up. Only
    /// a store at a known distance from the entry's stack pointer counts, so
    /// a word without its bit may change all the same.
    pub(super) changed: u32,
}

/// Returns how far a function's frame pointer stands from where the stack
/// pointer stood at the entry.
///
/// # Arguments
///
/// * `ctx` - The function's context, for the callees.
/// * `code` - Decoded instructions per block.
/// * `entry` - Index of the entry block.
///
/// # Returns
///
/// The bytes, or `None` where `rbp` is not set once, by a copy of the stack
/// pointer in the entry block.
fn frame_pointer(ctx: &Ctx<'_>, code: &[Vec<Instruction>], entry: usize) -> Option<i64> {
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
            && i.op1_register().full_register() == Register::RSP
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

/// Reads which stack-passed arguments the body loads and which it changes,
/// through the stack pointer, followed from the entry, or a frame pointer
/// copied from it.
///
/// The frame scan at discovery places each read against the pushes and
/// pops before it in the image, and misses an argument read after a
/// callee popped what was pushed for it. Here the stack pointer is
/// followed through the blocks while every move of it is known
/// ([`block_depths`]), and what follows a move nothing states is read through
/// the frame pointer alone ([`frame_pointer`]), which counts a load under
/// System V's convention only. A slot read above the return address and the
/// shadow space before its block writes it is an argument; the highest one
/// within [`STACK_PARAMS_MAX`] sets the count, and a read beyond that is no
/// argument. A `pop` to memory stores where the stack pointer stands after
/// it, so it counts as no change.
///
/// # Arguments
///
/// * `ctx` - The function's context, for the convention and the callees.
/// * `code` - Decoded instructions per block.
/// * `succs` - Successor block indices per block.
/// * `entry` - Index of the entry block.
pub(super) fn stack_params(
    ctx: &Ctx<'_>,
    code: &[Vec<Instruction>],
    succs: &[Vec<usize>],
    entry: usize,
) -> StackParams {
    let mut factory = InstructionInfoFactory::new();
    let depths = block_depths(ctx, code, succs, entry, None);
    let frame = frame_pointer(ctx, code, entry);
    let word = ctx.conv.word;
    let first = word + ctx.conv.shadow;
    let mut found = StackParams::default();
    for (block, at) in code.iter().zip(&depths) {
        let mut sp = *at;
        let mut written: BTreeSet<i64> = BTreeSet::new();
        for i in block {
            let operand = (0..i.op_count()).find(|k| i.op_kind(*k) == OpKind::Memory);
            let (base, loads) = match i.memory_base().full_register() {
                Register::RSP => (sp, true),
                Register::RBP => (frame, *ctx.conv == abi::SYSV_X64),
                _ => (None, false),
            };
            if let Some(k) = operand
                && let Some(base) = base
                && i.memory_index() == Register::None
            {
                let o = base + crate::disasm::displacement(i, ctx.bitness);
                let access = factory.info(i).op_access(k);
                let stores = matches!(
                    access,
                    OpAccess::Write
                        | OpAccess::CondWrite
                        | OpAccess::ReadWrite
                        | OpAccess::ReadCondWrite
                );
                if stores && i.mnemonic() != Mnemonic::Pop {
                    let bytes = i64::try_from(i.memory_size().size()).unwrap_or(0);
                    found.changed |= words_over(o.saturating_sub(first), bytes, word);
                }
                match access {
                    OpAccess::Write | OpAccess::CondWrite if loads => {
                        written.insert(o);
                    }
                    OpAccess::Read
                    | OpAccess::CondRead
                    | OpAccess::ReadWrite
                    | OpAccess::ReadCondWrite
                        if loads
                            && o >= first
                            && (o - first) % word == 0
                            && !written.contains(&o) =>
                    {
                        let n = u32::try_from((o - first) / word + 1).unwrap_or(u32::MAX);
                        if n <= STACK_PARAMS_MAX {
                            found.loaded = found.loaded.max(n);
                        }
                    }
                    _ => {}
                }
            }
            sp = sp.and_then(|sp| Some(sp + sp_move(ctx, &mut factory, i)?));
        }
    }
    found
}

/// Returns a bit per stack word an access touches, of the first
/// [`STACK_PARAMS_MAX`].
///
/// # Arguments
///
/// * `start` - Its offset from the first word.
/// * `bytes` - Its length.
/// * `word` - A word's size in bytes.
fn words_over(start: i64, bytes: i64, word: i64) -> u32 {
    if start.saturating_add(bytes) <= 0 {
        return 0;
    }
    (0..STACK_PARAMS_MAX)
        .filter(|n| ranges_overlap(i64::from(*n) * word, word, start, bytes))
        .fold(0, |bits, n| bits | (1 << n))
}
