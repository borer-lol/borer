//! The stack words a caller passes a function: how many its body reads and
//! which it changes.

use super::lift::region::ranges_overlap;
use super::*;

/// What a function's body does to the stack words its caller passes.
#[derive(Debug, Default)]
pub(super) struct StackParams {
    /// How many it reads, up to the highest one.
    pub(super) loaded: u32,
    /// Those it changes.
    pub(super) changed: StackChanges,
}

/// Which stack words its caller passes a function changes, itself and in the
/// functions it hands them on to.
///
/// Only what is known counts, so a word this leaves out may change all the
/// same.
#[derive(Debug, Clone, Default)]
pub(super) struct StackChanges {
    /// A bit per word one of its own stores writes, from the first word up,
    /// at a known distance from the entry's stack pointer.
    own: u32,
    /// Where it jumps on to with the stack pointer where it stood at the
    /// entry, which leaves the target the same words, at most
    /// [`StackChanges::TARGETS_MAX`] of them.
    tails: BTreeSet<u64>,
}

impl StackChanges {
    /// Most functions the words are followed to, over all jumps.
    const TARGETS_MAX: usize = 16;

    /// Returns a bit per word that the function changes, or one it jumps on
    /// to within [`lift::TAIL_DEPTH`] jumps. A target with no body to read
    /// adds none.
    ///
    /// Each target's own shape is asked for, which holds nothing of the
    /// targets after it, so a cycle of jumps ends.
    ///
    /// # Arguments
    ///
    /// * `ctx` - The calling function's context.
    pub(super) fn words(&self, ctx: &Ctx<'_>) -> u32 {
        let (mut words, mut seen) = (self.own, BTreeSet::new());
        let mut targets = self.tails.clone();
        for _ in 0..lift::TAIL_DEPTH {
            let mut next = BTreeSet::new();
            for t in targets {
                if seen.len() >= Self::TARGETS_MAX || !seen.insert(t) {
                    continue;
                }
                if let Some(shape) = callee_shape(ctx, t) {
                    words |= shape.changed.own;
                    next.extend(&shape.changed.tails);
                }
            }
            targets = next;
        }
        words
    }

    /// Returns the heap the changes take, in bytes.
    pub(super) fn bytes(&self) -> usize {
        self.tails.len() * size_of::<u64>()
    }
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
/// it, so it counts as no change. A jump out of the function with the stack
/// pointer back where it stood at the entry hands the words on.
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
                if lift::access_writes(access) && i.mnemonic() != Mnemonic::Pop {
                    let bytes = i64::try_from(i.memory_size().size()).unwrap_or(0);
                    found.changed.own |= words_over(o.saturating_sub(first), bytes, word);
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
        if sp == Some(0) && found.changed.tails.len() < StackChanges::TARGETS_MAX {
            found.changed.tails.extend(tail_target(ctx, block));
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
