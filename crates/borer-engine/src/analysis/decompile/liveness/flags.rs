//! Which blocks read the flags another block set.

use std::sync::Arc;

use super::settle_backward;
use crate::analysis::decompile::Ctx;
use crate::analysis::decompile::arch::Lifter;
use crate::analysis::decompile::lift::{self, Env};
use crate::isa::x86::{FlowControl, Instruction, Mnemonic};

/// Records which blocks read flags they did not set themselves
/// ([`Ctx::flag_readers`]), and past which the carry they start with is
/// read ([`Ctx::carry_readers`]).
///
/// # Arguments
///
/// * `ctx` - Per-function state.
/// * `code` - Per block, its decoded instructions.
/// * `succs` - Successor block indices per block.
///
/// # Returns
///
/// `None` when the request was cancelled.
pub(in crate::analysis::decompile) fn note_flag_readers<L: Lifter>(
    ctx: &mut Ctx<'_>,
    code: &[Vec<L::Insn>],
    succs: &[Vec<usize>],
) -> Option<()> {
    ctx.flag_readers = Arc::new(code.iter().map(|b| L::reads_inherited_flags(b)).collect());
    let uses: Vec<lift::CarryUse> = code.iter().map(|b| L::carry_use(b)).collect();
    let mut read: Vec<bool> = uses.iter().map(|u| *u == lift::CarryUse::Reads).collect();
    if read.contains(&true) {
        settle_backward(succs, |b, next| {
            let rises =
                !read[b] && uses[b] == lift::CarryUse::Keeps && next.iter().any(|&s| read[s]);
            read[b] |= rises;
            rises
        })?;
    }
    ctx.carry_readers = Arc::new(read);
    Some(())
}

/// Tells, per block, whether the carry it leaves is read by something whose
/// text does not show its value ([`lift::CarryRead::unshown`]).
///
/// Beside a callee and an instruction that stays assembly, that is code the
/// block jumps to outside the function, and a reader past a join whose
/// paths' flags did not agree on a carry.
///
/// # Arguments
///
/// * `ctx` - Per-function state, with the blocks that read the carry.
/// * `code` - Per block, its decoded instructions.
/// * `succs` - Successor block indices per block.
/// * `ins` - Per block, the state the dataflow starts it in.
///
/// # Returns
///
/// One answer per block, none at all for a function without an instruction
/// that sets the carry alone. `None` when the request was cancelled.
pub(in crate::analysis::decompile) fn unshown_carry(
    ctx: &Ctx<'_>,
    code: &[Vec<Instruction>],
    succs: &[Vec<usize>],
    ins: &[Env],
) -> Option<Vec<bool>> {
    let alone =
        |i: &Instruction| matches!(i.mnemonic(), Mnemonic::Stc | Mnemonic::Clc | Mnemonic::Cmc);
    if !code.iter().flatten().any(alone) {
        return Some(Vec::new());
    }
    let undecided = |&s: &usize| ctx.carry_readers[s] && ins[s].flags.carry().is_none();
    let mut unshown: Vec<bool> = code
        .iter()
        .zip(succs)
        .map(|(b, next)| jumps_out(b, next.len()) || next.iter().any(undecided))
        .collect();
    settle_backward(succs, |b, next| {
        let rises = !unshown[b]
            && next.iter().any(|&s| {
                let after = lift::CarryRead {
                    here: succs[s].iter().any(|&t| ctx.carry_readers[t]),
                    unshown: unshown[s],
                };
                after.before_block(&code[s]).unshown
            });
        unshown[b] |= rises;
        rises
    })?;
    Some(unshown)
}

/// Tells whether a block ends in a jump that may leave the function.
///
/// # Arguments
///
/// * `instrs` - The block's instructions.
/// * `successors` - How many blocks of the function it goes on to.
fn jumps_out(instrs: &[Instruction], successors: usize) -> bool {
    match instrs.last().map(Instruction::flow_control) {
        Some(FlowControl::UnconditionalBranch | FlowControl::IndirectBranch) => successors == 0,
        Some(FlowControl::ConditionalBranch) => successors < 2,
        _ => false,
    }
}
