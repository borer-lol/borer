//! Where a call or a jump goes, and the tail call a conditional branch out
//! of the function makes.

use super::*;
use crate::analysis::{Analysis, RefKind};

/// Returns the near-branch target when operand 0 is a near branch.
///
/// # Arguments
///
/// * `instr` - Any decoded instruction.
pub(in crate::analysis::decompile) fn near_target(instr: &Instruction) -> Option<u64> {
    match instr.op0_kind() {
        OpKind::NearBranch16 | OpKind::NearBranch32 | OpKind::NearBranch64 => {
            Some(instr.near_branch_target())
        }
        _ => None,
    }
}

/// Returns the address a call or jump names outright: a near branch, or
/// an absolute or rip-relative memory operand (`call [0x...]`, `jmp qword
/// [rel slot]` through an import slot).
///
/// # Arguments
///
/// * `instr` - The call or jump.
pub(in crate::analysis::decompile) fn static_target(instr: &Instruction) -> Option<u64> {
    match instr.op0_kind() {
        OpKind::Memory
            if matches!(instr.memory_base(), Register::None | Register::RIP)
                && instr.memory_index() == Register::None =>
        {
            Some(instr.memory_displacement64())
        }
        _ => near_target(instr),
    }
}

/// Most reference sites of a branch's target read for a call among them
/// ([`called`]).
const SITES_READ_MAX: usize = 256;

/// Tells whether a function starts at an address and something calls it.
///
/// Such a function takes its arguments and hands its result back as the
/// calling convention says. A piece only jumps reach, the cold part of a
/// split function among them, may read any register its jumps left, and is
/// no callee.
///
/// # Arguments
///
/// * `analysis` - The functions and their reference sites.
/// * `target` - The address.
///
/// # Returns
///
/// `false` as well when no call is among its first [`SITES_READ_MAX`]
/// sites.
pub(in crate::analysis::decompile) fn called(analysis: &Analysis, target: u64) -> bool {
    analysis.function(target).is_some()
        && analysis
            .xrefs_to(target)
            .iter()
            .take(SITES_READ_MAX)
            .any(|site| site.kind == RefKind::Call)
}

/// Tells whether a conditional branch to an address is a tail call: it
/// leaves the function for one something calls ([`called`]).
///
/// # Arguments
///
/// * `ctx` - The function's block starts, and the analysis.
/// * `target` - Where the branch goes.
pub(in crate::analysis::decompile) fn conditional_tail(ctx: &Ctx<'_>, target: u64) -> bool {
    !ctx.block_starts.contains(&target) && called(ctx.analysis, target)
}

/// Tells whether an x86 instruction is a conditional jump that is a tail
/// call ([`conditional_tail`]).
///
/// # Arguments
///
/// * `ctx` - The function's block starts, and the analysis.
/// * `instr` - The instruction.
pub(in crate::analysis::decompile) fn tail_branch(ctx: &Ctx<'_>, instr: &Instruction) -> bool {
    instr.is_jcc_short_or_near() && conditional_tail(ctx, instr.near_branch_target())
}

/// What a block held before the tail call its branch makes was read
/// ([`Exec::before_tail`]).
pub(in crate::analysis::decompile) struct BeforeTail {
    /// The symbolic state.
    env: Env,
    /// What the flags held.
    flags: Flags,
    /// How many lines the block had.
    lines: usize,
    /// How many effects it had recorded.
    effects: usize,
    /// How many of its instructions had no model.
    unmodeled: usize,
}

impl Exec<'_, '_> {
    /// Starts reading the tail call a conditional branch makes, when it
    /// makes one ([`conditional_tail`]) and the frame is torn down there.
    ///
    /// # Arguments
    ///
    /// * `target` - Where the branch goes.
    ///
    /// # Returns
    ///
    /// The state to hand to [`Exec::after_tail`]; `None` for a branch that
    /// is no tail call.
    pub(in crate::analysis::decompile) fn open_tail(&self, target: u64) -> Option<BeforeTail> {
        (self.env.sp == Some(0) && conditional_tail(self.ctx, target)).then(|| self.before_tail())
    }

    /// Notes what the block holds before a conditional branch's tail call
    /// is lifted, which the path that falls through goes on from.
    pub(in crate::analysis::decompile) fn before_tail(&self) -> BeforeTail {
        BeforeTail {
            env: self.env.clone(),
            flags: self.flags.clone(),
            lines: self.lines.len(),
            effects: self.effects.len(),
            unmodeled: self.unmodeled,
        }
    }

    /// Takes the statements of a conditional branch's tail call out of the
    /// block, and puts the state, the lines and the effects back as they
    /// were before it.
    ///
    /// # Arguments
    ///
    /// * `before` - What [`Exec::before_tail`] noted.
    ///
    /// # Returns
    ///
    /// The statements; `None` in the dataflow pass, which keeps no text,
    /// and when the call did not lift.
    pub(in crate::analysis::decompile) fn after_tail(
        &mut self,
        before: BeforeTail,
    ) -> Option<Vec<String>> {
        let tail = self.lines.split_off(before.lines);
        self.effects.truncate(before.effects);
        *self.env = before.env;
        self.flags = before.flags;
        let lifted = self.unmodeled == before.unmodeled && self.emit;
        self.unmodeled = before.unmodeled;
        lifted.then_some(tail)
    }

    /// The statements an x86 conditional jump into another function runs:
    /// the tail call, read once the block has nothing left to write, so
    /// that nothing past the call needs a register or the flags.
    ///
    /// The dataflow pass reads it too, for the stack slots its arguments
    /// read, and keeps no text.
    ///
    /// # Arguments
    ///
    /// * `target` - Where the branch goes.
    ///
    /// # Returns
    ///
    /// The statements; `None` for a branch that is no tail call.
    pub(super) fn branch_tail(&mut self, target: u64) -> Option<Vec<String>> {
        let before = self.open_tail(target)?;
        self.regs_needed = Some(Needed::NOTHING);
        self.flags = Flags::Unknown;
        self.tail_call(target);
        self.after_tail(before)
    }
}
