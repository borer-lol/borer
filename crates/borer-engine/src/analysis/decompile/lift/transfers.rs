//! Where a call or a jump goes, and the tail call a conditional branch out
//! of the function makes.

use super::*;
use crate::analysis::decompile::new_ctx;
use crate::analysis::decompile::params::{decode_blocks, sp_move};
use crate::analysis::{Analysis, Function, RefKind};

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
fn called(analysis: &Analysis, target: u64) -> bool {
    analysis.function(target).is_some()
        && analysis
            .xrefs_to(target)
            .iter()
            .take(SITES_READ_MAX)
            .any(|site| site.kind == RefKind::Call)
}

/// A conditional branch.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::analysis::decompile) struct Exit {
    /// Its address.
    pub(in crate::analysis::decompile) at: u64,
    /// Where it goes when it is taken.
    pub(in crate::analysis::decompile) target: u64,
}

/// Tells whether a conditional branch is a tail call.
///
/// It is one when it leaves the function for one something calls
/// ([`called`]) with the stack pointer back where it stood at the entry.
/// The parameters, the result's width, what a callee is read to take and
/// the text all ask this, so none of them lists what another leaves out.
/// The function is walked once, and only when a branch of it may be one,
/// under a context of its own: a prototype the asker's context looked up
/// before is no longer noted as read, and the answer would outlive it.
///
/// # Arguments
///
/// * `ctx` - The program, its analysis and the overlay.
/// * `entry` - The entry of the function the branch is in.
/// * `exit` - The branch.
/// * `decode` - Decodes the function's blocks.
/// * `read` - Reads a conditional branch that may be a tail call.
/// * `moved` - The bytes an instruction adds to the stack pointer, `None`
///   when nothing says.
pub(in crate::analysis::decompile) fn conditional_tail<I>(
    ctx: &Ctx<'_>,
    entry: u64,
    exit: Exit,
    decode: impl FnOnce(&Ctx<'_>, &Function) -> Vec<Vec<I>>,
    read: impl Fn(&Ctx<'_>, &I) -> Option<Exit>,
    mut moved: impl FnMut(&Ctx<'_>, &I) -> Option<i64>,
) -> bool {
    if let Some(known) = ctx.memo.conditional_tails.borrow().get(&entry) {
        return known.contains(&exit.at);
    }
    if !called(ctx.analysis, exit.target) {
        return false;
    }
    let find = || {
        let Some(f) = ctx.analysis.function(entry) else {
            return BTreeSet::new();
        };
        let starts: BTreeSet<u64> = f.blocks.iter().map(|b| b.start).collect();
        let own = new_ctx(
            ctx.program,
            ctx.analysis,
            ctx.overlay,
            f,
            ctx.bitness,
            starts.clone(),
            &[],
        );
        let code = decode(&own, f);
        let (succs, first) = edges(f);
        let depths = depths(&code, &succs, first, |i| moved(&own, i));
        code.iter()
            .zip(depths)
            .filter_map(|(instrs, depth)| {
                let exit = read(&own, instrs.last()?).filter(|e| !starts.contains(&e.target))?;
                let end = instrs
                    .iter()
                    .try_fold(depth?, |sp, i| Some(sp + moved(&own, i)?))?;
                (end == 0 && called(ctx.analysis, exit.target)).then_some(exit.at)
            })
            .collect()
    };
    let tails = ctx.analysis.derived.get_or_build_item(
        "conditional_tails",
        ctx.overlay_key,
        entry,
        find,
        |tails: &BTreeSet<u64>| tails.len() * size_of::<u64>(),
    );
    let is_tail = tails.contains(&exit.at);
    ctx.memo.conditional_tails.borrow_mut().insert(entry, tails);
    is_tail
}

/// Tells whether an x86 instruction is a conditional jump that is a tail
/// call ([`conditional_tail`]).
///
/// One whose target pops other argument bytes than the function itself is
/// none: whoever called the function would find its stack moved.
///
/// # Arguments
///
/// * `ctx` - The program, its analysis and the overlay.
/// * `entry` - The entry of the function the instruction is in.
/// * `instr` - The instruction.
pub(in crate::analysis::decompile) fn tail_branch(
    ctx: &Ctx<'_>,
    entry: u64,
    instr: &Instruction,
) -> bool {
    let exit = |i: &Instruction| {
        i.is_jcc_short_or_near().then(|| Exit {
            at: i.ip(),
            target: i.near_branch_target(),
        })
    };
    let pops_alike = |own: &Ctx<'_>, target: u64| {
        let pop = |t: u64| stated_pop(own, Some(t), None);
        pop(entry).zip(pop(target)).is_none_or(|(a, b)| a == b)
    };
    let mut factory = None;
    exit(instr).is_some_and(|e| {
        conditional_tail(
            ctx,
            entry,
            e,
            decode_blocks,
            |own, i| exit(i).filter(|e| pops_alike(own, e.target)),
            |own, i| {
                let factory = factory.get_or_insert_with(InstructionInfoFactory::new);
                sp_move(own, factory, i)
            },
        )
    })
}

/// Returns the tail call an x86 function's entry block ends in on a
/// condition ([`tail_branch`]).
///
/// # Arguments
///
/// * `ctx` - The program, its analysis and the decoder.
/// * `info` - Register-access facts.
/// * `entry` - The function's entry.
///
/// # Returns
///
/// Its target and the registers the block writes before it; `None` when
/// the block ends otherwise, calls, or is longer than a prologue.
pub(super) fn entry_tail(
    ctx: &Ctx<'_>,
    info: &mut InstructionInfoFactory,
    entry: u64,
) -> Option<(u64, BTreeSet<Register>)> {
    /// Longest entry block read.
    const INSTRS_MAX: usize = 64;
    let blocks = &ctx.analysis.function(entry)?.blocks;
    let at = blocks.binary_search_by_key(&entry, |b| b.start).ok()?;
    let block = blocks.get(at)?;
    let mut written = BTreeSet::new();
    let mut va = block.start;
    for _ in 0..INSTRS_MAX {
        let i = ctx.decode(va).filter(|_| va < block.end)?;
        match i.flow_control() {
            FlowControl::Next => {}
            FlowControl::ConditionalBranch if tail_branch(ctx, entry, &i) => {
                return Some((i.near_branch_target(), written));
            }
            _ => return None,
        }
        let used = info.info(&i).used_registers().iter();
        written.extend(
            used.filter(|u| access_writes(u.access()))
                .map(|u| canon(u.register(), ctx.bitness)),
        );
        va = i.next_ip();
    }
    None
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
    /// * `instr` - The block's last instruction.
    ///
    /// # Returns
    ///
    /// The statements; `None` for one that is no such tail call.
    pub(super) fn branch_tail(&mut self, instr: &Instruction) -> Option<Vec<String>> {
        if !tail_branch(self.ctx, self.ctx.entry, instr) {
            return None;
        }
        let before = self.before_tail();
        self.regs_needed = Some(Needed::NOTHING);
        self.flags = Flags::Unknown;
        self.tail_call(instr.near_branch_target());
        self.after_tail(before)
    }
}
