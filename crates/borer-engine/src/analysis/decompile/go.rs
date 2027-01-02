//! Stack growth checks emitted by Go for amd64.

use super::*;

/// A recognized guard and the annotation retained in the decompilation.
#[derive(Clone)]
pub(super) struct GoCheck {
    /// Conditional branch to the stack growth code.
    pub(super) branch: u64,
    /// Earlier branch to the same code if the prospective stack pointer wraps.
    pub(super) underflow: Option<u64>,
    /// Human-readable evidence of the folded check.
    pub(super) note: String,
}

impl GoCheck {
    /// Tests whether this guard owns the branch.
    ///
    /// # Arguments
    ///
    /// * `ip` - The branch instruction's address.
    pub(super) fn matches(&self, ip: u64) -> bool {
        self.branch == ip || self.underflow == Some(ip)
    }
}

/// Finds the Go stack check and excludes a verified arm64 retry from
/// dataflow so its reloads never join the incoming arguments at entry.
/// The decoded blocks and the analysis's original edges stay intact.
///
/// # Arguments
///
/// * `ctx` - The function's context.
/// * `f` - The function being lifted.
/// * `code` - Each block's instructions.
/// * `idx` - Block indices by start address.
/// * `succs` - The decompiler's local successors, before computing predecessors.
///
/// # Returns
///
/// The branch and header note, or `None` if no check was recognized.
pub(super) fn fold_go_check<L: Lifter>(
    ctx: &Ctx<'_>,
    f: &Function,
    code: &[Vec<L::Insn>],
    idx: &BTreeMap<u64, usize>,
    succs: &mut [Vec<usize>],
) -> Option<GoCheck> {
    let check = L::go_check(ctx, f.entry, code, idx)?;
    if ctx.program.arch == crate::program::Arch::Arm64 {
        let fall = idx.get(&f.blocks.get(ctx.entry_block)?.end)?;
        let exits = succs.get_mut(ctx.entry_block)?;
        if exits.len() != 2 || !exits.contains(fall) {
            return None;
        }
        exits.retain(|s| s == fall);
    }
    Some(check)
}

/// Checks an exact Go runtime entry rather than accepting a name prefix.
///
/// # Arguments
///
/// * `ctx` - The decoded image and its functions.
/// * `entry` - The caller, which must differ from the runtime target.
/// * `target` - Destination of the direct call.
///
/// # Returns
///
/// The symbol in the image, or `None` if it is not a known stack helper.
pub(super) fn morestack<'a>(ctx: &'a Ctx<'_>, entry: u64, target: u64) -> Option<&'a str> {
    if target == entry || !ctx.program.go.as_ref()?.lists(target) {
        return None;
    }
    let name = ctx.analysis.function(target)?.name.as_deref()?;
    matches!(
        name.strip_suffix(".abi0").unwrap_or(name),
        "runtime.morestack_noctxt" | "runtime.morestack"
    )
    .then_some(name)
}

/// Checks the retry sequence after both branches of a large frame guard.
///
/// # Arguments
///
/// * `entry` - The address execution must retry.
/// * `save` - The instructions up to the call.
/// * `resume` - The block immediately after the call.
///
/// # Returns
///
/// Whether each argument returns from the same home and the jump restarts the function.
fn retries(entry: u64, save: &[Instruction], resume: &[Instruction]) -> bool {
    let [restore @ .., retry] = resume else {
        return false;
    };
    if retry.mnemonic() != Mnemonic::Jmp
        || lift::near_target(retry) != Some(entry)
        || save.len() != restore.len()
        || save.len() > abi::GO_X64.args.len()
    {
        return false;
    }
    let slot = |i: &Instruction| {
        i.mnemonic() == Mnemonic::Mov
            && i.memory_base() == Register::RSP
            && i.memory_index() == Register::None
            && i.segment_prefix() == Register::None
    };
    save.iter()
        .zip(restore)
        .zip(abi::GO_X64.args)
        .enumerate()
        .all(|(n, ((a, b), &r))| {
            slot(a)
                && slot(b)
                && a.op0_kind() == OpKind::Memory
                && a.op1_register() == r
                && b.op1_kind() == OpKind::Memory
                && b.op0_register() == r
                && a.memory_displacement64() == (crate::num::from_usize(n) + 1) * 8
                && a.memory_displacement64() == b.memory_displacement64()
        })
}

/// Finds the stack guard, including the borrow check on large frames.
///
/// # Arguments
///
/// * `ctx` - The function's context.
/// * `entry` - The function's entry.
/// * `code` - Decoded instructions per block.
/// * `idx` - Block index by start address.
///
/// # Returns
///
/// The guard and its header note, or `None` for unproven checks.
pub(super) fn stack_check(
    ctx: &Ctx<'_>,
    entry: u64,
    code: &[Vec<Instruction>],
    idx: &BTreeMap<u64, usize>,
) -> Option<GoCheck> {
    if !abi::takes_go_registers(ctx.program, entry) {
        return None;
    }
    let block = |va| code.get(*idx.get(&va)?).map(Vec::as_slice);
    let first = code.get(ctx.entry_block)?.as_slice();
    let (guard, large) = match first {
        [mov, sub, jb]
            if jb.condition_code() == ConditionCode::b
                && mov.mnemonic() == Mnemonic::Mov
                && mov.op0_register() == Register::R12
                && mov.op1_register() == Register::RSP
                && sub.mnemonic() == Mnemonic::Sub
                && sub.op0_register() == Register::R12
                && sub.op1_kind() == OpKind::Immediate32to64
                && sub.immediate32to64() > 0 =>
        {
            (block(jb.next_ip())?, Some((sub, jb)))
        }
        _ => (first, None),
    };
    let (reg, jbe) = guard_branch(guard, large.is_some())?;
    let slow = lift::near_target(jbe)?;
    if slow <= jbe.next_ip() {
        return None;
    }
    let [save @ .., call] = block(slow)? else {
        return None;
    };
    if call.mnemonic() != Mnemonic::Call {
        return None;
    }
    let callee = morestack(ctx, entry, lift::near_target(call)?)?;
    let mut note = String::new();
    if let Some((sub, jb)) = large {
        if lift::near_target(jb)? != slow || !retries(entry, save, block(call.next_ip())?) {
            return None;
        }
        note = format!("sub r12, {:#x}; jb {callee}; ", sub.immediate32to64());
    }
    let reg = expr_render::reg_name(reg);
    Some(GoCheck {
        branch: jbe.ip(),
        underflow: large.map(|(_, jb)| jb.ip()),
        note: format!("{note}cmp {reg}, [r14+0x10]; jbe {callee}"),
    })
}

/// Matches the complete compare block, including any stack adjustment.
///
/// # Arguments
///
/// * `guard` - The instructions ending in the guard branch.
/// * `large` - Whether an earlier block already subtracted the frame size.
///
/// # Returns
///
/// The compared register and branch instruction, or `None` on any other code.
pub(super) fn guard_branch(guard: &[Instruction], large: bool) -> Option<(Register, &Instruction)> {
    let [setup @ .., cmp, jbe] = guard else {
        return None;
    };
    let reg = cmp.op0_register();
    let sp = match (large, setup, reg) {
        (false, [], Register::RSP) | (true, [], Register::R12) => true,
        (false, [lea], Register::R12) => {
            lea.mnemonic() == Mnemonic::Lea
                && lea.op0_register() == reg
                && lea.memory_base() == Register::RSP
                && lea.memory_index() == Register::None
                && lea.memory_displacement64().cast_signed() < 0
        }
        _ => false,
    };
    if !sp
        || cmp.mnemonic() != Mnemonic::Cmp
        || cmp.op1_kind() != OpKind::Memory
        || cmp.memory_base() != Register::R14
        || cmp.memory_index() != Register::None
        || cmp.memory_displacement64() != 0x10
        || cmp.segment_prefix() != Register::None
        || jbe.condition_code() != ConditionCode::be
    {
        return None;
    }
    Some((reg, jbe))
}
