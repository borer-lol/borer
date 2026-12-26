//! Which argument registers a function reads no higher than their low 32
//! bits.
//!
//! A caller's `mov ecx, eax` clears the upper half of `rcx`, which the C it
//! is written as may not. Where the callee can never tell, the text needs no
//! mask. Only the whole body proves that: `test ecx, ecx` may come before a
//! read of all of `rcx`.

use super::*;
use crate::cancel::Cancel;

/// Returns the argument registers whose upper half no path from the entry
/// reads before the register is written whole.
///
/// Every read of more than 32 bits counts, a copy, a save and an address
/// among them, and so does whatever may hand the register on: a call, a jump
/// out of the function or through a register or a table, and an interrupt. A
/// block whose code does not lead where its successors say counts as reading
/// everything. A return hands on the registers a result comes back in: all
/// of Go's, and `rdx` on System V and where a caller reads it after the call
/// ([`Function::hands_back_rdx`]).
///
/// A block is walked again only for a register that still holds its argument
/// there and did on no walk before, so at most once per argument register.
///
/// # Arguments
///
/// * `ctx` - The function's context, its convention chosen.
/// * `f` - The function.
/// * `code` - Decoded instructions per block.
/// * `succs` - Successor block indices per block.
///
/// # Returns
///
/// A bit per integer argument register, in convention order; none for a
/// 32-bit function, whose registers have no upper half.
pub(super) fn low_only(
    ctx: &Ctx<'_>,
    f: &Function,
    code: &[Vec<Instruction>],
    succs: &[Vec<usize>],
) -> u8 {
    let starts = |b: usize, at: u64| {
        let first = code.get(b).and_then(|instrs| instrs.first());
        first.is_some_and(|i| i.ip() == at)
    };
    let Some(entry) = (0..code.len()).find(|&b| starts(b, f.entry)) else {
        return 0;
    };
    if ctx.bitness != 64 {
        return 0;
    }
    let all = argument_bits(ctx, |_| true);
    let go = *ctx.conv == abi::GO_X64;
    let second = ctx.conv.float_seq || f.hands_back_rdx;
    let returned = argument_bits(ctx, |i| {
        go || second && ctx.conv.args.get(i) == Some(&Register::RDX)
    });
    let mut factory = InstructionInfoFactory::new();
    let mut walked = vec![0u8; code.len()];
    let mut whole = 0u8;
    let mut work = vec![(entry, all)];
    while let Some((b, carried)) = work.pop() {
        if Cancel::raised() {
            return 0;
        }
        let mut held = carried & !walked[b] & !whole;
        walked[b] |= held;
        for instr in &code[b] {
            if held == 0 {
                break;
            }
            let (read, written) = whole_accesses(ctx, &mut factory, instr, returned);
            whole |= held & read;
            held &= !(read | written);
        }
        if held == 0 {
            continue;
        }
        let Some(exits) = code[b].last().and_then(exits) else {
            whole |= held;
            continue;
        };
        for at in exits.into_iter().flatten() {
            match succs[b].iter().find(|&&s| starts(s, at)) {
                Some(&s) => work.push((s, held)),
                None => whole |= held,
            }
        }
    }
    all & !whole
}

/// Returns the integer argument registers a test holds for, a bit each in
/// convention order.
///
/// # Arguments
///
/// * `ctx` - The convention.
/// * `holds` - The test, given a register's position.
fn argument_bits(ctx: &Ctx<'_>, holds: impl Fn(usize) -> bool) -> u8 {
    (0..ctx.conv.args.len().min(8))
        .filter(|&i| holds(i))
        .fold(0, |bits, i| bits | (1 << i))
}

/// Returns the argument registers an instruction may read above their low
/// 32 bits, and those it writes whole.
///
/// `lea eax, [rcx+1]` names all of `rcx` and keeps the low half of a sum,
/// which the low halves alone decide.
///
/// # Arguments
///
/// * `ctx` - The convention, and what declares the import a call reaches.
/// * `factory` - What lists the registers an instruction uses.
/// * `instr` - The instruction.
/// * `returned` - The registers a return hands on.
///
/// # Returns
///
/// The registers read and the registers written, a bit each.
fn whole_accesses(
    ctx: &Ctx<'_>,
    factory: &mut InstructionInfoFactory,
    instr: &Instruction,
    returned: u8,
) -> (u8, u8) {
    let mut read = match instr.flow_control() {
        FlowControl::Next | FlowControl::ConditionalBranch | FlowControl::UnconditionalBranch => 0,
        FlowControl::Return => returned,
        FlowControl::Call | FlowControl::IndirectCall => {
            let taken = import_positions(ctx, instr);
            argument_bits(ctx, |i| taken.is_none_or(|n| i < n))
        }
        FlowControl::IndirectBranch
        | FlowControl::Interrupt
        | FlowControl::XbeginXabortXend
        | FlowControl::Exception => argument_bits(ctx, |_| true),
    };
    let low_sum = instr.mnemonic() == Mnemonic::Lea && instr.op0_register().size() <= 4;
    let mut written = 0;
    for used in factory.info(instr).used_registers() {
        let bit = argument_bits(ctx, |i| ctx.conv.args.get(i) == Some(&used.register()));
        if lift::access_reads(used.access()) && !low_sum {
            read |= bit;
        }
        if matches!(used.access(), OpAccess::Write | OpAccess::ReadWrite) {
            written |= bit;
        }
    }
    (read, written)
}

/// Returns how many argument positions a call fills, when the import it
/// reaches states them.
///
/// Only Microsoft x64 gives each position one register: System V may split a
/// structure over two.
///
/// # Arguments
///
/// * `ctx` - The program and its imports.
/// * `call` - The call.
///
/// # Returns
///
/// The positions, or `None` where the call may take any register.
fn import_positions(ctx: &Ctx<'_>, call: &Instruction) -> Option<usize> {
    if ctx.conv.float_seq {
        return None;
    }
    let import = lift::import_prototype(ctx, lift::static_target(call))?;
    let hidden = usize::from(import.hidden_return);
    (!import.variadic).then(|| import.positions().0 + hidden)
}

/// Returns where a block may go after its last instruction.
///
/// # Arguments
///
/// * `last` - The instruction.
///
/// # Returns
///
/// The one or two addresses, none after a return, or `None` where the
/// instruction does not say.
fn exits(last: &Instruction) -> Option<[Option<u64>; 2]> {
    let next = Some(last.next_ip());
    match last.flow_control() {
        FlowControl::Next | FlowControl::Call | FlowControl::IndirectCall => Some([next, None]),
        FlowControl::ConditionalBranch => Some([next, Some(lift::near_target(last)?)]),
        FlowControl::UnconditionalBranch => Some([Some(lift::near_target(last)?), None]),
        FlowControl::Return => Some([None, None]),
        FlowControl::IndirectBranch
        | FlowControl::Interrupt
        | FlowControl::XbeginXabortXend
        | FlowControl::Exception => None,
    }
}
