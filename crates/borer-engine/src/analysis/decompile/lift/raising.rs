//! The stack pointer at each instruction of a block, and at those that may
//! raise an exception, which the runtime resumes a handler with.

use super::Exec;
use crate::isa::x86::{FlowControl, Instruction, Mnemonic, OpKind};

/// The stack pointer one instruction runs with.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::analysis::decompile) struct Depth {
    /// The instruction's address.
    start: u64,
    /// The address past it.
    end: u64,
    /// The slot offset the stack pointer has there; `None` where it is
    /// unknown.
    pub(in crate::analysis::decompile) sp: Option<i64>,
    /// How many times the stack pointer differs between neighbors in the
    /// list up to this one.
    moves: usize,
}

/// The stack pointer at a block's instructions, in address order.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub(in crate::analysis::decompile) struct Depths {
    /// At every one.
    pub(in crate::analysis::decompile) every: Vec<Depth>,
    /// At those that may raise.
    pub(in crate::analysis::decompile) raising: Vec<Depth>,
}

/// Adds an instruction to a list of stack pointers.
///
/// # Arguments
///
/// * `depths` - The list, in address order.
/// * `i` - The instruction, past every one in the list.
/// * `sp` - The slot offset the stack pointer has there.
fn note(depths: &mut Vec<Depth>, i: &Instruction, sp: Option<i64>) {
    let moves = depths
        .last()
        .map_or(0, |d| d.moves + usize::from(d.sp != sp));
    depths.push(Depth {
        start: i.ip(),
        end: i.next_ip(),
        sp,
        moves,
    });
}

/// Returns the stack pointers at the instructions some range covers a part
/// of: for each range the first, and the next that differs from it.
///
/// # Arguments
///
/// * `depths` - A list of a block's, in address order.
/// * `ranges` - Sorted, disjoint half-open address ranges.
pub(in crate::analysis::decompile) fn covered<'a>(
    depths: &'a [Depth],
    ranges: &'a [(u64, u64)],
) -> impl Iterator<Item = &'a Depth> {
    let first = depths.first().map_or(0, |d| d.start);
    let past = depths.last().map_or(0, |d| d.end);
    let from = ranges.partition_point(|&(_, end)| end <= first);
    ranges[from..]
        .iter()
        .take_while(move |&&(start, _)| start < past)
        .flat_map(move |&(start, end)| {
            let at = depths.get(depths.partition_point(|d| d.end <= start));
            let moved = at.and_then(|a| depths.get(depths.partition_point(|d| d.moves <= a.moves)));
            [at, moved]
                .into_iter()
                .flatten()
                .filter(move |d| d.start < end)
        })
}

/// Tells whether an instruction may raise: a call, an access to memory, a
/// division or a trap.
///
/// # Arguments
///
/// * `i` - The instruction.
fn may_raise(i: &Instruction) -> bool {
    let traps = matches!(
        i.flow_control(),
        FlowControl::Call
            | FlowControl::IndirectCall
            | FlowControl::Interrupt
            | FlowControl::Exception
    ) || matches!(i.mnemonic(), Mnemonic::Div | Mnemonic::Idiv);
    let accesses = i.is_string_instruction()
        || !matches!(i.mnemonic(), Mnemonic::Lea | Mnemonic::Nop)
            && (0..i.op_count()).any(|n| i.op_kind(n) == OpKind::Memory);
    traps || accesses
}

impl Exec<'_, '_> {
    /// Moves on to an instruction: writes its comment, and notes the stack
    /// pointer it runs with where a handler may run with that one.
    ///
    /// One above the stated frame is an epilogue's: the runtime finishes that
    /// and runs no handler of the function.
    ///
    /// # Arguments
    ///
    /// * `i` - The instruction.
    /// * `depths` - The block's so far.
    pub(super) fn arrive(&mut self, i: &Instruction, depths: &mut Depths) {
        self.at = i.ip();
        self.comment(i.ip());
        let Some(stated) = self.ctx.eh_roots.first().and_then(|r| r.sp) else {
            return;
        };
        let sp = self.env.sp;
        if sp.is_some_and(|sp| sp > stated) {
            return;
        }
        note(&mut depths.every, i, sp);
        if may_raise(i) {
            note(&mut depths.raising, i, sp);
        }
    }
}
