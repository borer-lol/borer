//! The stack pointer at the instructions that may raise an exception, which
//! the runtime resumes a handler with.

use super::Exec;
use crate::isa::x86::{FlowControl, Instruction, Mnemonic, OpKind};

/// Instructions of a block that may raise, one after the other at one stack
/// pointer.
#[derive(Debug, Clone, Copy)]
pub(in crate::analysis::decompile) struct Raising {
    /// The first one's address.
    start: u64,
    /// The address past the last one.
    end: u64,
    /// The slot offset the stack pointer has there; `None` where it is
    /// unknown.
    pub(in crate::analysis::decompile) sp: Option<i64>,
}

/// Returns the runs of a block that some range covers a part of.
///
/// Neighboring runs differ in their stack pointer, so a reader that
/// stops at the first difference looks at no more than two for each range.
///
/// # Arguments
///
/// * `runs` - The block's runs, in address order.
/// * `ranges` - Sorted, disjoint half-open address ranges.
pub(in crate::analysis::decompile) fn covered<'a>(
    runs: &'a [Raising],
    ranges: &'a [(u64, u64)],
) -> impl Iterator<Item = &'a Raising> {
    let first = runs.first().map_or(0, |run| run.start);
    let past = runs.last().map_or(0, |run| run.end);
    let from = ranges.partition_point(|&(_, end)| end <= first);
    ranges[from..]
        .iter()
        .take_while(move |&&(start, _)| start < past)
        .flat_map(move |&(start, end)| {
            let at = runs.partition_point(|run| run.end <= start);
            runs[at..].iter().take_while(move |run| run.start < end)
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
    /// pointer it runs with where it may raise and a handler runs with that
    /// one.
    ///
    /// One above the stated frame is an epilogue's: the runtime finishes that
    /// and runs no handler of the function.
    ///
    /// # Arguments
    ///
    /// * `i` - The instruction.
    /// * `raising` - The block's runs so far.
    pub(super) fn arrive(&mut self, i: &Instruction, raising: &mut Vec<Raising>) {
        self.at = i.ip();
        self.comment(i.ip());
        let Some(stated) = self.ctx.eh_roots.first().and_then(|r| r.sp) else {
            return;
        };
        let sp = self.env.sp;
        if sp.is_some_and(|sp| sp > stated) || !may_raise(i) {
            return;
        }
        match raising.last_mut().filter(|run| run.sp == sp) {
            Some(run) => run.end = i.next_ip(),
            None => raising.push(Raising {
                start: i.ip(),
                end: i.next_ip(),
                sp,
            }),
        }
    }
}
