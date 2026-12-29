//! Which walked code never goes on: functions that never return and calls
//! that reach one.

use super::super::helpers::{goes_through_fs, replaces_return, sets_nonzero_status};
use super::*;

impl WalkState<'_> {
    /// Tells whether a walked function's own code never returns: no block
    /// returns or leaves the function by a jump, and either some path ends,
    /// each that does at a trap or at a call to a function known never to
    /// return, or the function is a closed loop.
    ///
    /// A compiler's clone of a function that never returns (GCC's
    /// `.constprop`, `.isra` and `.part` copies) carries no name the
    /// symbol table's no-return list knows, and its callers may lay out
    /// live code right after the call, so only its body says it never
    /// returns.
    ///
    /// A closed loop is proven only by direct branches between blocks with no
    /// byte skipped. A call in it may hide the way out. So may a jump table
    /// read short, an instruction that did not decode, and code the runtime
    /// resumes the function at after a fault ([`Self::may_resume`]). None of
    /// these is taken as proof. A walk the fuel cut has an edge to a block it
    /// lacks, so it is none either, nor is a function no block was read of.
    ///
    /// A retpoline is a call whose callee puts a jump's target in place of the
    /// return address ([`replaces_return`]), then a loop or a trap only
    /// speculation runs. A function that holds one is never proven so.
    ///
    /// A function that catches is never proven so: the throw or fault its
    /// path ends in may be the one it catches, and it then goes on at code
    /// the walk may not have. `__CxxFrameHandler3` names that code only
    /// through its catch funclets, found later.
    ///
    /// # Arguments
    ///
    /// * `f` - The walked function.
    pub(super) fn ends_every_path(&self, f: &Function) -> bool {
        if self.split.catching.contains(&f.entry) {
            return false;
        }
        let inside: FxHashSet<u64> = f.blocks.iter().map(|b| b.start).collect();
        let mut ends = false;
        let mut closed = !f.blocks.is_empty();
        for b in &f.blocks {
            let stays = b.successors.iter().all(|s| inside.contains(s));
            match b.term {
                BlockTerm::Ret => return false,
                BlockTerm::Jmp | BlockTerm::Cond | BlockTerm::Fall | BlockTerm::Indirect
                    if !stays || b.successors.is_empty() =>
                {
                    return false;
                }
                BlockTerm::Jmp | BlockTerm::Cond => {}
                BlockTerm::Fall => closed &= b.successors.contains(&b.end),
                BlockTerm::Indirect => closed = false,
                BlockTerm::Invalid => ends = true,
                BlockTerm::Call if stays && !b.successors.is_empty() => closed = false,
                BlockTerm::Call => {
                    if !self.calls_noreturn(b.start, b.end) {
                        return false;
                    }
                    ends = true;
                }
            }
        }
        let cursors = &self.worker.cursors;
        (ends || (closed && !self.may_resume(f)))
            && !f
                .callees
                .iter()
                .any(|&t| replaces_return(cursors.program, cursors.bitness, t))
    }

    /// Tells whether the runtime may resume a function at code none of its
    /// instructions reaches, after a fault in it.
    ///
    /// It may where such code is known ([`Self::extra_roots`]), where the x64
    /// exception table registers any handler for the function or cannot be
    /// read to say ([`crate::unwind::registers_handler`]), and where 32-bit
    /// code goes through `fs`, as linking a frame into the handler chain at
    /// `fs:[0]` does. The table and the link are asked for themselves:
    /// `__CxxFrameHandler3` names where it resumes only through its catch
    /// funclets, found later, and `_except_handler3`'s scope table is not
    /// read. A cookie check's handler or another read through `fs` counts
    /// too, which costs only a missed proof.
    ///
    /// # Arguments
    ///
    /// * `f` - The walked function.
    fn may_resume(&self, f: &Function) -> bool {
        let program = self.worker.cursors.program;
        self.extra_roots.contains_key(&f.entry)
            || crate::unwind::registers_handler(program, f.entry) != Some(false)
            || goes_through_fs(program, self.worker.cursors.bitness, f)
    }

    /// Tells whether the call ending a block reaches a function known never
    /// to return, directly, through a linker's thunk, or through an import's
    /// slot (`call [slot]`, or a thunk's `jmp [slot]`), or reaches glibc's
    /// `error` either way with a nonzero constant status the block sets
    /// ([`sets_nonzero_status`]).
    ///
    /// # Arguments
    ///
    /// * `start` - The block's first instruction.
    /// * `end` - The end of the block's last instruction, the call.
    pub(super) fn calls_noreturn(&self, start: u64, end: u64) -> bool {
        let program = self.worker.cursors.program;
        let bitness = self.worker.cursors.bitness;
        let mut before = Vec::new();
        let mut va = start;
        let call = loop {
            let Some(i) = decode_at(program, bitness, va) else {
                return false;
            };
            if i.is_invalid() || i.next_ip() > end || i.next_ip() <= va {
                return false;
            }
            if i.next_ip() == end {
                break i;
            }
            before.push(i);
            va = i.next_ip();
        };
        let slot = match call.flow_control() {
            FlowControl::IndirectCall => call_slot(&call),
            FlowControl::Call if self.noreturn.contains(call.near_branch_target()) => return true,
            FlowControl::Call => {
                past_endbr(program, bitness, call.near_branch_target()).and_then(|i| slot_jump(&i))
            }
            _ => return false,
        };
        slot.is_some_and(|slot| {
            self.noreturn_slots.contains(&slot)
                || (self.status_exits.contains(&slot)
                    && sets_nonzero_status(program, bitness, &before, |_| false))
        })
    }
}
