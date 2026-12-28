//! Register facts the x86 lifter reads: the canonical register a lane
//! belongs to, high-byte registers, float operand sizes and stack cleanup.

use super::*;
use crate::analysis::decompile::{block_depths, sp_after};
use crate::analysis::seh32::{Builder, Level, index_read, is_seh_link, kept_past_unlink};
use crate::analysis::{FuncletRole, Function};

/// Returns the canonical register a text variable is named after.
///
/// General-purpose registers unify with their full-width parent (`eax` to
/// `rax`, or to `eax` in 32-bit code); vector registers unify on `xmm`.
///
/// # Arguments
///
/// * `r` - Any register.
/// * `bitness` - `32` or `64`.
pub(in crate::analysis::decompile) fn canon(r: Register, bitness: u32) -> Register {
    if r.is_vector_register() {
        as_xmm(r)
    } else if r.is_gpr() {
        if bitness == 32 {
            r.full_register32()
        } else {
            r.full_register()
        }
    } else {
        r
    }
}

/// Tells whether `r` is one of the legacy high-byte registers (`ah`..`dh`).
///
/// # Arguments
///
/// * `r` - Any register.
pub(super) fn is_high_byte(r: Register) -> bool {
    matches!(r, Register::AH | Register::BH | Register::CH | Register::DH)
}

/// Tells whether a memory operand size is a floating-point format.
///
/// # Arguments
///
/// * `ms` - The operand's memory size from iced.
pub(super) fn is_float(ms: MemorySize) -> bool {
    matches!(
        ms,
        MemorySize::Float16 | MemorySize::Float32 | MemorySize::Float64 | MemorySize::Float80
    )
}

/// Tells whether the instruction after a call is the caller's own stack
/// cleanup, `add esp, N` or a `pop` into a scratch register: the callee
/// popped nothing, which is what `__cdecl` means.
///
/// # Arguments
///
/// * `next` - The instruction that runs after the call, when known.
pub(super) fn cleans_stack(next: Option<&Instruction>) -> bool {
    next.is_some_and(|n| match n.mnemonic() {
        Mnemonic::Add => {
            n.op0_kind() == OpKind::Register
                && n.op0_register() == Register::ESP
                && matches!(n.op1_kind(), OpKind::Immediate8to32 | OpKind::Immediate32)
        }
        Mnemonic::Pop => {
            n.op0_kind() == OpKind::Register
                && matches!(n.op0_register(), Register::ECX | Register::EDX)
        }
        _ => false,
    })
}

/// The structured exception handler a function registers.
#[derive(Debug, Default, Clone)]
pub(in crate::analysis::decompile) struct SehFrame {
    /// It writes the head of the handler chain: its prologue is a frame
    /// helper or links a record of its own, or it puts the previous head
    /// back.
    pub(in crate::analysis::decompile) registered: bool,
    /// Where the registration keeps the try level; `None` when no
    /// registration a compiler writes is recognized, or the function uses
    /// the slot itself.
    pub(in crate::analysis::decompile) level: Option<Level>,
    /// The stores past the unlink of the handler, which keep no level.
    past: BTreeSet<u64>,
}

impl SehFrame {
    /// Tells whether a store keeps the try level.
    ///
    /// # Arguments
    ///
    /// * `instr` - The store.
    /// * `addr` - Its address.
    fn keeps_level(&self, instr: &Instruction, addr: &Expr) -> bool {
        let at = if let Expr::Sp(k) = addr {
            Some(*k)
        } else {
            None
        };
        self.level.is_some_and(|level| level.kept_by(instr, at)) && !self.past.contains(&instr.ip())
    }
}

impl Exec<'_, '_> {
    /// Tells whether a store is the compiler's own, the link of the handler
    /// or a store of its try level, and notes what it says of the handler.
    ///
    /// # Arguments
    ///
    /// * `instr` - The store.
    /// * `addr` - Its address.
    pub(super) fn keeps_handler(&mut self, instr: &Instruction, addr: &Expr) -> bool {
        if self.ctx.seh_frame.registered && is_seh_link(instr) {
            self.seh_registered = true;
            return true;
        }
        let keeps = self.ctx.seh_frame.keeps_level(instr, addr);
        if keeps && self.emit {
            self.ctx.memo.level_stores.insert(instr.ip());
        }
        keeps
    }
}

/// Finds the structured exception handler the function runs under.
///
/// A frame helper (`__SEH_prolog4`) does the registration in the callee;
/// an inline prologue stores `esp`, or a frame address, to `fs:[0]`
/// itself. A fragment that discovery split off its function has no
/// prologue, but the unlink it runs before returning, `fs:[0]` restored
/// from the frame, is the same evidence; in a function with a frame of its
/// own, that store alone restores a head the function read.
///
/// # Arguments
///
/// * `ctx` - Names, for the frame helper.
/// * `f` - The function.
/// * `code` - Decoded instructions per block.
/// * `succs` - Successor block indices per block.
pub(in crate::analysis::decompile) fn seh_frame(
    ctx: &Ctx<'_>,
    f: &Function,
    code: &[Vec<Instruction>],
    succs: &[Vec<usize>],
) -> SehFrame {
    let registers = |i: &Instruction| {
        is_seh_link(i) && i.op1_kind() == OpKind::Register && i.op1_register() == Register::ESP
    };
    let framed = code.first().is_some_and(|entry| {
        entry.iter().any(|i| {
            i.mnemonic() == Mnemonic::Mov
                && i.op0_kind() == OpKind::Register
                && i.op0_register() == Register::EBP
                && i.op1_kind() == OpKind::Register
                && i.op1_register() == Register::ESP
        })
    });
    let registered = code.first().is_some_and(|entry| {
        entry
            .last()
            .is_some_and(|i| crate::analysis::render::frame_helper(ctx.analysis, ctx.overlay, i))
            || entry.iter().any(registers)
            || (framed && entry.iter().any(is_seh_link))
    }) || (!framed
        && code
            .iter()
            .flatten()
            .any(|i| is_seh_link(i) && !registers(i)));
    let level = unread_level(ctx, f, code, succs);
    SehFrame {
        registered,
        level,
        past: level.map_or_else(BTreeSet::new, |level| kept_past_unlink(level, code, succs)),
    }
}

/// Finds where the function keeps a try level that only the exception
/// runtime reads.
///
/// The catch and unwind funclets of a C++ function move the level of their
/// parent. A function that loads the slot or takes its address uses it as a
/// variable, and its stores stay in the text. A frame address that only
/// covers the slot is no such use: the registration's own is one.
///
/// # Arguments
///
/// * `ctx` - The function's context, for the callees and the parent.
/// * `f` - The function.
/// * `code` - Decoded instructions per block.
/// * `succs` - Successor block indices per block.
fn unread_level(
    ctx: &Ctx<'_>,
    f: &Function,
    code: &[Vec<Instruction>],
    succs: &[Vec<usize>],
) -> Option<Level> {
    if let Some(funclet) = f.funclet {
        return match funclet.role {
            FuncletRole::Catch(..) | FuncletRole::Unwind(_) => {
                Level::inherited(ctx.program, ctx.analysis, funclet.parent, f)
            }
            FuncletRole::Handler
            | FuncletRole::Filter(_)
            | FuncletRole::Finally(_)
            | FuncletRole::Except(_) => None,
        };
    }
    let level = Level::unread(ctx.program, ctx.analysis, f)?;
    let known = match level.builder {
        Builder::Helper { past, esp } | Builder::Unseen { past, esp } => Some((past, esp)),
        Builder::Inline | Builder::Parent => None,
    };
    let depths = block_depths(ctx, code, succs, ctx.entry_block, known);
    let mut factory = InstructionInfoFactory::new();
    let mut before: BTreeMap<u64, i64> = BTreeMap::new();
    for (block, start) in code.iter().zip(depths) {
        let mut esp = start;
        for i in block {
            before.extend(esp.map(|at| (i.ip(), at)));
            esp = sp_after(ctx, &mut factory, i, esp, known);
        }
    }
    let read = index_read(level, code, succs, ctx.entry_block, |i| {
        before.get(&i.ip()).copied()
    });
    (!read).then_some(level)
}
