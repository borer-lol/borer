//! The arm64 lifter: executes one block of A64 instructions over the
//! decompiler's symbolic environment.
//!
//! The arm64 counterpart of [`super::lift`], through the same executor
//! ([`Exec`]): the same [`Env`], [`Expr`] values, [`BlockOut`] and
//! recorded effects, so values stay symbolic until the text needs them and
//! stack slots, stores and writing values out follow the x86 lifter's
//! rules. A register is a [`Key::A64`] variable. The stack pointer is the
//! tracked offset [`Expr::Sp`] while it is one, so a frame's slots are
//! [`Key::Slot`]s; a `w` write zero-extends into its `x` register, cut
//! where a whole read needs it as the x86 lifter cuts a 32-bit write, a
//! scalar `v` write clears the bits above it, the zero register reads 0 and a
//! write to it vanishes. Pointer authentication and branch target
//! identification change no value. The flags are the x86 lifter's, read
//! through what set them ([`flags`]), and a conditional select is an
//! [`Expr::Ternary`]. In the entry block a store of a register the callee
//! must preserve ([`callee_saved`]) is a save, as the x86 lifter reads a
//! push. The scalar floating-point arithmetic, compares and conversions
//! and the vector moves and bitwise logic are modeled as the x86 lifter
//! models its own ([`float`], [`step`]). `mrs` and `msr` move `TPIDR_EL0`
//! and `NZCV` only; an instruction without a model (the packed arithmetic,
//! any other system register, a supervisor call) stays an `/* asm */`
//! comment and forgets what it writes. A call passes its callee the
//! arguments the arm64 procedure call standard puts in registers and
//! assigns its result ([`call`]); what a function itself takes and hands
//! back is read from its code and its declarations ([`mod@shape`]); which
//! registers each instruction reads and writes is [`live`]'s.

mod call;
pub(in crate::analysis::decompile) mod flags;
mod float;
mod live;
pub(in crate::analysis::decompile) mod mem;
mod shape;
mod simd;
mod step;

use std::collections::BTreeMap;

pub(in crate::analysis::decompile) use flags::{modeled_call, modeled_system};
pub(in crate::analysis::decompile) use live::effects;
pub(in crate::analysis::decompile) use shape::{
    INT_ARGS, RESULT_REG, arg_reg, built as built_shape, callee_shape, decode_blocks, entry_env,
    param_types, ret_lane, shape, writes_result,
};

use super::Ctx;
use super::abi::a64::{SYSCALL_NUMBER, callee_saved};
use super::expr::{
    Cc, Cond, Expr, Flags, IntCast, Key, Op, Ty, fold, known_bits, mask, sign_extend,
};
use super::lift::region::Touch;
use super::lift::{
    BlockFacts, BlockOut, Branch, Callee, EffectKind, Env, Exec, LiveFn, Pass, PhiFn,
};
use crate::isa::a64::{self, Flow, Insn, Mnemonic, Opnd, Reg, Shift};
use crate::isa::x86::ConditionCode;
use crate::program::Program;
use flags::Test;

/// Decodes the instruction at `va`.
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `va` - The address: four-byte aligned, in executable, file-backed
///   memory.
///
/// # Returns
///
/// The instruction, or `None` when the address is misaligned, unmapped or
/// not executable.
pub(in crate::analysis::decompile) fn decode(program: &Program, va: u64) -> Option<Insn> {
    if !va.is_multiple_of(crate::num::from_usize(a64::INSN_LEN))
        || !crate::analysis::is_executable_va(program, va)
    {
        return None;
    }
    let bytes: [u8; a64::INSN_LEN] = program.read_va(va, a64::INSN_LEN)?.try_into().ok()?;
    Some(a64::decode(u32::from_le_bytes(bytes), va))
}

/// Executes one arm64 block from `env`, returning its lines and
/// control-flow facts, as [`super::lift::exec_block`] does an x86 block.
///
/// Flag liveness is computed backwards inside the block, the block's own
/// branch counting as a reader and `flags_out` keeping them live to the
/// end. A conditional branch's condition is read after the phi writes, so
/// it names what the text holds there. The equality a predecessor's
/// branch established holds over the block's reads, and a comment the
/// overlay holds for an instruction precedes its lines. Of the flags
/// rebases ([`BlockFacts::rebase_flags`]) only the one that holds them in a
/// temporary applies ([`Exec::hold_flags`]), the others being x86 decisions.
///
/// # Arguments
///
/// * `ctx` - Per-function state.
/// * `instrs` - The block's instructions.
/// * `env` - State at the block's entry; updated to the state at its exit.
/// * `pass` - Record text (the emission pass) or only compute state.
/// * `phi` - Values the block must write out at its end, and the liveness
///   oracle used while doing so.
/// * `facts` - Whether a successor reads the flags, the equality the block
///   runs under, and whether it is the entry block.
///
/// # Returns
///
/// The lines and the block's branch, jump and slot facts.
pub(in crate::analysis::decompile) fn exec_block_a64(
    ctx: &mut Ctx<'_>,
    instrs: &[Insn],
    env: &mut Env,
    pass: Pass,
    phi: Option<(&PhiFn<'_>, &LiveFn<'_>)>,
    facts: BlockFacts<'_>,
) -> BlockOut {
    let start = instrs.first().map_or(0, |i| i.va);
    let table_load = table_load(ctx, instrs);
    let mut lift = Lift {
        ex: Exec::new(ctx, env, pass, &facts, start),
        table_load,
        tpidr: Expr::Const(0),
    };
    let live = flags::live_after(instrs, facts.flags_out);
    let mut out = BlockOut::default();
    let mut jcc = None;
    for (idx, i) in instrs.iter().enumerate() {
        lift.ex.at = i.va;
        lift.ex.comment(i.va);
        lift.ex.flags_needed = live.get(idx).copied().unwrap_or(u32::MAX);
        lift.ex.need_at(idx);
        let later = instrs.get(idx + 1..).unwrap_or(&[]);
        match i.flow {
            Flow::Next => lift.step(i, later),
            Flow::CondJump => match (flags::test(i), i.target()) {
                (Some(test), Some(to)) => jcc = Some((test, to, next(i))),
                _ => lift.unmodeled(i),
            },
            Flow::Jump => match i.target() {
                Some(t) if lift.ex.ctx.block_starts.contains(&t) => out.goto = Some(t),
                Some(t) => lift.tail_call(Callee::Direct(t), t),
                None => lift.jump(i, &mut out),
            },
            Flow::Call => lift.call(i),
            Flow::Return => lift.ret(),
            Flow::Invalid => lift.unmodeled(i),
        }
        lift.ex.bound_flags();
    }
    lift.ex.hold_flags(facts.rebase_flags);
    lift.finish(out, jcc, facts.flags_out, phi, start)
}

/// The load of a jump table's entry in a block that dispatches through a
/// table the analysis resolved.
///
/// It is the last load before the `br` indexed by a register, which every
/// compiler's dispatch ends with ([`crate::analysis::a64`]'s switch
/// shapes).
///
/// # Arguments
///
/// * `ctx` - Per-function state: the analysis's jump tables.
/// * `instrs` - The block's instructions.
fn table_load(ctx: &Ctx<'_>, instrs: &[Insn]) -> Option<u64> {
    let br = instrs.last()?;
    if br.flow != Flow::Jump
        || br.target().is_some()
        || !ctx.analysis.jump_tables.contains_key(&br.va)
    {
        return None;
    }
    instrs
        .iter()
        .rev()
        .find(|i| {
            matches!(i.mnemonic, Mnemonic::Ldr(_))
                && matches!(i.operands[1], Opnd::Mem(m) if m.index.is_some())
        })
        .map(|i| i.va)
}

/// The address after an instruction.
///
/// # Arguments
///
/// * `i` - The instruction.
fn next(i: &Insn) -> u64 {
    i.va.wrapping_add(crate::num::from_usize(a64::INSN_LEN))
}

/// Recognizes Go's stack guard and the complete retry through `morestack`.
///
/// The entry compares `sp` or `sp - frame_delta` with `g.stackguard0`.
/// The slow path hands the link register to the runtime in `x3`, restores
/// the arguments it saved and jumps back to this entry. Both functions
/// must be in the Go table, and the callee's name must come from the file.
///
/// # Arguments
///
/// * `ctx` - The function's context.
/// * `entry` - Its entry address.
/// * `code` - Each block's instructions.
/// * `idx` - Block indices by start address.
///
/// # Returns
///
/// The branch and header note, or `None` if any part is missing.
pub(in crate::analysis::decompile) fn go_check(
    ctx: &Ctx<'_>,
    entry: u64,
    code: &[Vec<Insn>],
    idx: &BTreeMap<u64, usize>,
) -> Option<super::GoCheck> {
    /// `ldr x16, [x28, #16]` reads the goroutine's stack guard.
    const GUARD: u32 = 0xf940_0b90;
    /// `cmp sp, x16` checks a small frame.
    const CMP_SP: u32 = 0xeb30_63ff;
    /// `cmp x17, x16` checks the adjusted stack pointer.
    const CMP_X17: u32 = 0xeb10_023f;
    /// `mov x3, x30` passes the caller's return address.
    const PASS_LR: u32 = 0xaa1e_03e3;
    let go = ctx.program.go.as_ref()?;
    if !go.version.register_abi() || !go.lists(entry) {
        return None;
    }
    let [load, adjust @ .., cmp, branch] = code.get(ctx.entry_block)?.as_slice() else {
        return None;
    };
    if load.word != GUARD || branch.op != a64::Op::BCond(a64::Cond::Ls) {
        return None;
    }
    let delta = match (adjust, cmp.word) {
        ([], CMP_SP) => None,
        ([sub], CMP_X17) if sub.mnemonic == Mnemonic::Sub => {
            let [
                Opnd::Reg {
                    reg: Reg::X(17),
                    bits: 64,
                },
                Opnd::Reg {
                    reg: Reg::Sp,
                    bits: 64,
                },
                Opnd::Imm(n @ 1..=4095),
                _,
            ] = sub.operands
            else {
                return None;
            };
            Some(n)
        }
        _ => return None,
    };
    let slow = branch.target()?;
    if slow <= next(branch) {
        return None;
    }
    let [saves @ .., lr, call] = code.get(*idx.get(&slow)?)?.as_slice() else {
        return None;
    };
    if lr.word != PASS_LR || call.op != a64::Op::Bl {
        return None;
    }
    let name = super::go::morestack(ctx, entry, call.target()?)?;
    let reload = *idx.get(&next(call))?;
    let [restores @ .., retry] = code.get(reload)?.as_slice() else {
        return None;
    };
    if retry.op != a64::Op::B || retry.target()? != entry || !go_spills(saves, restores) {
        return None;
    }
    let check = match delta {
        Some(n) => format!("sub x17, sp, #{n:#x}; cmp x17, x16"),
        None => "cmp sp, x16".to_owned(),
    };
    Some(super::GoCheck {
        branch: branch.va,
        underflow: None,
        reload: Some(reload),
        note: format!("ldr x16, [x28, #0x10]; {check}; b.ls {name}"),
    })
}

/// Checks that a retry only saves and restores consecutive Go argument
/// registers in their slots above the return address.
///
/// Each slot is naturally aligned to the stored width. The plain offset
/// forms are checked by encoding since the decoded mnemonics also cover
/// unprivileged and ordered accesses. A signed 32-bit argument can come
/// back through `ldrsw`, still from the same slot into the same register.
///
/// # Arguments
///
/// * `saves` - Instructions before passing the link register.
/// * `restores` - Instructions after the call and before the retry jump.
fn go_spills(saves: &[Insn], restores: &[Insn]) -> bool {
    /// Go passes integer arguments in `x0` through `x15`.
    const ARGS: u8 = 16;
    /// The addressing class and store opcode, excluding the width.
    const CLASS: u32 = 0x3fc0_0000;
    /// `str` with an unsigned immediate offset.
    const SINGLE: u32 = 0x3900_0000;
    /// `stp` with a signed immediate offset and no writeback.
    const PAIR: u32 = 0x2900_0000;
    /// The bit changing `str` or `stp` to its matching load.
    const LOAD: u32 = 1 << 22;
    /// The bit changing `str Wt` to `ldrsw Xt`.
    const SIGNED: u32 = 1 << 23;
    if saves.len() != restores.len() || saves.len() > usize::from(ARGS) {
        return false;
    }
    let (mut reg, mut offset) = (0, 8u16);
    for (save, restore) in saves.iter().zip(restores) {
        let Opnd::Reg {
            reg: Reg::X(n),
            bits: bits @ (32 | 64),
        } = save.operands[0]
        else {
            return false;
        };
        let second = Opnd::Reg {
            reg: Reg::X(reg + 1),
            bits,
        };
        let (width, count) = match (save.word & CLASS, save.mnemonic) {
            (SINGLE, Mnemonic::Str(a64::Width::Byte)) => (1, 1u8),
            (SINGLE, Mnemonic::Str(a64::Width::Reg)) => (bits / 8, 1),
            (PAIR, Mnemonic::Stp) if save.operands[1] == second => (bits / 8, 2),
            _ => return false,
        };
        let changed = save.word ^ restore.word;
        let signed = changed == SIGNED && width == 4 && count == 1;
        if n != reg || reg + count > ARGS || changed != LOAD && !signed {
            return false;
        }
        let Opnd::Mem(m) = save.operands[usize::from(count)] else {
            return false;
        };
        offset = offset.next_multiple_of(width);
        if m.base != Reg::Sp || m.disp != i64::from(offset) {
            return false;
        }
        offset += width * u16::from(count);
        reg += count;
    }
    true
}

/// Tells whether an instruction sets the flags, a call among them.
///
/// # Arguments
///
/// * `i` - The instruction.
pub(in crate::analysis::decompile) fn flags_set(i: &Insn) -> bool {
    flags::writes(i)
}

/// Tells whether an instruction reads the flags.
///
/// # Arguments
///
/// * `i` - The instruction.
pub(in crate::analysis::decompile) fn flags_read(i: &Insn) -> bool {
    flags::reads(i).is_some()
}

/// Tells whether a block reads the flags before it sets them, so depends on
/// flags a predecessor left (`cmp; b.eq A; ... A: b.lt B`).
///
/// # Arguments
///
/// * `instrs` - The block's instructions.
pub(in crate::analysis::decompile) fn reads_inherited_flags(instrs: &[Insn]) -> bool {
    for i in instrs {
        if flags::reads(i).is_some() {
            return true;
        }
        if flags::writes(i) {
            return false;
        }
    }
    false
}

/// Counts the instructions of a block that render as statements, which the
/// structurer weighs copying a block by.
///
/// The epilogue renders as nothing: the return, the stack adjustment, the
/// reloads of the registers the function preserves for its caller from the
/// frame, and the landing pads and pointer authentication around them.
///
/// # Arguments
///
/// * `instrs` - The block's instructions.
pub(in crate::analysis::decompile) fn body_len(instrs: &[Insn]) -> usize {
    let quiet = |i: &Insn| {
        let restores = matches!(i.mnemonic, Mnemonic::Ldr(_) | Mnemonic::Ldp(_))
            && i.registers()
                .writes
                .iter()
                .all(|r| *r == Reg::Sp || callee_saved(*r));
        let moves_sp = matches!(i.mnemonic, Mnemonic::Add | Mnemonic::Sub)
            && matches!(i.operands[0], Opnd::Reg { reg: Reg::Sp, .. });
        restores
            || moves_sp
            || matches!(
                i.op,
                a64::Op::Ret | a64::Op::Nop | a64::Op::Bti | a64::Op::Pac
            )
    };
    instrs.iter().filter(|i| !quiet(i)).count()
}

/// Cuts a value to its low `bits`; from 64 bits up it is kept whole.
///
/// # Arguments
///
/// * `e` - The value.
/// * `bits` - The width kept.
fn low(e: Expr, bits: u16) -> Expr {
    if bits >= 64 {
        e
    } else {
        mask(e, (1u64 << bits) - 1)
    }
}

/// The low 64 bits of a value a `v` register holds, which may be wider:
/// its own variable, or a 128-bit load.
///
/// # Arguments
///
/// * `e` - The value.
fn low64(e: Expr) -> Expr {
    match e {
        Expr::Var(Key::A64(Reg::V(_))) | Expr::Deref(_, Ty::U128) => {
            IntCast::Trunc.cast(e, Ty::U64)
        }
        other => other,
    }
}

/// The width in bits an expression carries for an operand width.
///
/// # Arguments
///
/// * `bits` - The operand's width, 8 to 128.
fn width8(bits: u16) -> u8 {
    u8::try_from(bits).unwrap_or(u8::MAX)
}

/// Whether an instruction is in its vector form: the arrangement operands
/// the decoder leaves unmodeled in place of its registers.
///
/// # Arguments
///
/// * `i` - The instruction.
fn vector(i: &Insn) -> bool {
    matches!(i.operands[0], Opnd::Other)
}

/// A register operand shifted or extended as the encoding says, with
/// every bit the machine reads and none it does not.
///
/// # Arguments
///
/// * `raw` - The register's whole value.
/// * `bits` - The width it is read at, 32 or 64.
/// * `shift` - The shift or extension.
/// * `amount` - The shift, or the left shift after an extension.
/// * `width` - The operation's width: bits above it do not matter, since
///   the result is cut to it.
fn shifted(raw: Expr, bits: u16, shift: Shift, amount: u8, width: u16) -> Expr {
    let by = Expr::Const(u64::from(amount));
    let shl = |e: Expr| fold(Op::Shl, e, by.clone(), 64);
    match shift {
        Shift::Lsl | Shift::Uxtx | Shift::Sxtx if bits >= width => shl(raw),
        Shift::Lsl | Shift::Uxtx | Shift::Sxtx => shl(low(raw, bits)),
        Shift::Lsr => fold(Op::Shr(64), low(raw, bits), by, 64),
        Shift::Asr if bits >= 64 => fold(Op::Sar, raw, by, 64),
        Shift::Asr => fold(Op::Sar, sign_extend(raw, width8(bits)), by, 64),
        Shift::Ror if amount == 0 => low(raw, bits),
        Shift::Ror => fold(Op::Ror(width8(bits)), low(raw, bits), by, 64),
        Shift::Uxtb => shl(low(raw, 8)),
        Shift::Uxth => shl(low(raw, 16)),
        Shift::Uxtw => shl(low(raw, 32)),
        Shift::Sxtb => shl(sign_extend(raw, 8)),
        Shift::Sxth => shl(sign_extend(raw, 16)),
        Shift::Sxtw => shl(sign_extend(raw, 32)),
    }
}

/// One block's lifting over the shared executor.
struct Lift<'c, 'a> {
    /// The executor: the environment, the function's state and the lines.
    ex: Exec<'c, 'a>,
    /// The load of the entry of the jump table the block dispatches
    /// through, whose index is the switch's ([`table_load`]).
    table_load: Option<u64>,
    /// `TPIDR_EL0`. A block starts at zero and does not inherit another's:
    /// the machine a check runs starts with the thread pointer clear.
    tpidr: Expr,
}

impl Lift<'_, '_> {
    /// Reads a register's whole value.
    ///
    /// # Arguments
    ///
    /// * `r` - The register, read at 64 bits ([`Lift::reg_at`]).
    fn read(&self, r: Reg) -> Expr {
        self.reg_at(r, 64)
    }

    /// Reads a register at the width an instruction reads it.
    ///
    /// An `x` or `v` register reads as the environment holds it, the stack
    /// pointer as its tracked offset, the zero register as 0. A `w` write
    /// leaves the value it computed uncut ([`Lift::write`]), so a read of
    /// 32 bits or fewer is that value, whose bits above the read a caller
    /// cuts where they matter, and a whole read of a register a `w` write
    /// left cuts it to the low 32 bits the machine kept.
    ///
    /// # Arguments
    ///
    /// * `r` - The register.
    /// * `bits` - The width read, 8 to 128.
    fn reg_at(&self, r: Reg, bits: u16) -> Expr {
        match r {
            Reg::Zr => Expr::Const(0),
            Reg::Sp => self
                .ex
                .env
                .sp
                .map_or_else(|| self.ex.env.get(Key::A64(Reg::Sp)), Expr::Sp),
            Reg::X(_) if bits > 32 && self.ex.env.narrow.get(&Key::A64(r)).copied() == Some(32) => {
                mask(
                    self.ex.assumed(self.ex.env.get(Key::A64(r)), 32),
                    0xffff_ffff,
                )
            }
            Reg::X(_) | Reg::V(_) => {
                let read = u8::try_from(bits.min(64)).unwrap_or(64);
                self.ex.assumed(self.ex.env.get(Key::A64(r)), read)
            }
        }
    }

    /// Writes a register at a width, lazily.
    ///
    /// A `w` write zero-extends into its `x` register, as the x86 lifter's
    /// 32-bit writes do: the value is kept uncut and the register held
    /// narrow ([`super::lift::Env::narrow`]) when it may have bits above
    /// 32, so only a whole read cuts it ([`Lift::reg_at`]). A scalar `v`
    /// write clears the bits above it, so its value is cut to the width —
    /// unless the value is a float, whose bits already fit the width its
    /// type gives and which a mask would read as an operation on the
    /// number; a write to the zero register vanishes; the stack pointer is
    /// tracked as an offset while the value is one, and held as a value
    /// when not.
    ///
    /// # Arguments
    ///
    /// * `r` - The register.
    /// * `bits` - The width written.
    /// * `v` - The value.
    fn write(&mut self, r: Reg, bits: u16, v: Expr) {
        let w = matches!(r, Reg::X(_)) && bits == 32;
        let v = if w || v.is_float() { v } else { low(v, bits) };
        match (r, v) {
            (Reg::Zr, _) => {}
            (Reg::Sp, Expr::Sp(k)) => {
                self.ex.env.sp = Some(k);
                self.ex.env.vals.remove(&Key::A64(Reg::Sp));
            }
            (Reg::Sp, v) => {
                self.ex.env.sp = None;
                self.ex.assign(Key::A64(Reg::Sp), v);
            }
            (Reg::X(_), v) if w => {
                let key = Key::A64(r);
                let wide = known_bits(&v) > 0xffff_ffff;
                self.ex.assign(key, v);
                if wide && self.ex.env.narrow.get(&key).is_none_or(|b| *b > 32) {
                    self.ex.env.narrow.insert(key, 32);
                }
            }
            (Reg::X(_) | Reg::V(_), v) => self.ex.assign(Key::A64(r), v),
        }
    }

    /// Writes the registers an instruction sets at once, in order, every
    /// value read before any changes (a pair load and its write-back), the
    /// early write-out of one waiting until all are recorded, as
    /// [`Exec::reg_write_all`] does.
    ///
    /// # Arguments
    ///
    /// * `writes` - Each register, the width written and its value.
    fn write_all(&mut self, writes: Vec<(Reg, u16, Expr)>) {
        let outer = self.ex.deferred.replace(Vec::new());
        for (r, bits, v) in writes {
            self.write(r, bits, v);
        }
        self.ex.end_wait(outer);
    }

    /// Reads a source operand: a general register, a shifted or extended
    /// one, or an immediate.
    ///
    /// # Arguments
    ///
    /// * `i` - The instruction.
    /// * `k` - The operand's position.
    /// * `width` - The operation's width, 32 or 64.
    ///
    /// # Returns
    ///
    /// The value, whose bits above `width` the caller cuts or does not
    /// depend on; `None` for any other operand.
    fn source(&self, i: &Insn, k: usize, width: u16) -> Option<Expr> {
        match i.operands.get(k).copied()? {
            Opnd::Reg {
                reg: reg @ (Reg::X(_) | Reg::Sp | Reg::Zr),
                bits,
            } => Some(self.reg_at(reg, bits)),
            Opnd::Shifted {
                reg: reg @ (Reg::X(_) | Reg::Sp | Reg::Zr),
                bits,
                shift,
                amount,
            } => Some(shifted(self.reg_at(reg, bits), bits, shift, amount, width)),
            Opnd::Imm(v) => Some(Expr::Const(v)),
            Opnd::Reg { .. }
            | Opnd::Shifted { .. }
            | Opnd::None
            | Opnd::PcRel(_)
            | Opnd::Mem(_)
            | Opnd::Cond(_)
            | Opnd::Other => None,
        }
    }

    /// Lifts an instruction without a model: keeps its assembly as a
    /// comment and forgets every register it may write, the flags and, if
    /// it has a memory operand, what memory held, the frame's bytes from
    /// its address up among it: the decoder does not say how many it moves.
    /// A word of the scalable extensions does not say where it moves any, so
    /// it may touch any slot, unless its top bit is clear: every load, store
    /// and prefetch of SVE sets it, and so does all of SME.
    ///
    /// The registers are its first operand, the old value an atomic hands
    /// its second, the `v` register a vector form names in its low five
    /// bits, a written-back base, and those a call out of the program
    /// (`svc`, `hvc`, `smc`) hands its results back in
    /// ([`live::handed_back`]); such a call may write any memory. What the
    /// instruction reads is written out first ([`Exec::show_reads`]), so the
    /// text holds the values it takes. It counts as unmodeled whatever it
    /// writes, since a check cannot tell what it left.
    ///
    /// # Arguments
    ///
    /// * `i` - The instruction.
    fn unmodeled(&mut self, i: &Insn) {
        let mut written = Vec::new();
        match i.operands[0] {
            Opnd::Reg { reg, .. } => written.push(reg),
            Opnd::Other => written.push(Reg::V(crate::num::lo8(u64::from(i.word & 0x1f)))),
            Opnd::None
            | Opnd::Shifted { .. }
            | Opnd::Imm(_)
            | Opnd::PcRel(_)
            | Opnd::Mem(_)
            | Opnd::Cond(_) => {}
        }
        if let (Mnemonic::Atomic(..), Opnd::Reg { reg, .. }) = (i.mnemonic, i.operands[1]) {
            written.push(reg);
        }
        let mut memory = None;
        for o in &i.operands {
            if let Opnd::Mem(m) = o {
                memory = self.address(*o);
                if m.mode != a64::Mode::Offset {
                    written.push(m.base);
                }
            }
        }
        let place = memory.map(|(at, _)| (at, None));
        let scalable = matches!(i.op, a64::Op::Sve | a64::Op::Sme) && i.word >> 31 == 1;
        let leaves = i.op == a64::Op::Syscall;
        let named = i.registers().reads;
        let mut read: Vec<Key> = named.into_iter().map(|(r, _)| Key::A64(r)).collect();
        if leaves {
            let args = (0..=8).chain([SYSCALL_NUMBER]);
            read.extend(args.map(|n| Key::A64(Reg::X(n))));
            written.extend(live::handed_back(self.ex.ctx, i));
        }
        let kept = self.ex.keep_reads(read.iter().copied());
        if place.is_some() || scalable || leaves {
            self.ex.settle_unmodeled(place.as_ref(), Touch::Update);
        }
        self.ex.show_reads(&read, &kept);
        for r in written {
            match r {
                Reg::Zr => {}
                Reg::Sp => {
                    self.ex.env.sp = None;
                    self.ex.clobber(Key::A64(Reg::Sp));
                }
                Reg::X(_) | Reg::V(_) => self.ex.clobber(Key::A64(r)),
            }
        }
        self.ex.unmodeled += 1;
        self.ex.flags = Flags::Unknown;
        self.ex.asm_line(|| a64::text(i), read);
    }

    /// Lifts a jump through a register: the dispatch of a jump table the
    /// analysis resolved, a tail call through a table of functions, else a
    /// computed `goto`.
    ///
    /// # Arguments
    ///
    /// * `i` - The `br`.
    /// * `out` - Where a jump table's target goes.
    fn jump(&mut self, i: &Insn, out: &mut BlockOut) {
        let Opnd::Reg { reg, .. } = i.operands[0] else {
            return self.unmodeled(i);
        };
        let target = self.read(reg);
        if self.ex.ctx.analysis.jump_tables.contains_key(&i.va) {
            out.switch_target = Some(target);
            return;
        }
        let entries = self.ex.function_table(&target);
        if let Some(like) = self.ex.table_callee(&entries, |e| self.arg_keys(e)) {
            return self.tail_call(Callee::Through(target), like);
        }
        if self.ex.emit {
            let line = format!("goto *{};", target.render(&self.ex.names()));
            self.ex.lines.push(line);
        }
        self.ex.record(EffectKind::Jump(target));
    }

    /// The condition a conditional branch is taken under, read where the
    /// block ends.
    ///
    /// # Arguments
    ///
    /// * `test` - What the branch tests.
    /// * `tested` - The value of the register a `cbz` or `tbz` tests, read
    ///   before the phis; read now when `None`.
    fn branch_cond(&self, test: Test, tested: Option<Expr>) -> Cond {
        use ConditionCode as C;
        let checked = self.ex.ctx.go_check.as_ref();
        match test {
            Test::Flags(c) if checked.is_some_and(|g| g.branch == self.ex.at) => {
                flags::condition(&flags::answer(c, Expr::Const(0)), c)
            }
            Test::Flags(c) => flags::condition(&self.ex.flags, c),
            Test::Zero { reg, bits, zero } => Cond {
                cc: Cc(if zero { C::e } else { C::ne }),
                flags: Flags::Cmp(
                    tested.unwrap_or_else(|| self.reg_at(reg, bits)),
                    Expr::Const(0),
                    width8(bits),
                ),
            },
            Test::Bit {
                reg,
                bits,
                bit,
                set,
            } if u16::from(bit) + 1 == bits => {
                let v = tested.unwrap_or_else(|| self.reg_at(reg, bits));
                Cond {
                    cc: Cc(if set { C::s } else { C::ns }),
                    flags: Flags::Test(v.clone(), v, width8(bits)),
                }
            }
            Test::Bit {
                reg,
                bits,
                bit,
                set,
            } => Cond {
                cc: Cc(if set { C::ne } else { C::e }),
                flags: Flags::Test(
                    tested.unwrap_or_else(|| self.reg_at(reg, bits)),
                    Expr::Const(1 << bit),
                    width8(bits),
                ),
            },
        }
    }

    /// Ends the block as [`super::lift::exec_block`] does: drops dead
    /// flags, places the phis, captures the branch, hands the flags on to a
    /// successor that reads them and records what the block's statements
    /// do.
    ///
    /// # Arguments
    ///
    /// * `out` - What the instructions found so far.
    /// * `jcc` - The block's conditional branch: its test, target and
    ///   fall-through.
    /// * `flags_out` - Some successor reads the flags the block leaves.
    /// * `phi` - Values to write out at the end, and the liveness oracle.
    /// * `start` - The block's first address.
    fn finish(
        mut self,
        mut out: BlockOut,
        jcc: Option<(Test, u64, u64)>,
        flags_out: bool,
        phi: Option<(&PhiFn<'_>, &LiveFn<'_>)>,
        start: u64,
    ) -> BlockOut {
        if jcc.is_none() && !flags_out {
            self.ex.flags = Flags::Unknown;
        }
        self.ex.flags_needed = u32::MAX;
        let tested = match jcc {
            Some((Test::Zero { reg, bits, .. } | Test::Bit { reg, bits, .. }, ..)) => {
                Some(self.reg_at(reg, bits))
            }
            Some((Test::Flags(_), ..)) | None => None,
        };
        let holds = tested.is_some();
        if holds {
            self.ex.switch_idx = tested;
        }
        if let Some((phi, live)) = phi {
            for k in phi(self.ex.env) {
                self.ex.materialize_phi(k, live);
            }
        }
        let tested = if holds {
            self.ex.switch_idx.take()
        } else {
            None
        };
        if let Some((test, target, fall)) = jcc {
            let cond = self.branch_cond(test, tested);
            out.branch_const = cond.eval().map(|taken| (taken, target, fall));
            self.ex.record_branch(&cond);
            out.branch = Some(Branch { cond, target, fall });
        }
        let mut ex = self.ex;
        out.switch_idx = ex.switch_idx.take();
        if let Some(idx) = out.switch_idx.as_ref().filter(|_| ex.emit) {
            ex.record(EffectKind::Switch(idx.clone()));
        }
        out.local_flags = ex.leave_flags(flags_out);
        ex.close(out, Some(start))
    }
}

#[cfg(test)]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
mod tests {
    use super::{decode, exec_block_a64};
    use crate::analysis::decompile::lift::{BlockFacts, Env, Pass};
    use crate::analysis::decompile::new_ctx;
    use crate::analysis::decompile::verify::Probe;
    use crate::analysis::{Analysis, Overlay};
    use crate::program::{Arch, Program, Section};

    /// A prologue's saves of the frame record and of a callee-saved
    /// register hold no slot.
    ///
    /// Those stores, made before anything writes the registers, are saves,
    /// which no line stores, in the entry block and in a block a
    /// shrink-wrapped prologue moved them to alike, while a register the
    /// callee need not preserve stays a stored value. Under the block check
    /// every store keeps its value, which the check compares.
    #[test]
    fn a_prologue_saves_the_frame_record_and_callee_saved_registers() {
        let words: [u32; 4] = [
            0xd503_233f, // ASM: paciasp
            0xa9be_7bfd, // ASM: stp x29, x30, [sp, #-0x20]!
            0xf900_0bf3, // ASM: str x19, [sp, #0x10]
            0xf900_0fe0, // ASM: str x0, [sp, #0x18]
        ];
        let mut bytes: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
        bytes.resize(0x100, 0);
        let text = Section::mapped(".text", 0x1000, 0, 0x100, false, true);
        let p = Program::raw(bytes, Arch::Arm64, 0, Some(0x1000), vec![text]);
        let a = Analysis::compute(&p);
        let f = a.function(0x1000).expect("the entry is a function");
        let overlay = Overlay::default();
        let instrs: Vec<_> = (0..4).filter_map(|k| decode(&p, 0x1000 + 4 * k)).collect();
        for (entry, checked, want) in [
            (true, false, vec![-8]),
            (false, false, vec![-8]),
            (false, true, vec![-32, -24, -16, -8]),
        ] {
            let starts = f.blocks.iter().map(|b| b.start).collect();
            let mut ctx = new_ctx(&p, &a, &overlay, f, 64, starts, &[]);
            ctx.probe = checked.then(Probe::default);
            let mut env = Env::entry();
            let facts = BlockFacts {
                entry,
                ..BlockFacts::default()
            };
            let out = exec_block_a64(&mut ctx, &instrs, &mut env, Pass::Emission, None, facts);
            let held: Vec<i64> = env.slot_bits.keys().copied().collect();
            assert_eq!(held, want, "entry {entry}: {:?}", out.lines);
            assert_eq!(env.sp, Some(-32));
            assert_eq!(out.unmodeled, 0);
        }
    }
}
