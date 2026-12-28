//! Loads and stores for the ARM32 lifter: one register, a pair, and the
//! block transfers, in every addressing mode.
//!
//! An address is the base plus an immediate or a shifted register, or a
//! literal's absolute address; off the stack pointer it is a frame offset,
//! so the access is a stack slot. A pre-indexed access writes the address
//! back to its base and a post-indexed one the base plus the offset, after
//! the access. `push` and `stm` store the lowest register at the lowest
//! address, `pop` and `ldm` load them so, and a `strex` is its store and a
//! status of zero.

use super::super::expr::{Cond, Expr, Op, Ty, fold, mask, sign_extend, ternary};
use super::super::lift::EffectKind;
use super::super::lift::region::Place;
use super::flags::zero_test;
use super::float::{self, bits};
use super::{Lift, offset};
use crate::isa::a32::{
    Addr, Block, DpKind, Index, Insn, Offset, Op as AOp, Operand, PC, Reg, Shift, Width,
};

/// The type a load or store of `width` moves.
///
/// # Arguments
///
/// * `width` - What it moves.
pub(super) fn access(width: Width) -> Ty {
    match width {
        Width::Word => Ty::U32,
        Width::Byte | Width::SByte => Ty::U8,
        Width::Half | Width::SHalf => Ty::U16,
    }
}

/// A register shifted by a constant for an address, without the carry.
///
/// # Arguments
///
/// * `x` - The register's value.
/// * `shift` - The shift.
/// * `n` - The amount.
fn scaled(x: Expr, shift: Shift, n: u8) -> Expr {
    let by = Expr::Const(u64::from(n));
    match (shift, n) {
        (_, 0) => x,
        (Shift::Lsl, _) => fold(Op::Shl, x, by, 32),
        (Shift::Lsr, _) => fold(Op::Shr(32), x, by, 32),
        (Shift::Asr, _) => super::step::sar(x, by),
        (Shift::Ror | Shift::Rrx, _) => fold(Op::Ror(32), x, by, 32),
    }
}

impl Lift<'_, '_> {
    /// The address a memory operand names, and the value it writes back
    /// to its base.
    ///
    /// # Arguments
    ///
    /// * `i` - The instruction.
    /// * `a` - The operand.
    pub(super) fn address(&self, i: &Insn, a: Addr) -> (Expr, Option<(Reg, Expr)>) {
        let base = if a.base == PC {
            Expr::Const(i.pc() & !3 & super::WORD)
        } else {
            self.get(i, a.base)
        };
        let at = match a.offset {
            Offset::Imm(d) => offset(base.clone(), i64::from(d)),
            Offset::Reg {
                rm,
                sub,
                shift,
                amount,
            } => {
                let off = scaled(self.get(i, rm), shift, amount);
                fold(if sub { Op::Sub } else { Op::Add }, base.clone(), off, 32)
            }
        };
        match a.index {
            Index::Offset => (at, None),
            Index::Pre => (at.clone(), Some((a.base, at))),
            Index::Post => (base, Some((a.base, at))),
        }
    }

    /// What a memory operand writes back to its base, read once the access is
    /// done.
    ///
    /// The access may write out a store whose slot the base's pending value
    /// names, and the base with it: only the register then names what the
    /// machine adds to. [`Lift::span`] is read again for the same reason.
    ///
    /// # Arguments
    ///
    /// * `i` - The instruction.
    /// * `a` - The operand.
    fn write_back(&self, i: &Insn, a: Addr) -> Option<(Reg, Expr)> {
        self.address(i, a).1
    }

    /// The value a load from a literal pool reads: the bytes the image
    /// holds at a `pc`-relative address in a section nothing writes, which
    /// are as constant as the code around them.
    ///
    /// # Arguments
    ///
    /// * `a` - The load's memory operand.
    /// * `at` - The address it names.
    /// * `n` - The bytes it reads, 1 to 8.
    ///
    /// # Returns
    ///
    /// The little-endian value, or `None` for a load that is no literal's.
    pub(super) fn literal(&self, a: Addr, at: &Expr, n: u16) -> Option<u64> {
        let Expr::Const(va) = *at else {
            return None;
        };
        if a.base != PC || a.index != Index::Offset {
            return None;
        }
        let program = self.ex.ctx.program;
        if program.section_at(va)?.writable {
            return None;
        }
        let bytes = program.read_va(va, usize::from(n))?;
        Some(
            bytes
                .iter()
                .rev()
                .fold(0, |acc, b| (acc << 8) | u64::from(*b)),
        )
    }

    /// Lifts a load or store of core registers.
    ///
    /// # Arguments
    ///
    /// * `i` - The instruction.
    ///
    /// # Returns
    ///
    /// `None` for a form not modeled: one that writes `pc` (lifted as the
    /// jump or return it is), or a base written back that is also loaded.
    pub(super) fn memory(&mut self, i: &Insn) -> Option<()> {
        match i.op {
            AOp::Load { width, rt, addr } | AOp::LoadEx { width, rt, addr } => {
                if rt == PC {
                    return None;
                }
                let (at, _) = self.address(i, addr);
                if let Some(t) = self.dispatch_index(i, addr) {
                    self.table_idx = Some(t);
                }
                let ty = access(width);
                let v = match self.literal(addr, &at, u16::from(ty.bits() / 8)) {
                    Some(c) => Expr::Const(c),
                    None => self.ex.read_at(at, ty),
                };
                let v = if width.signed() {
                    sign_extend(v, ty.bits())
                } else {
                    v
                };
                let mut writes = vec![(rt, v)];
                writes.extend(self.write_back(i, addr));
                self.write_all(writes);
                Some(())
            }
            AOp::Store { width, rt, addr } => {
                self.store_one(i, width, rt, addr);
                if let Some((r, a)) = self.write_back(i, addr) {
                    self.write(r, a);
                }
                Some(())
            }
            AOp::StoreEx {
                width,
                rd,
                rt,
                addr,
            } => {
                self.store_one(i, width, rt, addr);
                self.put(rd, Expr::Const(0))
            }
            AOp::LoadDual { rt, rt2, addr } => {
                let (at, _) = self.address(i, addr);
                let words = self.ex.read_each(vec![at.clone(), offset(at, 4)], Ty::U32);
                let mut writes: Vec<(Reg, Expr)> = [rt, rt2].into_iter().zip(words).collect();
                writes.extend(self.write_back(i, addr));
                self.write_all(writes);
                Some(())
            }
            AOp::StoreDual { rt, rt2, addr } => {
                self.store_words(i, [rt, rt2], &|l| l.address(i, addr).0);
                if let Some((r, w)) = self.write_back(i, addr) {
                    self.write(r, w);
                }
                Some(())
            }
            AOp::Ldm {
                rn,
                regs,
                wback,
                block,
            } => self.load_multiple(i, rn, regs & 0x7fff, wback, block),
            AOp::Stm {
                rn,
                regs,
                wback,
                block,
            } => {
                if regs & 0x8000 != 0 {
                    return None;
                }
                let bytes = 4 * i64::from(regs.count_ones());
                self.store_words(i, list(regs), &|l| l.span(i, rn, bytes, block).0);
                if wback {
                    self.write(rn, self.span(i, rn, bytes, block).1);
                }
                Some(())
            }
            AOp::Dp { .. }
            | AOp::Movw { .. }
            | AOp::Movt { .. }
            | AOp::Adr { .. }
            | AOp::Mul { .. }
            | AOp::MulLong { .. }
            | AOp::Smmul { .. }
            | AOp::Smulxy { .. }
            | AOp::Div { .. }
            | AOp::Clz { .. }
            | AOp::Rbit { .. }
            | AOp::Rev { .. }
            | AOp::Rev16 { .. }
            | AOp::Revsh { .. }
            | AOp::Bfx { .. }
            | AOp::Sat { .. }
            | AOp::Bfi { .. }
            | AOp::Extend { .. }
            | AOp::B { .. }
            | AOp::Bl { .. }
            | AOp::Blx { .. }
            | AOp::BlxReg { .. }
            | AOp::Bx { .. }
            | AOp::Cbz { .. }
            | AOp::Tb { .. }
            | AOp::It { .. }
            | AOp::Svc { .. }
            | AOp::Trap
            | AOp::Nop
            | AOp::Mrs { .. }
            | AOp::Msr { .. }
            | AOp::VLoad { .. }
            | AOp::VStore { .. }
            | AOp::VLdm { .. }
            | AOp::VStm { .. }
            | AOp::FpBin { .. }
            | AOp::FpUn { .. }
            | AOp::FpImm { .. }
            | AOp::FpCmp { .. }
            | AOp::Vcvt { .. }
            | AOp::VmovCore { .. }
            | AOp::VmovPair { .. }
            | AOp::Vmrs { .. }
            | AOp::Vmsr { .. }
            | AOp::Neon { .. }
            | AOp::Unknown
            | AOp::Invalid => None,
        }
    }

    /// The loads of `ldm` and `pop`, `pc` left out: each listed register
    /// from its word, the base written back.
    ///
    /// # Arguments
    ///
    /// * `i` - The instruction.
    /// * `rn` - The base.
    /// * `regs` - The registers, `pc` not among them.
    /// * `wback` - Whether the base is written back.
    /// * `block` - The order.
    pub(super) fn load_multiple(
        &mut self,
        i: &Insn,
        rn: Reg,
        regs: u16,
        wback: bool,
        block: Block,
    ) -> Option<()> {
        let all = if let AOp::Ldm { regs: r, .. } = i.op {
            r
        } else {
            regs
        };
        let bytes = 4 * i64::from(all.count_ones());
        let start = self.span(i, rn, bytes, block).0;
        let at = list(regs)
            .zip(0i64..)
            .map(|(_, k)| offset(start.clone(), 4 * k));
        let words = self.ex.read_each(at.collect(), Ty::U32);
        let mut writes: Vec<(Reg, Expr)> = list(regs).zip(words).collect();
        if wback && regs & (1 << register_number(rn)) == 0 {
            writes.push((rn, self.span(i, rn, bytes, block).1));
        }
        self.write_all(writes);
        Some(())
    }

    /// Returns the address of each element an instruction loads or stores,
    /// and what each moves.
    ///
    /// # Arguments
    ///
    /// * `i` - The instruction.
    ///
    /// # Returns
    ///
    /// `None` for an instruction that names no memory, and for an Advanced
    /// SIMD transfer, whose elements the decoder does not say.
    pub(super) fn elements(&self, i: &Insn) -> Option<(Vec<Expr>, Ty)> {
        let (start, count, ty) = match i.op {
            AOp::VLdm {
                rn,
                first,
                count,
                db,
                ..
            }
            | AOp::VStm {
                rn,
                first,
                count,
                db,
                ..
            } => {
                let bytes = i64::from(bits(first) / 8) * i64::from(count);
                let block = if db { Block::Db } else { Block::Ia };
                let start = self.span(i, rn, bytes, block).0;
                (start, u32::from(count), float::ty(first))
            }
            AOp::Ldm {
                rn, regs, block, ..
            }
            | AOp::Stm {
                rn, regs, block, ..
            } => {
                let count = regs.count_ones();
                let start = self.span(i, rn, 4 * i64::from(count), block).0;
                (start, count, Ty::U32)
            }
            AOp::VLoad { vd, addr } | AOp::VStore { vd, addr } => {
                (self.address(i, addr).0, 1, float::ty(vd))
            }
            AOp::Load { width, addr, .. }
            | AOp::LoadEx { width, addr, .. }
            | AOp::Store { width, addr, .. }
            | AOp::StoreEx { width, addr, .. } => (self.address(i, addr).0, 1, access(width)),
            AOp::LoadDual { addr, .. } | AOp::StoreDual { addr, .. } => {
                (self.address(i, addr).0, 2, Ty::U32)
            }
            AOp::Neon { .. }
            | AOp::Unknown
            | AOp::Invalid
            | AOp::Mrs { .. }
            | AOp::Msr { .. }
            | AOp::Vmrs { .. }
            | AOp::Vmsr { .. }
            | AOp::VmovCore { .. }
            | AOp::VmovPair { .. }
            | AOp::Vcvt { .. }
            | AOp::FpCmp { .. }
            | AOp::FpImm { .. }
            | AOp::FpUn { .. }
            | AOp::FpBin { .. }
            | AOp::Nop
            | AOp::Trap
            | AOp::Svc { .. }
            | AOp::It { .. }
            | AOp::Tb { .. }
            | AOp::Cbz { .. }
            | AOp::Bx { .. }
            | AOp::BlxReg { .. }
            | AOp::Blx { .. }
            | AOp::Bl { .. }
            | AOp::B { .. }
            | AOp::Extend { .. }
            | AOp::Bfi { .. }
            | AOp::Bfx { .. }
            | AOp::Sat { .. }
            | AOp::Revsh { .. }
            | AOp::Rev16 { .. }
            | AOp::Rev { .. }
            | AOp::Rbit { .. }
            | AOp::Clz { .. }
            | AOp::Div { .. }
            | AOp::Smulxy { .. }
            | AOp::Smmul { .. }
            | AOp::MulLong { .. }
            | AOp::Mul { .. }
            | AOp::Adr { .. }
            | AOp::Movt { .. }
            | AOp::Movw { .. }
            | AOp::Dp { .. } => return None,
        };
        let size = i64::from(ty.bits() / 8);
        let at = (0..i64::from(count)).map(|k| offset(start.clone(), k * size));
        Some((at.collect(), ty))
    }

    /// Returns the memory an instruction names: its first address and its
    /// length in bytes, `None` for an Advanced SIMD transfer whose length
    /// the decoder does not say.
    ///
    /// # Arguments
    ///
    /// * `i` - The instruction.
    ///
    /// # Returns
    ///
    /// `None` when it names no address.
    pub(super) fn touched(&self, i: &Insn) -> Option<Place> {
        if let AOp::Neon { transfer, .. } = i.op {
            return transfer.map(|t| (self.get(i, t.at), t.bytes));
        }
        let (at, ty) = self.elements(i)?;
        let len = u32::from(ty.bits() / 8) * u32::try_from(at.len()).ok()?;
        Some((at.into_iter().next()?, Some(len)))
    }

    /// Stores the low bits of one register.
    ///
    /// # Arguments
    ///
    /// * `i` - The instruction.
    /// * `width` - What it moves.
    /// * `rt` - The register.
    /// * `addr` - The memory operand.
    fn store_one(&mut self, i: &Insn, width: Width, rt: Reg, addr: Addr) {
        let ty = access(width);
        let v = self.get(i, rt);
        let v = if ty.bits() < 32 {
            mask(v, (1u64 << ty.bits()) - 1)
        } else {
            v
        };
        let (at, _) = self.address(i, addr);
        self.ex.store_at(at, ty, v);
    }

    /// Stores registers to consecutive words.
    ///
    /// Each register and the address are read just before their own store:
    /// a store may write out a value that read the bytes it overwrites, and
    /// only the register then names what the machine stores (`ldrb r1,
    /// [sp, #1]; strd r0, r1, [sp]`).
    ///
    /// # Arguments
    ///
    /// * `i` - The instruction.
    /// * `regs` - The registers, in the order of their words.
    /// * `start` - Reads the address of the first word.
    fn store_words(
        &mut self,
        i: &Insn,
        regs: impl IntoIterator<Item = Reg>,
        start: &dyn Fn(&Self) -> Expr,
    ) {
        for (k, r) in (0i64..).zip(regs) {
            let (at, v) = (offset(start(self), 4 * k), self.get(i, r));
            self.ex.store_at(at, Ty::U32, v);
        }
    }

    /// The first address a block transfer touches and the base it writes
    /// back.
    ///
    /// # Arguments
    ///
    /// * `i` - The instruction.
    /// * `rn` - The base.
    /// * `bytes` - The length of every register it moves, `pc` among them.
    /// * `block` - The order.
    pub(super) fn span(&self, i: &Insn, rn: Reg, bytes: i64, block: Block) -> (Expr, Expr) {
        let base = self.get(i, rn);
        match block {
            Block::Ia => (base.clone(), offset(base, bytes)),
            Block::Ib => (offset(base.clone(), 4), offset(base, bytes)),
            Block::Da => (offset(base.clone(), 4 - bytes), offset(base, -bytes)),
            Block::Db => (offset(base.clone(), -bytes), offset(base, -bytes)),
        }
    }

    /// The index of the jump table a load reads an entry of, when the
    /// block dispatches through it: the load's index register.
    ///
    /// # Arguments
    ///
    /// * `i` - The load.
    /// * `addr` - Its address.
    fn dispatch_index(&self, i: &Insn, addr: Addr) -> Option<Expr> {
        if self.table_load != Some(i.va) {
            return None;
        }
        let Offset::Reg { rm, .. } = addr.offset else {
            return None;
        };
        Some(self.get(i, rm))
    }

    /// Where a jump that computes its own target goes: `ldr pc`, `tbb`,
    /// `tbh` and `add pc`, a dispatch whose table the analysis left out.
    ///
    /// A loaded target keeps its Thumb bit, as `bx` keeps that of its register;
    /// a computed one has none.
    ///
    /// # Arguments
    ///
    /// * `i` - The jump.
    ///
    /// # Returns
    ///
    /// The address, or `None` for any other jump and for a load that writes
    /// its base back.
    pub(super) fn dispatched(&mut self, i: &Insn) -> Option<Expr> {
        let to = if let AOp::Load {
            width: Width::Word,
            addr,
            ..
        } = i.op
            && addr.index == Index::Offset
        {
            let (at, _) = self.address(i, addr);
            self.ex.read_at(at, Ty::U32)
        } else if let AOp::Tb { half, rn, rm } = i.op {
            let (ty, by) = if half { (Ty::U16, 1) } else { (Ty::U8, 0) };
            let index = scaled(self.get(i, rm), Shift::Lsl, by);
            let at = fold(Op::Add, self.get(i, rn), index, 32);
            let entry = scaled(self.ex.read_at(at, ty), Shift::Lsl, 1);
            fold(Op::Add, self.get(i, PC), entry, 32)
        } else if let AOp::Dp {
            kind: DpKind::Add,
            rn,
            src:
                Operand::Reg {
                    rm,
                    shift: Shift::Lsl,
                    amount,
                },
            ..
        } = i.op
        {
            let by = scaled(self.get(i, rm), Shift::Lsl, amount);
            mask(fold(Op::Add, self.get(i, rn), by, 32), super::WORD & !1)
        } else {
            return None;
        };
        Some(to)
    }

    /// A store under a condition: memory takes the value when the
    /// condition holds and keeps what it held otherwise, the text an `if`
    /// around the store. Write-back forms are not modeled.
    ///
    /// The condition was read with the operands, so it is held with them
    /// while the values the store may change are written out: after `cmp
    /// r5, #0; ldr r5, [r6]; strne r1, [r7]` it asks of the `r5` compared.
    ///
    /// # Arguments
    ///
    /// * `i` - The store.
    /// * `cond` - Its condition on the flags.
    pub(super) fn conditional_store(&mut self, i: &Insn, cond: Cond) -> Option<()> {
        let AOp::Store { width, rt, addr } = i.op else {
            return None;
        };
        if addr.index != Index::Offset {
            return None;
        }
        let ty = access(width);
        let v = self.get(i, rt);
        let mut new = if ty.bits() < 32 {
            mask(v, (1u64 << ty.bits()) - 1)
        } else {
            v
        };
        let (mut at, _) = self.address(i, addr);
        if matches!(at, Expr::Sp(_)) {
            return None;
        }
        let loaded = self.ex.read_at(at.clone(), ty);
        let mut seen = self.ex.tmp_of(&loaded, ty);
        let word = self.ex.word_ty();
        let mut asked = Expr::Cond(Box::new(cond));
        self.ex.settle_write_around(
            &mut at,
            None,
            false,
            &mut [(&mut new, ty), (&mut asked, word)],
        );
        self.ex.protect_memory_around(&mut [
            (&mut at, word),
            (&mut new, ty),
            (&mut seen, ty),
            (&mut asked, word),
        ]);
        let c = match asked {
            Expr::Cond(c) => *c,
            held => zero_test(held, false),
        };
        let kept = ternary(c.clone(), new.clone(), seen);
        self.ex.note_escape(&kept);
        if let Some(p) = &mut self.ex.ctx.probe {
            p.store(&at, ty, &kept);
        }
        if self.ex.emit {
            let names = self.ex.names();
            let shown = c.render(&names, false);
            let lhs = Expr::deref(at.clone(), ty).render(&names);
            let rhs = new.render(&names);
            self.ex.lines.push(format!("if ({shown}) {{"));
            self.ex.lines.push(format!("{lhs} = {rhs};"));
            self.ex.lines.push("}".to_owned());
        }
        self.ex.record(EffectKind::Store(Box::new((at, ty, kept))));
        Some(())
    }
}

/// The registers of a block transfer, lowest first.
///
/// # Arguments
///
/// * `regs` - Bit `n` for `rn`.
pub(super) fn list(regs: u16) -> impl Iterator<Item = Reg> {
    (0u8..16).filter(move |n| regs & (1 << n) != 0).map(Reg::R)
}

/// The number of a core register.
///
/// # Arguments
///
/// * `r` - The register.
fn register_number(r: Reg) -> u8 {
    match r {
        Reg::R(n) => n,
        Reg::S(_) | Reg::D(_) => 0,
    }
}
