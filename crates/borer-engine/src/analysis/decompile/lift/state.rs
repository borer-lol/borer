//! The executor's state: register and memory reads and writes, stack slots, and
//! writing values out.

use super::region::{Region, STORE_BYTES_MAX, bytes_of, ranges_overlap};
use super::*;
use crate::analysis::decompile::expr_render::register_mask;
use crate::analysis::decompile::frame::{Access, subnormal};

/// Returns how many bytes an instruction's memory operand is, and as many
/// as there are when the instruction does not say.
///
/// # Arguments
///
/// * `instr` - The instruction.
pub(super) fn operand_bytes(instr: &Instruction) -> i64 {
    memory_len(instr.memory_size()).map_or(i64::MAX, i64::from)
}

/// Returns how many bytes a memory size is, where it says so.
///
/// # Arguments
///
/// * `size` - The size.
pub(super) fn memory_len(size: MemorySize) -> Option<u32> {
    u32::try_from(size.size()).ok().filter(|&n| n != 0)
}

/// Tells whether a variable is a machine register whose pending value
/// liveness may drop.
///
/// One is an x86 register, an arm64 general or `v` register, or an ARM32
/// or RISC-V register other than the stack pointer, which is tracked as an
/// offset, not a value. Every variant is named, so a new kind of variable
/// is decided here and not left out.
///
/// # Arguments
///
/// * `k` - The variable.
pub(in crate::analysis::decompile) fn is_register(k: Key) -> bool {
    use crate::isa::{a32, a64, rv};
    match k {
        Key::Reg(_) | Key::A64(a64::Reg::X(_) | a64::Reg::V(_)) => true,
        Key::A32(r) => r != a32::SP,
        Key::Rv(r) => r != rv::SP,
        Key::A64(a64::Reg::Sp | a64::Reg::Zr)
        | Key::Slot(_)
        | Key::Global(..)
        | Key::Tmp(_)
        | Key::Param(_) => false,
    }
}

/// What the reader of a pending value looks at.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Operand {
    /// All of it.
    Whole,
    /// Its low bits, this many.
    Low(u8),
    /// The float of this many bits it holds.
    Float(u8),
}

/// Returns the flags with each operand replaced.
///
/// Two equal operands are replaced once, so a compare of a value with
/// itself stays one.
///
/// # Arguments
///
/// * `flags` - The flags.
/// * `replace` - Returns what an operand becomes, given what the flags look
///   at of it.
fn map_operands(flags: Flags, replace: &mut dyn FnMut(Expr, Operand) -> Expr) -> Flags {
    let mut pair = |l: Expr, r: Expr, kind| {
        let same = l == r;
        let l = replace(l, kind);
        let r = if same { l.clone() } else { replace(r, kind) };
        (l, r)
    };
    match flags {
        Flags::Cmp(l, r, bits) => {
            let (l, r) = pair(l, r, Operand::Low(bits));
            Flags::Cmp(l, r, bits)
        }
        Flags::Float(l, r, bits) => {
            let (l, r) = pair(l, r, Operand::Float(bits));
            Flags::Float(l, r, bits)
        }
        Flags::FCmp(p, l, r, bits) => {
            let (l, r) = pair(l, r, Operand::Float(bits));
            Flags::FCmp(p, l, r, bits)
        }
        Flags::Test(l, r, bits) => {
            let (l, r) = pair(l, r, Operand::Low(bits));
            Flags::Test(l, r, bits)
        }
        Flags::Add(l, r, bits) => {
            let (l, r) = pair(l, r, Operand::Low(bits));
            Flags::Add(l, r, bits)
        }
        Flags::Result(e, bits) => Flags::Result(replace(e, Operand::Low(bits)), bits),
        Flags::Shift(e, bits, c) => {
            let (e, c) = (replace(e, Operand::Whole), replace(c, Operand::Whole));
            Flags::Shift(e, bits, c)
        }
        Flags::Carry(e) => Flags::Carry(replace(e, Operand::Whole)),
        Flags::Truth(e, cc) => Flags::Truth(replace(e, Operand::Whole), cc),
        Flags::Unknown => Flags::Unknown,
    }
}

impl<'a> Exec<'_, 'a> {
    /// Returns the name resolver for rendering.
    pub(in crate::analysis::decompile) fn names(&self) -> Names<'a> {
        self.ctx.names()
    }

    /// Returns the decoder bitness (32 or 64).
    pub(super) fn bitness(&self) -> u32 {
        self.ctx.bitness
    }

    /// Returns the text variable of an x86 register (its canonical parent).
    ///
    /// Code the lifters share may compare it with a key, but asks no register
    /// set for it: another instruction set's function would answer for the
    /// register that shares its code ([`regs::code`]).
    ///
    /// # Arguments
    ///
    /// * `r` - Any register.
    pub(super) fn canon(&self, r: Register) -> Key {
        Key::Reg(canon(r, self.bitness()))
    }

    /// Returns the stack pointer register for this bitness.
    pub(super) fn rsp(&self) -> Register {
        if self.bitness() == 32 {
            Register::ESP
        } else {
            Register::RSP
        }
    }

    /// Tells whether a register write lands on the stack pointer, a narrow
    /// one included.
    ///
    /// A 64-bit program that writes `esp` (`lea esp, [rbx+c]`, `xchg esp,
    /// eax`) moves the stack pointer as surely as one that writes `rsp`;
    /// comparing the full register would miss it and leave the tracked
    /// offset at a value the machine no longer holds.
    ///
    /// # Arguments
    ///
    /// * `r` - The register written.
    pub(super) fn is_stack_pointer(&self, r: Register) -> bool {
        self.canon(r) == self.canon(self.rsp())
    }

    /// Returns the accumulator register for this bitness.
    pub(super) fn rax(&self) -> Register {
        if self.bitness() == 32 {
            Register::EAX
        } else {
            Register::RAX
        }
    }

    /// Returns the data register for this bitness (high half of products).
    pub(super) fn rdx(&self) -> Register {
        if self.bitness() == 32 {
            Register::EDX
        } else {
            Register::RDX
        }
    }

    /// Returns the machine word type for this bitness.
    pub(in crate::analysis::decompile) fn word_ty(&self) -> Ty {
        if self.bitness() == 32 {
            Ty::U32
        } else {
            Ty::U64
        }
    }

    /// Reads a register as an expression.
    ///
    /// The stack pointer reads as its tracked offset; byte and word registers
    /// mask (and shift, for `ah`-style registers) their parent's value, unless
    /// the parent holds a value a call left no wider than the lane read
    /// ([`Env::narrow`]); 32-bit reads are not masked (documented roughness,
    /// the lifter's invariant).
    ///
    /// # Arguments
    ///
    /// * `r` - The register as written in the instruction.
    pub(super) fn reg_read(&self, r: Register) -> Expr {
        self.reg_low(r, WHOLE)
    }

    /// Reads a register as [`Exec::reg_read`] does, for a reader that keeps
    /// only the low bits of what it computes from it.
    ///
    /// The block's equality assumption reaches such a read as far as the
    /// reader keeps the value ([`Exec::assumed`]): under `ecx == 5`, the
    /// `rcx` in `lea eax, [rcx+8]` is 5, since the sum's low half is all
    /// the `lea` keeps.
    ///
    /// # Arguments
    ///
    /// * `r` - The register as written in the instruction.
    /// * `bits` - How many low bits of the value the reader keeps.
    pub(super) fn reg_low(&self, r: Register, bits: u8) -> Expr {
        if r == self.rsp() {
            return match self.env.sp {
                Some(k) => Expr::Sp(k),
                None => self
                    .env
                    .vals
                    .get(&self.canon(r))
                    .cloned()
                    .unwrap_or(Expr::Var(self.canon(r))),
            };
        }
        let key = self.canon(r);
        let narrow = self.env.narrow.get(&key).copied().unwrap_or(64);
        let read = match r.size() {
            1 if is_high_byte(r) => 16,
            8 if narrow == 32 && self.ctx.bitness == 64 => 32,
            n => u8::try_from(8 * n).unwrap_or(WHOLE),
        };
        let full = self.assumed(self.env.get(key), read.min(bits));
        match r.size() {
            1 if is_high_byte(r) => high_byte(full),
            1 if narrow <= 8 => full,
            1 => mask(full, 0xff),
            2 if narrow <= 16 => full,
            2 => mask(full, 0xffff),
            8 if narrow == 32 && self.ctx.bitness == 64 => mask(full, 0xffff_ffff),
            _ => full,
        }
    }

    /// A register's whole value as the environment holds it, its upper half
    /// cleared when a 32-bit write left it so: the value a byte or word
    /// write merges into (`mov r12d, eax; xor r12b, 1` keeps `rax`'s upper
    /// half out of `r12`).
    ///
    /// # Arguments
    ///
    /// * `key` - The register.
    pub(super) fn full_value(&self, key: Key) -> Expr {
        let v = self.env.get(key);
        if self.ctx.bitness == 64 && self.env.narrow.get(&key) == Some(&32) {
            mask(v, 0xffff_ffff)
        } else {
            v
        }
    }

    /// Applies the block's equality assumption to a value being read.
    ///
    /// A fact of the whole variable replaces it wherever the value reads
    /// it. A fact of its low bits (`cmp ecx, 5` of a 64-bit `rcx`) says
    /// nothing of the rest, so it replaces only a read that is the variable
    /// itself and no wider than the compare: `mov eax, ecx` reads 5, and
    /// `mov [rdx], rcx` stores the variable.
    ///
    /// # Arguments
    ///
    /// * `e` - The value as the environment holds it.
    /// * `bits` - How many of its low bits the read uses.
    ///
    /// # Returns
    ///
    /// `e` with the assumed variable replaced by its constant, or `e` itself.
    pub(in crate::analysis::decompile) fn assumed(&self, e: Expr, bits: u8) -> Expr {
        match self.assume {
            Some((k, c, WHOLE)) if e.mentions(k) => e.subst(&Expr::Var(k), &Expr::Const(c)),
            Some((k, c, known)) if bits <= known && e.is_var(k) => Expr::Const(c),
            _ => e,
        }
    }

    /// Reads operand `op` of `instr` as an expression.
    ///
    /// # Arguments
    ///
    /// * `instr` - The instruction.
    /// * `op` - Operand index.
    ///
    /// # Returns
    ///
    /// The register or memory value, the branch target or immediate as a
    /// constant, and `0` for operand kinds the lifter does not model.
    pub(super) fn val(&mut self, instr: &Instruction, op: u32) -> Expr {
        match instr.op_kind(op) {
            OpKind::Register => self.reg_read(instr.op_register(op)),
            OpKind::Memory => self.mem_read(instr, op),
            OpKind::NearBranch16 | OpKind::NearBranch32 | OpKind::NearBranch64 => {
                Expr::Const(instr.near_branch_target())
            }
            k if is_imm(k) => Expr::Const(instr.immediate(op)),
            _ => Expr::Const(0),
        }
    }

    /// Reads the operand of a bit count, scan or byte swap at the width the
    /// instruction works on.
    ///
    /// A count, scan or swap of a value depends on its width, not only on
    /// its value (`lzcnt eax, ecx` counts from bit 31), and the register's
    /// value is read whole (a 32-bit read is not masked), so an
    /// operand narrower than the machine word is cast to its width: the
    /// operation is the one on its operand's type, as C reads
    /// `lzcnt((uint32_t)x)`. A load of that width already has it.
    ///
    /// # Arguments
    ///
    /// * `instr` - The instruction.
    /// * `op` - Operand index.
    /// * `bits` - The operation's width.
    pub(super) fn lane_operand(&mut self, instr: &Instruction, op: u32, bits: u8) -> Expr {
        let v = self.val(instr, op);
        match &v {
            _ if bits >= self.word_ty().bits() => v,
            Expr::Const(_) => v,
            Expr::Deref(_, t) | Expr::Cast(_, t, _) | Expr::Bitcast(_, t) if t.bits() == bits => v,
            _ => IntCast::Trunc.cast(v, Ty::from_bits(bits)),
        }
    }

    /// Builds the address expression of the instruction's memory operand.
    ///
    /// A missing base yields a constant, and so does a `rip` or `eip` one,
    /// as iced sums it with the next instruction's address. `fs`/`gs`
    /// segment prefixes add the segment register as a variable. A 16-bit
    /// address ([`crate::disasm::addresses_16_bit`]) reads the 16-bit
    /// registers and takes its displacement as the signed word it is. The
    /// sum wraps at the bits the operand is addressed with
    /// ([`crate::disasm::address_bits`]).
    ///
    /// # Arguments
    ///
    /// * `instr` - The instruction.
    /// * `op` - Operand index (iced exposes one memory operand per instruction).
    pub(super) fn addr(&self, instr: &Instruction, op: u32) -> Expr {
        let _ = op;
        self.addr_low(instr, WHOLE)
    }

    /// Builds the address a `lea` computes, read as far as its destination
    /// keeps it ([`Exec::addr_low`]).
    ///
    /// The sum is taken at 64 bits, so one that folds to a constant is cut
    /// to what the destination keeps: under `ecx == 0xffffffff`, `lea eax,
    /// [rcx+8]` is 7, not `0x100000007`.
    ///
    /// # Arguments
    ///
    /// * `instr` - The `lea`, its destination a register.
    pub(super) fn lea(&self, instr: &Instruction) -> Expr {
        let kept = u8::try_from(8 * instr.op0_register().size()).unwrap_or(WHOLE);
        match self.addr_low(instr, kept) {
            Expr::Const(c) => Expr::Const(c & mask_bits(kept)),
            a => a,
        }
    }

    /// Builds the address [`Exec::addr`] builds, for a reader that keeps
    /// only its low bits: a `lea` into a 32-bit register keeps the low half
    /// of the sum, which the low halves of its registers decide
    /// ([`Exec::reg_low`]).
    ///
    /// The sum is taken at 64 bits. In 32-bit code the machine wraps it at
    /// 4 GiB, so one that folds to a constant is cut there: `[ecx+8]` with
    /// `ecx` 0xffffffff is 7. A 32-bit address in 64-bit code
    /// ([`crate::disasm::wraps_at_32`]) wraps there too, folded or not:
    /// under `ecx == 0xffffffff`, `lea rax, [ecx+8]` is 7, not
    /// `0x100000007`.
    ///
    /// # Arguments
    ///
    /// * `instr` - The instruction.
    /// * `bits` - How many low bits of the address the reader keeps.
    fn addr_low(&self, instr: &Instruction, bits: u8) -> Expr {
        let sixteen = crate::disasm::addresses_16_bit(instr);
        let disp = if sixteen {
            i64::from(crate::num::lo16(instr.memory_displacement64()).cast_signed()).cast_unsigned()
        } else {
            crate::disasm::displacement(instr, self.bitness()).cast_unsigned()
        };
        let base = instr.memory_base();
        let mut e = if instr.is_ip_rel_memory_operand() {
            Expr::Const(instr.ip_rel_memory_address())
        } else if base == Register::None {
            Expr::Const(disp)
        } else {
            fold(Op::Add, self.reg_low(base, bits), Expr::Const(disp), 64)
        };
        let index = instr.memory_index();
        if index != Register::None {
            let scaled = fold(
                Op::Mul,
                self.reg_low(index, bits),
                Expr::Const(u64::from(instr.memory_index_scale())),
                64,
            );
            e = fold(Op::Add, e, scaled, 64);
        }
        let kept = crate::disasm::address_bits(instr, self.bitness());
        if kept < 64 && (kept == 16 || self.bitness() == 64 || matches!(e, Expr::Const(_))) {
            e = fold(Op::And, e, Expr::Const(mask_bits(kept)), 64);
        }
        let seg = instr.segment_prefix();
        if matches!(seg, Register::FS | Register::GS) {
            e = fold(Op::Add, Expr::Var(Key::Reg(seg)), e, 64);
        }
        if let Expr::Sp(k) = &e {
            self.rounded(base, *k);
        }
        self.in_alloca(e)
    }

    /// Spells an address inside a block an `alloca` made room for through
    /// the variable that holds the block's address.
    ///
    /// `[rcx+rax]` with `rcx` the stack pointer before the `alloca` and
    /// `rax` its size negated is the block's first byte, whichever way the
    /// sum is written ([`dynamic_room`]), and a constant past it is an
    /// offset into the block.
    ///
    /// # Arguments
    ///
    /// * `e` - The address.
    ///
    /// # Returns
    ///
    /// The address through the block's variable, or `e` itself.
    fn in_alloca(&self, e: Expr) -> Expr {
        if self.env.allocas.is_empty() {
            return e;
        }
        let (room, past) = match &e {
            Expr::Bin(Op::Add, l, r) => match (&**l, &**r) {
                (inner, Expr::Const(c)) if !matches!(inner, Expr::Sp(_)) => (inner.clone(), *c),
                _ => (e.clone(), 0),
            },
            _ => (e.clone(), 0),
        };
        let Some((k, size)) = room_below(&room) else {
            return e;
        };
        let held = self
            .env
            .allocas
            .iter()
            .find(|(at, n, _)| *at == k && *n == size)
            .map(|(_, _, t)| Expr::Var(*t));
        match held {
            Some(t) if past == 0 => t,
            Some(t) => fold(Op::Add, t, Expr::Const(past), 64),
            None => e,
        }
    }

    /// Returns the access type of the instruction's memory operand.
    ///
    /// # Arguments
    ///
    /// * `instr` - The instruction.
    pub(super) fn mem_ty(instr: &Instruction) -> Ty {
        let ms = instr.memory_size();
        Ty::from_size(ms.size(), is_float(ms))
    }

    /// Reads the instruction's memory operand.
    ///
    /// Stack slots read through [`Exec::slot_read`]; constant data addresses
    /// become named globals (recorded for declaration); anything else is a
    /// typed dereference.
    ///
    /// # Arguments
    ///
    /// * `instr` - The instruction.
    /// * `op` - Operand index.
    pub(super) fn mem_read(&mut self, instr: &Instruction, op: u32) -> Expr {
        let ty = Self::mem_ty(instr);
        let addr = self.addr(instr, op);
        let addr = self.tls_to_global(addr);
        self.read_operand(addr, ty, operand_bytes(instr))
    }

    /// Reads a memory operand at `addr`, accounting for the bytes of a slot
    /// past those its type says ([`Exec::read_past_slot`]).
    ///
    /// # Arguments
    ///
    /// * `addr` - The address.
    /// * `ty` - The access type.
    /// * `bytes` - The operand's length.
    pub(super) fn read_operand(&mut self, addr: Expr, ty: Ty, bytes: i64) -> Expr {
        if let Expr::Sp(k) = addr
            && bytes > SLOT_BYTES_MAX
        {
            self.read_past_slot(k, bytes);
        }
        self.read_at(addr, ty)
    }

    /// Reads memory of `ty` at `addr`, as [`Exec::mem_read`] reads an
    /// operand.
    ///
    /// A read through a computed frame address (`[esp+eax*4+0x10]`) may
    /// land on any slot from its base up, so their pending stores are
    /// written out first ([`Exec::settle_computed`]).
    ///
    /// # Arguments
    ///
    /// * `addr` - The address.
    /// * `ty` - The access type.
    pub(in crate::analysis::decompile) fn read_at(&mut self, addr: Expr, ty: Ty) -> Expr {
        match addr {
            Expr::Sp(k) => self.slot_read(k, ty),
            Expr::Const(a) if self.is_data(a) && self.const_float(a, ty).is_some() => self
                .const_float(a, ty)
                .map_or(Expr::Const(0), |bits| Expr::FConst(bits, ty)),
            Expr::Const(a) if self.is_data(a) => {
                let key = Key::Global(a, ty);
                self.note_global(a, ty);
                self.assumed(Expr::Var(key), ty.bits())
            }
            other => Expr::deref(self.settle_computed(other, None), ty),
        }
    }

    /// Records an access of `ty` to the global at `a` (emission pass only),
    /// the first one fixing the type it is declared with.
    ///
    /// # Arguments
    ///
    /// * `a` - The global's address.
    /// * `ty` - The access type.
    pub(in crate::analysis::decompile) fn note_global(&mut self, a: u64, ty: Ty) {
        if !self.emit {
            return;
        }
        self.ctx.globals.insert((a, ty));
        if !self.ctx.global_types.contains_key(&a) {
            std::sync::Arc::make_mut(&mut self.ctx.global_types).insert(a, ty);
        }
    }

    /// Tells whether `a` lies in a non-executable (data) section.
    ///
    /// # Arguments
    ///
    /// * `a` - A virtual address.
    pub(in crate::analysis::decompile) fn is_data(&self, a: u64) -> bool {
        let program = self.ctx.program;
        crate::analysis::decompile::expr::tls_slot(a).is_some()
            || program.declared_at(a).is_some_and(|s| !s.executable)
    }

    /// Replaces the address of a known TLS singleton slot with the synthetic
    /// global that names it.
    ///
    /// Either operand order is folded: the compiler writes the block plus the
    /// constant slot offset as often as the constant plus the block
    /// (`0x90 + r15`), and leaving the second form raw left the manager access
    /// spelled as a bare dereference where the first read as the singleton.
    /// A slot offset the file states that would carry the global past the top
    /// of the address space keeps the address as it is.
    ///
    /// # Arguments
    ///
    /// * `addr` - A memory operand's address.
    pub(super) fn tls_to_global(&self, addr: Expr) -> Expr {
        if let Expr::Bin(Op::Add, a, b) = &addr {
            let block_off = match (&**a, &**b) {
                (block, Expr::Const(off)) => Some((block, *off)),
                (Expr::Const(off), block) => Some((block, *off)),
                _ => None,
            };
            if let Some((block, off)) = block_off
                && self.env.is_tls_block(block)
                && self.ctx.analysis.classes.tls_slots.contains_key(&off)
                && let Some(at) = crate::analysis::decompile::expr::TLS_BASE.checked_add(off)
            {
                return Expr::Const(at);
            }
        }
        addr
    }

    /// Reads a stack slot.
    ///
    /// An overlapping slot with a known value has an unemitted store the
    /// reader may depend on through aliasing, so it is written out first;
    /// so is the slot itself when its pending store has another width
    /// (`movups [rsp+40h], xmm0; movzx r9d, word [rsp+40h]` reads two bytes
    /// of the sixteen the store has not written yet). A slot whose value is
    /// known at exactly this width yields that value, its bits when a float
    /// is read as an integer ([`bitcast`]); otherwise the slot's text
    /// variable is read at this width. The bytes past the first sixteen of
    /// a wider store are read through the slot stored
    /// ([`Exec::read_wide_tail`]).
    ///
    /// # Arguments
    ///
    /// * `k` - Slot offset from the entry rsp.
    /// * `ty` - Access type.
    pub(super) fn slot_read(&mut self, k: i64, ty: Ty) -> Expr {
        if let Some(v) = self.read_wide_tail(k, ty) {
            return v;
        }
        self.ctx.frame.note(k, Access::Load(ty));
        self.note_slot(k, ty);
        if let Some(v) = self.slot_view(k, ty) {
            return self.assumed(v, ty.bits());
        }
        for (o, bits) in self.stores_over(k, bytes_of(ty.bits())) {
            if o != k || bits != ty.bits() {
                self.materialize(Key::Slot(o), &mut Vec::new(), None);
            }
        }
        self.note_slot_use(k, ty.bits());
        if self.env.slot_bits.get(&k) == Some(&ty.bits())
            && let Some(v) = self.env.vals.get(&Key::Slot(k))
        {
            let v = self.stored_as(v, ty);
            return self.assumed(v, ty.bits());
        }
        if let Some(&stored) = self.env.slot_bits.get(&k)
            && stored > ty.bits()
            && stored <= 64
            && !ty.is_float()
        {
            let whole = Expr::deref(Expr::Sp(k), Ty::from_bits(stored));
            return self.assumed(mask(whole, (1u64 << ty.bits()) - 1), ty.bits());
        }
        self.assumed(Expr::deref(Expr::Sp(k), ty), ty.bits())
    }

    /// Reads a slot as a view of the stores this block made around it: the
    /// high part of one wider store, or a word two narrower stores fill.
    ///
    /// An aggregate passed or returned by value in registers is spilled at
    /// `-O0` one way and read back the other: a structure of two `int`s
    /// arrives in one register, is stored whole and read a field at a time
    /// (`h_point_cross`), or is built a field at a time and read back whole
    /// into the result register (`h_mkpoint`). Each slot's text variable
    /// holds only its own store, so the view is spelled over the stores'
    /// values ([`Exec::slot_bits_of`]): the high half is a shift of the
    /// whole, the whole an `|` of the halves.
    ///
    /// # Arguments
    ///
    /// * `k` - Slot offset from the entry rsp.
    /// * `ty` - Access type, an integer of at most 64 bits.
    ///
    /// # Returns
    ///
    /// The value, or `None` when the read is no such view: it starts a
    /// store, another store of this block overlaps it, or a store's bits
    /// spell no integer ([`Exec::slot_bits_of`]).
    pub(super) fn slot_view(&mut self, k: i64, ty: Ty) -> Option<Expr> {
        if matches!(ty, Ty::F32 | Ty::F64 | Ty::U128) {
            return None;
        }
        let bits = ty.bits();
        let end = k.saturating_add(i64::from(bits / 8));
        let stores: Vec<(i64, u8)> = self
            .slot_def
            .range(k.saturating_sub(STORE_BYTES_MAX - 1)..end)
            .filter(|&(&d, &n)| ranges_overlap(d, n, k, bytes_of(bits)))
            .map(|(&d, n)| (d, u8::try_from(n.saturating_mul(8)).unwrap_or(u8::MAX)))
            .collect();
        match *stores.as_slice() {
            [(d, dbits)]
                if d < k && d.saturating_add(i64::from(dbits / 8)) >= end && dbits <= 64 =>
            {
                let shift = u64::try_from(k - d).ok()?.checked_mul(8)?;
                let whole = self.slot_bits_of(d, dbits)?;
                let high = fold(Op::Shr(dbits), whole, Expr::Const(shift), dbits);
                Some(mask(high, mask_bits(bits)))
            }
            [(lo, lbits), (hi, hbits)]
                if lo == k
                    && lbits < bits
                    && hi == k.saturating_add(i64::from(lbits / 8))
                    && hi.saturating_add(i64::from(hbits / 8)) == end =>
            {
                let high = self.slot_bits_of(hi, hbits)?;
                let low = self.slot_bits_of(lo, lbits)?;
                let upper = fold(
                    Op::Shl,
                    mask(high, mask_bits(hbits)),
                    Expr::Const(u64::from(lbits)),
                    bits,
                );
                Some(fold(Op::Or, upper, mask(low, mask_bits(lbits)), bits))
            }
            _ => None,
        }
    }

    /// Returns the bits a store of this block left in a slot, as an
    /// integer of the store's width.
    ///
    /// A value the environment holds at that width that is an integer
    /// ([`Exec::integral`]) is itself; any other pending value is written
    /// out first, and the slot's variable is read at the store's width.
    ///
    /// # Arguments
    ///
    /// * `d` - The store's slot offset.
    /// * `dbits` - Its width in bits.
    ///
    /// # Returns
    ///
    /// The bits, or `None` when the block stored a floating-point value
    /// there ([`Exec::float_def`]), or a value whose type the text decides
    /// later: their bits are no integer the slot's variable spells.
    fn slot_bits_of(&mut self, d: i64, dbits: u8) -> Option<Expr> {
        if self.float_def.contains(&d) {
            return None;
        }
        if let Some(v) = self.env.vals.get(&Key::Slot(d)) {
            if self.env.slot_bits.get(&d) != Some(&dbits) {
                self.materialize(Key::Slot(d), &mut Vec::new(), None);
            } else if self.integral(v) {
                return Some(v.clone());
            } else {
                return None;
            }
        }
        Some(Expr::deref(Expr::Sp(d), Ty::from_bits(dbits)))
    }

    /// Tells whether a value is an integer by its own shape
    /// ([`integer_bits`]), or a parameter the convention passes in a
    /// general register.
    ///
    /// # Arguments
    ///
    /// * `v` - The value.
    pub(super) fn integral(&self, v: &Expr) -> bool {
        match v {
            Expr::Var(Key::Param(i)) => self.ctx.arg_floats & (1u8 << (*i).min(7)) == 0,
            _ => integer_bits(v),
        }
    }

    /// Lifts a drop of the stack pointer by a run-time amount as the
    /// `alloca` it compiles from.
    ///
    /// `sub rsp, rax` after a `__chkstk` of a computed size, or `mov rsp,
    /// rcx` with `rcx` the old stack pointer less one, makes room on the
    /// stack the frame does not have: the text gets `t = alloca(n);` and
    /// every value that is the new stack pointer, the stack pointer itself
    /// among them, is `t` from here on. The size the compiler rounded up to
    /// the stack's alignment (`align_up(n, 0x10)`) is written as the size
    /// asked for. The statement is checked as the assignment of the new
    /// stack pointer it is on the machine.
    ///
    /// # Arguments
    ///
    /// * `sp` - The stack pointer's variable.
    /// * `v` - The new stack pointer: the old one less `size`.
    /// * `size` - The bytes made room for.
    pub(super) fn alloca(&mut self, sp: Key, v: &Expr, size: Expr) {
        let t = self.fresh_tmp(Ty::U64);
        emit_line!(self, {
            let n = self.names();
            let asked = match &size {
                Expr::Helper(Helper::AlignUp, args) if args.len() == 2 => args.first(),
                _ => None,
            }
            .unwrap_or(&size);
            format!("{} = alloca({});", n.key(t), asked.render(&n))
        });
        self.record(EffectKind::Assign(t, v.clone(), 64));
        for (k, held) in &mut self.env.vals {
            if held == v {
                *held = Expr::Var(t);
                self.shown.remove(k);
            }
        }
        if let Some((k, _)) = room_below(v) {
            self.env.allocas.push((k, size, t));
        }
        self.env.vals.insert(sp, Expr::Var(t));
        self.env.sp = None;
    }

    /// Records a slot's declaration type on first sight (emission pass only).
    ///
    /// # Arguments
    ///
    /// * `k` - Slot offset.
    /// * `ty` - Access type.
    pub(super) fn note_slot(&mut self, k: i64, ty: Ty) {
        self.declare(Key::Slot(k), ty);
    }

    /// Assigns a register lazily: the value stays symbolic until needed.
    ///
    /// Writing the stack pointer updates the tracked offset instead; a write
    /// that lowers it by an amount no constant gives is an `alloca`
    /// ([`Exec::alloca`]). A byte
    /// or word write merges into the parent register only when some later
    /// instruction reads bits it keeps; otherwise the lane is the whole value
    /// (`mov al, [p]; mov [q], al` never mentions `rax`).
    ///
    /// # Arguments
    ///
    /// * `r` - The register as written in the instruction.
    /// * `v` - The new value.
    pub(super) fn reg_write(&mut self, r: Register, v: Expr) {
        self.env.frame_written(r);
        if self.is_stack_pointer(r) {
            /// Most bytes a `sub esp` outside the prologue makes room for
            /// arguments with: a structure passed by value is copied there.
            const ARGS_ROOM_MAX: i64 = 0x100;
            let sp_key = self.canon(r);
            let region = self.env.vals.remove(&sp_key);
            if self.bitness() == 64 && r.size() == 8 {
                if let Some(size) = dynamic_room(&v) {
                    self.alloca(sp_key, &v, size);
                    return;
                }
                if let Some(Expr::Var(t)) = region
                    && v.mentions(t)
                {
                    self.put([(sp_key, v)]);
                    self.env.sp = None;
                    return;
                }
            }
            let before = self.env.sp;
            self.env.sp = match v {
                _ if self.bitness() == 64 && r.size() < 8 => None,
                Expr::Sp(k) => Some(k),
                Expr::Bin(Op::And, ref l, ref m)
                    if matches!(**l, Expr::Sp(_))
                        && matches!(**m, Expr::Const(c) if c.wrapping_neg().is_power_of_two() && c.wrapping_neg() <= 4096) =>
                {
                    self.env.rounding.sp = true;
                    match **l {
                        Expr::Sp(k) => Some(k),
                        _ => None,
                    }
                }
                _ => None,
            };
            if let (Some(b), Some(a)) = (before, self.env.sp)
                && self.bitness() == 32
                && !self.entry
                && (b - a).abs() <= ARGS_ROOM_MAX
            {
                let bytes = u32::try_from((b - a).abs()).unwrap_or(0);
                self.push_bytes = if a < b {
                    self.push_bytes.saturating_add(bytes)
                } else {
                    self.push_bytes.saturating_sub(bytes)
                };
            }
            return;
        }
        let key = self.canon(r);
        let lane = lane_bits(r);
        let needed = self
            .regs_needed
            .as_ref()
            .map_or(64, |m| m.get(&key).unwrap_or(0));
        let merged = match r.size() {
            1 if is_high_byte(r) => {
                crate::analysis::decompile::expr::merge_bits(self.full_value(key), v, 8, 8)
            }
            1 | 2
                if needed <= lane
                    && matches!(&v, Expr::Var(k) if self.env.narrow.get(k).is_some_and(|b| *b <= lane)) =>
            {
                v
            }
            1 | 2 if needed <= lane => mask(v, if lane == 8 { 0xff } else { 0xffff }),
            1 => crate::analysis::decompile::expr::merge_bits(self.full_value(key), v, 8, 0),
            2 => crate::analysis::decompile::expr::merge_bits(self.full_value(key), v, 16, 0),
            _ => v,
        };
        let wide = known_bits(&merged) > 0xffff_ffff;
        self.low32_write = (wide && r.size() == 4 && self.ctx.bitness == 64).then_some(key);
        self.assign(key, merged);
        if self.low32_write.take().is_some() && self.env.narrow.get(&key).is_none_or(|b| *b > 32) {
            self.env.narrow.insert(key, 32);
        }
    }

    /// Records `key := v`; expressions above [`MAX_EXPR`] nodes, and those
    /// above [`INLINE_MAX`] that the block reads twice or more before
    /// rewriting `key`, are written out immediately. A vector register keeps
    /// inlining, since its one declared type may not fit every value, and so
    /// does half of a division idiom ([`Expr::partial_idiom`]), which only
    /// reads as the division it is once its sign fix folds into it.
    ///
    /// A timestamp the block reads twice is written out even when it is
    /// small, so two stores do not read the clock twice.
    ///
    /// # Arguments
    ///
    /// * `key` - The variable.
    /// * `v` - Its new value.
    pub(in crate::analysis::decompile) fn assign(&mut self, key: Key, v: Expr) {
        let v = self.bounded(v);
        self.written_here.insert(key);
        self.big_written.remove(&key);
        let scalar = !matches!(key, Key::Reg(r) if r.is_vector_register())
            && !matches!(key, Key::A64(crate::isa::a64::Reg::V(_)));
        let again = scalar && self.ahead.reads(key) >= 2;
        let early = again
            && (v.size() > INLINE_MAX || holds_read(&v, MachineRead::Time { aux: false }))
            && !v.partial_idiom()
            || v.shows_more_than(MAX_EXPR);
        if early {
            self.big_written.insert(key, v.clone());
        }
        self.set(key, v);
        if early {
            match self.deferred.as_mut() {
                Some(d) => d.push(key),
                None => self.materialize(key, &mut Vec::new(), None),
            }
        }
    }

    /// The expression `key` was written out as, when a later read is only
    /// its name.
    ///
    /// A float's width lives on that expression. The next assignment drops
    /// it until that assignment is written out too, so a store does not
    /// keep a width the register no longer holds.
    ///
    /// # Arguments
    ///
    /// * `key` - The variable.
    pub(in crate::analysis::decompile) fn early_value(&self, key: Key) -> Option<&Expr> {
        self.big_written.get(&key)
    }

    /// Writes the registers an instruction sets at once, each value read
    /// before any of them changes (`imul` sets `edx:eax`, `xchg` both its
    /// operands).
    ///
    /// Every value is recorded before any is written out early, so the
    /// write-out of one protects the others as readers of its old value: a
    /// value held aside while another was written out would name the new
    /// one (`edx = smulhi32(x, y); eax = x * y;` with `x` reading `edx`).
    ///
    /// # Arguments
    ///
    /// * `writes` - The registers, in the order the instruction sets them,
    ///   with their values.
    pub(super) fn reg_write_all(&mut self, writes: Vec<(Register, Expr)>) {
        let outer = self.deferred.replace(Vec::new());
        for (r, v) in writes {
            self.reg_write(r, v);
        }
        self.end_wait(outer);
    }

    /// Ends the wait of the early write-outs for an instruction's writes:
    /// they happen now, or once the wait this one is inside ends.
    ///
    /// # Arguments
    ///
    /// * `outer` - What [`Exec::deferred`] held before the wait.
    pub(in crate::analysis::decompile) fn end_wait(&mut self, outer: Option<Vec<Key>>) {
        let waiting = std::mem::replace(&mut self.deferred, outer).unwrap_or_default();
        match self.deferred.as_mut() {
            Some(outer) => outer.extend(waiting),
            None => {
                for k in waiting {
                    self.materialize(k, &mut Vec::new(), None);
                }
            }
        }
    }

    /// A value as the environment may hold it: itself, or, when nothing is
    /// written out and it is past [`SYMBOLIC_MAX`] nodes, a fresh unknown.
    ///
    /// # Arguments
    ///
    /// * `v` - The value.
    pub(super) fn bounded(&mut self, v: Expr) -> Expr {
        if self.ctx.symbolic_only && v.size() > SYMBOLIC_MAX {
            self.ctx.tmp_count += 1;
            Expr::Var(Key::Tmp(self.ctx.tmp_count))
        } else {
            v
        }
    }

    /// Names the truth or the word the flags hold in a temporary once it is
    /// past [`FLAGS_MAX`] nodes.
    ///
    /// An instruction that reads the flags and sets them again nests the
    /// earlier ones in the new: twice for an A32 compare under a condition,
    /// four times for an `adcs`, once for a `ccmp`, an x86 `adc` or an `inc`
    /// that passes the carry on. A run of them would double, or deepen, at
    /// each step. A compare holds only operands, which [`Exec::assign`]
    /// keeps small.
    pub(in crate::analysis::decompile) fn bound_flags(&mut self) {
        let large = |e: &Expr| e.size() > FLAGS_MAX;
        if self.flags_needed != 0
            && let Flags::Carry(e) | Flags::Truth(e, _) = &self.flags
            && large(e)
        {
            self.protect_flags(&large);
        }
    }

    /// Lowers the escape floor when a stack address flows somewhere a callee can see it.
    ///
    /// Everything from that offset up to the caller frame may then be read by
    /// calls anywhere in the function, and the calls this point reaches may
    /// write what the address does ([`Env::escapes`]).
    ///
    /// # Arguments
    ///
    /// * `e` - The value that escaped (an argument or a stored value).
    pub(in crate::analysis::decompile) fn note_escape(&mut self, e: &Expr) {
        if let Some(k) = e.frame_escape(&self.env.pointers, self.env.sp) {
            self.ctx.escape_floor = Some(self.ctx.escape_floor.map_or(k, |f| f.min(k)));
            let conv = self.ctx.conv;
            let joined = self.ctx.frame.reaches_parameters_from(conv);
            let reached = Escapes::of(e, k, &self.env.pointers, conv, joined);
            self.env.escapes = self.env.escapes.join(reached);
        }
    }

    /// Copies an operand in flight into a temporary when it reads one of
    /// `keys`, variables whose pending values a write-out is about to put
    /// in the text.
    ///
    /// The operand was read before those values, through the variable's
    /// text name or, for a slot, a computed frame address, so once they are
    /// written it would read what they left (`mov ecx,[rsp+58h]; mov
    /// [rsp+58h],rbx; ...; mov [rsp+58h],ecx`).
    ///
    /// # Arguments
    ///
    /// * `e` - The operand.
    /// * `ty` - Its type, the temporary's declaration.
    /// * `keys` - The variables that may be written out ([`Exec::pending`]).
    pub(super) fn hold_pending_reads(&mut self, e: Expr, ty: Ty, keys: &[Key]) -> Expr {
        if keys.iter().any(|k| e.may_read(*k, &self.env.pointers)) {
            self.tmp_of(&e, ty)
        } else {
            e
        }
    }

    /// Holds the terms of a frame address beside its frame base as
    /// [`Exec::hold_pending_reads`] holds an operand, keeping the base, so
    /// the access still names the frame it reaches into.
    ///
    /// # Arguments
    ///
    /// * `addr` - The address.
    /// * `keys` - The variables that may be written out.
    pub(super) fn hold_index(&mut self, addr: Expr, keys: &[Key]) -> Expr {
        match addr {
            Expr::Sp(_) => addr,
            Expr::Bin(op @ (Op::Add | Op::Sub), l, r)
                if [&l, &r]
                    .iter()
                    .any(|e| e.frame_base(&self.env.pointers).is_some()) =>
            {
                let l = self.hold_index(*l, keys);
                let r = self.hold_index(*r, keys);
                Expr::Bin(op, Box::new(l), Box::new(r))
            }
            other => {
                let word = self.word_ty();
                self.hold_pending_reads(other, word, keys)
            }
        }
    }

    /// Holds an instruction's operands as [`Exec::hold_pending_reads`] and
    /// [`Exec::hold_index`] do, against the variables it is about to write
    /// out.
    ///
    /// # Arguments
    ///
    /// * `written` - The variables ([`Exec::written_with`]).
    /// * `addr` - The address the instruction accesses, if any.
    /// * `flight` - Its other operands, each with the type of a temporary
    ///   that holds it.
    pub(super) fn hold_operands(
        &mut self,
        written: &BTreeSet<Key>,
        addr: Option<&mut Expr>,
        flight: &mut [(&mut Expr, Ty)],
    ) {
        let written: Vec<Key> = written.iter().copied().collect();
        for (e, ty) in flight.iter_mut() {
            **e = self.hold_pending_reads(e.clone(), *ty, &written);
        }
        if let Some(addr) = addr {
            *addr = self.hold_index(addr.clone(), &written);
        }
    }

    /// The variables with a value still pending, which a write-out of
    /// slots may put in the text, or none when `writes_out` is false.
    ///
    /// # Arguments
    ///
    /// * `writes_out` - Whether the access about to run writes slots out:
    ///   a partial overwrite of a pending store, or an access through a
    ///   computed frame address ([`Exec::settle_frame_region`]).
    pub(super) fn pending(&self, writes_out: bool) -> Vec<Key> {
        if !writes_out {
            return Vec::new();
        }
        self.env
            .vals
            .iter()
            .filter(|(k, v)| **v != Expr::Var(**k))
            .map(|(k, _)| *k)
            .collect()
    }

    /// Stores to a stack slot lazily.
    ///
    /// A partial overwrite of another known slot, or of this one's pending
    /// store at a wider width, writes that store out first (its text
    /// variable must hold the bytes the new store keeps). Readers of the old
    /// slot value in the environment stay valid because the lazy store
    /// changes nothing in the text yet, and writing it out protects them;
    /// those that read its bytes at another offset are written out here
    /// ([`Exec::settle_overwritten`]). A stored value that reads a slot
    /// written out so is copied into a temporary first, since it was read
    /// before that store (`mov ecx,[rsp+58h]; mov [rsp+58h],rbx; ...; mov
    /// [rsp+58h],ecx`). A store to a slot a handler may read is written at
    /// once ([`Ctx::handler_slots`]).
    ///
    /// # Arguments
    ///
    /// * `k` - Slot offset.
    /// * `ty` - Store type.
    /// * `bytes` - The store's length, which a `ymm` store's type falls
    ///   short of ([`Exec::mem_ty`]).
    /// * `v` - The stored value.
    pub(super) fn slot_write(&mut self, k: i64, ty: Ty, bytes: i64, v: Expr) {
        self.fill_rooms(Region::Span(k, k.saturating_add(bytes)));
        if !self.seh_registered {
            return;
        }
        if self.is_register_save(ty, &v) {
            self.ctx.frame.saved_on_top |= k.saturating_add(bytes) == 0;
            self.env.vals.remove(&Key::Slot(k));
            self.env.slot_bits.remove(&k);
            return;
        }
        let access = Access::store(ty, &v);
        self.ctx.frame.note(k, access);
        if matches!(access, Access::StoreInt(_)) {
            self.forget_interface(k);
        }
        let (ty, mut v) = self.ctx.frame.store(k, ty, v);
        self.note_slot(k, ty);
        let longest = self.slot_def.entry(k).or_default();
        *longest = (*longest).max(bytes);
        self.frame_reads.push_store(k, bytes);
        if matches!(ty, Ty::F32 | Ty::F64) || v.is_float() {
            self.float_def.insert(k);
        }
        let bits = ty.bits();
        let mut overlapping = self.stores_over(k, bytes);
        overlapping.retain(|&(o, obits)| o != k || bytes < self.stored_bytes(o, obits));
        self.settle_overwritten(k, bytes, &overlapping, Some((&mut v, ty)));
        for (o, _) in overlapping {
            self.materialize(Key::Slot(o), &mut Vec::new(), None);
            self.env.slot_bits.remove(&o);
        }
        self.note_wide_store(k, bytes);
        if !self.mixes_cookie(&v) {
            self.note_escape(&v);
        }
        self.env.slot_bits.insert(k, bits);
        self.env.last_stores.insert(k, ty);
        let v = self.bounded(v);
        let written = self.ctx.handler_slots.contains(&k) || v.shows_more_than(MAX_EXPR);
        self.set(Key::Slot(k), v);
        if written {
            self.materialize(Key::Slot(k), &mut Vec::new(), None);
        }
    }

    /// Stores to the instruction's memory operand: slot stores stay lazy, real stores emit.
    ///
    /// # Arguments
    ///
    /// * `instr` - The instruction (operand 0 is the destination).
    /// * `v` - The stored value.
    pub(super) fn store(&mut self, instr: &Instruction, v: Expr) {
        if self.ctx.seh_frame && (is_seh_link(instr) || try_level_store(instr, self.ctx.bitness)) {
            self.seh_registered |= is_seh_link(instr);
            return;
        }
        let ty = Self::mem_ty(instr);
        let addr = self.addr(instr, 0);
        let addr = self.tls_to_global(addr);
        self.store_spanning(addr, ty, operand_bytes(instr), v);
    }

    /// Stores `v` of `ty` at `addr`, over the bytes `ty` says
    /// ([`Exec::store_spanning`]).
    ///
    /// # Arguments
    ///
    /// * `addr` - The address.
    /// * `ty` - The store type.
    /// * `v` - The stored value.
    pub(in crate::analysis::decompile) fn store_at(&mut self, addr: Expr, ty: Ty, v: Expr) {
        self.store_spanning(addr, ty, bytes_of(ty.bits()), v);
    }

    /// Stores `v` of `ty` at `addr`, as [`Exec::store`] stores to an
    /// operand: a slot lazily, anything else as a store line.
    ///
    /// A store through a computed frame address may land on any slot from
    /// its base up, so their pending stores are written out first and
    /// their values forgotten ([`Exec::settle_computed`]). A float
    /// constant stored as an integer of its width (a dword copy of a
    /// `float` slot) is its bits, not the number converted. A subnormal
    /// stored as a float of its width is taken for an integer or an
    /// address copied through a float register, by the [`subnormal`]
    /// heuristic, and stored as the integer. A single stored as a quadword is
    /// its bits ([`Exec::stored_quadword`]), and an integer a float register holds is
    /// stored to memory as the integer ([`Exec::memory_ty`]).
    ///
    /// # Arguments
    ///
    /// * `addr` - The address.
    /// * `ty` - The store type.
    /// * `bytes` - The store's length.
    /// * `v` - The stored value.
    fn store_spanning(&mut self, addr: Expr, ty: Ty, bytes: i64, v: Expr) {
        let (ty, v) = match v {
            Expr::FConst(bits, fty)
                if fty.bits() == ty.bits()
                    && (matches!(ty, Ty::U32 | Ty::U64) || subnormal(bits, ty.bits())) =>
            {
                (Ty::from_bits(ty.bits()), Expr::Const(bits))
            }
            other => (ty, self.stored_quadword(other, ty)),
        };
        match addr {
            Expr::Sp(k) => self.slot_write(k, ty, bytes, v),
            other => {
                let parked = self.park_timestamps();
                let mut other = other;
                let mut v = v;
                for (from, to) in &parked {
                    other = other.subst(from, to);
                    v = v.subst(from, to);
                }
                let ty = self.memory_ty(&v, ty);
                let other = self.settle_computed(other, Some((&mut v, ty)));
                match float_store(ty, &v) {
                    Some((fty, fv)) => self.emit_store(other, fty, &fv),
                    None => self.emit_store(other, ty, &v),
                }
            }
        }
    }

    /// Recognizes a push that only makes room on the stack.
    ///
    /// MSVC reserves a word of frame with `push ecx` rather than
    /// `sub esp,4`, in the prologue and after calls alike. The register then
    /// holds nothing on any path here ([`Env::unset`]): the last call
    /// clobbered it, or the function neither set nor received it. The slot
    /// gets no value, so the push never renders as the store of an unset
    /// register nor counts among the words pushed for a callee of unknown
    /// arity. It is still pushed for the next call ([`Env::fresh`]): MSVC
    /// fills a parameter the callee ignores the same way (`push ecx; push
    /// [ebp+8]; push ecx; call f` for an `f` reading only its second word),
    /// and a call stated to take the word passes a variable nothing sets
    /// where a call left the register so ([`Env::rooms`]), so the arguments
    /// above it keep their places and no older store to the slot shows as
    /// the value. A register written out under its own name is set, and its
    /// push is the argument it is, as is a push of the `eax` a call just
    /// returned.
    ///
    /// # Arguments
    ///
    /// * `v` - The pushed value.
    pub(super) fn makes_room(&self, v: &Expr) -> bool {
        matches!(v, Expr::Var(k @ Key::Reg(_)) if self.env.unset.contains(k))
    }

    /// Recognizes the save of a callee-saved register, in the prologue or
    /// wherever a shrink-wrapped prologue put it.
    ///
    /// A store of a register the function preserves for its caller
    /// ([`abi::saved`]) in full (a word for a general register, sixteen
    /// bytes for `xmm6` and up under the Microsoft x64 convention) that
    /// still holds its entry value (written on no path here, no lazy
    /// value; [`Env::touched`]) is the compiler preserving it, an ABI event
    /// and no statement: the slot is left without a value so the save never
    /// renders, and the matching restore before `ret` is dead code. Under
    /// the block check ([`super::super::verify`]) a save stays the store it
    /// is, which the check compares with the machine's.
    ///
    /// # Arguments
    ///
    /// * `ty` - Store type.
    /// * `v` - The stored value.
    pub(super) fn is_register_save(&self, ty: Ty, v: &Expr) -> bool {
        let Expr::Var(key) = v else {
            return false;
        };
        self.ctx.probe.is_none()
            && abi::saved(self.ctx.conv, *key, ty.bits())
            && !self.env.touched.contains(key)
            && !self.written_here.contains(key)
            && !self.env.vals.contains_key(key)
    }

    /// Emits a store to non-slot memory after protecting memory readers.
    ///
    /// The dataflow pass prints no store, so it copies the value only for a
    /// probe ([`Ctx::probe`]).
    ///
    /// # Arguments
    ///
    /// * `addr` - The destination address.
    /// * `ty` - Store type.
    /// * `v` - The stored value; a value computed from the destination
    ///   itself (`*p = *p + 1`) renders as a compound assignment (`*p += 1`),
    ///   as a register's does. A store narrower than a word keeps only the
    ///   value's low bits, so the masks those bits pass through are dropped
    ///   ([`crate::analysis::decompile::expr::low_bits_read`]).
    pub(super) fn emit_store(&mut self, mut addr: Expr, ty: Ty, v: &Expr) {
        self.note_escape(v);
        if !self.emit && self.ctx.probe.is_none() {
            self.protect_memory();
            return;
        }
        let mut v = match ty {
            Ty::U8 | Ty::U16 | Ty::U32 => {
                crate::analysis::decompile::expr::low_bits_read(v.clone(), ty.bits())
            }
            Ty::U64 | Ty::U128 | Ty::F32 | Ty::F64 => v.clone(),
        };
        let word = self.word_ty();
        self.protect_memory_around(&mut [(&mut addr, word), (&mut v, ty)]);
        let v = &v;
        if let Some(p) = &mut self.ctx.probe {
            p.store(&addr, ty, v);
        }
        if let Expr::Const(a) = addr
            && self.is_data(a)
        {
            self.note_global(a, ty);
        }
        if !self.emit {
            return;
        }
        self.record(EffectKind::Store(Box::new((addr.clone(), ty, v.clone()))));
        let n = self.names();
        let at = |e: &Expr| e.render_at(&n, ty.bits());
        let line = match addr {
            Expr::Const(a) if self.is_data(a) => {
                format!("{} = {};", n.global_place(a, ty).0, at(v))
            }
            other => {
                let lhs = Expr::deref(other, ty);
                let compound = match v {
                    Expr::Bin(op, l, r) => match op.compound() {
                        Some(sym) if **l == lhs => Some((sym, r.as_ref())),
                        Some(sym) if op.is_commutative() && **r == lhs => Some((sym, l.as_ref())),
                        _ => None,
                    },
                    _ => None,
                };
                match compound {
                    Some(("+=", Expr::Const(c)))
                        if *c >= 1 << 63 && c.wrapping_neg() <= 0xffff_ffff =>
                    {
                        format!("{} -= {};", lhs.render(&n), c.wrapping_neg())
                    }
                    Some((sym, rhs)) => format!("{} {sym} {};", lhs.render(&n), at(rhs)),
                    None => format!("{} = {};", lhs.render(&n), at(v)),
                }
            }
        };
        emit_line!(self, line);
    }

    /// Writes `key`'s symbolic value out as `name = value;`.
    ///
    /// Every reader of the old text value is protected first; pending flags
    /// that read `key` are parked. The value written is the one left after
    /// that: a reader written out first may have parked it in a temporary,
    /// since it reads the reader's old value (`tmp_1 = (rax + rbx) * 100;
    /// rax += rbx; rbx = tmp_1;`).
    ///
    /// # Arguments
    ///
    /// * `key` - The variable to write out.
    /// * `stack` - Keys whose materialization is in progress: a reader found
    ///   there and this key read each other, so the reader's value is parked
    ///   in a temporary instead.
    /// * `live` - At a block end, the liveness oracle that lets dead
    ///   registers be forgotten instead of written.
    pub(in crate::analysis::decompile) fn materialize(
        &mut self,
        key: Key,
        stack: &mut Vec<Key>,
        live: Option<&LiveFn<'_>>,
    ) {
        if self.ctx.symbolic_only {
            return;
        }
        let own = Expr::Var(key);
        if self.env.vals.get(&key).is_none_or(|v| *v == own) {
            self.env.vals.remove(&key);
            return;
        }
        stack.push(key);
        self.protect_readers(key, stack, live);
        stack.pop();
        self.protect_flag_readers(key);
        let Some(val) = self.env.vals.get(&key).cloned() else {
            return;
        };
        if val == own {
            self.env.vals.remove(&key);
            return;
        }
        self.write_out(key, &val);
    }

    /// Emits `name = value;`, as a compound assignment when `value` is `name op y`.
    ///
    /// Writing the variable the block's equality assumption is about ends
    /// that assumption: from here on `name` denotes the new value, not the
    /// one the branch compared. The expression is kept when the register
    /// was not already written out for its size, so a later read of the
    /// name can still see a float's width. A 32-bit write zero-extends:
    /// the value kept for a later read in the block stays whole, and the
    /// text wraps it, or a `uint64_t` sum of it keeps bits the machine
    /// cleared.
    ///
    /// # Arguments
    ///
    /// * `key` - The variable.
    /// * `val` - Its value, removed from the environment here.
    pub(super) fn write_out(&mut self, key: Key, val: &Expr) {
        if self.ctx.symbolic_only {
            return;
        }
        self.end_fact(&|e: &Expr| e.is_var(key));
        self.declare(key, self.ty_of(key));
        self.big_written.entry(key).or_insert_with(|| val.clone());
        self.env.vals.remove(&key);
        self.env.rename_ah(key, val);
        if key == self.canon(self.rax()) {
            self.env.result_in_rax = true;
        }
        let class = self.env.class_of_expr(self.ctx, val);
        let (array, block) = (self.env.is_tls_array(val), self.env.is_tls_block(val));
        let pointer = self.env.pointers.of(val);
        self.env.forget_object(key);
        self.env.pointers.join(key, pointer);
        if let Some(c) = class {
            self.env.classes.insert(key, c);
        }
        if array {
            self.env.tls_arrays.insert(key);
        }
        if block {
            self.env.tls_blocks.insert(key);
        }
        if !self.emit {
            return;
        }
        let bits = match key {
            Key::Global(_, ty) => ty.bits(),
            Key::Slot(o) => self
                .env
                .slot_bits
                .get(&o)
                .copied()
                .unwrap_or_else(|| self.ty_of(key).bits()),
            Key::Reg(_) | Key::Tmp(_) | Key::Param(_) | Key::A64(_) | Key::A32(_) | Key::Rv(_) => {
                self.ty_of(key).bits()
            }
        };
        let val = &match key {
            Key::Slot(_) | Key::Global(..) if bits < 64 && !val.is_float() => {
                crate::analysis::decompile::expr::low_bits_read(val.clone(), bits)
            }
            Key::Slot(_)
            | Key::Global(..)
            | Key::Reg(_)
            | Key::Tmp(_)
            | Key::Param(_)
            | Key::A64(_)
            | Key::A32(_)
            | Key::Rv(_) => val.clone(),
        };
        let val = &self.written_float(key, val.clone());
        self.record(EffectKind::Assign(key, val.clone(), bits));
        let n = self.names();
        let name = match key {
            Key::Slot(o) => n.slot_at(o, self.slot_write_ty(o, val, bits, &n)).0,
            Key::Reg(_)
            | Key::Tmp(_)
            | Key::Param(_)
            | Key::Global(..)
            | Key::A64(_)
            | Key::A32(_)
            | Key::Rv(_) => n.key(key),
        };
        let shown = if self.ctx.bitness == 64 && self.env.narrow.get(&key) == Some(&32) {
            mask(val.clone(), 0xffff_ffff)
        } else {
            val.clone()
        };
        let at = self.written_bits(key, bits);
        let compound = match &shown {
            Expr::Bin(op, l, r) => match op.compound() {
                Some(sym) if l.is_var(key) => Some((sym, (**r).clone())),
                Some(sym) if op.is_commutative() && r.is_var(key) => Some((sym, (**l).clone())),
                _ => None,
            },
            _ => None,
        };
        let line = match compound {
            Some(("+=", Expr::Const(c))) if c >= 1 << 63 && c.wrapping_neg() <= 0xffff_ffff => {
                format!("{name} -= {};", c.wrapping_neg())
            }
            Some((sym @ ("&=" | "|=" | "^="), Expr::Const(c))) if bits <= 32 => {
                let mask = Expr::Const(register_mask(c, n.word));
                format!("{name} {sym} {};", mask.render(&n))
            }
            Some((sym, rhs)) => format!("{name} {sym} {};", rhs.render_at(&n, at)),
            None => format!("{name} = {};", shown.render_at(&n, at)),
        };
        self.lines.push(line);
    }

    /// Builds the location expression of a memory operand for intrinsics that
    /// update memory in place.
    ///
    /// # Arguments
    ///
    /// * `instr` - The instruction (operand 0 is the memory operand).
    ///
    /// # Returns
    ///
    /// A slot name, a named global, or a typed dereference.
    pub(super) fn location(&mut self, instr: &Instruction) -> Expr {
        let ty = Self::mem_ty(instr);
        match self.addr(instr, 0) {
            Expr::Sp(k) => {
                self.note_slot(k, ty);
                Expr::deref(Expr::Sp(k), ty)
            }
            Expr::Const(a) if self.is_data(a) => {
                self.note_global(a, ty);
                Expr::Var(Key::Global(a, ty))
            }
            other => Expr::deref(other, ty),
        }
    }

    /// Returns what a register an atomic gives the old value held before it,
    /// for the flags read after it.
    ///
    /// A value that names the register or is still a load is copied into a
    /// temporary: after `lock cmpxchg [rcx], edx` the register is the value
    /// returned, and `[rcx]` may be the one stored. The register's pending
    /// value then reads the copy, so the load is made once. A byte or a word
    /// lands in a variable of its own ([`Exec::old_value`]), so there the
    /// register's name still reads what it held.
    ///
    /// # Arguments
    ///
    /// * `key` - The register.
    /// * `value` - What the instruction reads of it.
    /// * `bits` - Operand width.
    fn hold_replaced(&mut self, key: Key, value: &Expr, bits: u8) -> Expr {
        if self.flags_needed == 0 {
            return value.clone();
        }
        let held = self.tmp_if(value.clone(), Operand::Whole, &|e| {
            e.mem_dependent() || (replaces_register(bits) && e.mentions(key))
        });
        if let Some(pending) = self.env.vals.get_mut(&key) {
            *pending = pending.subst(value, &held);
        }
        held
    }

    /// Lifts `[lock] cmpxchg [m], src` as a `cmpxchgN` intrinsic.
    ///
    /// rax receives the old value; ZF says whether it matched the expected
    /// value (so the store happened). A stored value computed from an
    /// expected one that was loaded reads the same load, and so does one
    /// computed from a second load of the same address: the environment
    /// holds no difference between them. A byte or a word writes only that
    /// part of rax.
    ///
    /// # Arguments
    ///
    /// * `instr` - The instruction.
    /// * `bits` - Operand width.
    pub(super) fn cmpxchg(&mut self, instr: &Instruction, bits: u8) {
        let rax_key = self.canon(self.rax());
        let accumulator = sized_register(self.rax(), bits);
        let read = self.reg_read(accumulator);
        let mut expected = self.hold_replaced(rax_key, &read, bits);
        let mut new = self.val(instr, 1);
        if read.mem_dependent() {
            new = new.subst(&read, &expected);
        }
        let replaced = replaces_register(bits).then_some(rax_key);
        let mut loc = self.atomic_location(instr, &mut [&mut expected, &mut new], replaced);
        let old = self.old_value(rax_key, &mut loc, &mut [&mut expected, &mut new], bits);
        self.atomic_line(old, format_args!("cmpxchg{bits}"), &[&loc, &expected, &new]);
        self.flags = if self.flags_needed & !RflagsBits::ZF == 0 {
            Flags::Cmp(Expr::Var(old), expected, bits)
        } else {
            Flags::Cmp(expected, Expr::Var(old), bits)
        };
        if !replaces_register(bits) {
            self.reg_write(accumulator, Expr::Var(old));
        }
    }

    /// The memory an atomic read-modify-write touches, once its effect is
    /// accounted for: every known value in memory is forgotten, and the
    /// stack slots it reads and writes are settled
    /// ([`Exec::settle_atomic`]).
    ///
    /// # Arguments
    ///
    /// * `instr` - The instruction.
    /// * `flight` - Its other operands, rewritten in place where the writes
    ///   that come before it change what they read.
    /// * `replaced` - The register it replaces whole, if any. Once the
    ///   operands are read nothing reads its pending value, which is dropped
    ///   where flags are read later: written out here, it would put the
    ///   register's name into an operand those flags read.
    fn atomic_location(
        &mut self,
        instr: &Instruction,
        flight: &mut [&mut Expr],
        replaced: Option<Key>,
    ) -> Expr {
        let mut loc = self.location(instr);
        if let Some(key) = replaced.filter(|_| self.flags_needed != 0) {
            self.env.vals.remove(&key);
        }
        let (ty, word) = (Self::mem_ty(instr), self.word_ty());
        let mut all: Vec<(&mut Expr, Ty)> = flight.iter_mut().map(|e| (&mut **e, ty)).collect();
        if let Expr::Deref(addr, _) = &mut loc {
            all.push((&mut **addr, word));
        }
        self.protect_memory_around(&mut all);
        if let Expr::Deref(addr, _) = &mut loc {
            self.settle_atomic(addr, ty, flight);
        }
        loc
    }

    /// Writes an atomic as the line `result = name(operands);`.
    ///
    /// # Arguments
    ///
    /// * `result` - The variable it assigns.
    /// * `name` - The intrinsic's name.
    /// * `operands` - Its operands, the memory first.
    fn atomic_line(&mut self, result: Key, name: std::fmt::Arguments<'_>, operands: &[&Expr]) {
        emit_line!(self, {
            let n = self.names();
            let shown: Vec<String> = operands.iter().map(|e| e.render(&n)).collect();
            format!("{} = {name}({});", n.key(result), shown.join(", "))
        });
        self.record(EffectKind::Unmodeled);
    }

    /// Returns the variable an atomic's line gives the old value to: the
    /// register it loads, forgotten first ([`Exec::clobber_around`]), or for
    /// a byte or a word, which leaves the rest of the register as it was, a
    /// temporary the caller writes into it ([`Exec::reg_write`]).
    ///
    /// # Arguments
    ///
    /// * `key` - The register.
    /// * `loc` - The atomic's memory operand.
    /// * `flight` - Its other operands.
    /// * `bits` - Operand width.
    fn old_value(&mut self, key: Key, loc: &mut Expr, flight: &mut [&mut Expr], bits: u8) -> Key {
        if !replaces_register(bits) {
            return self.fresh_tmp(Ty::from_bits(bits));
        }
        self.clobber_around(key, loc, flight, bits);
        self.declare(key, self.word_ty());
        key
    }

    /// Forgets the register an atomic loads, keeping right the operands the
    /// instruction holds: the values that read that register are written
    /// out first, and an operand that reads a variable they change is
    /// copied into a temporary before (`mov r8d, ecx; lea ecx, [rax+1];
    /// lock cmpxchg [rdi], r8d` stores the old `ecx`).
    ///
    /// # Arguments
    ///
    /// * `key` - The register.
    /// * `loc` - The atomic's memory operand.
    /// * `flight` - Its other operands, read after the register changes or
    ///   in the text that changes it.
    /// * `bits` - Their width.
    fn clobber_around(&mut self, key: Key, loc: &mut Expr, flight: &mut [&mut Expr], bits: u8) {
        let written = self.written_with(&|_, v| v.may_read(key, &self.env.pointers));
        let ty = Ty::from_bits(bits);
        let mut held: Vec<(&mut Expr, Ty)> = flight.iter_mut().map(|e| (&mut **e, ty)).collect();
        let addr = match loc {
            Expr::Deref(addr, _) => Some(&mut **addr),
            _ => None,
        };
        self.hold_operands(&written, addr, &mut held);
        self.clobber(key);
    }

    /// Lifts `[lock] xadd [m], r` as an `xaddN` intrinsic.
    ///
    /// The register receives the old value, memory the sum.
    ///
    /// The flags are those of the addition the exchange performs, of the old
    /// value the register receives and the addend it held before: memory
    /// holds the sum by then. A slot whose value is known gives that value.
    ///
    /// The symbolic pass reads every value as the block found it, so there the
    /// register and the memory take the values the machine leaves them, for
    /// the block check to compare.
    ///
    /// # Arguments
    ///
    /// * `instr` - The instruction.
    /// * `bits` - Operand width.
    pub(super) fn xadd(&mut self, instr: &Instruction, bits: u8) {
        let (old, add, loaded) = if self.ctx.symbolic_only {
            let (old, add) = (self.val(instr, 0), self.val(instr, 1));
            self.store(instr, fold(Op::Add, old.clone(), add.clone(), bits));
            (old.clone(), add, Some(old))
        } else {
            self.xadd_line(instr, bits)
        };
        self.flags = if self.zero_or_sign_only() {
            Flags::Result(fold(Op::Add, old, add, bits), bits)
        } else {
            Flags::Add(old, add, bits)
        };
        if let Some(loaded) = loaded {
            self.reg_write(instr.op1_register(), loaded);
        }
    }

    /// Writes the `xaddN` line of [`Exec::xadd`].
    ///
    /// # Arguments
    ///
    /// * `instr` - The instruction.
    /// * `bits` - Operand width.
    ///
    /// # Returns
    ///
    /// The old value and the addend, as the lines after it read them, and
    /// the value the register is yet to be written with, where the line did
    /// not assign it.
    fn xadd_line(&mut self, instr: &Instruction, bits: u8) -> (Expr, Expr, Option<Expr>) {
        let key = self.canon(instr.op1_register());
        let read = self.val(instr, 1);
        let mut add = self.hold_replaced(key, &read, bits);
        let read_after = self.flags_needed != 0;
        let mut known = Some(self.val(instr, 0)).filter(|old| {
            read_after
                && !old.mentions(key)
                && !old.mem_dependent()
                && !old.reads_frame(&self.env.pointers, &|_| true)
        });
        let mut flight = vec![&mut add];
        flight.extend(known.as_mut());
        let replaced = replaces_register(bits).then_some(key);
        let mut loc = self.atomic_location(instr, &mut flight, replaced);
        let result = self.old_value(key, &mut loc, &mut flight, bits);
        self.atomic_line(result, format_args!("xadd{bits}"), &[&loc, &add]);
        let loaded = (!replaces_register(bits)).then_some(Expr::Var(result));
        (known.unwrap_or(Expr::Var(result)), add, loaded)
    }

    /// Emits a `lock`-prefixed read-modify-write as an atomic intrinsic.
    ///
    /// `lock add [m], v` becomes `tmp = atomic_add32(m, v);`, the temporary
    /// holding the new value so a flag reader after it (`lock dec` then
    /// `jz` on a reference count) reads `tmp == 0`; with no flag reader
    /// after it, it is a statement, `atomic_add32(m, v);`, as a reference
    /// count taken is. A reader of the carry or the overflow needs the operand
    /// too, copied before the atomic where it is still a load. `inc` and
    /// `dec` arrive as add and sub of one. Memory is forgotten as after any
    /// store through an unknown pointer.
    ///
    /// # Arguments
    ///
    /// * `instr` - The instruction.
    /// * `bits` - Operand width.
    /// * `op` - The arithmetic mnemonic.
    /// * `v` - The operand value.
    pub(super) fn locked(&mut self, instr: &Instruction, bits: u8, op: Mnemonic, v: &Expr) {
        let name = match op {
            Mnemonic::Add => "add",
            Mnemonic::Sub => "sub",
            Mnemonic::And => "and",
            Mnemonic::Or => "or",
            _ => "xor",
        };
        let mut v = v.clone();
        let loc = self.atomic_location(instr, &mut [&mut v], None);
        if self.flags_needed == 0 {
            emit_line!(self, {
                let n = self.names();
                format!("atomic_{name}{bits}({}, {});", loc.render(&n), v.render(&n))
            });
            self.record(EffectKind::Unmodeled);
            self.flags = Flags::Unknown;
            return;
        }
        if matches!(op, Mnemonic::Add | Mnemonic::Sub) && !self.zero_or_sign_only() {
            v = self.tmp_if(v, Operand::Whole, &Expr::mem_dependent);
        }
        let id = if self.emit {
            self.ctx.tmp_count += 1;
            self.ctx.tmp_count
        } else {
            self.tmp_local += 1;
            self.tmp_local
        };
        let key = Key::Tmp(id);
        self.declare(key, Self::mem_ty(instr));
        self.atomic_line(key, format_args!("atomic_{name}{bits}"), &[&loc, &v]);
        let new = Expr::Var(key);
        self.flags = match op {
            _ if self.zero_or_sign_only() => Flags::Result(new, bits),
            Mnemonic::Add => Flags::Add(fold(Op::Sub, new, v.clone(), bits), v, bits),
            Mnemonic::Sub => Flags::Cmp(fold(Op::Add, new, v.clone(), bits), v, bits),
            _ => Flags::Test(new.clone(), new, bits),
        };
    }

    /// Tells whether every flag bit a later reader needs is the zero or the
    /// sign flag.
    ///
    /// Those two an arithmetic result answers on its own, so `sub rbx, 1;
    /// jne` reads the register the result lands in, `rbx != 0`, and not a
    /// copy of what the register held. A reader of the carry or the
    /// overflow needs the operands.
    pub(super) fn zero_or_sign_only(&self) -> bool {
        self.flags_needed & !(RflagsBits::ZF | RflagsBits::SF) == 0
    }

    /// Parks `key`'s value in a temporary so it can be assigned later without
    /// re-reading variables that change first.
    ///
    /// An x87 register's value is parked in a `double`, which holds it
    /// whole; anything else in a word.
    ///
    /// # Arguments
    ///
    /// * `key` - The variable whose value is parked.
    pub(super) fn park(&mut self, key: Key) {
        let Some(val) = self.env.vals.remove(&key) else {
            return;
        };
        let parked = match val {
            Expr::Const(_) => val,
            _ if key.is_x87() => self.tmp_of(&val, Ty::F64),
            _ => self.tmp_of(&val, self.word_ty()),
        };
        self.env.vals.insert(key, parked);
    }

    /// Reads a float constant from read-only data.
    ///
    /// # Arguments
    ///
    /// * `a` - Address of the value.
    /// * `ty` - The access type; only [`Ty::F32`] and [`Ty::F64`] qualify.
    ///
    /// # Returns
    ///
    /// The bit pattern when `a` lies in a non-writable section, else `None`.
    pub(super) fn const_float(&self, a: u64, ty: Ty) -> Option<u64> {
        let width = match ty {
            Ty::F32 => 4,
            Ty::F64 => 8,
            Ty::U8 | Ty::U16 | Ty::U32 | Ty::U64 | Ty::U128 => return None,
        };
        let program = self.ctx.program;
        if program.section_at(a).is_none_or(|s| s.writable) {
            return None;
        }
        let bytes = program.read_va(a, width)?;
        let mut buf = [0u8; 8];
        buf[..width].copy_from_slice(bytes);
        Some(u64::from_le_bytes(buf))
    }

    /// Returns the declaration type of a variable.
    ///
    /// # Arguments
    ///
    /// * `key` - The variable.
    ///
    /// # Returns
    ///
    /// The scalar float type a vector register held (else `uint128_t`), the
    /// word type for registers, temporaries and globals, and the first-seen
    /// (else last-stored, else word) type for slots.
    pub(super) fn ty_of(&self, key: Key) -> Ty {
        match key {
            Key::Reg(r) if r.is_vector_register() => {
                self.ctx.reg_ty.get(&key).copied().unwrap_or(Ty::U128)
            }
            Key::Reg(r) if r >= Register::ST0 && r <= Register::ST7 => Ty::F64,
            Key::A64(crate::isa::a64::Reg::V(_)) => Ty::U128,
            Key::A32(crate::isa::a32::Reg::D(_)) => {
                self.ctx.reg_ty.get(&key).copied().unwrap_or(Ty::U64)
            }
            Key::A32(crate::isa::a32::Reg::S(_)) => {
                self.ctx.reg_ty.get(&key).copied().unwrap_or(self.word_ty())
            }
            Key::Rv(crate::isa::rv::Reg::F(_)) => {
                self.ctx.reg_ty.get(&key).copied().unwrap_or(Ty::U64)
            }
            Key::Reg(_)
            | Key::Tmp(_)
            | Key::Global(..)
            | Key::Param(_)
            | Key::A64(_)
            | Key::A32(_)
            | Key::Rv(_) => self.word_ty(),
            Key::Slot(k) => self
                .ctx
                .declared
                .get(&Key::Slot(k))
                .copied()
                .or_else(|| self.env.slot_bits.get(&k).map(|b| Ty::from_bits(*b)))
                .unwrap_or(self.word_ty()),
        }
    }

    /// Records a variable's declaration type on first sight (emission pass only).
    ///
    /// A wide 8-byte slot is `uint64_t` ahead of that first access. A
    /// non-constant store narrower than 64 bits leaves the first width.
    ///
    /// # Arguments
    ///
    /// * `key` - The variable.
    /// * `ty` - Its type.
    pub(in crate::analysis::decompile) fn declare(&mut self, key: Key, ty: Ty) {
        if self.emit && !self.ctx.declared.contains_key(&key) {
            let ty = match key {
                Key::Slot(k) => self
                    .ctx
                    .frame
                    .ty(k)
                    .or_else(|| self.ctx.frame.wide(k).then_some(Ty::U64))
                    .unwrap_or(ty),
                Key::Reg(_)
                | Key::Param(_)
                | Key::Tmp(_)
                | Key::Global(..)
                | Key::A64(_)
                | Key::A32(_)
                | Key::Rv(_) => ty,
            };
            self.ctx.declared.insert(key, ty);
            if let Key::Slot(k) = key {
                std::sync::Arc::make_mut(&mut self.ctx.slot_types).insert(k, ty);
            }
        }
    }

    /// Materializes every environment entry (other than `key` itself) that
    /// may read text variable `key` ([`Expr::may_read`]).
    ///
    /// At a block end (`live` given) a register nobody reads again is simply
    /// forgotten; a reader already being materialized is parked instead.
    ///
    /// # Arguments
    ///
    /// * `key` - The variable about to change.
    /// * `stack` - Keys whose materialization is in progress.
    /// * `live` - Liveness oracle at a block end.
    pub(super) fn protect_readers(
        &mut self,
        key: Key,
        stack: &mut Vec<Key>,
        live: Option<&LiveFn<'_>>,
    ) {
        let readers: Vec<Key> = self
            .env
            .vals
            .iter()
            .filter(|(k, v)| **k != key && v.may_read(key, &self.env.pointers))
            .map(|(k, _)| *k)
            .collect();
        for x in readers {
            let dead = match live {
                Some(l) => is_register(x) && !l(x),
                None => self.dead_reg(x),
            };
            if dead {
                self.forget_dead(x);
            } else if stack.contains(&x) {
                self.park(x);
            } else {
                self.materialize(x, stack, live);
            }
        }
    }

    /// Returns the variables that change in the text when some pending
    /// values are written out: theirs, and those of the pending values that
    /// read one of these, which go before it ([`Exec::protect_readers`]). A
    /// register nothing reads later is forgotten instead, so it is none.
    ///
    /// # Arguments
    ///
    /// * `first` - Selects the values written out.
    pub(super) fn written_with(&self, first: &dyn Fn(Key, &Expr) -> bool) -> BTreeSet<Key> {
        let mut writes: BTreeSet<Key> = BTreeSet::new();
        loop {
            let slots = Key::Slot(i64::MIN)..=Key::Slot(i64::MAX);
            let highest = writes.range(slots).next_back().copied();
            let more: Vec<Key> = self
                .env
                .vals
                .iter()
                .filter(|(k, v)| {
                    !writes.contains(*k)
                        && !self.dead_reg(**k)
                        && **v != Expr::Var(**k)
                        && (first(**k, v)
                            || v.any_var(&|j| writes.contains(&j))
                            || highest.is_some_and(|slot| v.may_read(slot, &self.env.pointers)))
                })
                .map(|(k, _)| *k)
                .collect();
            if more.is_empty() {
                return writes;
            }
            writes.extend(more);
        }
    }

    /// Writes out every value that was read from memory, as
    /// [`Exec::protect_memory`] does, keeping right the operands an
    /// instruction holds while it does.
    ///
    /// A store's value and address, or an atomic's operands, were read from
    /// the environment before the writes, so a variable they name may change
    /// under them: after `mov ecx, [rax+rcx*4]; mov [rbx+0x24], ecx` the
    /// write-out of `rcx = g[rcx]` makes the stored `g[rcx]` read the new
    /// `rcx`. Where an operand holds the pending value of a variable being
    /// written, it reads that variable instead (`*(rbx + 0x24) = rcx`); where
    /// it still needs the old value of one, it is copied into a temporary
    /// before any write. Only the emission pass renders these operands, so
    /// the dataflow pass protects as before.
    ///
    /// # Arguments
    ///
    /// * `flight` - The operands, rewritten in place, each with the type a
    ///   temporary holding it is declared with.
    pub(in crate::analysis::decompile) fn protect_memory_around(
        &mut self,
        flight: &mut [(&mut Expr, Ty)],
    ) {
        /// The first marker id, counted down: far above any temporary.
        const MARK: u32 = u32::MAX - 1;
        if !self.emit
            || self.ctx.symbolic_only
            || !flight
                .iter()
                .any(|(e, _)| e.any_var(&|k| self.env.vals.contains_key(&k)))
        {
            self.protect_memory();
            return;
        }
        let writes = self.written_with(&|_, v| v.mem_dependent());
        let hazard = |e: &Expr| e.any_var(&|j| writes.contains(&j));
        if !flight.iter().any(|(e, _)| hazard(e)) {
            self.protect_memory();
            return;
        }
        let mut order: Vec<(Key, Expr)> = writes
            .iter()
            .filter_map(|k| Some((*k, self.env.vals.get(k)?.clone())))
            .collect();
        order.sort_by_key(|(_, v)| std::cmp::Reverse(v.size()));
        let marker = |i: usize| Expr::Var(Key::Tmp(MARK - u32::try_from(i).unwrap_or(0)));
        for (e, ty) in flight.iter_mut() {
            if !hazard(e) {
                continue;
            }
            let marked = order
                .iter()
                .enumerate()
                .fold((*e).clone(), |m, (i, (_, v))| m.subst(v, &marker(i)));
            **e = if hazard(&marked) {
                self.tmp_of(e, *ty)
            } else {
                marked
            };
        }
        self.protect_memory();
        for (i, (k, _)) in order.iter().enumerate() {
            let now = self.env.vals.get(k).cloned().unwrap_or(Expr::Var(*k));
            for (e, _) in flight.iter_mut() {
                **e = e.subst(&marker(i), &now);
            }
        }
    }

    /// Writes out every value that was read from memory, because a store or
    /// call is about to change memory; a register nothing reads later is
    /// forgotten instead.
    pub(in crate::analysis::decompile) fn protect_memory(&mut self) {
        let readers: Vec<Key> = self
            .env
            .vals
            .iter()
            .filter(|(_, v)| v.mem_dependent())
            .map(|(k, _)| *k)
            .collect();
        self.write_out_readers(readers);
        self.protect_flags(&|e: &Expr| e.mem_dependent());
    }

    /// Writes out the values of `readers`, which read what is about to
    /// change; a register nothing reads later is forgotten instead.
    ///
    /// # Arguments
    ///
    /// * `readers` - The variables, in the order written.
    pub(super) fn write_out_readers(&mut self, readers: Vec<Key>) {
        for r in readers {
            if self.dead_reg(r) {
                self.forget_dead(r);
            } else {
                self.materialize(r, &mut Vec::new(), None);
            }
        }
    }

    /// Tells whether register `k` is read by no later instruction, so its
    /// pending value may be dropped rather than written out.
    ///
    /// An x87 register never is: the next push or pop moves its value to a
    /// neighbouring position, a read the per-instruction needs do not see.
    ///
    /// # Arguments
    ///
    /// * `k` - The variable; only registers can be dead here.
    pub(in crate::analysis::decompile) fn dead_reg(&self, k: Key) -> bool {
        is_register(k)
            && !k.is_x87()
            && self
                .regs_needed
                .as_ref()
                .is_some_and(|m| !m.contains_key(&k))
    }

    /// Counts registers as read by a later instruction, so that writing
    /// values out keeps theirs ([`Exec::dead_reg`]): the ones the
    /// instruction being lifted has yet to read.
    ///
    /// # Arguments
    ///
    /// * `reads` - The registers.
    ///
    /// # Returns
    ///
    /// Those no later instruction reads, for [`Exec::release_reads`].
    pub(in crate::analysis::decompile) fn keep_reads(
        &mut self,
        reads: impl IntoIterator<Item = Key>,
    ) -> Vec<Key> {
        let mut kept = Vec::new();
        if let Some(needed) = self.regs_needed.as_mut() {
            for r in reads {
                if !needed.contains_key(&r) {
                    needed.insert(r, WHOLE);
                    kept.push(r);
                }
            }
        }
        kept
    }

    /// Ends [`Exec::keep_reads`].
    ///
    /// # Arguments
    ///
    /// * `kept` - What it returned.
    pub(super) fn release_reads(&mut self, kept: &[Key]) {
        if let Some(needed) = self.regs_needed.as_mut() {
            for r in kept {
                needed.remove(r);
            }
        }
    }

    /// Drops the pending value of a dead register ([`Exec::dead_reg`])
    /// without writing it out.
    ///
    /// Its text variable then holds no value the machine does, so the
    /// register is no longer named as one, nor counted as set for the next
    /// call ([`Env::clobbered`], [`Env::fresh`]): a computed
    /// jump the text reads as a tail call (`jmp rax` through a table the
    /// analysis could not bound) reads arguments the liveness never saw,
    /// and passed `rdx` by its stale name after a store dropped the load
    /// it held.
    ///
    /// # Arguments
    ///
    /// * `k` - The register.
    pub(super) fn forget_dead(&mut self, k: Key) {
        self.env.vals.remove(&k);
        self.big_written.remove(&k);
        self.env.fresh.remove(&k);
        self.env.clobbered.insert(k);
    }

    /// Ends the block's equality assumption when it is about a variable
    /// going stale: the branch that gave it read the value the variable
    /// held before.
    ///
    /// A global is one wherever memory is about to change: after `cmp dword
    /// [g], 5; jne` the block starts under `g == 5`, and past its `mov
    /// dword [g], 7`, or a store through a pointer that may be `&g`, a
    /// read of `g` is the read it is, not 5.
    ///
    /// # Arguments
    ///
    /// * `stale` - Selects the values about to become stale.
    fn end_fact(&mut self, stale: &dyn Fn(&Expr) -> bool) {
        if self.assume.is_some_and(|(k, ..)| stale(&Expr::Var(k))) {
            self.assume = None;
        }
    }

    /// Copies pending flag operands that may read variable `key` into
    /// temporaries before it changes ([`Exec::protect_flags`]).
    ///
    /// # Arguments
    ///
    /// * `key` - The variable.
    fn protect_flag_readers(&mut self, key: Key) {
        let held = self.env.pointers.clone();
        self.protect_flags(&|e: &Expr| e.may_read(key, &held));
    }

    /// Copies pending flag operands matching `pred` into temporaries so the
    /// eventual condition still reads the values the compare saw, and ends
    /// the block's equality assumption when it is about such a value
    /// ([`Self::end_fact`]).
    ///
    /// Dead flags are dropped instead of protected, and so is a compare in
    /// the status word an instruction already read ([`Status::read`]) or none
    /// will ([`Exec::status_needed`]). What `ah` holds is forgotten once its
    /// own expression goes stale: read again it would be another value.
    ///
    /// PERF: every store, call and value written out asks, and most make no
    /// operand stale, so the flags are taken apart only for one that is.
    ///
    /// # Arguments
    ///
    /// * `pred` - Selects the operands about to become stale.
    pub(super) fn protect_flags(&mut self, pred: &dyn Fn(&Expr) -> bool) {
        self.end_fact(pred);
        if let Some(mut ah) = self.env.status_ah.take()
            && !pred(&ah.0)
            && self.reads_ah_later()
            && matches!(ah.1, Flags::Float(..))
        {
            ah.1 = self.held_flags(ah.1, pred);
            self.env.status_ah = Some(ah);
        }
        if let Some(mut status) = self.env.status.take()
            && !((status.read || !self.status_needed) && status.flags.any_operand(pred))
        {
            status.flags = self.held_flags(status.flags, pred);
            self.env.status = Some(status);
        }
        if self.flags_needed == 0 {
            self.flags = Flags::Unknown;
        } else if self.flags.any_operand(pred) {
            let flags = std::mem::replace(&mut self.flags, Flags::Unknown);
            self.flags = self.held_flags(flags, pred);
        }
        if let Some(idx) = self.switch_idx.take() {
            self.switch_idx = Some(self.tmp_if(idx, Operand::Whole, pred));
        }
    }

    /// Returns flags whose operands `pred` selects are copied into
    /// temporaries.
    ///
    /// # Arguments
    ///
    /// * `flags` - The flags.
    /// * `pred` - Selects the operands about to become stale.
    fn held_flags(&mut self, flags: Flags, pred: &dyn Fn(&Expr) -> bool) -> Flags {
        map_operands(flags, &mut |e, kind| self.tmp_if(e, kind, pred))
    }

    /// Returns what reads a variable's pending value back once it is
    /// written out: the variable itself, or a stack slot read at the width
    /// the value was stored at when its name is declared at another.
    ///
    /// A slot's name reads as many bits as it is declared with, so a
    /// `uint32_t local_58` holds only the low half of the qword stored to
    /// it (`*(uint64_t*)&local_58 = x;`), and a dword stored to a `uint64_t`
    /// leaves the name's high half what it was. A read at the store's width
    /// is the value when the value is an integer the store keeps whole, or
    /// when its reader looks at no bit above the store's; the name itself
    /// is when its reader looks at exactly the bits it is declared with, all
    /// of them stored. A slot declared wider than a word is named bare at
    /// every width ([`Names::slot_at`]), so no read of it is spelled at the
    /// store's.
    ///
    /// # Arguments
    ///
    /// * `key` - The variable.
    /// * `value` - Its pending value.
    /// * `need` - The low bits of the value its reader looks at, when that
    ///   is all it looks at: a compare of that width of the value itself.
    ///
    /// # Returns
    ///
    /// The read, or `None` when no read of the variable is the value: a
    /// float, a slot declared wider than a word, or bits the store did not
    /// keep.
    pub(super) fn read_back(&self, key: Key, value: &Expr, need: Option<u8>) -> Option<Expr> {
        let Key::Slot(o) = key else {
            return Some(Expr::Var(key));
        };
        let declared = self.ty_of(key).bits();
        let stored = self.env.slot_bits.get(&o).copied().unwrap_or(declared);
        if stored == declared {
            return Some(self.slot_read_back(o, value, stored));
        }
        if need == Some(declared) && declared < stored {
            return Some(Expr::Var(key));
        }
        let kept = known_bits(value) & !mask_bits(stored) == 0 || need.is_some_and(|b| b <= stored);
        (declared <= 64 && stored <= 64 && !value.is_float() && kept)
            .then(|| Expr::deref(Expr::Sp(o), Ty::from_bits(stored)))
    }

    /// Places a phi: writes `key = value;` at the block's end.
    ///
    /// The values that read the old `key` are written out first. Then
    /// condition and switch-index operands that computed exactly `value`
    /// read it back from `key` ([`Exec::read_back`]; a copy or constant is
    /// not worth naming, so only real computations are rewritten);
    /// operands reading the old `key` any other way are copied to
    /// temporaries. The readers go first because
    /// writing one out copies the operands that read it into temporaries,
    /// which would otherwise copy a rewritten operand before `key` holds
    /// what it reads (`tmp_1 = r11 | r8;` ahead of `r8 <<= 12` for `r11 |
    /// (r8 << 12)`).
    ///
    /// A value the text already holds, written out for an instruction
    /// without a model ([`Exec::show_reads`]), is not written again.
    ///
    /// Nothing is held for the compare in the status word or the one `ah`
    /// holds: the dataflow hands them on, and forgets one that reads a
    /// variable written here.
    ///
    /// # Arguments
    ///
    /// * `key` - The variable a successor needs in the text.
    /// * `live` - Liveness oracle for the readers protected on the way.
    pub(in crate::analysis::decompile) fn materialize_phi(&mut self, key: Key, live: &LiveFn<'_>) {
        if self.shown.contains(&key) {
            self.env.vals.remove(&key);
        }
        if !self.env.vals.contains_key(&key) {
            return;
        }
        (self.env.status, self.env.status_ah) = (None, None);
        self.protect_readers(key, &mut vec![key], Some(live));
        let Some(value) = self.env.vals.get(&key).cloned() else {
            return;
        };
        let value = &value;
        let marker = Expr::Var(Key::Tmp(0));
        let rewrite = |ex: &mut Self, e: Expr, kind: Operand| -> Expr {
            if matches!(e, Expr::Const(_)) {
                return e;
            }
            let bits = match kind {
                Operand::Low(bits) => Some(bits),
                Operand::Whole | Operand::Float(_) => None,
            };
            let back = (value.size() > 1)
                .then(|| ex.read_back(key, value, bits.filter(|_| e == *value)))
                .flatten();
            let marked = match &back {
                Some(_) => e.subst(value, &marker),
                None => e.clone(),
            };
            match &back {
                _ if marked.mentions(key) => ex.tmp_if(e, kind, &|_| true),
                Some(b) => marked.subst(&marker, b),
                None => marked,
            }
        };
        let flags = std::mem::replace(&mut self.flags, Flags::Unknown);
        self.flags = map_operands(flags, &mut |e, kind| rewrite(self, e, kind));
        if let Some(idx) = self.switch_idx.take() {
            self.switch_idx = Some(rewrite(self, idx, Operand::Whole));
        }
        let Some(val) = self.env.vals.remove(&key) else {
            return;
        };
        self.write_out(key, &val);
    }

    /// Copies `e` into a fresh temporary when `pred` selects it.
    ///
    /// A float compare's operand is copied into a float of the width the
    /// compare reads, whatever its name is declared as: [`Exec::ty_of`]
    /// answers a word for every global and temporary. Anything else is
    /// copied into a word.
    ///
    /// # Arguments
    ///
    /// * `e` - The expression; constants are never copied.
    /// * `kind` - What its reader looks at.
    /// * `pred` - Decides whether the copy is needed.
    ///
    /// # Returns
    ///
    /// The temporary's variable, or `e` unchanged.
    pub(super) fn tmp_if(&mut self, e: Expr, kind: Operand, pred: &dyn Fn(&Expr) -> bool) -> Expr {
        if matches!(e, Expr::Const(_)) || !pred(&e) {
            return e;
        }
        let ty = match kind {
            Operand::Float(32) => Ty::F32,
            Operand::Float(64) => Ty::F64,
            Operand::Low(_) | Operand::Whole | Operand::Float(_) => self.word_ty(),
        };
        self.tmp_of(&e, ty)
    }

    /// Declares a fresh temporary of type `ty`, numbered for the pass.
    ///
    /// # Arguments
    ///
    /// * `ty` - The temporary's declared type.
    ///
    /// # Returns
    ///
    /// The temporary's key.
    pub(in crate::analysis::decompile) fn fresh_tmp(&mut self, ty: Ty) -> Key {
        let id = if self.emit {
            self.ctx.tmp_count += 1;
            self.ctx.tmp_count
        } else {
            self.tmp_local += 1;
            self.tmp_local
        };
        let key = Key::Tmp(id);
        self.declare(key, ty);
        key
    }

    /// Copies `e` into a fresh temporary of type `ty`.
    ///
    /// # Arguments
    ///
    /// * `e` - The expression.
    /// * `ty` - The temporary's declared type.
    ///
    /// # Returns
    ///
    /// The temporary's variable.
    pub(in crate::analysis::decompile) fn tmp_of(&mut self, e: &Expr, ty: Ty) -> Expr {
        let key = self.fresh_tmp(ty);
        if let (Some(p), Key::Tmp(id)) = (&mut self.ctx.probe, key) {
            p.temp(id, e);
        }
        if self.emit {
            let n = self.names();
            let line = format!("{} = {};", n.key(key), e.render(&n));
            self.lines.push(line);
            self.record(EffectKind::Assign(key, e.clone(), ty.bits()));
        }
        self.env.pointers.join(key, self.env.pointers.of(e));
        Expr::Var(key)
    }

    /// Forgets `key` because it is about to change without a modeled value,
    /// ending the block's equality assumption when it is about `key`, and
    /// the expression it was written out as ([`Self::early_value`]) with
    /// what it pointed at: its name no longer stands for that value.
    ///
    /// # Arguments
    ///
    /// * `key` - The variable being clobbered.
    pub(in crate::analysis::decompile) fn clobber(&mut self, key: Key) {
        self.end_fact(&|e: &Expr| e.is_var(key));
        self.protect_readers(key, &mut Vec::new(), None);
        self.protect_flag_readers(key);
        self.env.vals.remove(&key);
        self.env.forget_object(key);
        self.env.narrow.remove(&key);
        self.env.unset.remove(&key);
        self.big_written.remove(&key);
        if let Key::Slot(o) = key {
            self.env.slot_bits.remove(&o);
        }
    }
}

/// Tells whether a write of `bits` bits replaces a general register whole:
/// a byte or a word leaves the rest of it as it was.
///
/// # Arguments
///
/// * `bits` - The width written.
fn replaces_register(bits: u8) -> bool {
    bits >= Ty::U32.bits()
}

/// The bytes a new stack pointer makes room for below a tracked one, when
/// no constant gives them: `sp - n` or `sp + -n` with `n` computed.
///
/// # Arguments
///
/// * `v` - The new stack pointer.
///
/// # Returns
///
/// The amount, or `None` for a constant one or a value not relative to a
/// tracked stack offset.
fn dynamic_room(v: &Expr) -> Option<Expr> {
    room_below(v).map(|(_, size)| size)
}

/// Reads a value as a stack offset less an amount no constant gives: `sp -
/// n`, `sp + -n` or `-n + sp`.
///
/// # Arguments
///
/// * `v` - The value.
///
/// # Returns
///
/// The offset and the amount, or `None` for any other value.
fn room_below(v: &Expr) -> Option<(i64, Expr)> {
    let (k, size) = match v {
        Expr::Bin(Op::Sub, base, size) => match **base {
            Expr::Sp(k) => (k, &**size),
            _ => return None,
        },
        Expr::Bin(Op::Add, l, r) => match (&**l, &**r) {
            (Expr::Sp(k), Expr::Un(UnOp::Neg, size)) | (Expr::Un(UnOp::Neg, size), Expr::Sp(k)) => {
                (*k, &**size)
            }
            _ => return None,
        },
        _ => return None,
    };
    (!matches!(size, Expr::Const(_))).then(|| (k, size.clone()))
}
