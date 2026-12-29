//! Atomic read-modify-writes: `cmpxchg`, `xadd` and the `lock`-prefixed
//! arithmetic, each one line that names its memory once.

use super::*;

impl Exec<'_, '_> {
    /// Tells whether the text has to show an instruction as one step that no
    /// other thread writes in between.
    ///
    /// The symbolic check compares values only, so it reads a locked
    /// instruction as the plain one.
    ///
    /// # Arguments
    ///
    /// * `instr` - The instruction.
    pub(in crate::analysis::decompile::lift) fn is_atomic(&self, instr: &Instruction) -> bool {
        instr.has_lock_prefix() && !self.ctx.symbolic_only
    }

    /// Builds the location expression of the memory an intrinsic updates in
    /// place.
    ///
    /// # Arguments
    ///
    /// * `addr` - Its address.
    /// * `ty` - The access type.
    ///
    /// # Returns
    ///
    /// A slot name, a named global, or a typed dereference.
    fn location(&mut self, addr: Expr, ty: Ty) -> Expr {
        match addr {
            Expr::Sp(k) => {
                self.note_slot(k, ty);
                Expr::deref(Expr::Sp(k), ty)
            }
            Expr::Const(a) if self.is_data(a) => {
                self.note_global(a, ty);
                Expr::Var(Key::Global(a, ty.bits()))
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
        let held = self.tmp_if(value.clone(), &|e| {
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
    pub(in crate::analysis::decompile::lift) fn cmpxchg(&mut self, instr: &Instruction, bits: u8) {
        let rax_key = self.canon(self.rax());
        let accumulator = sized_register(self.rax(), bits);
        let read = self.reg_read(accumulator);
        let mut expected = self.hold_replaced(rax_key, &read, bits);
        let mut new = self.val(instr, 1);
        if read.mem_dependent() {
            new = new.subst(&read, &expected);
        }
        let replaced = replaces_register(bits).then_some(rax_key);
        let (addr, ty) = (self.addr(instr, 0), Self::mem_ty(instr));
        let mut loc = self.atomic_location(addr, ty, &mut [&mut expected, &mut new], replaced);
        let old = self.old_value(rax_key, &mut loc, &mut [&mut expected, &mut new], bits);
        self.atomic_line(
            Some(old),
            format_args!("cmpxchg{bits}"),
            &[&loc, &expected, &new],
        );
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
    /// * `addr` - The memory's address.
    /// * `ty` - The access type.
    /// * `flight` - The other operands, rewritten in place where the writes
    ///   that come before it change what they read.
    /// * `replaced` - The register it replaces whole, if any. Once the
    ///   operands are read nothing reads its pending value, which is dropped
    ///   where flags are read later: written out here, it would put the
    ///   register's name into an operand those flags read.
    fn atomic_location(
        &mut self,
        addr: Expr,
        ty: Ty,
        flight: &mut [&mut Expr],
        replaced: Option<Key>,
    ) -> Expr {
        let mut loc = self.location(addr, ty);
        if let Some(key) = replaced.filter(|_| self.flags_needed != 0) {
            self.env.vals.remove(&key);
        }
        let word = self.word_ty();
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

    /// Writes an atomic as the line `result = name(operands);`, or as
    /// `name(operands);`.
    ///
    /// # Arguments
    ///
    /// * `result` - The variable it assigns, if anything reads one.
    /// * `name` - The intrinsic's name.
    /// * `operands` - Its operands, the memory first.
    fn atomic_line(
        &mut self,
        result: Option<Key>,
        name: std::fmt::Arguments<'_>,
        operands: &[&Expr],
    ) {
        emit_line!(self, {
            let n = self.names();
            let shown: Vec<String> = operands.iter().map(|e| e.render(&n)).collect();
            let assigned = result.map_or_default(|key| format!("{} = ", n.key(key)));
            format!("{assigned}{name}({});", shown.join(", "))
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
    pub(in crate::analysis::decompile::lift) fn xadd(&mut self, instr: &Instruction, bits: u8) {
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
        let (addr, ty) = (self.addr(instr, 0), Self::mem_ty(instr));
        let mut loc = self.atomic_location(addr, ty, &mut flight, replaced);
        let result = self.old_value(key, &mut loc, &mut flight, bits);
        self.atomic_line(Some(result), format_args!("xadd{bits}"), &[&loc, &add]);
        let loaded = (!replaces_register(bits)).then_some(Expr::Var(result));
        (known.unwrap_or(Expr::Var(result)), add, loaded)
    }

    /// Writes a locked `bts`, `btr` or `btc` as an atomic of its bit.
    ///
    /// A reader of the carry needs the bit from before. The new value of an
    /// `atomic_or32` no longer holds it, so the line is then
    /// `tmp = atomic_fetch_or32(m, bit);`, which returns the old value. A
    /// reader of the zero flag alone needs neither: the flags from before
    /// stay ([`Exec::bit_flags`]).
    ///
    /// # Arguments
    ///
    /// * `name` - The operation, `or`, `and` or `xor`.
    /// * `place` - The address and the type of the memory.
    /// * `operand` - The bit, or for `and` all others.
    /// * `n` - The bit's index.
    pub(in crate::analysis::decompile::lift) fn locked_bit(
        &mut self,
        name: &str,
        (addr, ty): (Expr, Ty),
        mut operand: Expr,
        mut n: Expr,
    ) {
        let bits = ty.bits();
        let loc = self.atomic_location(addr, ty, &mut [&mut operand, &mut n], None);
        let operands = [&loc, &operand];
        if self.flags_needed & !RflagsBits::ZF == 0 {
            self.atomic_line(None, format_args!("atomic_{name}{bits}"), &operands);
            return;
        }
        let old = self.fresh_tmp(ty);
        self.atomic_line(
            Some(old),
            format_args!("atomic_fetch_{name}{bits}"),
            &operands,
        );
        self.bit_flags(bit_at(Expr::Var(old), n, bits));
    }

    /// Writes `lock not [m]` as an atomic exclusive or with every bit set.
    ///
    /// # Arguments
    ///
    /// * `instr` - The instruction.
    /// * `bits` - Operand width.
    pub(in crate::analysis::decompile::lift) fn locked_not(
        &mut self,
        instr: &Instruction,
        bits: u8,
    ) {
        let (addr, ty) = (self.addr(instr, 0), Self::mem_ty(instr));
        let loc = self.atomic_location(addr, ty, &mut [], None);
        let every = unary(UnOp::Not, Expr::Const(0), bits);
        self.atomic_line(None, format_args!("atomic_xor{bits}"), &[&loc, &every]);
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
    pub(in crate::analysis::decompile::lift) fn locked(
        &mut self,
        instr: &Instruction,
        bits: u8,
        op: Mnemonic,
        v: &Expr,
    ) {
        let name = match op {
            Mnemonic::Add => "add",
            Mnemonic::Sub => "sub",
            Mnemonic::And => "and",
            Mnemonic::Or => "or",
            _ => "xor",
        };
        let mut v = v.clone();
        let (addr, ty) = (self.addr(instr, 0), Self::mem_ty(instr));
        let loc = self.atomic_location(addr, ty, &mut [&mut v], None);
        if self.flags_needed == 0 {
            self.atomic_line(None, format_args!("atomic_{name}{bits}"), &[&loc, &v]);
            self.flags = Flags::Unknown;
            return;
        }
        if matches!(op, Mnemonic::Add | Mnemonic::Sub) && !self.zero_or_sign_only() {
            v = self.tmp_if(v, &Expr::mem_dependent);
        }
        let key = self.fresh_tmp(ty);
        self.atomic_line(Some(key), format_args!("atomic_{name}{bits}"), &[&loc, &v]);
        let new = Expr::Var(key);
        self.flags = match op {
            _ if self.zero_or_sign_only() => Flags::Result(new, bits),
            Mnemonic::Add => Flags::Add(fold(Op::Sub, new, v.clone(), bits), v, bits),
            Mnemonic::Sub => Flags::Cmp(fold(Op::Add, new, v.clone(), bits), v, bits),
            _ => Flags::Test(new.clone(), new, bits),
        };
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
