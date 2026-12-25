//! The float compare whose outcome waits in the status word.

use super::*;

/// What the last float compare left in a status word an instruction moves
/// into the flags: the x87 one's `fnstsw ax` and `sahf`, the VFP one's
/// `vmrs`.
#[derive(Debug, Clone, PartialEq)]
pub(in crate::analysis::decompile) struct Status {
    /// The flags the outcome becomes.
    pub flags: Flags,
    /// An instruction has read the outcome on every path here. Compilers
    /// read one once, so nothing is written for the sake of a second read.
    pub read: bool,
}

impl Status {
    /// Returns the outcome of a compare nothing has read.
    ///
    /// # Arguments
    ///
    /// * `flags` - The flags it becomes.
    pub(in crate::analysis::decompile) fn new(flags: Flags) -> Self {
        Self { flags, read: false }
    }

    /// Joins the status words of two paths.
    ///
    /// # Arguments
    ///
    /// * `other` - The other path's.
    ///
    /// # Returns
    ///
    /// `None` when the paths compared different values.
    pub(super) fn meet(self, other: &Self) -> Option<Self> {
        let read = self.read && other.read;
        (self.flags == other.flags).then_some(Self { read, ..self })
    }
}

impl Env {
    /// Forgets the compare an instruction writes the condition bits of the
    /// status word over: `fxam` and `fprem` leave an outcome of their own
    /// there, `fsincos` clears `C2`, `fninit` and `fldenv` replace them all.
    /// The decoder lists no flag for the ones that load the whole x87 state.
    ///
    /// PERF: this runs for every instruction, so the decoder's tables are
    /// asked only while a compare waits.
    ///
    /// # Arguments
    ///
    /// * `instr` - The instruction about to run.
    pub(super) fn overwrite_status(&mut self, instr: &Instruction) {
        if self.status.is_none() {
            return;
        }
        let written = instr.rflags_written() | instr.rflags_cleared();
        let loaded = matches!(
            instr.mnemonic(),
            Mnemonic::Fxrstor
                | Mnemonic::Fxrstor64
                | Mnemonic::Xrstor
                | Mnemonic::Xrstor64
                | Mnemonic::Xrstors
                | Mnemonic::Xrstors64
        );
        if loaded || written & (RflagsBits::C0 | RflagsBits::C2 | RflagsBits::C3) != 0 {
            self.status = None;
        }
    }

    /// Reads the status word's outcome, and notes that it was read.
    ///
    /// # Returns
    ///
    /// The flags it becomes, `None` when the compare is not known.
    pub(in crate::analysis::decompile) fn read_status(&mut self) -> Option<Flags> {
        let status = self.status.as_mut()?;
        status.read = true;
        Some(status.flags.clone())
    }

    /// Names the byte `ah` holds by its register once the register's value
    /// is written out.
    ///
    /// # Arguments
    ///
    /// * `key` - The variable written out.
    /// * `val` - What it held.
    pub(super) fn rename_ah(&mut self, key: Key, val: &Expr) {
        if let Some((held, _)) = &mut self.status_ah
            && matches!(key, Key::Reg(Register::EAX | Register::RAX))
            && *held == high_byte(val.clone())
        {
            *held = high_byte(Expr::Var(key));
        }
    }

    /// Takes the compare `ah` holds from a predecessor, past what the
    /// predecessor assigns at its end: named by the register when that is
    /// written out and this block does not carry its value as well,
    /// forgotten when it reads what changed.
    ///
    /// # Arguments
    ///
    /// * `out` - The predecessor's OUT environment.
    /// * `assigned` - The variables it assigns at its end.
    /// * `stale` - Tells whether an expression reads one of them.
    pub(in crate::analysis::decompile) fn settle_ah(
        &mut self,
        out: &Env,
        assigned: &BTreeSet<Key>,
        stale: &dyn Fn(&Expr) -> bool,
    ) {
        if self.status_ah.is_none() {
            return;
        }
        self.status_ah = out
            .status_ah
            .clone()
            .filter(|(held, flags)| !stale(held) && !flags.any_operand(stale));
        for key in assigned {
            if !self.vals.contains_key(key)
                && let Some(val) = out.vals.get(key)
            {
                self.rename_ah(*key, val);
            }
        }
    }
}

/// Returns the second byte of a register's value, the one `ah` names.
///
/// # Arguments
///
/// * `full` - The register's value.
pub(super) fn high_byte(full: Expr) -> Expr {
    mask(fold(Op::Shr(64), full, Expr::Const(8), 64), 0xff)
}

impl Exec<'_, '_> {
    /// Models `fnstsw ax`: `ax` holds the status word, and `ah` the compare
    /// in it. An earlier status word still read is written out first.
    pub(super) fn status_word(&mut self) {
        self.keep_earlier(MachineRead::Status);
        let word = Helper::FpuStatus(self.nonce());
        self.reg_write(Register::AX, Expr::Helper(word, Vec::new()));
        let read = self.env.read_status();
        self.env.status_ah = read.map(|flags| (self.reg_read(Register::AH), flags));
    }

    /// Models `lahf`: `ah` holds the float compare in the flags. The byte of
    /// an earlier one still read is written out first, the compare kept
    /// meanwhile though no later instruction may read the flags themselves.
    pub(super) fn save_flags(&mut self) {
        let needed = std::mem::replace(&mut self.flags_needed, u32::MAX);
        self.keep_earlier(MachineRead::Flags);
        self.flags_needed = needed;
        let saved = self.flags.clone();
        let byte = Helper::Lahf(self.nonce());
        self.reg_write(Register::AH, Expr::Helper(byte, Vec::new()));
        self.env.status_ah = Some((self.reg_read(Register::AH), saved));
    }

    /// Models `sahf`: the flags are the compare `ah` holds, unknown when it
    /// holds anything else.
    pub(super) fn restore_flags(&mut self) {
        let ah = self.reg_read(Register::AH);
        self.flags = match self.env.status_ah.clone() {
            Some((held, saved)) if held == ah => saved,
            _ => Flags::Unknown,
        };
    }

    /// Tells whether a later instruction reads `ah`.
    pub(super) fn reads_ah_later(&self) -> bool {
        let ah = self.canon(Register::AH);
        self.regs_needed
            .as_ref()
            .is_none_or(|m| m.get(&ah).is_some_and(|lane| lane >= 16))
    }

    /// Hands the compare `ah` holds on to the block's successors, when `ah`
    /// still holds it, one of them reads `ah` and it reads no temporary of
    /// the block.
    pub(super) fn leave_ah(&mut self) {
        let Some((held, flags)) = self.env.status_ah.take() else {
            return;
        };
        let before = self.tmp_before;
        let own = |k: Key| matches!(k, Key::Tmp(id) if id > before);
        if self.reads_ah_later() && held == self.reg_read(Register::AH) && !flags.any_var(&own) {
            self.env.status_ah = Some((held, flags));
        }
    }
}
