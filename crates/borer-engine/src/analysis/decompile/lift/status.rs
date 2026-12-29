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

/// What an instruction does with the outcome in the status word.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::analysis::decompile) enum StatusUse {
    /// Fetches it.
    Reads,
    /// Leaves an outcome of its own there.
    Sets,
    /// Leaves the function, for good or for a callee that compares too.
    Ends,
    /// Nothing.
    Keeps,
}

/// Tells for each instruction of a block whether it or a later one may fetch
/// the outcome in the status word once it has run. Past the block one may.
///
/// # Arguments
///
/// * `instrs` - The block's instructions.
/// * `used` - What one of them does with the outcome.
pub(in crate::analysis::decompile) fn status_needed<I>(
    instrs: &[I],
    used: impl Fn(&I) -> StatusUse,
) -> Vec<bool> {
    let mut later = true;
    let mut needed: Vec<bool> = instrs
        .iter()
        .rev()
        .map(|i| match used(i) {
            StatusUse::Reads => {
                later = true;
                true
            }
            StatusUse::Sets => std::mem::replace(&mut later, false),
            StatusUse::Ends => {
                later = false;
                false
            }
            StatusUse::Keeps => later,
        })
        .collect();
    needed.reverse();
    needed
}

/// Returns what an x86 instruction does with the outcome in the status word.
///
/// Every call ends the outcome's use, one the text leaves out
/// ([`Shown::Elided`]) too, though the compare outlives it: a call ends its
/// block, and the copy of an operand is a temporary the next block cannot
/// read ([`BLOCK_TMP`]). A compare still current crosses to that block as it
/// is, and one a store makes stale is lost there with or without a copy.
///
/// # Arguments
///
/// * `instr` - The instruction.
pub(super) fn status_use(instr: &Instruction) -> StatusUse {
    match instr.flow_control() {
        FlowControl::Call | FlowControl::IndirectCall | FlowControl::Return => StatusUse::Ends,
        _ if matches!(instr.mnemonic(), Mnemonic::Fnstsw | Mnemonic::Fstsw)
            && instr.op0_register() == Register::AX =>
        {
            StatusUse::Reads
        }
        _ if writes_status(instr) => StatusUse::Sets,
        _ => StatusUse::Keeps,
    }
}

/// Tells whether an instruction writes the condition bits of the status word.
///
/// A compare, `fxam` and `fprem` leave an outcome of their own there,
/// `fsincos` clears `C2`, `fninit` and `fldenv` replace them all. The decoder
/// lists no flag for the ones that load the whole x87 state.
///
/// # Arguments
///
/// * `instr` - The instruction.
fn writes_status(instr: &Instruction) -> bool {
    let written = instr.rflags_written() | instr.rflags_cleared();
    written & (RflagsBits::C0 | RflagsBits::C2 | RflagsBits::C3) != 0
        || matches!(
            instr.mnemonic(),
            Mnemonic::Fxrstor
                | Mnemonic::Fxrstor64
                | Mnemonic::Xrstor
                | Mnemonic::Xrstor64
                | Mnemonic::Xrstors
                | Mnemonic::Xrstors64
        )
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
    fn meet(mut self: Box<Self>, other: &Self) -> Option<Box<Self>> {
        self.read &= other.read;
        (self.flags == other.flags).then_some(self)
    }
}

impl Env {
    /// Keeps the compares waiting in the status word and in `ah` that another
    /// path to the same place left too.
    ///
    /// # Arguments
    ///
    /// * `other` - The other path's state.
    pub(super) fn meet_status(&mut self, other: &Self) {
        let status = self.status.take().zip(other.status.as_deref());
        self.status = status.and_then(|(status, other)| status.meet(other));
        self.status_ah = self
            .status_ah
            .take()
            .filter(|ah| other.status_ah.as_ref() == Some(ah));
    }

    /// Forgets the compare an instruction writes the condition bits of the
    /// status word over ([`writes_status`]).
    ///
    /// PERF: this runs for every instruction, so the decoder's tables are
    /// asked only while a compare waits.
    ///
    /// # Arguments
    ///
    /// * `instr` - The instruction about to run.
    pub(super) fn overwrite_status(&mut self, instr: &Instruction) {
        if self.status.is_some() && writes_status(instr) {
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
        if let Some((held, _)) = self.status_ah.as_deref_mut()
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
            .as_ref()
            .filter(|ah| !stale(&ah.0) && !ah.1.any_operand(stale))
            .cloned();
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
        self.env.status_ah = read.map(|flags| Box::new((self.reg_read(Register::AH), flags)));
    }

    /// Writes out a status word still read before an instruction without a
    /// model writes another over it.
    ///
    /// # Arguments
    ///
    /// * `instr` - The instruction.
    pub(super) fn keep_status_word(&mut self, instr: &Instruction) {
        if writes_status(instr) {
            self.keep_earlier(MachineRead::StatusWrite);
        }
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
        self.env.status_ah = Some(Box::new((self.reg_read(Register::AH), saved)));
    }

    /// Models `sahf`: the flags are the compare `ah` holds, unknown when it
    /// holds anything else.
    pub(super) fn restore_flags(&mut self) {
        let ah = self.reg_read(Register::AH);
        self.flags = match self.env.status_ah.as_deref() {
            Some((held, saved)) if *held == ah => saved.clone(),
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
        let Some(ah) = self.env.status_ah.take() else {
            return;
        };
        let before = self.tmp_before;
        let own = |k: Key| matches!(k, Key::Tmp(id) if id > before);
        if self.reads_ah_later() && ah.0 == self.reg_read(Register::AH) && !ah.1.any_var(&own) {
            self.env.status_ah = Some(ah);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Two paths into a block keep the compare they share, read only when
    /// both have read it, and no compare when theirs differ.
    ///
    /// # Panics
    ///
    /// When a join keeps another compare.
    #[test]
    fn a_join_keeps_the_compare_both_paths_left() {
        let left = |id: u32, read: bool| {
            let tmp = |id: u32| Expr::Var(Key::Tmp(id));
            let mut env = Env::unknown();
            env.status = Some(Box::new(Status {
                flags: Flags::Float(tmp(id), tmp(9), 64),
                read,
            }));
            env
        };
        let joined = |a: Env, b: &Env| a.meet(b).status;
        assert_eq!(joined(left(1, true), &left(1, true)), left(1, true).status);
        assert_eq!(
            joined(left(1, true), &left(1, false)),
            left(1, false).status
        );
        assert_eq!(
            joined(left(1, false), &left(1, true)),
            left(1, false).status
        );
        assert_eq!(joined(left(1, true), &left(2, true)), None);
        assert_eq!(joined(left(1, true), &Env::unknown()), None);
        assert_eq!(joined(Env::unknown(), &left(1, true)), None);
    }
}
