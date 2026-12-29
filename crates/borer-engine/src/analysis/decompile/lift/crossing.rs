//! How the flags a block leaves reach the successor that reads them.

use super::*;

/// Why the flags a successor reads cannot cross to it as they are: they
/// read temporaries of the block, whose names mean nothing in another.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::analysis::decompile) enum LocalFlags {
    /// They are one value, a truth or a word, which a shared temporary can
    /// hold ([`Rebase::Held`]).
    Value,
    /// They are the operands of a comparison or an operation.
    Operands,
}

/// Returns the one value flags hold: a truth, or a word of flags.
///
/// # Arguments
///
/// * `flags` - The flags.
///
/// # Returns
///
/// `None` for the operands of a comparison or an operation, and for
/// unknown flags.
fn held_value(flags: &mut Flags) -> Option<&mut Expr> {
    match flags {
        Flags::Carry(e) | Flags::Truth(e, _) => Some(e),
        Flags::Cmp(..)
        | Flags::Float(..)
        | Flags::FCmp(..)
        | Flags::Test(..)
        | Flags::Result(..)
        | Flags::Shift(..)
        | Flags::Step(_)
        | Flags::Add(..)
        | Flags::Unknown => None,
    }
}

impl Exec<'_, '_> {
    /// Writes the truth or the word the flags hold to the shared temporary
    /// that carries them out of the block, where the dataflow chose one
    /// ([`Rebase::Held`]).
    ///
    /// Blocks that lead to one reader share the temporary, so one may write
    /// it while a value read from it is pending: that value is written out
    /// first, as before a write of any variable.
    ///
    /// # Arguments
    ///
    /// * `how` - How the block's flags are re-expressed.
    pub(in crate::analysis::decompile) fn hold_flags(&mut self, how: Option<Rebase>) {
        let Some(Rebase::Held(id)) = how else {
            return;
        };
        let key = Key::Tmp(id);
        let mut flags = std::mem::replace(&mut self.flags, Flags::Unknown);
        if let Some(held) = held_value(&mut flags) {
            let value = std::mem::replace(held, Expr::Var(key));
            self.set(key, value);
            self.materialize(key, &mut Vec::new(), None);
        }
        self.flags = flags;
    }

    /// Writes the truth of a join's condition to the temporary its blocks
    /// share ([`Rebase::Truth`]) and leaves flags that say so. Unknown flags
    /// write nothing, nor do flags that leave the carry a join asks for
    /// undecided: the join would take their guess for a known carry.
    ///
    /// Whatever still reads the temporary's old value, a pending register or
    /// the branch's own condition, is written out first.
    ///
    /// # Arguments
    ///
    /// * `cc` - The join's condition code.
    /// * `id` - The temporary.
    /// * `asked` - The condition the block's own branch tests, over the flags
    ///   as they are. It reads the saved values after, where the temporary
    ///   does not answer it.
    pub(super) fn share_truth(&mut self, cc: Cc, id: u32, asked: Option<&mut Cond>) {
        let carry_asked = matches!(cc.0, ConditionCode::b | ConditionCode::ae);
        if self.flags == Flags::Unknown || carry_asked && self.flags.carry().is_none() {
            return;
        }
        let cond = self.condition(cc);
        let apart = asked.filter(|a| a.cc != cc && a.cc != cc.invert());
        self.flags = apart.as_ref().map_or(Flags::Unknown, |a| a.flags.clone());
        let key = Key::Tmp(id);
        self.put([(key, cond.truth())]);
        self.materialize(key, &mut Vec::new(), None);
        let saved = std::mem::replace(&mut self.flags, Flags::Truth(Expr::Var(key), cc));
        if let Some(a) = apart {
            a.flags = saved;
        }
    }

    /// Returns the condition a block's branch tests once its flags are
    /// re-expressed for its successors.
    ///
    /// # Arguments
    ///
    /// * `cc` - The branch's code.
    /// * `asked` - The condition over the flags from before, for a code the
    ///   shared truth does not answer.
    pub(super) fn branch_condition(&self, cc: Cc, asked: Option<Cond>) -> Cond {
        match (&self.flags, asked) {
            (Flags::Truth(_, tcc), Some(a)) if *tcc != cc && tcc.invert() != cc => a,
            _ => self.condition(cc),
        }
    }

    /// Hands the flags on to the block's successors, unless they read a
    /// temporary of the block: in another block its name is another value's
    /// or no value's.
    ///
    /// A lift that writes nothing out ([`Ctx::symbolic_only`]) keeps them
    /// whatever they read. No block follows it: its caller evaluates the
    /// flags, and holds the value of every temporary, those it handed in
    /// for the flags of an earlier instruction among them.
    ///
    /// # Arguments
    ///
    /// * `wanted` - Whether a successor reads them.
    ///
    /// # Returns
    ///
    /// Why a successor that reads them does not get them.
    pub(in crate::analysis::decompile) fn leave_flags(
        &mut self,
        wanted: bool,
    ) -> Option<LocalFlags> {
        let mut flags = std::mem::replace(&mut self.flags, Flags::Unknown);
        self.env.flags = Flags::Unknown;
        if !wanted {
            return None;
        }
        let before = self.tmp_before;
        let own = |k: Key| matches!(k, Key::Tmp(id) if id > before);
        if self.ctx.symbolic_only || !flags.any_var(&own) {
            self.env.flags = flags;
            return None;
        }
        Some(match held_value(&mut flags) {
            Some(_) => LocalFlags::Value,
            None => LocalFlags::Operands,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::analysis::decompile::verify::function_ctx;
    use crate::analysis::{Analysis, Overlay};
    use crate::isa::x86::{Decoder, DecoderOptions};

    /// An instruction lifted on its own leaves flags that read the names its
    /// caller gave the flags before it.
    ///
    /// # Panics
    ///
    /// When the flags do not read the name.
    #[test]
    fn a_lift_that_writes_nothing_keeps_flags_over_its_callers_names() {
        let code = [
            0x11, 0xd1, // ASM: adc ecx, edx
            0xc3, // ASM: ret
        ];
        let p = Program::raw_x64(&code);
        let a = Analysis::compute(&p);
        let o = Overlay::default();
        let f = a.function(0x1000).expect("the entry is a function");
        let mut ctx = function_ctx(&p, &a, &o, f);
        let adc = Decoder::with_ip(64, &code, 0x1000, DecoderOptions::NONE).decode();
        let [left, right] = [u32::MAX, u32::MAX - 1].map(Key::Tmp);
        let mut env = Env::unknown();
        env.flags = Flags::Add(Expr::Var(left), Expr::Var(right), 32);
        exec_block(
            &mut ctx,
            &[adc],
            None,
            &mut env,
            Pass::Dataflow,
            None,
            BlockFacts {
                flags_out: true,
                ..BlockFacts::default()
            },
        );
        assert!(env.flags.any_var(&|k| k == left), "{:?}", env.flags);
    }
}
