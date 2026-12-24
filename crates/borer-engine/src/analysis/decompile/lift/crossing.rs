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

    /// Hands the flags, and the compare `ah` holds ([`Exec::leave_ah`]), on
    /// to the block's successors, unless they read a temporary of the block:
    /// in another block its name is another value's or no value's.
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
        self.leave_ah();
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
