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

/// How a condition reads an operand of the flags.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Compared {
    /// As an integer of this many bits.
    Integer(u8),
    /// As a float of this many bits.
    Float(u8),
    /// As a truth or a word.
    Word,
}

impl Compared {
    /// Returns the type a copy of the operand is declared with: the float
    /// compared, else a word, or the integer compared where a word cannot hold
    /// it.
    ///
    /// # Arguments
    ///
    /// * `word` - The type of a word.
    pub(super) fn ty(self, word: Ty) -> Ty {
        match self {
            Compared::Float(bits) => Ty::from_size(usize::from(bits / 8), true),
            Compared::Integer(bits) if bits > word.bits() => Ty::from_bits(bits),
            Compared::Integer(_) | Compared::Word => word,
        }
    }

    /// Returns the low bits an integer compare looks at, `None` for any other
    /// condition.
    pub(super) fn bits(self) -> Option<u8> {
        match self {
            Compared::Integer(bits) => Some(bits),
            Compared::Float(_) | Compared::Word => None,
        }
    }
}

/// Rewrites every operand of the flags.
///
/// The two sides of a compare are rewritten once where they are the same:
/// `test r, r` compares a value with itself, and copied once the condition
/// reads `t == 0` rather than `(t1 & t2) == 0`.
///
/// # Arguments
///
/// * `flags` - The flags.
/// * `rewrite` - Returns what takes the place of an operand, from how the
///   condition reads it.
pub(super) fn map_operands(flags: Flags, rewrite: &mut dyn FnMut(Expr, Compared) -> Expr) -> Flags {
    let mut pair = |l: Expr, r: Expr, by: Compared| {
        let same = l == r;
        let l = rewrite(l, by);
        let r = if same { l.clone() } else { rewrite(r, by) };
        (l, r)
    };
    match flags {
        Flags::Cmp(l, r, b) => {
            let (l, r) = pair(l, r, Compared::Integer(b));
            Flags::Cmp(l, r, b)
        }
        Flags::Float(l, r, b) => {
            let (l, r) = pair(l, r, Compared::Float(b));
            Flags::Float(l, r, b)
        }
        Flags::FCmp(p, l, r, b) => {
            let (l, r) = pair(l, r, Compared::Float(b));
            Flags::FCmp(p, l, r, b)
        }
        Flags::Test(l, r, b) => {
            let (l, r) = pair(l, r, Compared::Integer(b));
            Flags::Test(l, r, b)
        }
        Flags::Result(e, b) => Flags::Result(rewrite(e, Compared::Integer(b)), b),
        Flags::Shift(e, b, c) => {
            Flags::Shift(rewrite(e, Compared::Word), b, rewrite(c, Compared::Word))
        }
        Flags::Add(l, r, b) => {
            let by = Compared::Integer(b);
            Flags::Add(rewrite(l, by), rewrite(r, by), b)
        }
        Flags::Carry(e) => Flags::Carry(rewrite(e, Compared::Word)),
        Flags::Truth(e, cc) => Flags::Truth(rewrite(e, Compared::Word), cc),
        Flags::Unknown => Flags::Unknown,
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
