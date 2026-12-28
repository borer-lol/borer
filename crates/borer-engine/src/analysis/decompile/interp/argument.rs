//! The arguments of a call the text makes, and the half of one that C does not
//! hand over.
//!
//! C converts an argument to the type its parameter is declared with. One of a
//! variadic list travels as the `int` it is, and nothing says what the register
//! holds above its 32 bits. A run fills that half with [`UNSET_HALF`], so a
//! callee that reads it does something the binary does not. An import nothing
//! states may declare the parameter, so its argument is passed whole and noted.
//! A function of the image the text leaves undeclared gets zeros there, as the
//! `mov` of 32 bits into a register leaves them.

use std::collections::BTreeSet;

use super::*;
use crate::analysis::decompile::callees::Reads;
use crate::analysis::decompile::conversions::type_of;
use crate::analysis::decompile::kept::is_narrow;
use crate::analysis::decompile::unit;

/// What the upper half of an argument holds where C does not say: no zero, sign
/// or pointer looks like it.
const UNSET_HALF: u64 = 0xa5a5_a5a5_0000_0000;

/// What a run puts above the 32 bits C hands over of an argument.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Above {
    /// [`UNSET_HALF`], where nothing says what is there.
    Unset,
    /// Zeros, for a function of the image the text leaves undeclared.
    Zeros,
}

impl Above {
    /// Returns the bits.
    fn bits(self) -> u64 {
        match self {
            Self::Unset => UNSET_HALF,
            Self::Zeros => 0,
        }
    }
}

/// What a run says of the half of an argument C does not hand over, from least
/// to most.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum HalfUse {
    /// The callee ran on [`UNSET_HALF`]: what it did with it is in the result.
    Ran,
    /// The callee is or reached an import, and no run compares what an import
    /// is handed.
    Unseen,
    /// The format the call passes reads it.
    Read,
}

/// An argument of which C hands over 32 bits, to a callee no declaration
/// converts it for.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct HalfArgument {
    /// The callee's name.
    callee: String,
    /// The argument's position from zero.
    place: usize,
    /// The 1-based line that calls.
    pub(crate) line: usize,
    /// What the run says of the other half.
    pub(crate) used: HalfUse,
}

/// The arguments of a run C hands over half of.
#[derive(Debug, Default)]
pub(crate) struct Halves {
    /// The one the run says most of.
    pub(crate) worst: Option<HalfArgument>,
    /// The first whose width an agreement leaves open: one an import takes that
    /// nothing states, passed whole for its parameter may be declared, or a
    /// negative one of an undeclared function that reached an import.
    pub(crate) unstated: Option<HalfArgument>,
}

impl std::fmt::Display for HalfArgument {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let (callee, n) = (&self.callee, self.place + 1);
        write!(
            f,
            "argument {n} of {callee} is handed over in 32 bits at line {}",
            self.line
        )?;
        match self.used {
            HalfUse::Ran => f.write_str(", and what is above them nothing sets"),
            HalfUse::Unseen => f.write_str(", and nothing says whether it reads 64"),
            HalfUse::Read => f.write_str(", and the format reads 64"),
        }
    }
}

impl Script<'_> {
    /// Reads the callees no declaration converts an argument for, of those the
    /// text hands a narrow one.
    ///
    /// A text that hands over none looks up no callee, and neither does 32-bit
    /// code, whose words are the 32 bits.
    ///
    /// # Arguments
    ///
    /// * `overlay` - The names the text was written under.
    /// * `entry` - The function's entry.
    /// * `text` - The text the script was read from.
    pub(super) fn opened(mut self, overlay: &Overlay, entry: u64, text: &str) -> Self {
        if self.word != 64 {
            return self;
        }
        let narrow = |e: &Ast| self.type_of(e).is_some_and(is_narrow);
        let mut handed: BTreeSet<&str> = BTreeSet::new();
        for e in self.ops.iter().filter_map(|op| op.step.expression()) {
            visit(e, &mut |e| {
                if let Ast::Call(callee, args) = e
                    && let Ast::Name(name) = &**callee
                    && args.iter().any(narrow)
                {
                    handed.insert(name);
                }
            });
        }
        if !handed.is_empty() {
            let scope = (self.program, self.analysis, overlay, entry);
            let open = unit::unconverted(text, scope, &|name| handed.contains(name));
            self.open = Some(open);
        }
        self
    }

    /// Clears the copies of the sign above the 32 bits of an input, where the
    /// text hands the bare parameter to a function it leaves undeclared.
    ///
    /// A signed input is given widened to 64 bits, and no instruction did that. A
    /// callee the binary hands the register on to would see bits C hands to none.
    ///
    /// # Arguments
    ///
    /// * `args` - The argument values, in order.
    pub(crate) fn clear_copied_signs(&self, args: &mut [u64]) {
        let Some(open) = &self.open else {
            return;
        };
        let mut clear = |name: &str| {
            let mut params = self.sig.params.iter();
            let at = params.position(|(param, ty)| param == name && is_narrow(*ty));
            if let Some(value) = at.and_then(|at| args.get_mut(at))
                && sext(*value, 32) == *value
            {
                *value &= mask(32);
            }
        };
        for e in self.ops.iter().filter_map(|op| op.step.expression()) {
            visit(e, &mut |e| {
                if let Ast::Call(callee, handed) = e
                    && let Ast::Name(name) = &**callee
                    && let Some(call) = open.call(name, |at| handed.get(at))
                {
                    for (place, argument) in handed.iter().enumerate() {
                        if let Ast::Name(name) = argument
                            && call.of(place) == Reads::Undeclared
                        {
                            clear(name);
                        }
                    }
                }
            });
        }
    }

    /// The type C gives an expression, read off the text without running
    /// it: what a conditional's arms convert to before one is picked.
    ///
    /// # Arguments
    ///
    /// * `e` - The expression.
    ///
    /// # Returns
    ///
    /// The type, or `None` when the text does not say (a field no layout
    /// line sizes, a dereference of no pointer).
    pub(super) fn type_of(&self, e: &Ast) -> Option<CTy> {
        type_of(e, self.word, &|name, field| match field {
            None => Some(match self.vars.get(name) {
                Some(v) => v.ty,
                None => global_name(name).map_or(CTy::int(self.word, false), |(_, ty)| ty),
            }),
            Some(field) => {
                let off = field.strip_prefix("field_0x")?;
                let off = u64::from_str_radix(off, 16).ok()?;
                self.layouts.get(name)?.get(&off).copied()
            }
        })
    }
}

impl Running<'_, '_> {
    /// Evaluates a call's arguments to the words its callee takes
    /// ([`Running::passed`]), the half of one C does not hand over filled with
    /// [`UNSET_HALF`].
    ///
    /// A zero a format reads as a pointer is left whole: the text spells it
    /// `nullptr`, which reads as the same literal as `0`. So is an argument of an
    /// import nothing states, which is noted alone. One of an undeclared function
    /// of the image has zeros above what C hands over.
    ///
    /// # Arguments
    ///
    /// * `args` - The argument expressions.
    /// * `target` - The callee's entry.
    /// * `name` - The callee's name.
    ///
    /// # Errors
    ///
    /// When one does not evaluate, or a float cannot be passed.
    pub(super) fn arg_values(
        &mut self,
        args: &[Ast],
        target: u64,
        name: &str,
    ) -> Eval<(Vec<u64>, u8)> {
        let mut vals = args
            .iter()
            .map(|a| self.value(a))
            .collect::<Eval<Vec<Val>>>()?;
        self.half_at = None;
        let open = self.s.open.as_ref();
        if let Some(call) = open.and_then(|open| open.call(name, |at| args.get(at))) {
            for (place, (arg, val)) in args.iter().zip(&mut vals).enumerate() {
                let reads = call.of(place);
                let ty = self.s.type_of(arg).filter(|ty| is_narrow(*ty));
                let null = reads == Reads::Pointer && matches!(arg, Ast::Int(0, _));
                let Some(ty) = ty.filter(|_| !null) else {
                    continue;
                };
                let above = match reads {
                    Reads::Taken => continue,
                    Reads::Unstated => {
                        self.leave_open(name, place);
                        continue;
                    }
                    Reads::Undeclared => Above::Zeros,
                    Reads::Whole | Reads::Pointer => {
                        self.note(name, place, HalfUse::Read);
                        Above::Unset
                    }
                    Reads::Unknown => Above::Unset,
                };
                let ty = ty.promote(64);
                let low = self.convert(*val, ty)?.bits;
                if above == Above::Unset || ty.signed() && sext(low, 32) != low {
                    self.half_at = self.half_at.or(Some((place, above)));
                }
                *val = self.int(low | above.bits(), CTy::int(64, false));
            }
        }
        self.passed(target, vals)
    }

    /// Notes the argument C hands over half of, if the call that just ran had
    /// one.
    ///
    /// Zeros above a negative one are no copies of its sign. The comparison sees
    /// what the callee's own code did with them, and not what an import did.
    ///
    /// # Arguments
    ///
    /// * `callee` - The callee's name.
    /// * `imported` - Whether it is or reached an import.
    pub(super) fn note_half(&mut self, callee: &str, imported: bool) {
        let Some((place, above)) = self.half_at.take() else {
            return;
        };
        match (above, imported) {
            (Above::Unset, true) => self.note(callee, place, HalfUse::Unseen),
            (Above::Unset, false) => self.note(callee, place, HalfUse::Ran),
            (Above::Zeros, true) => self.leave_open(callee, place),
            (Above::Zeros, false) => {}
        }
    }

    /// Notes an argument whose width an agreement leaves open, unless the run has
    /// noted one ([`Halves::unstated`]).
    ///
    /// # Arguments
    ///
    /// * `callee` - The callee's name.
    /// * `place` - The argument's position from zero.
    fn leave_open(&mut self, callee: &str, place: usize) {
        self.half.unstated.get_or_insert_with(|| HalfArgument {
            callee: callee.to_owned(),
            place,
            line: self.line,
            used: HalfUse::Unseen,
        });
    }

    /// Keeps an argument C hands over half of, unless the run says as much of
    /// an earlier one.
    ///
    /// # Arguments
    ///
    /// * `callee` - The callee's name.
    /// * `place` - The argument's position from zero.
    /// * `used` - What the run says of the other half.
    fn note(&mut self, callee: &str, place: usize, used: HalfUse) {
        let worst = self.half.worst.as_ref();
        if worst.is_none_or(|half| half.used < used) {
            self.half.worst = Some(HalfArgument {
                callee: callee.to_owned(),
                place,
                line: self.line,
                used,
            });
        }
    }
}
