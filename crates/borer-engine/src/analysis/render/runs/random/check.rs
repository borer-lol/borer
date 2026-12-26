//! Runs a drawn function's text beside its binary and says how it differs.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use super::super::blame::BLAME_STEPS;
use super::super::vectors::{Drawn, cut};
use super::super::{
    Arg, End, Kind, Shared, Signature, Verdict, args_shown, buffer_base, lay_out, run_machine,
    run_one,
};
use super::generate::{ENTRY, Function, INPUTS, Target, draw_inputs};
use crate::analysis::decompile::interp::{Mode, Unset};
use crate::analysis::decompile::replay::Grade;
use crate::analysis::decompile::signature::{passing, printed};
use crate::analysis::decompile::{decompile_named, text_check};
use crate::analysis::{Analysis, Overlay};
use crate::num::lo32;
use crate::program::Program;

/// What a check says against a function, the worse the later: the lift's
/// check, then the text's runs by their typed outcome.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Family {
    /// The lift's check compared nothing.
    LiftUnchecked,
    /// The emulator contradicts a lifted statement.
    Lift,
    /// The text ran beside the binary on no input.
    Unchecked,
    /// The text reads a byte of a local it wrote through another local: it
    /// agrees where the two share the frame, and ISO C says they do not.
    Overlap,
    /// The text reads something else no line sets.
    Unset,
    /// The text declares a result narrower than the binary's, and loses
    /// bits of it.
    Narrow,
    /// The result differs above its low 32 bits only.
    Upper,
    /// The result differs in its low 32 bits.
    Result,
    /// The results agree and what was written does not.
    Memory,
    /// The text does not return where the binary does.
    Stop,
}

impl Family {
    /// Every family.
    pub(super) const ALL: [Self; 10] = [
        Self::LiftUnchecked,
        Self::Lift,
        Self::Unchecked,
        Self::Overlap,
        Self::Unset,
        Self::Narrow,
        Self::Upper,
        Self::Result,
        Self::Memory,
        Self::Stop,
    ];

    /// The check that says it.
    pub(super) fn side(self) -> Side {
        match self {
            Self::LiftUnchecked | Self::Lift => Side::Lift,
            Self::Unchecked
            | Self::Overlap
            | Self::Unset
            | Self::Narrow
            | Self::Upper
            | Self::Result
            | Self::Memory
            | Self::Stop => Side::Text,
        }
    }

    /// Tells whether the check compared nothing.
    pub(super) fn is_blind(self) -> bool {
        matches!(self, Self::LiftUnchecked | Self::Unchecked)
    }
}

/// One of a function's two checks.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Side {
    /// The lifted statements, held to the emulator.
    Lift,
    /// The text, run beside the binary.
    Text,
}

impl std::fmt::Display for Family {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::LiftUnchecked => "lift unchecked",
            Self::Lift => "lift disagrees",
            Self::Unchecked => "text unchecked",
            Self::Overlap => "overlapping slots read unset",
            Self::Unset => "other unset read",
            Self::Narrow => "return type too narrow",
            Self::Upper => "wrong upper half",
            Self::Result => "wrong result",
            Self::Memory => "wrong memory",
            Self::Stop => "text does not return",
        })
    }
}

/// What a text did on the inputs, read as ISO C.
#[derive(Default)]
pub(super) struct Runs {
    /// The first input it differs on, by index, and what differs there.
    differs: Option<(usize, String)>,
    /// Inputs it agrees on.
    pub(super) agreed: usize,
    /// Why inputs went unchecked, with how many each.
    unchecked: BTreeMap<String, usize>,
}

impl Runs {
    /// Runs a text on every input, past the first it differs on too, so how
    /// many go unchecked does not hang on the differences.
    ///
    /// # Arguments
    ///
    /// * `p` - The loaded image.
    /// * `a` - The analysis.
    /// * `shared` - The text.
    /// * `text` - Its lines.
    /// * `inputs` - The inputs.
    fn over(
        p: &Program,
        a: &Analysis,
        shared: &Shared<'_>,
        text: &str,
        inputs: &[Vec<Arg>],
    ) -> Self {
        let mut out = Self::default();
        for (n, input) in inputs.iter().enumerate() {
            match run_one(p, a, shared, ENTRY, input, BLAME_STEPS).verdict {
                Verdict::Agrees => out.agreed += 1,
                Verdict::Differs(line, why) => {
                    out.differs.get_or_insert_with(|| {
                        let line = line.checked_sub(1).and_then(|k| text.lines().nth(k));
                        let line = line.unwrap_or_default().trim();
                        (n, format!("{}: {line}: {why}", args_shown(input)))
                    });
                }
                Verdict::Unchecked(_, why) => *out.unchecked.entry(why).or_default() += 1,
            }
        }
        out
    }
}

/// A function's text and what its check found.
pub(super) struct Seen {
    /// The function's bytes.
    pub(super) code: Vec<u8>,
    /// What they run on.
    target: Target,
    /// The text.
    text: String,
    /// The first instruction whose lift the emulator contradicts.
    lift_at: Option<u64>,
    /// What the lift's check says against it, if anything.
    pub(super) lift: Option<Family>,
    /// What the text did on the inputs.
    pub(super) runs: Runs,
    /// What the runs say against the text, whatever the lift's check says;
    /// `None` when an input agrees and none differs.
    pub(super) family: Option<Family>,
}

impl Seen {
    /// All a test of the function needs: its bytes, its disassembly, its
    /// text, and what the check says of it.
    pub(super) fn report(&self) -> String {
        let bits = u32::from(self.target.bits());
        let mut out = format!("{} bytes:", self.target);
        for b in &self.code {
            let _ = write!(out, " {b:02x}");
        }
        out.push('\n');
        for line in crate::disasm::disassemble(&self.code, ENTRY, bits, self.code.len()) {
            let _ = writeln!(out, "  {:#x} {}", line.va, line.text);
        }
        out.push_str(&self.text);
        for family in self.lift.into_iter().chain(self.family) {
            let _ = writeln!(out, "{family}");
        }
        if let Some(at) = self.lift_at {
            let _ = writeln!(out, "the lift disagrees with the binary at {at:#x}");
        }
        if let Some((_, why)) = &self.runs.differs {
            let _ = writeln!(out, "differs on {why}");
        }
        for why in self.causes().keys() {
            let _ = writeln!(out, "unchecked: {why}");
        }
        out
    }

    /// Why inputs went unchecked, with how many each: the check's reason,
    /// and for an instruction the text leaves as asm, which.
    pub(super) fn causes(&self) -> BTreeMap<String, usize> {
        let asm = self.text.split_once("/* asm: ").and_then(|(_, rest)| {
            let name = rest.split_whitespace().next()?;
            Some(format!(" (the first is {name})"))
        });
        let mut out = BTreeMap::new();
        for (why, n) in &self.runs.unchecked {
            let which = asm.as_deref().filter(|_| why.contains("left as asm"));
            out.insert(format!("{why}{}", which.unwrap_or_default()), *n);
        }
        out
    }
}

/// Decompiles a function and checks its text.
///
/// # Arguments
///
/// * `f` - The function.
/// * `seed` - Its inputs' seed.
/// * `edit` - Makes the text that is run from the one decompiled.
///
/// # Returns
///
/// What the check found; `None` as [`Function::emit`].
pub(super) fn check(f: &Function, seed: u64, edit: impl Fn(String) -> String) -> Option<Seen> {
    let (code, result) = f.assemble()?;
    let p = Program::raw_page(f.target.arch(), &code);
    let (a, o) = (Analysis::compute(&p), Overlay::default());
    let text = edit(decompile_named(&p, &a, &o, ENTRY).unwrap_or_default());
    let (runs, family) = match printed(&text, f.target.bits()) {
        Ok(sig) => {
            let drawn = Drawn {
                sig,
                inputs: draw_inputs(f, seed),
                pass: passing(&p, &a, &o, ENTRY),
            };
            let shared = |mode| drawn.shared(&p, &a, &o, ENTRY, &text, mode);
            let iso = shared(Mode::Iso);
            let runs = Runs::over(&p, &a, &iso, &text, &drawn.inputs);
            let differs = runs.differs.as_ref();
            let family = match differs.and_then(|(n, _)| drawn.inputs.get(*n)) {
                Some(input) => match family_of(&p, &a, &iso, input) {
                    Family::Overlap => {
                        let framed = shared(Mode::Machine);
                        Some(behind(&p, &a, &framed, &drawn.inputs, input))
                    }
                    family => Some(family),
                },
                None if runs.agreed == 0 => Some(Family::Unchecked),
                None => narrows(&p, &a, &iso, &drawn.inputs, result).then_some(Family::Narrow),
            };
            (runs, family)
        }
        Err(why) => {
            let unchecked = BTreeMap::from([(why, INPUTS)]);
            let runs = Runs {
                unchecked,
                ..Runs::default()
            };
            (runs, Some(Family::Unchecked))
        }
    };
    let lift = text_check(&p, &a, &o, ENTRY);
    let lift = lift.as_ref().as_ref();
    let lift_at = lift.and_then(|c| c.disagree().first().copied());
    let compared = lift.is_some_and(|c| c.blocks().iter().any(|b| b.grade() != Grade::Unchecked));
    Some(Seen {
        code,
        target: f.target,
        text,
        lift_at,
        lift: match lift_at {
            Some(_) => Some(Family::Lift),
            None => (!compared).then_some(Family::LiftUnchecked),
        },
        runs,
        family,
    })
}

/// Says how a text that reads an unset byte of a local differs once its
/// locals share the frame, as the binary's do: a wrong result the refused
/// read hid counts before the read.
///
/// # Arguments
///
/// * `p` - The loaded image.
/// * `a` - The analysis.
/// * `framed` - The text, its locals in one frame.
/// * `inputs` - Every input.
/// * `refused` - The input whose run was refused.
fn behind(
    p: &Program,
    a: &Analysis,
    framed: &Shared<'_>,
    inputs: &[Vec<Arg>],
    refused: &[Arg],
) -> Family {
    let verdict = |input: &[Arg]| run_one(p, a, framed, ENTRY, input, BLAME_STEPS).verdict;
    let wrong = inputs
        .iter()
        .find(|input| matches!(verdict(input), Verdict::Differs(..)));
    match wrong {
        Some(input) => family_of(p, a, framed, input),
        None if verdict(refused) == Verdict::Agrees => Family::Overlap,
        None => Family::Unset,
    }
}

/// Says how a text differs on an input it is known to differ on, from the
/// two runs themselves. A read of an unset byte of a local is taken for an
/// overlap, which [`behind`] settles.
///
/// # Arguments
///
/// * `p` - The loaded image.
/// * `a` - The analysis.
/// * `shared` - The text.
/// * `input` - The input.
fn family_of(p: &Program, a: &Analysis, shared: &Shared<'_>, input: &[Arg]) -> Family {
    let layout = lay_out(buffer_base(p, input.len()), input);
    let ret = shared.sig.as_ref().ok().and_then(Signature::return_kind);
    let machine = run_machine(p, a, ENTRY, shared, ret, input, &layout, BLAME_STEPS, false);
    let run = shared.script.as_ref().ok();
    let run = run.and_then(|s| s.run(&layout.values, &layout.pokes, BLAME_STEPS));
    let (Some(machine), Some(run)) = (machine, run) else {
        return Family::Stop;
    };
    match run.end {
        End::Refused(Unset::Local(_)) => Family::Overlap,
        End::Refused(Unset::Register(_) | Unset::Parameter(_) | Unset::Variable(_)) => {
            Family::Unset
        }
        End::Returned(text) => match (text, machine.value) {
            (Some(text), Some(value)) if text != value && lo32(text) == lo32(value) => {
                Family::Upper
            }
            (Some(text), Some(value)) if text != value => Family::Result,
            _ => Family::Memory,
        },
        End::Trap | End::Fault(_) | End::Budget | End::Callee(..) | End::Unchecked(_) => {
            Family::Stop
        }
    }
}

/// Tells whether a text that agrees at the width it declares its result
/// loses bits the binary set above that width.
///
/// The declared result, extended as its type says, is held to all the bits
/// the last write of `rax` computed. A text that declares none loses all of
/// `rax`, which every drawn function writes.
///
/// # Arguments
///
/// * `p` - The loaded image.
/// * `a` - The analysis.
/// * `shared` - The text's signature and the convention.
/// * `inputs` - The inputs.
/// * `result` - How many bits that write computed.
fn narrows(
    p: &Program,
    a: &Analysis,
    shared: &Shared<'_>,
    inputs: &[Vec<Arg>],
    result: u8,
) -> bool {
    let ret = shared.sig.as_ref().ok().and_then(Signature::return_kind);
    if ret.is_some_and(|(_, bits)| bits >= result) {
        return false;
    }
    inputs.iter().any(|input| {
        let layout = lay_out(buffer_base(p, input.len()), input);
        let run = run_machine(
            p,
            a,
            ENTRY,
            shared,
            None,
            input,
            &layout,
            BLAME_STEPS,
            false,
        );
        run.and_then(|m| m.value).is_some_and(|rax| {
            ret.map_or(rax != 0, |(kind, bits)| {
                let stated = cut(rax, bits, matches!(kind, Kind::Int(_, true)));
                cut(stated, result, false) != cut(rax, result, false)
            })
        })
    })
}
