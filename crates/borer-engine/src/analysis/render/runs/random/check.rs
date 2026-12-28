//! Runs a drawn function's text beside its binary and says how it differs.

use std::cell::LazyCell;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use super::super::blame::BLAME_STEPS;
use super::super::held::{with_half, with_shift};
use super::super::vectors::{Drawn, cut};
use super::super::{
    Arg, End, Kind, Shared, Signature, Verdict, args_shown, buffer_base, judge, lay_out,
    run_machine,
};
use super::generate::{ENTRY, Function, INPUTS, Target, draw_inputs};
use crate::analysis::decompile::interp::{Mode, Undefined};
use crate::analysis::decompile::replay::Grade;
use crate::analysis::decompile::signature::{passing, printed};
use crate::analysis::decompile::{decompile_named, text_check};
use crate::analysis::{Analysis, Overlay};
use crate::num::lo32;
use crate::program::Program;

/// What a check says against a function, in the order a label names them: the
/// lift's check, then the text's runs by their typed outcome.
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
    /// The text shifts by the width of a type or more, which C leaves
    /// undefined.
    Shift,
    /// The text shifts so, and nothing else of its run was checked.
    ShiftUnchecked,
    /// The text declares a result narrower than the binary's, and loses
    /// bits of it.
    Narrow,
    /// The result differs above its low 32 bits only.
    Upper,
    /// The result differs in its low 32 bits.
    Result,
    /// What was written differs.
    Memory,
    /// The text does not return where the binary does.
    Stop,
}

impl std::fmt::Display for Family {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::LiftUnchecked => "lift unchecked",
            Self::Lift => "lift disagrees",
            Self::Unchecked => "text unchecked",
            Self::Overlap => "overlapping slots read unset",
            Self::Unset => "other unset read",
            Self::Shift => "undefined shift",
            Self::ShiftUnchecked => "undefined shift and unchecked",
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
    /// The first input it differs on, and what differs there.
    differs: Option<String>,
    /// Inputs it agrees on.
    pub(super) agreed: usize,
    /// Why inputs went unchecked, with how many each.
    unchecked: BTreeMap<String, usize>,
    /// Every way it differs on some input, [`Family::Unchecked`] when none
    /// says anything.
    pub(super) families: BTreeSet<Family>,
}

impl Runs {
    /// Runs a text on every input.
    ///
    /// Where it reads an unset byte of a local, its run with the locals in
    /// one frame, as the binary's are, says what is wrong.
    ///
    /// # Arguments
    ///
    /// * `p` - The loaded image.
    /// * `a` - The analysis.
    /// * `shared` - Reads the text in a mode.
    /// * `text` - Its lines.
    /// * `inputs` - The inputs.
    fn over<'s>(
        p: &Program,
        a: &Analysis,
        shared: impl Fn(Mode) -> Shared<'s>,
        text: &str,
        inputs: &[Vec<Arg>],
    ) -> Self {
        let mut out = Self::default();
        let iso = shared(Mode::Iso);
        let framed = LazyCell::new(|| shared(Mode::Machine));
        for input in inputs {
            let input = &iso.drawn(input);
            let (verdict, mut families) = judged(p, a, &iso, input);
            if families.contains(&Family::Overlap) {
                let (verdict, mut behind) = judged(p, a, &framed, input);
                let shift = behind.take(&Family::Shift);
                if verdict != Verdict::Agrees && (shift.is_none() || !behind.is_empty()) {
                    families = behind;
                    if families.is_empty() {
                        families.insert(Family::Unset);
                    }
                }
                families.extend(shift);
            }
            out.families.append(&mut families);
            match verdict {
                Verdict::Agrees => out.agreed += 1,
                Verdict::Differs(line, why) => {
                    out.differs.get_or_insert_with(|| {
                        let line = line.checked_sub(1).and_then(|k| text.lines().nth(k));
                        let line = line.unwrap_or_default().trim();
                        format!("{}: {line}: {why}", args_shown(input))
                    });
                }
                Verdict::Unchecked(_, why) => *out.unchecked.entry(why).or_default() += 1,
            }
        }
        if out.agreed == 0 && out.families.is_empty() {
            out.families.insert(Family::Unchecked);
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
    lift: Option<Family>,
    /// Blocks the lift's check did not compare.
    pub(super) blocks: usize,
    /// What the text did on the inputs.
    pub(super) runs: Runs,
}

impl Seen {
    /// All that is wrong, by name, empty for a function the checks agree
    /// with.
    pub(super) fn label(&self) -> String {
        let families = self.lift.iter().chain(&self.runs.families);
        let names: Vec<String> = families.map(Family::to_string).collect();
        names.join(", ")
    }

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
        let _ = writeln!(out, "{}", self.label());
        if let Some(at) = self.lift_at {
            let _ = writeln!(out, "the lift disagrees with the binary at {at:#x}");
        }
        if let Some(why) = &self.runs.differs {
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
    let runs = match printed(&text, f.target.bits()) {
        Ok(sig) => {
            let drawn = Drawn {
                sig,
                inputs: draw_inputs(f, seed),
                pass: passing(&p, &a, &o, ENTRY),
            };
            let shared = |mode| drawn.shared(&p, &a, &o, ENTRY, &text, mode);
            let mut runs = Runs::over(&p, &a, shared, &text, &drawn.inputs);
            if narrows(&p, &a, &shared(Mode::Iso), &drawn.inputs, result) {
                runs.families.insert(Family::Narrow);
            }
            runs
        }
        Err(why) => Runs {
            unchecked: BTreeMap::from([(why, INPUTS)]),
            families: BTreeSet::from([Family::Unchecked]),
            ..Runs::default()
        },
    };
    let lift = text_check(&p, &a, &o, ENTRY);
    let lift = lift.as_ref().as_ref();
    let lift_at = lift.and_then(|c| c.disagree().first().copied());
    let grades = lift.into_iter().flat_map(|c| c.blocks()).map(|b| b.grade());
    let (unchecked, compared): (Vec<_>, Vec<_>) = grades.partition(|g| *g == Grade::Unchecked);
    Some(Seen {
        code,
        target: f.target,
        text,
        lift_at,
        lift: match lift_at {
            Some(_) => Some(Family::Lift),
            None => compared.is_empty().then_some(Family::LiftUnchecked),
        },
        blocks: unchecked.len(),
        runs,
    })
}

/// Runs the binary and a text on one input, and says every way the text
/// differs. A read of an unset byte of a local is taken for an overlap,
/// which [`Runs::over`] settles.
///
/// # Arguments
///
/// * `p` - The loaded image.
/// * `a` - The analysis.
/// * `shared` - The text.
/// * `input` - The input.
fn judged(
    p: &Program,
    a: &Analysis,
    shared: &Shared<'_>,
    input: &[Arg],
) -> (Verdict, BTreeSet<Family>) {
    let silent = |why: &str| (Verdict::Unchecked(None, why.to_owned()), BTreeSet::new());
    let layout = lay_out(buffer_base(p, input.len()), input);
    let ret = shared.sig.as_ref().ok().and_then(Signature::return_kind);
    let machine = run_machine(p, a, ENTRY, shared, ret, input, &layout, BLAME_STEPS, false);
    let run = match &shared.script {
        Ok(script) => script.run(&layout.values, &layout.pokes, BLAME_STEPS),
        Err(why) => return silent(why),
    };
    let (Some(machine), Some(run)) = (machine, run) else {
        return silent("nothing ran");
    };
    let judge = |ret| {
        with_half(
            judge(&machine, &run, &layout.at, ret),
            run.half.worst.as_ref(),
        )
    };
    let verdict = judge(ret);
    let differs = matches!(verdict, Verdict::Differs(..));
    let found = |family| -> BTreeSet<Family> { differs.then_some(family).into_iter().collect() };
    let mut families: BTreeSet<Family> = match &run.end {
        End::Returned(text) => {
            let pair = text.zip(machine.value).filter(|(t, m)| differs && t != m);
            let result = pair.map(|(text, value)| {
                if lo32(text) == lo32(value) {
                    Family::Upper
                } else {
                    Family::Result
                }
            });
            let memory = matches!(judge(None), Verdict::Differs(..)).then_some(Family::Memory);
            result.into_iter().chain(memory).collect()
        }
        End::Refused(Undefined::Local(_)) => found(Family::Overlap),
        End::Refused(Undefined::Register(_) | Undefined::Parameter(_) | Undefined::Variable(_)) => {
            found(Family::Unset)
        }
        End::Trap | End::Fault(_) | End::Budget | End::Callee(..) | End::Unchecked(_) => {
            found(Family::Stop)
        }
    };
    if run.undefined.is_some() {
        families.insert(match verdict {
            Verdict::Unchecked(..) => Family::ShiftUnchecked,
            Verdict::Agrees | Verdict::Differs(..) => Family::Shift,
        });
    }
    (with_shift(verdict, run.undefined), families)
}

/// Tells whether the width a text declares its result at loses bits the
/// binary set above it.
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
        let input = &shared.drawn(input);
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
