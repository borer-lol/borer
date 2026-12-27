//! The outcomes of many retyped lines: those of random functions held to a
//! recorded table, and those of real files printed.
//!
//! ```text
//! BORER_RETYPE="a.exe;b.dll" cargo test --release -p borer-engine --lib the_table_of_retyped_lines_prints -- --ignored --nocapture
//! ```

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::ops::RangeInclusive;

use super::super::finish::{polish, polish_at};
use super::super::origin::Traced;
use super::super::{Kept, Passes, decompile_with};
use super::check::{Bench, Verdict};
use super::{Retyped, recorded};
use crate::analysis::render::runs::random::{images, printed_by, unlike};
use crate::analysis::{Analysis, Overlay, striped};
use crate::program::Program;

/// The seeds of the fixed run, each a function for x64 and one for x86.
const SEEDS: RangeInclusive<u64> = 1..=2_000;

/// The recorded outcomes of the fixed run.
const RECORDED: &str = include_str!("../retyped.tsv");

/// Examples printed of each outcome of a pass, one of a function.
const EXAMPLES_MAX: usize = 20;

/// The outcome of a line that computes what it did.
const AGREES: &str = "agrees";

/// The outcome of a line that needs bits a name may have lost.
const MAY_READ_CUT: &str = "may read cut bits";

/// Functions with a rewrite no random one reaches, each its declarations, an
/// empty line and its body.
///
/// One for each: a mask on a complement, on a load through a slot, on a
/// signed load and on a converted `double`, and a cast on what a virtual call
/// returns.
const TEXTS: [&str; 5] = [
    "uint64_t var1;\n\nvar1 = *(uint8_t*)a1;\nif ((~var1 & 0xff) != 0) {\n    return 1;\n}\nreturn 0;",
    "uint64_t var1;\nuint16_t local_10;\n\nlocal_10 = *(uint16_t*)a1;\nvar1 = *(uint32_t*)&local_10 & 0xffff;\nreturn var1 + a1;",
    "uint64_t var1;\nuint32_t var2;\n\nvar2 = *(uint32_t*)a1;\nvar1 = *(int16_t*)(var2 + 4) & 0xffffffff;\nreturn var1 + a1;",
    "uint64_t var1;\nuint32_t local_10;\n\nlocal_10 = *(uint32_t*)a1;\nvar1 = (int32_t)*(double*)&local_10 & 0xffffffff;\nreturn var1 + a1;",
    "uint32_t var1;\n\nvar1 = *(uint32_t*)a1;\nif ((int32_t)var1->vtable[0]() >= 0) {\n    return 1;\n}\nreturn 0;",
];

/// A line judged: the function it is in (a target and a seed, or an address),
/// its pass, what the check found, and the line as a report shows it.
pub(super) type Judged = (String, &'static str, &'static str, String);

/// Judges some lines of one function, again while they show another name a
/// value was cut to fit, since a line may read one before that is known.
///
/// # Arguments
///
/// * `bench` - What the lines run on.
/// * `place` - Names the function.
/// * `lines` - The lines.
pub(super) fn judge(bench: &Bench, place: &str, lines: &[Retyped]) -> Vec<Judged> {
    let mut lossy = BTreeSet::new();
    let verdicts = loop {
        let known = lossy.len();
        let found = lines.iter().map(|line| bench.check(line, &mut lossy));
        let found: Vec<Verdict> = found.collect();
        if lossy.len() == known {
            break found;
        }
    };
    let judged = lines.iter().zip(verdicts).map(|(line, verdict)| {
        let new = line.new.as_deref().map_or("", str::trim);
        let old = line.old.trim();
        let mut example = format!("{old}\n   => {new}");
        if let Verdict::Differs(values) = &verdict {
            let _ = write!(example, "\n      {values}");
        }
        let outcome = match verdict {
            Verdict::Agrees => AGREES,
            Verdict::Above => "reads above its type",
            Verdict::Unknown => "not comparable",
            Verdict::Regrown => "body of another length",
            Verdict::CutValue => "cut value",
            Verdict::Cut => "differs, cut address",
            Verdict::Escapes => "differs, size behind an address",
            Verdict::CutRead => MAY_READ_CUT,
            Verdict::Differs(_) if line.new.as_ref() == Some(&line.old) => "differs, same text",
            Verdict::Differs(_) => "differs, other text",
        };
        (place.to_owned(), line.pass.name(), outcome, example)
    });
    judged.collect()
}

/// Spells the table of some lines, which lists those that differ or may and
/// counts the others, and examples of each outcome but agreement.
///
/// # Arguments
///
/// * `judged` - The lines, those of a function side by side.
fn report(judged: &[Judged]) -> (String, String) {
    let mut table = RECORDED.lines().next().unwrap_or_default().to_owned() + "\n";
    let (mut listed, mut examples) = (String::new(), String::new());
    let mut groups: BTreeMap<_, Vec<(&str, &str)>> = BTreeMap::new();
    let apart = |outcome: &str| outcome.starts_with("differs") || outcome == MAY_READ_CUT;
    for (place, pass, outcome, example) in judged {
        let group = groups.entry((pass, outcome)).or_default();
        group.push((place, example));
        if apart(outcome) {
            let _ = writeln!(listed, "{place}\t{pass}\t{outcome}");
        }
    }
    for ((pass, outcome), mut lines) in groups {
        let count = format!("{pass}\t{outcome}\t{}\n", lines.len());
        if !apart(outcome) {
            table += &count;
        }
        if *outcome != AGREES {
            examples += &count;
            lines.dedup_by_key(|(place, _)| *place);
            for (place, example) in lines.into_iter().take(EXAMPLES_MAX) {
                let _ = writeln!(examples, "  {place}: {example}");
            }
        }
    }
    (table + listed.as_str(), examples)
}

/// Judges the lines the typing passes retype in each function of an image.
///
/// A function is polished once before the recording, so the texts of its
/// callees are kept, all of them, and not recorded with it.
///
/// # Arguments
///
/// * `bench` - What the lines run on.
/// * `name` - Names a function by its entry.
/// * `program` - The image.
fn judged_in(bench: &Bench, name: impl Fn(u64) -> String + Sync, program: &Program) -> Vec<Judged> {
    let (analysis, overlay) = (&Analysis::compute(program), &Overlay::default());
    analysis.derived.set_budget(usize::MAX);
    let entries: Vec<u64> = analysis.functions.iter().map(|f| f.entry).collect();
    let judged = striped(&entries, |&entry| {
        let raw = decompile_with(program, analysis, overlay, entry, true, &[], Kept::NOTHING);
        let Some(raw) = raw else {
            return Vec::new();
        };
        let polish = || {
            let text = Traced::new(raw.text.clone(), None);
            let (skip, shown) = (Passes::NONE, &raw.shown);
            drop(polish_at(
                text, skip, program, analysis, overlay, entry, shown,
            ));
        };
        polish();
        let lines = recorded(program, polish);
        judge(bench, &name(entry), &lines)
    });
    judged.into_iter().flatten().collect()
}

/// Judges the lines the typing passes retype in [`TEXTS`] and in the
/// functions of [`SEEDS`].
fn fixed_run() -> Vec<Judged> {
    let bench = Bench::new();
    let mut judged = Vec::new();
    for (k, text) in TEXTS.iter().enumerate() {
        let text = format!("// signature: uint64_t f(uint64_t a1)\n{text}\n");
        let lines = recorded(&bench.0, || drop(polish(&text, 64, &bench.1.packs)));
        judged.extend(judge(&bench, &format!("text\t{k}"), &lines));
    }
    let seeds: Vec<u64> = SEEDS.collect();
    let drawn = striped(&seeds, |&seed| {
        images(seed)
            .map(|(target, program)| judged_in(&bench, |_| format!("{target}\t{seed}"), &program))
    });
    judged.extend(drawn.into_iter().flatten().flatten());
    judged
}

/// The lines the typing passes retype in random functions and in [`TEXTS`]
/// have the outcomes `retyped.tsv` counts and lists.
///
/// # Panics
///
/// When a row is another, with the run that prints the new table and
/// examples of the lines behind the rows.
#[test]
fn retyped_lines_differ_only_as_recorded() {
    let (table, examples) = report(&fixed_run());
    if let Some(told) = unlike(RECORDED, &table) {
        let run = printed_by("", "the_table_of_retyped_lines_prints", "retyped.tsv");
        panic!("{told}{run}{examples}");
    }
}

/// Prints the examples and the table of the fixed run, or of every function
/// of the `BORER_RETYPE` files when that is set.
///
/// # Panics
///
/// When a file does not load.
#[test]
#[ignore = "prints the table to record, or that of the BORER_RETYPE files"]
fn the_table_of_retyped_lines_prints() {
    let Ok(paths) = std::env::var("BORER_RETYPE") else {
        let (table, examples) = report(&fixed_run());
        println!("{examples}\n{table}");
        return;
    };
    let bench = Bench::new();
    for path in paths.split(';').filter(|p| !p.is_empty()) {
        let program = Program::load_with(std::path::Path::new(path), false).expect("load");
        let judged = judged_in(&bench, |entry| format!("{entry:#x}"), &program);
        let (table, examples) = report(&judged);
        println!("# {path}\n{examples}\n{table}");
    }
}
