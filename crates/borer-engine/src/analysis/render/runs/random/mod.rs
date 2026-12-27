//! Random functions, assembled from a seed and held to their own text.
//!
//! Each seed draws one function for x64 and one for 32-bit x86, whose
//! decompiled text is graded as `certify` grades one: the lift's check, and
//! the text run as ISO C beside the binary, each on its own. The inputs are
//! the test's own, whole registers with junk above every narrow value, so a
//! parameter the text types too narrow shows. The functions that differ or go
//! unchecked are exactly those `random.tsv` lists by target and seed, and a
//! new one is printed shrunk. The test never writes the list: when it fails
//! it says which run prints the new one.

mod check;
mod generate;
mod report;

use std::collections::{BTreeMap, BTreeSet};
use std::ops::RangeInclusive;

use check::{Family, Seen, check};
use generate::{Function, INPUTS, Operand, Piece, SHAPES, Target, Turns, build, draw, runs};
use report::{Case, causes, list, shown, shrink, sweep, work};

use crate::analysis::striped;
use crate::isa::x86::{Code, Instruction, Register};
use crate::program::Program;

/// The seeds of the fixed run, each a function for both targets.
const SEEDS: RangeInclusive<u64> = 1..=10_000;

/// The recorded list.
const RECORDED: &str = include_str!("random.tsv");

/// The variable that names the first seed of a run over other seeds.
const FIRST: &str = "BORER_RANDOM_SEED";

/// The variable that says how many seeds such a run has.
const COUNT: &str = "BORER_RANDOM_COUNT";

/// Holds what a run found to its recorded list, line for line.
///
/// # Arguments
///
/// * `recorded` - The list.
/// * `found` - The list the run makes.
///
/// # Returns
///
/// `None` when they are equal, else the lines to remove from the list and to
/// add to it, one it has twice among the first.
pub(in crate::analysis) fn unlike(recorded: &str, found: &str) -> Option<String> {
    if recorded == found {
        return None;
    }
    let only = |of: &str, other: &str| -> String {
        let mut left: BTreeMap<&str, usize> = BTreeMap::new();
        for line in other.lines() {
            *left.entry(line).or_default() += 1;
        }
        let missing = of.lines().filter(|line| match left.get_mut(line) {
            Some(n) if *n > 0 => {
                *n -= 1;
                false
            }
            _ => true,
        });
        missing.map(|line| format!("{line}\n")).collect()
    };
    let (remove, add) = (only(recorded, found), only(found, recorded));
    Some(format!(
        "remove from the list:\n{remove}add to the list, each with a reason:\n{add}"
    ))
}

/// Says which run prints a new list.
///
/// # Arguments
///
/// * `variables` - What the run's environment sets, a space after each.
/// * `test` - The ignored test that prints it.
/// * `list` - The list's file name.
pub(in crate::analysis) fn printed_by(variables: &str, test: &str, list: &str) -> String {
    format!(
        "{variables}cargo test --release -p borer-engine --lib {test} -- --ignored --nocapture\nprints the new {list} last, from its `#` line to the first empty one\n"
    )
}

/// The images of the functions a seed draws, one for each target, by name.
///
/// # Arguments
///
/// * `seed` - The seed, not zero.
///
/// # Panics
///
/// When a drawn function reads something nothing set.
pub(in crate::analysis) fn images(seed: u64) -> [(String, Program); 2] {
    Target::ALL.map(|target| {
        let (code, _) = (draw(target, seed).assemble()).expect("a drawn function is sound");
        (target.to_string(), Program::raw_page(target.arch(), &code))
    })
}

/// The functions that differ or go unchecked, how they do and how much went
/// unchecked are what `random.tsv` lists. One that agrees now fails too: its
/// line goes, so it cannot come back unseen.
///
/// # Panics
///
/// When the list is another, with the lines, the run that prints the new list
/// and the new functions shrunk.
#[test]
fn random_functions_differ_only_as_recorded() {
    let cases = sweep(SEEDS);
    if let Some(told) = unlike(RECORDED, &list(&cases)) {
        let known: BTreeSet<&str> = RECORDED.lines().collect();
        let new = |case: &&Case| case.line().is_some_and(|l| !known.contains(l.as_str()));
        let seeds = format!("{FIRST}={} {COUNT}={} ", SEEDS.start(), SEEDS.count());
        let run = printed_by(&seeds, "random_functions_over_other_seeds", "random.tsv");
        panic!("{told}{run}{}", shown(cases.iter().filter(new).collect()));
    }
}

/// A long run over other seeds: [`FIRST`] names the first, [`COUNT`] how
/// many.
///
/// It prints the smallest functions that differ, why inputs went unchecked
/// and last the list, an empty line after it, and holds them to nothing.
///
/// # Panics
///
/// When a variable is not set or is no number.
#[test]
#[ignore = "set BORER_RANDOM_SEED and BORER_RANDOM_COUNT to run more seeds"]
fn random_functions_over_other_seeds() {
    let number = |name: &str| -> u64 {
        let value = std::env::var(name).unwrap_or_else(|_| panic!("{name} is not set"));
        value
            .parse()
            .unwrap_or_else(|_| panic!("{name} is no number"))
    };
    let first = number(FIRST).max(1);
    let last = first.saturating_add(number(COUNT));
    let cases = sweep(first..=last - 1);
    let wrong = |case: &&Case| case.line().is_some();
    println!("{}", shown(cases.iter().filter(wrong).collect()));
    for target in Target::ALL {
        println!("{target} unchecked:\n{}", causes(&cases, target));
    }
    println!("{}", list(&cases));
}

/// A list is held line for line: one too many, one missing and one there
/// twice are each told.
///
/// # Panics
///
/// When a difference is not told, or an equal list is.
#[test]
fn a_list_is_held_line_for_line() {
    let told = |recorded| unlike(recorded, "head\nx64\t1\ta\nx64\t2\tb\n");
    assert_eq!(told("head\nx64\t1\ta\nx64\t2\tb\n"), None);
    for (recorded, remove, add) in [
        ("head\nx64\t1\ta\n", "", "x64\t2\tb\n"),
        ("head\nx64\t1\ta\nx64\t2\tc\n", "x64\t2\tc\n", "x64\t2\tb\n"),
        ("head\nx64\t1\ta\nx64\t1\ta\nx64\t2\tb\n", "x64\t1\ta\n", ""),
    ] {
        let lines =
            format!("remove from the list:\n{remove}add to the list, each with a reason:\n{add}");
        assert_eq!(told(recorded), Some(lines));
    }
}

/// The fixed run draws every instruction of the table each target has, and
/// every structure.
///
/// # Panics
///
/// When one is never drawn.
#[test]
fn every_shape_is_drawn() {
    let work = work(SEEDS);
    let shapes = striped(&work, |(t, seed)| (*t, draw(*t, *seed).shape()));
    for target in Target::ALL {
        let drawn: BTreeSet<&str> = shapes
            .iter()
            .filter(|(t, _)| *t == target)
            .flat_map(|(_, shape)| shape.split(' '))
            .collect();
        for word in [
            "if",
            "else",
            "loop",
            "count",
            "push",
            "call",
            "divide",
            "return",
            "Mov_r32_rm32[]",
        ] {
            assert!(drawn.contains(word), "{target} never draws {word}");
        }
        for code in SHAPES.iter().filter(|c| runs(**c, target)) {
            let (name, memory) = (format!("{code:?}"), format!("{code:?}[]"));
            assert!(
                drawn.contains(name.as_str()) || drawn.contains(memory.as_str()),
                "{target} never draws {name}"
            );
        }
    }
}

/// `rax` plus `rcx`, both whole registers, as a function.
fn sum() -> Function {
    let t = Target::X64;
    let add = build(
        Code::Add_r64_rm64,
        &[t.reg(Register::RAX), t.reg(Register::RCX)],
    );
    Function {
        target: t,
        pointer: false,
        frame: false,
        body: vec![Piece::Op(add)],
    }
}

/// What the check says of a function whose text's `return` is rewritten.
///
/// # Arguments
///
/// * `f` - The function.
/// * `locals` - Declared after the text's signature, a line each.
/// * `wrong` - Makes the lines that stand for a `return` of a value.
///
/// # Panics
///
/// When the function reads something nothing set.
fn returning(f: &Function, locals: &str, wrong: fn(&str) -> String) -> Seen {
    let edit = |text: String| -> String {
        text.replacen("\n\n", &format!("\n{locals}\n"), 1)
            .lines()
            .map(|line| {
                let value = line.trim().strip_prefix("return ");
                match value.and_then(|v| v.strip_suffix(';')) {
                    Some(value) => format!("{}\n", wrong(value)),
                    None => format!("{line}\n"),
                }
            })
            .collect()
    };
    check(f, 1, edit).expect("the function is sound")
}

/// The check agrees with a right text, and names how a wrong one differs.
///
/// # Panics
///
/// When the right text differs, or a wrong one does not in its way.
#[test]
fn a_wrong_text_differs() {
    let right = returning(&sum(), "", |v| format!("return {v};"));
    assert!(right.runs.families.is_empty(), "{}", right.report());
    assert_eq!(right.runs.agreed, INPUTS, "{}", right.report());
    let narrow = |text: String| text.replacen("int64_t sub_", "int32_t sub_", 1);
    let narrow = check(&sum(), 1, narrow).expect("the sum is sound");
    let two = "uint64_t local_10;\nuint32_t local_c;\n";
    for (wrong, family) in [
        (
            returning(&sum(), "", |v| format!("return ({v}) + 1;")),
            Family::Result,
        ),
        (
            returning(&sum(), "", |v| format!("return (uint32_t)({v});")),
            Family::Upper,
        ),
        (narrow, Family::Narrow),
        (
            returning(&sum(), "uint64_t other;\n", |_| "return other;".to_owned()),
            Family::Unset,
        ),
        (
            returning(&sum(), "", |v| format!("return ({v}) << 64;")),
            Family::Shift,
        ),
        (
            returning(&sum(), two, |v| {
                format!("local_10 = {v};\nreturn ((uint64_t)local_c << 32) | (uint32_t)local_10;")
            }),
            Family::Overlap,
        ),
        (
            returning(&sum(), two, |v| {
                format!("local_10 = {v};\nreturn ((uint64_t)local_c << 32) | (uint32_t)~local_10;")
            }),
            Family::Result,
        ),
    ] {
        assert_eq!(
            wrong.runs.families,
            BTreeSet::from([family]),
            "{}",
            wrong.report()
        );
    }
}

/// A text wrong in one way on some inputs and in another on others is told
/// both.
///
/// # Panics
///
/// When the check names only one.
#[test]
fn every_input_is_judged() {
    let wrong = returning(&sum(), "", |v| {
        format!("return (a1 & 1) ? (uint32_t)({v}) : ({v}) + 1;")
    });
    let both = BTreeSet::from([Family::Upper, Family::Result]);
    assert_eq!(wrong.runs.families, both, "{}", wrong.report());
}

/// A wrong result past an undefined shift is told beside the shift.
///
/// # Panics
///
/// When the check names only one.
#[test]
fn a_difference_past_an_undefined_shift_is_told() {
    let wrong = returning(&sum(), "", |v| format!("return (({v}) << 64) + 1;"));
    let both = BTreeSet::from([Family::Shift, Family::Result]);
    assert_eq!(wrong.runs.families, both, "{}", wrong.report());
}

/// A text that shifts further than C defines and then calls what nothing
/// models is told as both, also where only the shared frame gets that far.
///
/// # Panics
///
/// When the check names it otherwise.
#[test]
fn an_undefined_shift_in_an_unchecked_run_has_its_own_name() {
    let unchecked = BTreeSet::from([Family::ShiftUnchecked]);
    let shift = |v: &str| format!("other = ({v}) << 64;\nreturn frobnicate(other);");
    let wrong = returning(&sum(), "uint64_t other;\n", shift);
    assert_eq!(wrong.runs.families, unchecked, "{}", wrong.report());
    let slots = "uint64_t local_10;\nuint32_t local_c;\nuint64_t other;\n";
    let wrong = returning(&sum(), slots, |v| {
        format!(
            "local_10 = {v};\nother = local_10 << 64;\nother += local_c;\nreturn frobnicate(other);"
        )
    });
    assert_eq!(wrong.runs.families, unchecked, "{}", wrong.report());
}

/// A text that leaves out a store differs in memory, and a wrong result
/// beside it does not hide that.
///
/// # Panics
///
/// When the check says something else.
#[test]
fn a_store_left_out_differs_in_memory() {
    let t = Target::X64;
    let store = build(
        Code::Mov_rm64_r64,
        &[t.at(Register::RSI, 0), t.reg(Register::RDX)],
    );
    let f = Function {
        pointer: true,
        body: vec![Piece::Op(store)],
        ..sum()
    };
    let right = check(&f, 1, |text| text).expect("the store is sound");
    assert!(right.runs.families.is_empty(), "{}", right.report());
    let without = |text: &str, result: &str| -> String {
        let kept = text.lines().filter(|line| !line.contains(" = "));
        kept.map(|line| format!("{}\n", line.replace("return ", result)))
            .collect()
    };
    let (memory, result) = (Family::Memory, Family::Result);
    for (returned, families) in [
        ("return ", BTreeSet::from([memory])),
        ("return 1 + ", BTreeSet::from([result, memory])),
    ] {
        let wrong = check(&f, 1, |text| without(&text, returned)).expect("the store is sound");
        assert_eq!(wrong.runs.families, families, "{}", wrong.report());
    }
}

/// A text that declares no result, or one of a byte for a wide immediate,
/// is too narrow, and one that no longer reads is unchecked.
///
/// # Panics
///
/// When the check says something else.
#[test]
fn a_result_left_out_is_too_narrow() {
    let t = Target::X64;
    let families = |body: Instruction, edit: fn(String) -> String| {
        let f = Function {
            body: vec![Piece::Op(body)],
            ..sum()
        };
        let seen = check(&f, 1, edit).expect("the function is sound");
        seen.runs.families
    };
    let argument = t.load(Register::RAX, t.reg(Register::RDX));
    let void = |_: String| "// signature: void f(uint64_t a1, uint64_t a2)\n\nreturn;\n".to_owned();
    assert_eq!(families(argument, void), BTreeSet::from([Family::Narrow]));
    let eax = Operand::Reg(Register::EAX);
    let wide = build(Code::Mov_r32_imm32, &[eax, Operand::Imm(0x1234_5678)]);
    let byte = |_: String| {
        "// signature: uint8_t f(uint64_t a1, uint64_t a2)\n\nreturn 0x78;\n".to_owned()
    };
    assert_eq!(families(wide, byte), BTreeSet::from([Family::Narrow]));
    let unread = |_: String| String::new();
    assert_eq!(
        families(argument, unread),
        BTreeSet::from([Family::Unchecked])
    );
}

/// A copy of a narrow value is no wide result, and a sum at full width is.
///
/// # Panics
///
/// When a width is another.
#[test]
fn a_copy_keeps_the_width_of_what_it_copies() {
    let t = Target::X64;
    let (al, dl) = (Operand::Reg(Register::AL), Operand::Reg(Register::DL));
    let eax = Operand::Reg(Register::EAX);
    let width = |body: Vec<Piece>| {
        let f = Function { body, ..sum() };
        f.assemble().expect("the function is sound").1
    };
    let narrow = Piece::Op(build(Code::Add_r8_rm8, &[al, dl]));
    let copy = Piece::Op(build(Code::Mov_r32_rm32, &[eax, eax]));
    let through = Piece::Push(Register::RAX, Register::RAX, [vec![sum().body[0].clone()]]);
    assert_eq!(width(vec![narrow.clone(), copy.clone()]), 8);
    assert_eq!(width(vec![narrow, through]), 8);
    assert_eq!(width(vec![sum().body[0].clone()]), 64);
    assert_eq!(width(vec![sum().body[0].clone(), copy]), 32);
    let whole = t.load(Register::RAX, t.reg(Register::RDX));
    assert_eq!(width(vec![Piece::Op(whole)]), 64);
    let ah = Operand::Reg(Register::AH);
    assert_eq!(
        width(vec![Piece::Op(build(Code::Mov_r8_rm8, &[ah, dl]))]),
        16
    );
    for (value, bits) in [(0x1234_5678, 32), (0x1234, 16), (-1, 8), (0x80, 8)] {
        let load = build(Code::Mov_r32_imm32, &[eax, Operand::Imm(value)]);
        assert_eq!(width(vec![Piece::Op(load)]), bits, "{value:#x}");
    }
}

/// The arm whose value takes most bits decides the result's width, first or
/// second.
///
/// An arm that ends on a write of `al` alone makes the result a byte: a
/// compiler leaves what it had in `eax` above a `sete al`.
///
/// # Panics
///
/// When a width is another.
#[test]
fn the_widest_arm_decides_unless_one_sets_a_byte_alone() {
    let (al, dl) = (Operand::Reg(Register::AL), Operand::Reg(Register::DL));
    let load = |value| {
        let to = Operand::Reg(Register::EAX);
        Piece::Op(build(Code::Mov_r32_imm32, &[to, Operand::Imm(value)]))
    };
    let (zero, wide) = (load(0), load(0x1234_5678));
    let byte = Piece::Op(build(Code::Add_r8_rm8, &[al, dl]));
    let whole = sum().body[0].clone();
    let compared = [Operand::Reg(Register::RCX), Operand::Reg(Register::RDX)];
    let flags = Piece::Op(build(Code::Cmp_r64_rm64, &compared));
    let width = |body: Vec<Piece>| {
        let f = Function { body, ..sum() };
        f.assemble().expect("the function is sound").1
    };
    for (one, two, bits) in [
        (&zero, &whole, 64),
        (&zero, &wide, 32),
        (&zero, &zero, 8),
        (&byte, &whole, 8),
        (&byte, &wide, 8),
    ] {
        for (then, other) in [(one, two), (two, one)] {
            let arms = [vec![then.clone()], vec![other.clone()]];
            let either = width(vec![flags.clone(), Piece::If(Code::Je_rel8_64, arms)]);
            let early = Piece::Return(Code::Je_rel8_64, [vec![then.clone()]]);
            let early = width(vec![flags.clone(), early, other.clone()]);
            assert_eq!([either, early], [bits; 2], "{then:?} and {other:?}");
        }
    }
    assert_eq!(width(vec![wide, byte]), 8);
}

/// Shrinking leaves the one instruction that matters, out of the
/// structures around it.
///
/// # Panics
///
/// When something else is left.
#[test]
fn shrinking_keeps_only_what_matters() {
    let t = Target::X64;
    let op = |code| Piece::Op(build(code, &[t.reg(Register::RAX), t.reg(Register::RCX)]));
    let inner = Piece::If(
        Code::Je_rel8_64,
        [vec![op(Code::Sub_r64_rm64)], vec![op(Code::Imul_r64_rm64)]],
    );
    let around = Piece::Loop(Turns::Fixed(3), [vec![op(Code::Add_r64_rm64), inner]]);
    let f = Function {
        target: t,
        pointer: true,
        frame: true,
        body: vec![op(Code::Mov_r64_rm64), around],
    };
    let least = shrink(f, |g| g.shape().contains("Imul_r64_rm64"));
    assert_eq!(least.shape(), "x64 Imul_r64_rm64");
    assert!(!least.pointer && !least.frame);
}
