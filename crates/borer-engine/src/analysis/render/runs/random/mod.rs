//! Random functions, assembled from a seed and held to their own text.
//!
//! Each seed draws one function for x64 and one for 32-bit x86, whose
//! decompiled text is graded as `certify` grades one: the lift's check, and
//! the text run as ISO C beside the binary, each on its own. The inputs are
//! the test's own, whole registers with junk above every narrow value, so a
//! parameter the text types too narrow shows. The functions that differ or go
//! unchecked are those `random.tsv` lists by target and seed, so one fixed
//! and one broken are both seen, and a new one is printed shrunk.

mod check;
mod generate;
mod report;

use std::collections::{BTreeMap, BTreeSet};
use std::ops::RangeInclusive;
use std::path::PathBuf;

use check::{Family, Seen, Side, check};
use generate::{Function, INPUTS, Operand, Piece, SHAPES, Target, Turns, build, draw, runs};
use report::{Change, Record, causes, shown, shrink, sweep, work};

use crate::analysis::striped;
use crate::isa::x86::{Code, Instruction, Register};
use crate::program::unusable_path;

/// The seeds of the fixed run, each a function for both targets.
const SEEDS: RangeInclusive<u64> = 1..=10_000;

/// The recorded differences.
const RECORDED: &str = include_str!("random.tsv");

/// The variable that names a file the new record is written to when the
/// fixed run fails.
const RECORD_TO: &str = "BORER_RANDOM_RECORD";

/// The functions that differ or go unchecked are those `random.tsv` lists,
/// none in a worse way.
///
/// A function it does not list is a new defect. One it lists that agrees is
/// a defect fixed, whose line goes, so it cannot come back. One that differs
/// in a less bad way passes with a hint.
///
/// # Panics
///
/// When a function is new, agrees now, went unchecked or got worse, with the
/// recorded lines and the functions shrunk.
#[test]
fn random_functions_differ_only_as_recorded() {
    let cases = sweep(SEEDS);
    let (recorded, found) = (Record::parse(RECORDED), Record::of(&cases));
    let changes = recorded.changes(&found);
    if changes.is_empty() {
        return;
    }
    let told = recorded.told(&changes, &cases);
    let written = match std::env::var_os(RECORD_TO).map(PathBuf::from) {
        Some(path) => {
            assert_eq!(unusable_path(&path), None, "{RECORD_TO}");
            std::fs::write(&path, found.to_string()).expect("the record is written");
            format!("the new random.tsv is at {}", path.display())
        }
        None => format!("{RECORD_TO}=<path> writes the new random.tsv there"),
    };
    assert!(
        changes.keys().all(|change| *change == Change::Better),
        "{told}\n{written}"
    );
    println!("{told}\n{written}");
}

/// A long run over other seeds: `BORER_RANDOM_SEED` is the first,
/// `BORER_RANDOM_COUNT` how many.
///
/// It prints the smallest functions that differ, every line a record of
/// them has and why inputs went unchecked, and holds them to nothing.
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
    let first = number("BORER_RANDOM_SEED").max(1);
    let last = first.saturating_add(number("BORER_RANDOM_COUNT"));
    let cases = sweep(first..=last - 1);
    let found = Record::of(&cases);
    println!("{}", shown(&cases, &found.0.keys().copied().collect()));
    for target in [Target::X64, Target::X86] {
        println!("{target} unchecked:\n{}", causes(&cases, target));
    }
    println!("{found}");
}

/// A record reads back as it was written, and says of each line how it
/// changed: one unchecked is no fix, and only a less bad one is no failure.
///
/// # Panics
///
/// When a line is lost or a change is another.
#[test]
fn a_record_tells_how_each_line_changed() {
    let text = |lines: &str| format!("{}\n{lines}", RECORDED.lines().next().unwrap_or_default());
    let old = text(
        "x64\t1\tlift disagrees\nx64\t1\twrong result\nx64\t2\twrong result\nx64\t3\twrong result\nx64\t4\tlift disagrees\nx86\t1\ttext unchecked\nx86\t2\twrong memory\n",
    );
    let new = text(
        "x64\t1\twrong result\nx64\t2\ttext unchecked\nx64\t3\twrong upper half\nx64\t4\tlift unchecked\nx64\t5\twrong result\nx86\t1\toverlapping slots read unset\nx86\t2\ttext does not return\n",
    );
    let (was, is) = (Record::parse(&old), Record::parse(&new));
    assert_eq!(was.to_string(), old);
    assert_eq!(
        was.changes(&is),
        BTreeMap::from([
            (Change::New, BTreeSet::from([(Target::X64, 5, Side::Text)])),
            (Change::Gone, BTreeSet::from([(Target::X64, 1, Side::Lift)])),
            (
                Change::Blind,
                BTreeSet::from([(Target::X64, 2, Side::Text), (Target::X64, 4, Side::Lift)])
            ),
            (
                Change::Worse,
                BTreeSet::from([(Target::X86, 1, Side::Text), (Target::X86, 2, Side::Text)])
            ),
            (
                Change::Better,
                BTreeSet::from([(Target::X64, 3, Side::Text)])
            ),
        ])
    );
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
    for target in [Target::X64, Target::X86] {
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
    assert_eq!(right.family, None, "{}", right.report());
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
        assert_eq!(wrong.family, Some(family), "{}", wrong.report());
    }
}

/// A text that leaves out a store differs in memory.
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
    assert_eq!(right.family, None, "{}", right.report());
    let without = |text: String| -> String {
        let kept = text.lines().filter(|line| !line.contains(" = "));
        kept.map(|line| format!("{line}\n")).collect()
    };
    let wrong = check(&f, 1, without).expect("the store is sound");
    assert_eq!(wrong.family, Some(Family::Memory), "{}", wrong.report());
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
    let family = |body: Instruction, edit: fn(String) -> String| {
        let f = Function {
            body: vec![Piece::Op(body)],
            ..sum()
        };
        check(&f, 1, edit).expect("the function is sound").family
    };
    let argument = t.load(Register::RAX, t.reg(Register::RDX));
    let void = |_: String| "// signature: void f(uint64_t a1, uint64_t a2)\n\nreturn;\n".to_owned();
    assert_eq!(family(argument, void), Some(Family::Narrow));
    let eax = Operand::Reg(Register::EAX);
    let wide = build(Code::Mov_r32_imm32, &[eax, Operand::Imm(0x1234_5678)]);
    let byte = |_: String| {
        "// signature: uint8_t f(uint64_t a1, uint64_t a2)\n\nreturn 0x78;\n".to_owned()
    };
    assert_eq!(family(wide, byte), Some(Family::Narrow));
    let unread = |_: String| String::new();
    assert_eq!(family(argument, unread), Some(Family::Unchecked));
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
