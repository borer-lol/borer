//! Tests of how a retyped line is judged, on lines written by hand.

use super::check::Bench;
use super::table::judge;
use super::*;

/// Returns a line written before and after its names changed type.
///
/// # Arguments
///
/// * `[was, now, last]` - The parameters before, after and after the last
///   pass.
/// * `(old, new)` - The line before and after.
///
/// # Panics
///
/// When a declaration does not read.
fn retyped([was, now, last]: [&str; 3], (old, new): (&str, &str)) -> Retyped {
    let text = |params: &str| format!("// signature: uint64_t f({params})\n\n");
    let types = |params: &str| {
        let read = header::types(&text(params), DataModel::unknown(64));
        Rc::new(read.expect("the header reads"))
    };
    Retyped {
        word: 64,
        format: BinaryFormat::Pe,
        pass: Pass::TypeParameters,
        was: types(was),
        now: types(now),
        last: types(last),
        old: old.to_owned(),
        new: Some(new.to_owned()),
    }
}

/// Returns the outcome of the check of a line of [`retyped`], and the line as
/// a report shows it.
///
/// # Arguments
///
/// * `types` - The parameters.
/// * `texts` - The line before and after.
///
/// # Panics
///
/// When the line is not judged once.
fn judged(types: [&str; 3], texts: (&str, &str)) -> (&'static str, String) {
    let judged = judge(&Bench::new(), "", &[retyped(types, texts)]);
    let (_, _, outcome, example) = judged.into_iter().next().expect("a line is judged");
    (outcome, example)
}

/// A value cut to fit its name is told apart for a line that needs the bits
/// lost, a copy of the name included and a later write not seen, and for no
/// other.
///
/// # Panics
///
/// When a line is judged otherwise.
#[test]
fn a_cut_value_differs_where_its_high_bits_are_read() {
    let was = "uint64_t a1, uint64_t a2, uint64_t a3";
    let now = "uint32_t a1, uint64_t a2, uint32_t a3";
    let (cut, read) = ("cut value", "may read cut bits");
    for (lines, found) in [
        (
            ["return a1 + a2;", "a1 = a2 * a2;", ""],
            [read, cut, "not comparable"],
        ),
        (
            ["a1 = a2 * a2;", "return (uint32_t)a1;", "return a3 + a2;"],
            [cut, "agrees", "reads above its type"],
        ),
        (
            ["a1 = a2 * a2;", "a3 = a1;", "return a3 + a2;"],
            [cut, cut, read],
        ),
        (
            ["a1 = a2 * a2;", "a1 = 0;", "return a1 + a2;"],
            [cut, "agrees", read],
        ),
    ] {
        let lines = lines.map(|line| retyped([was, now, now], (line, line)));
        let judged = judge(&Bench::new(), "", &lines);
        let outcomes: Vec<&str> = judged.iter().map(|(_, _, outcome, _)| *outcome).collect();
        assert_eq!(outcomes, found);
    }
}

/// A line whose names narrow is judged by what it computes, each of its
/// loads' addresses and its calls' arguments on its own.
///
/// Differences are a sum that wraps at 32 bits now, a load past its name, a
/// run only the new line ends without a value and a high half only it reads.
/// A target too narrow for its value is told apart, unless a later pass
/// narrows it.
///
/// # Panics
///
/// When a line is judged otherwise, or a condition differs on other values.
#[test]
fn a_line_is_judged_by_what_it_computes() {
    let (rewritten, same) = ("differs, other text", "differs, same text");
    let (cut, unknown) = ("differs, cut address", "not comparable");
    let above = "reads above its type";
    let escapes = "differs, size behind an address";
    let now = "uint32_t a1, int32_t a2";
    let types = ["uint64_t a1, uint64_t a2", now, now];
    let sum = "return (a1 & 0xffffffff) + (int64_t)(int32_t)a2;";
    let load = "return *(uint8_t*)(g1 + (a1 & 0xffffffff));";
    let (long, short) = ("*(uint64_t*)g1 = 0;", "*(uint32_t*)g1 = 0;");
    let test = "if ((a1 & 0xffffffff) + 1 != 0) break;";
    for (old, new, found) in [
        (sum, "return a1 + a2;", rewritten),
        (sum, "return a1 + (int64_t)a2;", "agrees"),
        ("f((a1 & 0xffffffff) * 3);", "f(a1 * 3);", rewritten),
        (load, "return *(uint8_t*)(g1 + a1);", "agrees"),
        (long, short, escapes),
        (short, long, escapes),
        (
            "return *(uint32_t*)&a1;",
            "return *(uint32_t*)&a2;",
            unknown,
        ),
        ("return f(a1);", "return a1;", unknown),
        ("7 / ((a1 & 0xffffffff) + 1);", "7 / (a1 + 1);", rewritten),
    ] {
        assert_eq!(judged(types, (old, new)).0, found, "{old}");
    }
    let (_, example) = judged(types, (test, "if (a1 + 1 != 0) break;"));
    let values = "a1 = 0xffffffff, 0x1 became 0x0";
    assert!(example.ends_with(values), "{example}");
    for (line, found) in [
        ("return ((a1 + 1) & 0xffffffff) * 2;", same),
        ("return g32_5000 + a1;", same),
        ("g64_1 = cmpxchg64(g64_2, 0, a1 + 1);", same),
        ("g64_1 = cmpxchg32(g32_2, a1, a1 + 1);", "agrees"),
        ("SetLastError(a1);", "agrees"),
        ("return *(uint64_t*)&a1;", same),
        ("*(uint64_t*)&a1 = 7;", same),
        ("return *(uint32_t*)&a1;", "agrees"),
        ("return *(uint32_t*)((uint8_t*)&a1 + 4);", escapes),
        ("f(&a1);", escapes),
        ("return *(uint8_t*)a1;", cut),
        ("*(uint8_t*)a1 = 0;", cut),
        ("(*a1)(1);", cut),
        ("return a1->vtable[0]();", cut),
        ("if (a1 == 1) {", above),
        ("f(a1);", above),
        ("return a1 @ 1;", unknown),
        ("return 1 + g64_1000->field_0x8;", unknown),
        ("for (a1 = 7; a1 != 0; a1 -= 1) {", unknown),
    ] {
        assert_eq!(judged(types, (line, line)).0, found, "{line}");
    }
    let (was, now) = ("uint64_t a1, uint64_t a2", "uint32_t a1, uint64_t a2");
    let (step, carry) = ("return a1 + 4;", "a2 = a1 + 0xffff;");
    let (half, whole) = ("if ((uint32_t)a2 != 0) {", "if (a2 != 0) {");
    let (product, low) = ("a1 = a2 * a2;", "a1 = (uint32_t)a2;");
    let (extended, shifted) = ("a1 = (int64_t)(int32_t)a2;", "a1 = (a1 >> 8) * a2;");
    let (pointer, later) = ("uint32_t *a1", "uint32_t a1, uint16_t a2");
    for (types, old, new, found) in [
        (["uint64_t a1", pointer, pointer], step, step, "agrees"),
        ([was, now, now], carry, carry, same),
        ([was, now, later], carry, carry, "agrees"),
        ([was, now, now], half, whole, rewritten),
        (
            [was, now, now],
            "if ((uint32_t)a2 == 5) {",
            "if (a2 == 5) {",
            rewritten,
        ),
        ([was, now, now], product, product, "cut value"),
        ([was, now, now], extended, extended, "cut value"),
        ([was, now, now], shifted, shifted, "may read cut bits"),
        ([was, now, now], low, low, "agrees"),
    ] {
        assert_eq!(judged(types, (old, new)).0, found, "{types:?} {old}");
    }
}
