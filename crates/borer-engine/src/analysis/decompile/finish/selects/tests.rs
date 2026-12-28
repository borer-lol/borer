//! The rewrites on hand-written text, each beside a case that keeps its
//! form.

use std::collections::BTreeMap;

use super::{DataModel, Facts, Known, RULES, Rule, integer_bits};
use crate::program::BinaryFormat;

/// Runs [`super::select_statements`] on a text that types all its fields.
///
/// # Arguments
///
/// * `text` - A function.
/// * `word` - The machine word's type.
/// * `taken` - The helpers' names the image holds.
pub(in crate::analysis::decompile::finish) fn select_statements(
    text: &str,
    word: &str,
    taken: &[&str],
) -> String {
    let fields = &BTreeMap::new();
    let known = Known {
        word,
        model: DataModel::unknown(integer_bits(word).unwrap_or(64)),
        taken,
        fields,
    };
    super::select_statements(text, &known)
}

/// Tells whether `rule`, run alone with no gate in front, rewrites line
/// `k` of `text`.
///
/// # Arguments
///
/// * `rule` - The rule.
/// * `text` - A function.
/// * `k` - The line.
fn fires(rule: &Rule, text: &str, k: usize) -> bool {
    let mut lines: Vec<String> = text.lines().map(str::to_owned).collect();
    let fields = &BTreeMap::new();
    let known = Known {
        word: "uint64_t",
        model: DataModel::unknown(64),
        taken: &[],
        fields,
    };
    (rule.apply)(&mut lines, k, &known).is_some()
}

/// Tells whether line `k` of `text` meets what `rule` needs to start.
///
/// # Arguments
///
/// * `rule` - The rule.
/// * `text` - A function.
/// * `k` - The line.
fn starts(rule: &Rule, text: &str, k: usize) -> bool {
    let lines: Vec<String> = text.lines().map(str::to_owned).collect();
    rule.start.holds(Facts::at(&lines, k))
}

/// Each rule of the table fires on its own text at a line that meets its
/// start, and on no line of any of these texts does a rule fire where its
/// start fails.
#[test]
fn the_gate_lets_every_rule_through() {
    let cases = [
        (
            "unspell",
            1,
            "// signature: uint32_t f(uint32_t a2)\na2 = umax(a2, 7);\n",
        ),
        ("kept_select", 0, "  var2 = var3 == 0 ? 0 : var2;\n"),
        (
            "clamp_hoist",
            2,
            "uint32_t arg_0, r3;\n\nr3 = a1 | ((arg_0 < 2 ? 2 : arg_0) << 0x1c);\nreturn r3;\n",
        ),
        (
            "hoist_break_copy",
            0,
            "if (a1 == 0) {\n  var1 = a2;\n  break;\n}\nvar1 = a2;\n",
        ),
        (
            "and_chain",
            2,
            "uint64_t var2, rbx;\n\nif (sub_1(rbx) == 0) {\n  var2 = rbx->field_0x0;\n  if (*(uint8_t*)(var2 + 8) == 61) {\n    sub_2(rbx);\n  }\n}\nreturn 0;\n",
        ),
        (
            "redundant_if_return",
            0,
            "if (a1 != 0) {\n  sub_1(a1);\n  return 0;\n}\nreturn 0;\n",
        ),
        (
            "merge_shared_return",
            0,
            "if (a1 == 0) {\n  sub_1(a2);\n  return var1;\n}\nsub_2(a2);\nreturn var1;\n",
        ),
        (
            "preassigned_if_else",
            0,
            "var1 = 0;\nif (a1 != 0) {\n  sub_1(a1);\n  var1 = a2;\n}\nreturn var1;\n",
        ),
        (
            "or_default",
            2,
            "uint32_t local_c;\n\nif (a1 == 0x40011000) {\n  local_c = g32_20000004;\n} else {\n  local_c = g32_20000000;\n  if (a1 == 0x40011400) {\n    local_c = g32_20000004;\n  }\n}\n*(uint32_t*)(a1 + 8) = local_c;\n",
        ),
        (
            "named_choice",
            4,
            "uint64_t var1;\nFILE *stdout; // @ 0x7160\nFILE *stderr; // @ 0x71a0\n\nif (a1 == 0) {\n  var1 = stdout;\n} else {\n  var1 = stderr;\n}\nfprintf(var1, s);\n",
        ),
        (
            "complement_bits",
            2,
            "uint32_t r3;\n\nr3 = (a2 != 8 ? (a2 == 8 ? a1->field_0xc & 0xffffefff : a1->field_0xc) | 0x1000 : (a2 == 8 ? a1->field_0xc & 0xffffefff : a1->field_0xc));\na1->field_0xc = r3;\n",
        ),
        (
            "dup_merge",
            0,
            "if (a1 != 0) {\n  if (a2 > 0 && a2 < 9) {\n    g32_1000 = a2;\n  } else {\n    sub_1(a1);\n  }\n} else {\n  sub_1(a1);\n}\n",
        ),
        (
            "truth_diamond",
            0,
            "if (a2 <= a1 || *(uint8_t*)(a2 - 1) != 10) {\n  var1 = 0;\n} else {\n  var1 = 1;\n}\nreturn var1;\n",
        ),
        (
            "return_chain",
            1,
            "r0 = sub_2(a1);\nif (sub_1(a1) == 0) {\n  return 0;\n}\nif (a2 < 3 || a3 != 0) return 0;\nreturn 1;\n",
        ),
        (
            "register_choice",
            3,
            "void *var3;\nuint32_t local_18;\n\nif (a2 == 0) {\n  var3 = nullptr;\n} else {\n  var3 = a2 + 8;\n}\n",
        ),
    ];
    for (name, k, text) in cases {
        let rule = RULES.iter().find(|r| r.name == name);
        assert!(
            rule.is_some_and(|r| fires(r, text, k) && starts(r, text, k)),
            "{name} on {text:?}"
        );
    }
    for rule in &RULES {
        let case = cases.iter().find(|(name, ..)| *name == rule.name);
        assert!(case.is_some(), "no case for {}", rule.name);
        for (_, _, text) in cases {
            for at in 0..text.lines().count() {
                assert!(
                    starts(rule, text, at) || !fires(rule, text, at),
                    "{} at line {at} of {text:?}",
                    rule.name
                );
            }
        }
    }
}

/// A function the gate rejects at every line comes back unchanged.
///
/// No rule run alone without the gate rewrites any of its lines either: near
/// misses of an `if`, a `?` inside a comment's neighbour and names that hold
/// no helper.
#[test]
fn a_function_the_gate_rejects_is_unchanged() {
    let texts = [
        "uint64_t var1;\n\nvar1 = a1;\nwhile (var1 != 0) {\n  var1 = sub_1(var1);\n}\nreturn var1;\n",
        "uint32_t local_c;\n\nlocal_c = 1;\nif(a1 == 0) {\n  local_c = 0;\n} else {\n  local_c = 1;\n}\nreturn local_c;\n",
        "uint64_t var1;\n\nvar1 = 0;\n} else if (a1 != 0) {\n  var1 = a2;\n  break;\n}\nvar1 = a2;\n",
        "uint64_t ifa, var1;\n\nvar1 = ifa;\nelse_if (var1) {\n  var1 = 1;\n} else {\n  var1 = 0;\n}\nreturn var1;\n",
        "uint32_t var1;\n\nvar1 = sub_1(\"maps (a1 & 3)\");\nvar1 = var1 | 0x1000;\na1->field_0xc = var1;\n",
    ];
    for text in texts {
        assert_eq!(select_statements(text, "uint64_t", &[]), text);
        for at in 0..text.lines().count() {
            for rule in &RULES {
                assert!(!starts(rule, text, at), "line {at} of {text:?}");
                assert!(!fires(rule, text, at), "line {at} of {text:?}");
            }
        }
    }
}

/// A conditional move that keeps its variable on one side is an `if`;
/// one that picks between two other values stays a choice.
#[test]
fn a_kept_select_is_an_if() {
    assert_eq!(
        select_statements("  var2 = var3 == 0 ? 0 : var2;\n", "uint64_t", &[]),
        "  if (var3 == 0) {\n    var2 = 0;\n  }\n"
    );
    assert_eq!(
        select_statements("x = (a1 < 2 ? x : 2);\n", "uint64_t", &[]),
        "if (a1 >= 2) {\n  x = 2;\n}\n"
    );
    assert_eq!(
        select_statements("x = (a1 == 0 ? 0 : x) & 0xffffffff;\n", "uint64_t", &[]),
        "if (a1 == 0) {\n  x = 0;\n}\nx = x & 0xffffffff;\n"
    );
    let picked = "x = a1 < 2 ? a2 : 2;\n";
    assert_eq!(select_statements(picked, "uint64_t", &[]), picked);
    let nested = "x = (a1 < 2 ? 1 : 2) + x;\n";
    assert_eq!(select_statements(nested, "uint64_t", &[]), nested);
}

/// A clamp of a variable read only there is the `if` before its use;
/// read again later, or inside a loop, it stays a choice.
#[test]
fn a_clamp_before_its_one_use_is_an_if() {
    let text = "uint32_t arg_0, r3;\n\nr3 = a1 | ((arg_0 < 2 ? 2 : arg_0) << 0x1c);\nreturn r3;\n";
    assert_eq!(
        select_statements(text, "uint64_t", &[]),
        "uint32_t arg_0, r3;\n\nif (arg_0 < 2) {\n  arg_0 = 2;\n}\nr3 = a1 | (arg_0 << 0x1c);\nreturn r3;\n"
    );
    let read = text.replace("return r3;", "return r3 + arg_0;");
    assert_eq!(select_statements(&read, "uint64_t", &[]), read);
    let looped = "uint32_t arg_0, r3;\n\nwhile (a1 != 0) {\n  r3 = a1 | ((a2 < 2 ? 2 : arg_0) << 0x1c);\n}\nreturn r3;\n";
    assert_eq!(select_statements(looped, "uint64_t", &[]), looped);
}

/// A clamp is judged against the function as the rules before it left it.
///
/// Two clamps in a row are two `if`s, and a declaration a rewrite moved
/// down still counts. A name an earlier rewrite's test reads, a slot's
/// address in a rewritten line, a loop around one, and a string that holds
/// the name each keep the choice; a comment that holds it does not.
#[test]
fn a_clamp_reads_the_lines_earlier_rules_wrote() {
    for (text, want) in [
        (
            "uint32_t arg_0, arg_4, r3, r4;\n\nr3 = (arg_0 < 2 ? 2 : arg_0) << 1;\nr4 = (arg_4 < 3 ? 3 : arg_4) << 2;\nreturn r3 + r4;\n",
            "uint32_t arg_0, arg_4, r3, r4;\n\nif (arg_0 < 2) {\n  arg_0 = 2;\n}\nr3 = arg_0 << 1;\nif (arg_4 < 3) {\n  arg_4 = 3;\n}\nr4 = arg_4 << 2;\nreturn r3 + r4;\n",
        ),
        (
            "var1 = a1 != 0 ? 3 : var1;\nuint32_t arg_0, r3;\n\nr3 = (arg_0 < 2 ? 2 : arg_0) << 1;\nreturn r3 + var1;\n",
            "if (a1 != 0) {\n  var1 = 3;\n}\nuint32_t arg_0, r3;\n\nif (arg_0 < 2) {\n  arg_0 = 2;\n}\nr3 = arg_0 << 1;\nreturn r3 + var1;\n",
        ),
        (
            "uint32_t arg_0, arg_4, r3, r4;\n\nr3 = (arg_0 < arg_4 ? arg_4 : arg_0) << 1;\nr4 = (arg_4 < 3 ? 3 : arg_4) << 2;\nreturn r3 + r4;\n",
            "uint32_t arg_0, arg_4, r3, r4;\n\nif (arg_0 < arg_4) {\n  arg_0 = arg_4;\n}\nr3 = arg_0 << 1;\nr4 = (arg_4 < 3 ? 3 : arg_4) << 2;\nreturn r3 + r4;\n",
        ),
        (
            "uint32_t local_10, r4;\nuint64_t local_8, var1;\n\nvar1 = a1 != 0 ? &local_8 : var1;\nr4 = (local_10 < 2 ? 2 : local_10) << 1;\nreturn r4 + var1;\n",
            "uint32_t local_10, r4;\nuint64_t local_8, var1;\n\nif (a1 != 0) {\n  var1 = &local_8;\n}\nr4 = (local_10 < 2 ? 2 : local_10) << 1;\nreturn r4 + var1;\n",
        ),
        (
            "uint32_t arg_0, r3;\nuint64_t var1;\n\nwhile (a1 != 0) {\n  var1 = a2 != 0 ? 3 : var1;\n  r3 = (arg_0 < 2 ? 2 : arg_0) << 1;\n}\nreturn r3 + var1;\n",
            "uint32_t arg_0, r3;\nuint64_t var1;\n\nwhile (a1 != 0) {\n  if (a2 != 0) {\n    var1 = 3;\n  }\n  r3 = (arg_0 < 2 ? 2 : arg_0) << 1;\n}\nreturn r3 + var1;\n",
        ),
        (
            "uint32_t arg_0, r3;\nchar *var2;\n\nvar2 = \"arg_0\";\nr3 = (arg_0 < 2 ? 2 : arg_0) << 1;\nreturn r3;\n",
            "uint32_t arg_0, r3;\nchar *var2;\n\nvar2 = \"arg_0\";\nr3 = (arg_0 < 2 ? 2 : arg_0) << 1;\nreturn r3;\n",
        ),
        (
            "uint32_t arg_0, r3;\n\n// arg_0 is clamped\nr3 = (arg_0 < 2 ? 2 : arg_0) << 1;\nreturn r3;\n",
            "uint32_t arg_0, r3;\n\n// arg_0 is clamped\nif (arg_0 < 2) {\n  arg_0 = 2;\n}\nr3 = arg_0 << 1;\nreturn r3;\n",
        ),
    ] {
        assert_eq!(select_statements(text, "uint64_t", &[]), want);
    }
}

/// A default store before an `if` moves into the `else` arm when only a
/// comment names the slot's address, and stays when a line of code does.
#[test]
fn a_noted_address_keeps_no_default_store_in_front() {
    let text = "// note: &local_8 escapes\nuint64_t local_8;\n\nlocal_8 = 0;\nif (a1 != 0) {\n  sub_1(a1);\n  local_8 = a2;\n}\nreturn local_8;\n";
    assert_eq!(
        select_statements(text, "uint64_t", &[]),
        "// note: &local_8 escapes\nuint64_t local_8;\n\nif (a1 != 0) {\n  sub_1(a1);\n  local_8 = a2;\n} else {\n  local_8 = 0;\n}\nreturn local_8;\n"
    );
    let taken = text.replace("return local_8;", "sub_2(&local_8);");
    assert_eq!(select_statements(&taken, "uint64_t", &[]), taken);
    let global = text
        .replace("local_8;\n\n", "local_8; // @ 0x140003000\n\n")
        .replace("local_8", "local_time");
    assert_eq!(select_statements(&global, "uint64_t", &[]), global);
}

/// An `if` nested alone in an `if`, behind values only its test reads,
/// is one test; a value read after it keeps the two apart.
#[test]
fn nested_tests_are_one_chain() {
    let text = "uint64_t var2, rbx;\n\nif (sub_1(rbx) == 0) {\n  var2 = rbx->field_0x0;\n  if (*(uint8_t*)(var2 + 8) == 61) {\n    sub_2(rbx);\n  }\n}\nreturn 0;\n";
    assert_eq!(
        select_statements(text, "uint64_t", &[]),
        "uint64_t var2, rbx;\n\nif (sub_1(rbx) == 0 && *(uint8_t*)(rbx->field_0x0 + 8) == 61) {\n  sub_2(rbx);\n}\nreturn 0;\n"
    );
    let read = text.replace("return 0;", "return var2;");
    assert_eq!(select_statements(&read, "uint64_t", &[]), read);
    let flag = text.replace("*(uint8_t*)(var2 + 8) == 61", "var2 != 0");
    assert_eq!(select_statements(&flag, "uint64_t", &[]), flag);
}

/// A value put into the test that reads its variable is converted as the
/// variable converts it, unless it has that type or the test cannot tell.
#[test]
fn a_value_in_a_nested_test_is_read_as_its_variable() {
    for (ty, value, test, want) in [
        ("uint64_t", "a1->field_0x8", "var1 > 5", "a1->field_0x8 > 5"),
        (
            "uint64_t",
            "a1->field_8",
            "var1 > 5",
            "((uint64_t)a1->field_8) > 5",
        ),
        (
            "uint32_t",
            "*(uint32_t*)(a1 + 4)",
            "var1 > 5",
            "(*(uint32_t*)(a1 + 4)) > 5",
        ),
        (
            "int32_t",
            "*(uint32_t*)(a1 + 4)",
            "var1 > 5",
            "((int32_t)(*(uint32_t*)(a1 + 4))) > 5",
        ),
        (
            "uint32_t",
            "a1->kind",
            "var1 > 5",
            "((uint32_t)a1->kind) > 5",
        ),
        (
            "uint32_t",
            "(uint32_t)a1->kind",
            "var1 > 5",
            "((uint32_t)a1->kind) > 5",
        ),
        (
            "uint32_t",
            "*(uint8_t*)a1",
            "var1 > 5",
            "(*(uint8_t*)a1) > 5",
        ),
        (
            "uint32_t",
            "*(uint8_t*)a1",
            "var1 - 5 < 3",
            "((uint32_t)(*(uint8_t*)a1)) - 5 < 3",
        ),
        (
            "uint8_t",
            "*(uint32_t*)a1",
            "var1 == 5",
            "((uint8_t)(*(uint32_t*)a1)) == 5",
        ),
    ] {
        assert_nested(ty, value, test, want);
    }
}

/// A parameter a nested test reads is as wide as its type's name means in the
/// file: `LONG` is 32 bits in a PE, as the variable it was put in is.
#[test]
fn a_value_in_a_nested_test_has_the_type_the_file_gives_its_name() {
    let fields = &BTreeMap::new();
    let known = Known {
        word: "uint64_t",
        model: DataModel {
            format: BinaryFormat::Pe,
            ..DataModel::unknown(64)
        },
        taken: &[],
        fields,
    };
    let head = "// signature: uint64_t f(uint64_t a1, LONG a2)\nint32_t var1;\n\n";
    let text = format!(
        "{head}if (a1 != 0) {{\n  var1 = a2;\n  if (var1 > 5) {{\n    sub_2();\n  }}\n}}\nreturn 0;\n"
    );
    assert_eq!(
        super::select_statements(&text, &known),
        format!("{head}if (a1 != 0 && a2 > 5) {{\n  sub_2();\n}}\nreturn 0;\n")
    );
}

/// Checks the test two nested `if`s become when the second reads a variable.
///
/// # Arguments
///
/// * `ty` - The variable's type.
/// * `value` - The value the variable is set to.
/// * `test` - The second test.
/// * `want` - The second test in the one that comes out.
///
/// # Panics
///
/// When another test comes out.
fn assert_nested(ty: &str, value: &str, test: &str, want: &str) {
    let text = format!(
        "{ty} var1;\n\nif (a2 != 0) {{\n  var1 = {value};\n  if ({test}) {{\n    sub_2();\n  }}\n}}\nreturn 0;\n"
    );
    assert_eq!(
        select_statements(&text, "uint64_t", &[]),
        format!("{ty} var1;\n\nif (a2 != 0 && {want}) {{\n  sub_2();\n}}\nreturn 0;\n")
    );
}

/// A value in a range both types hold needs no cast where it is compared, on
/// either side.
///
/// It keeps the cast where one place of the test could tell the types apart.
#[test]
fn a_value_both_types_compare_alike_takes_no_cast() {
    for (ty, value, test, want) in [
        (
            "uint32_t",
            "*(uint8_t*)(a1 + 4) & 3",
            "var1 == 1",
            "(*(uint8_t*)(a1 + 4) & 3) == 1",
        ),
        (
            "uint32_t",
            "*(uint8_t*)a1",
            "g32_20 == var1",
            "g32_20 == (*(uint8_t*)a1)",
        ),
        (
            "int64_t",
            "*(uint32_t*)a1",
            "var1 < (int32_t)a3",
            "((int64_t)(*(uint32_t*)a1)) < (int32_t)a3",
        ),
        (
            "uint32_t",
            "*(int8_t*)a1",
            "var1 > 5",
            "((uint32_t)(*(int8_t*)a1)) > 5",
        ),
        (
            "uint32_t",
            "*(uint8_t*)a1",
            "var1 > 5 && var1 - 5 < 3",
            "((uint32_t)(*(uint8_t*)a1)) > 5 && ((uint32_t)(*(uint8_t*)a1)) - 5 < 3",
        ),
        (
            "uint32_t",
            "*(uint8_t*)a1",
            "(uint8_t)var1 == 5",
            "(uint8_t)((uint32_t)(*(uint8_t*)a1)) == 5",
        ),
        (
            "uint32_t",
            "*(uint8_t*)a1",
            "!(var1 > 5)",
            "!((*(uint8_t*)a1) > 5)",
        ),
    ] {
        assert_nested(ty, value, test, want);
    }
}

/// What an expression can come to decides whether its variable's type shows: a
/// sum that wraps, a difference below zero, a shift by a known count or not.
#[test]
fn a_computed_value_is_tested_by_its_range() {
    for (ty, value, test, want) in [
        (
            "uint64_t",
            "*(uint32_t*)a1 + *(uint32_t*)a2",
            "var1 > 5",
            "(*(uint32_t*)a1 + *(uint32_t*)a2) > 5",
        ),
        (
            "uint32_t",
            "*(int32_t*)a1 + *(int32_t*)a2",
            "var1 > 5",
            "((uint32_t)(*(int32_t*)a1 + *(int32_t*)a2)) > 5",
        ),
        (
            "uint32_t",
            "*(uint8_t*)a1 - *(uint8_t*)a2",
            "var1 > 5",
            "((uint32_t)(*(uint8_t*)a1 - *(uint8_t*)a2)) > 5",
        ),
        (
            "uint32_t",
            "*(uint8_t*)a1 << 4",
            "var1 > 5",
            "(*(uint8_t*)a1 << 4) > 5",
        ),
        (
            "uint32_t",
            "*(uint8_t*)a1 << a3",
            "var1 > 5",
            "((uint32_t)(*(uint8_t*)a1 << a3)) > 5",
        ),
    ] {
        assert_nested(ty, value, test, want);
    }
}

/// An `==` at the width of a value and its variable takes the bits of both, not
/// the sign. A wider one, or a narrower value, shows it.
#[test]
fn an_equality_at_one_width_takes_no_cast() {
    for (ty, value, test, want) in [
        (
            "uint32_t",
            "*(int32_t*)a1",
            "var1 == 5",
            "(*(int32_t*)a1) == 5",
        ),
        (
            "uint32_t",
            "*(int32_t*)a1",
            "(uint32_t)var1 == 5",
            "(*(int32_t*)a1) == 5",
        ),
        (
            "uint32_t",
            "*(int32_t*)a1",
            "(uint32_t)var1 > 5",
            "((uint32_t)(*(int32_t*)a1)) > 5",
        ),
        (
            "int32_t",
            "*(uint32_t*)a1",
            "0xffffffff != var1",
            "0xffffffff != (*(uint32_t*)a1)",
        ),
        (
            "uint32_t",
            "*(int32_t*)a1",
            "var1 == a3",
            "((uint32_t)(*(int32_t*)a1)) == a3",
        ),
        (
            "uint64_t",
            "*(int32_t*)a1",
            "var1 == 5",
            "((uint64_t)(*(int32_t*)a1)) == 5",
        ),
        (
            "uint16_t",
            "*(int16_t*)a1",
            "var1 == 5",
            "((uint16_t)(*(int16_t*)a1)) == 5",
        ),
    ] {
        assert_nested(ty, value, test, want);
    }
}

/// A negated value written into a negation keeps its parentheses.
#[test]
fn a_negation_put_into_a_nested_test_is_no_decrement() {
    let text = "uint64_t var2;\n\nif (a1 != 0) {\n  var2 = -a3;\n  if (-var2 == a2) {\n    sub_2(a1);\n  }\n}\nreturn 0;\n";
    assert_eq!(
        select_statements(text, "uint64_t", &[]),
        "uint64_t var2;\n\nif (a1 != 0 && -(-a3) == a2) {\n  sub_2(a1);\n}\nreturn 0;\n"
    );
}

/// A byte-wide flag compared with zero in a chain is the flag; a wider
/// value, or a flag outside a chain, keeps its comparison.
#[test]
fn flags_in_a_chain_are_bare() {
    let text = "uint8_t local_11;\nuint64_t rax;\n\nwhile (rax != 0 && local_11 != 0) {\n  rax = sub_1(rax);\n}\nif (g8_71f3 == 0 || (local_11 != 0)) {\n  return local_11 != 0;\n}\nreturn 0;\n";
    assert_eq!(
        select_statements(text, "uint64_t", &[]),
        "uint8_t local_11;\nuint64_t rax;\n\nwhile (rax != 0 && local_11) {\n  rax = sub_1(rax);\n}\nif (!g8_71f3 || (local_11 != 0)) {\n  return local_11 != 0;\n}\nreturn 0;\n"
    );
}

/// A flag whose name ends or begins another's is bare only where it stands
/// whole, and a line reads its own flags, not every flag of the function.
///
/// # Panics
///
/// When a test is respelled wrongly, or 4,000 flags on 4,000 lines take two
/// seconds, as trying every flag on every line did.
#[test]
fn each_line_reads_its_own_flags() {
    const FLAGS: usize = 4_000;
    let text = "bool f1, f12, xf1;\n\ng32_10 = (f12 == 0 && f1 != 0 && xf1 != 0 && yf1 != 0);\n";
    assert_eq!(
        select_statements(text, "uint64_t", &[]),
        "bool f1, f12, xf1;\n\ng32_10 = (!f12 && f1 && xf1 && yf1 != 0);\n"
    );
    let declared: Vec<String> = (0..FLAGS).map(|k| format!("f{k}")).collect();
    let body = |test: &str| -> String {
        (0..FLAGS)
            .map(|k| format!("g32_10 = (f{k}{test} && a1);\n"))
            .collect()
    };
    let head = format!("bool {};\n\n", declared.join(", "));
    let text = format!("{head}{}", body(" != 0"));
    #[expect(
        clippy::disallowed_methods,
        reason = "the test bounds the time many flags take"
    )]
    let started = std::time::Instant::now();
    let out = select_statements(&text, "uint64_t", &[]);
    let took = started.elapsed();
    assert_eq!(out, format!("{head}{}", body("")));
    assert!(took < std::time::Duration::from_secs(2), "took {took:?}");
}

/// Arms that store `1` and `0` behind a short-circuit test are the
/// test's truth value, after the statements both arms open with; behind
/// one comparison they stay an `if`.
#[test]
fn a_truth_diamond_is_a_truth_value() {
    let text = "if (a2 <= a1 || *(uint8_t*)(a2 - 1) != 10) {\n  local_18 = var1;\n  var1 = 0;\n} else {\n  local_18 = var1;\n  var1 = 1;\n}\nreturn var1;\n";
    assert_eq!(
        select_statements(text, "uint64_t", &[]),
        "local_18 = var1;\nvar1 = a2 > a1 && *(uint8_t*)(a2 - 1) == 10;\nreturn var1;\n"
    );
    let lone = "if (a2 <= a1) {\n  var1 = 0;\n} else {\n  var1 = 1;\n}\nreturn var1;\n";
    assert_eq!(select_statements(lone, "uint64_t", &[]), lone);
    let read = text.replace("local_18 = var1;", "a1 = var1;");
    assert_eq!(select_statements(&read, "uint64_t", &[]), read);
    let global = text.replace("local_18 = var1;", "g32_1000 = 1;");
    assert_eq!(select_statements(&global, "uint64_t", &[]), global);
    let quoted = "uint8_t g8_1000;

puts(\"a && g8_1000 == 0 || b\");
return 0;
";
    assert_eq!(select_statements(quoted, "uint64_t", &[]), quoted);
    let pointed = format!(
        "sub_9(&local_18);
{text}"
    );
    assert_eq!(select_statements(&pointed, "uint64_t", &[]), pointed);
}

/// A store to a global between two tests stays a store: another
/// function may read it, so it is no temporary to fold into the test.
#[test]
fn a_global_store_between_tests_stays() {
    let text = "if (a1 != 0) {
  g32_1000 = *(uint32_t*)a2;
  if (g32_1000 == 61) {
    sub_2();
  }
}
return 0;
";
    assert_eq!(select_statements(text, "uint64_t", &[]), text);
    let called = "uint32_t var1;

if (a2 != 0) {
  var1 = *(uint32_t*)a1;
  if (sub_3(a1) == var1) {
    sub_2();
  }
}
return 0;
";
    assert_eq!(select_statements(called, "uint64_t", &[]), called);
}

/// An `else` that stores a default and then the first arm's value under
/// a second test is one `||`. A call in that default stays two tests,
/// because the call would then run when the first test is true.
#[test]
fn an_or_of_two_stores_is_one_test() {
    let text = "uint32_t local_c;\n\nif (a1 == 0x40011000) {\n  local_c = g32_20000004;\n} else {\n  local_c = g32_20000000;\n  if (a1 == 0x40011400) {\n    local_c = g32_20000004;\n  }\n}\n*(uint32_t*)(a1 + 8) = local_c;\n";
    assert_eq!(
        select_statements(text, "uint64_t", &[]),
        "uint32_t local_c;\n\nlocal_c = g32_20000000;\nif (a1 == 0x40011000 || a1 == 0x40011400) {\n  local_c = g32_20000004;\n}\n*(uint32_t*)(a1 + 8) = local_c;\n"
    );
    let called = text.replace("local_c = g32_20000000;", "local_c = sub_1();");
    assert_eq!(select_statements(&called, "uint64_t", &[]), called);
    let global = text.replace("local_c", "g32_10");
    assert_eq!(select_statements(&global, "uint64_t", &[]), global);
    let named = text.replace("local_c", "local_time");
    assert_eq!(select_statements(&named, "uint64_t", &[]), named);
    let noted =
        format!("// note: &local_c escapes; locals from there up are reloaded after calls\n{text}");
    let noted_out = format!(
        "// note: &local_c escapes; locals from there up are reloaded after calls\n{}",
        select_statements(text, "uint64_t", &[])
    );
    assert_eq!(select_statements(&noted, "uint64_t", &[]), noted_out);
    let aliased = text.replace("uint32_t local_c;", "uint32_t local_c;\nsub_9(&local_c);");
    assert_eq!(select_statements(&aliased, "uint64_t", &[]), aliased);
    let guarded = "uint32_t local_c;\n\nif (a1 == 0) {\n  local_c = 1;\n} else {\n  local_c = *(uint32_t*)a1;\n  if (a2 != 0) {\n    local_c = 1;\n  }\n}\nreturn local_c;\n";
    assert_eq!(select_statements(guarded, "uint64_t", &[]), guarded);
    let alias = "uint32_t local_c;\nuint32_t local_58;\n\nif (((uint32_t*)&local_58)[a1] == 1) {\n  local_c = 2;\n} else {\n  local_c = 0;\n  if (a2 != 0) {\n    local_c = 2;\n  }\n}\nreturn local_c;\n";
    assert_eq!(select_statements(alias, "uint64_t", &[]), alias);
}

/// A global's address set before an `if` that sets another moves into
/// the `else` arm, as a constant does; a local's address stays.
#[test]
fn a_global_address_before_an_if_is_its_else() {
    let text = "uint64_t buf;\n\nbuf = &g64_c740;\nif (g32_c728 != 0) {\n  kill(-g32_c728, 9);\n  buf = &g64_c840;\n}\nwrite(2, buf, 1);\n";
    assert_eq!(
        select_statements(text, "uint64_t", &[]),
        "uint64_t buf;\n\nif (g32_c728 != 0) {\n  kill(-g32_c728, 9);\n  buf = &g64_c840;\n} else {\n  buf = &g64_c740;\n}\nwrite(2, buf, 1);\n"
    );
    let local = text.replace("&g64_c740", "&local_8");
    assert_eq!(select_statements(&local, "uint64_t", &[]), local);
}

/// Arms that store two different names of one type are a choice. An arm
/// that computes a value, or two names of different types, stays an
/// `if`, which is the statement a source wrote.
#[test]
fn two_names_in_an_if_are_a_choice() {
    let text = "uint64_t var1;\nFILE *stdout; // @ 0x7160\nFILE *stderr; // @ 0x71a0\n\nif (a1 == 0) {\n  var1 = stdout;\n} else {\n  var1 = stderr;\n}\nfprintf(var1, s);\n";
    assert_eq!(
        select_statements(text, "uint64_t", &[]),
        "uint64_t var1;\nFILE *stdout; // @ 0x7160\nFILE *stderr; // @ 0x71a0\n\nvar1 = a1 == 0 ? stdout : stderr;\nfprintf(var1, s);\n"
    );
    let mixed = "uint64_t var1;\nint32_t narrow;\nuint32_t wide;\n\nif (c) {\n  var1 = narrow;\n} else {\n  var1 = wide;\n}\nreturn var1;\n";
    assert_eq!(select_statements(mixed, "uint64_t", &[]), mixed);
    let mixed_sig = "// signature: void f(int32_t narrow, uint32_t wide)\nuint64_t var1;\n\nif (c) {\n  var1 = narrow;\n} else {\n  var1 = wide;\n}\nreturn var1;\n";
    assert_eq!(select_statements(mixed_sig, "uint64_t", &[]), mixed_sig);
    let same_sig = "// signature: void f(FILE* stdout, FILE *stderr)\nuint64_t var1;\n\nif (a1 == 0) {\n  var1 = stdout;\n} else {\n  var1 = stderr;\n}\nreturn var1;\n";
    assert_eq!(
        select_statements(same_sig, "uint64_t", &[]),
        "// signature: void f(FILE* stdout, FILE *stderr)\nuint64_t var1;\n\nvar1 = a1 == 0 ? stdout : stderr;\nreturn var1;\n"
    );
    let listed = "FILE *var1, *var2, *var3, var4;\n\nif (a1 == 0) {\n  var1 = var2;\n} else {\n  var1 = var3;\n}\nreturn var1;\n";
    assert_eq!(
        select_statements(listed, "uint64_t", &[]),
        "FILE *var1, *var2, *var3, var4;\n\nvar1 = a1 == 0 ? var2 : var3;\nreturn var1;\n"
    );
    let unlike = listed.replace("= var3", "= var4");
    assert_eq!(select_statements(&unlike, "uint64_t", &[]), unlike);
    let bare = "\nif (a1 == 0) {\n  var1 = stdout;\n} else {\n  var1 = stderr;\n}\n";
    assert_eq!(select_statements(bare, "uint64_t", &[]), bare);
    let expr = "uint32_t r1;\n\nif (a1 == 0) {\n  r1 = a1 + a2;\n} else {\n  r1 = a1 + a3;\n}\nreturn r1;\n";
    assert_eq!(select_statements(expr, "uint64_t", &[]), expr);
}

/// A select between a field and that field with one bit updated, under
/// the opposite comparison, is the `if` of the bit. A later read of the
/// temporary keeps the select.
#[test]
fn a_complementary_bit_is_an_if() {
    let text = "uint32_t r3;\n\nr3 = (a2 != 8 ? (a2 == 8 ? a1->field_0xc & 0xffffefff : a1->field_0xc) | 0x1000 : (a2 == 8 ? a1->field_0xc & 0xffffefff : a1->field_0xc));\na1->field_0xc = r3;\n";
    assert_eq!(
        select_statements(text, "uint64_t", &[]),
        "uint32_t r3;\n\nif (a2 != 8) {\n  a1->field_0xc = (uint32_t)(a1->field_0xc | 0x1000);\n} else {\n  a1->field_0xc = (uint32_t)(a1->field_0xc & 0xffffefff);\n}\n"
    );
    let clear = "uint32_t r1;\n\nr1 = (a2 != 1 ? (a2 == 1 ? a1->field_0x4 | a4 : a1->field_0x4) & (a4 ^ 0xffffffff) : (a2 == 1 ? a1->field_0x4 | a4 : a1->field_0x4));\na1->field_0x4 = r1;\nr1 = 0;\n";
    assert_eq!(
        select_statements(clear, "uint64_t", &[]),
        "uint32_t r1;\n\nif (a2 != 1) {\n  a1->field_0x4 = (uint32_t)(a1->field_0x4 & (a4 ^ 0xffffffff));\n} else {\n  a1->field_0x4 = (uint32_t)(a1->field_0x4 | a4);\n}\nr1 = 0;\n"
    );
    let direct = "uint32_t r3;\n\nr3 = (a2 != 8 ? a1->field_0xc | 0x1000 : a1->field_0xc & 0xffffefff);\na1->field_0xc = (a2 != 8 ? a1->field_0xc | 0x1000 : a1->field_0xc & 0xffffefff);\n";
    assert_eq!(
        select_statements(direct, "uint64_t", &[]),
        "uint32_t r3;\n\nif (a2 != 8) {\n  a1->field_0xc = (uint32_t)(a1->field_0xc | 0x1000);\n} else {\n  a1->field_0xc = (uint32_t)(a1->field_0xc & 0xffffefff);\n}\n"
    );
    let direct_clear = "uint32_t r1;\n\nr1 = (a2 != 1 ? a1->field_0x4 & (a4 ^ 0xffffffff) : a1->field_0x4 | a4);\na1->field_0x4 = r1;\nr1 = 0;\n";
    assert_eq!(
        select_statements(direct_clear, "uint64_t", &[]),
        "uint32_t r1;\n\nif (a2 != 1) {\n  a1->field_0x4 = (uint32_t)(a1->field_0x4 & (a4 ^ 0xffffffff));\n} else {\n  a1->field_0x4 = (uint32_t)(a1->field_0x4 | a4);\n}\nr1 = 0;\n"
    );
    let reread = "uint32_t r3;

r3 = (r3 != 8 ? a1->field_0xc | 0x1000 : a1->field_0xc & 0xffffefff);
a1->field_0xc = (r3 != 8 ? a1->field_0xc | 0x1000 : a1->field_0xc & 0xffffefff);
";
    assert_eq!(select_statements(reread, "uint64_t", &[]), reread);
    let unrelated = "uint32_t r3;\n\nr3 = (a2 != 8 ? a1->field_0xc | 0x1000 : a1->field_0xc & 0xff);\na1->field_0xc = r3;\n";
    assert_eq!(select_statements(unrelated, "uint64_t", &[]), unrelated);
    let live = "uint32_t r3;\n\nr3 = (a2 != 8 ? (a2 == 8 ? a1->field_0xc & 0xffffefff : a1->field_0xc) | 0x1000 : (a2 == 8 ? a1->field_0xc & 0xffffefff : a1->field_0xc));\na1->field_0xc = r3;\nreturn r3;\n";
    assert_eq!(select_statements(live, "uint64_t", &[]), live);
    let branched = "uint32_t r3;\n\nr3 = (a2 != 8 ? (a2 == 8 ? a1->field_0xc & 0xffffefff : a1->field_0xc) | 0x1000 : (a2 == 8 ? a1->field_0xc & 0xffffefff : a1->field_0xc));\na1->field_0xc = r3;\nif (a3) {\n  r3 = a4;\n}\nreturn r3;\n";
    assert_eq!(select_statements(branched, "uint64_t", &[]), branched);
    let called = "uint32_t r3;\n\nr3 = (next() != 8 ? (next() == 8 ? a1->field_0xc & 0xffffefff : a1->field_0xc) | 0x1000 : (next() == 8 ? a1->field_0xc & 0xffffefff : a1->field_0xc));\na1->field_0xc = r3;\n";
    assert_eq!(select_statements(called, "uint64_t", &[]), called);
    let spun = "uint32_t r3;\n\nwhile (a3) {\n  consume(r3);\n  r3 = (a2 != 8 ? (a2 == 8 ? a1->field_0xc & 0xffffefff : a1->field_0xc) | 0x1000 : (a2 == 8 ? a1->field_0xc & 0xffffefff : a1->field_0xc));\n  a1->field_0xc = r3;\n}\n";
    assert_eq!(select_statements(spun, "uint64_t", &[]), spun);
    let indexed = "uint32_t r3;\n\nr3 = (a2 != 8 ? (a2 == 8 ? table[r3] & 0xffffefff : table[r3]) | 0x1000 : (a2 == 8 ? table[r3] & 0xffffefff : table[r3]));\ntable[r3] = r3;\n";
    assert_eq!(select_statements(indexed, "uint64_t", &[]), indexed);
    let escaped = "uint32_t local_c;\n\nescape(&local_c);\nlocal_c = (a2 != 8 ? (a2 == 8 ? a1->field_0xc & 0xffffefff : a1->field_0xc) | 0x1000 : (a2 == 8 ? a1->field_0xc & 0xffffefff : a1->field_0xc));\na1->field_0xc = local_c;\n";
    assert_eq!(select_statements(escaped, "uint64_t", &[]), escaped);
    let wide = "uint64_t r3;\n\nr3 = (a2 != 8 ? (a2 == 8 ? a1->field_0xc & 0xffffefff : a1->field_0xc) | 0x1000 : (a2 == 8 ? a1->field_0xc & 0xffffefff : a1->field_0xc));\na1->field_0xc = r3;\n";
    assert_eq!(
        select_statements(wide, "uint64_t", &[]),
        "uint64_t r3;\n\nif (a2 != 8) {\n  a1->field_0xc = (uint64_t)(a1->field_0xc | 0x1000);\n} else {\n  a1->field_0xc = (uint64_t)(a1->field_0xc & 0xffffefff);\n}\n"
    );
}

/// Break copies, redundant return guards, preassigned `if`/`else` stores,
/// and duplicated `else` arms fold into their single-statement forms.
#[test]
fn break_copies_and_split_branches_fold() {
    let break_copy = "if (a1 == 0) {\n  var1 = a2;\n  break;\n}\nvar1 = a2;\n";
    assert_eq!(
        select_statements(break_copy, "uint64_t", &[]),
        "var1 = a2;\nif (a1 == 0) {\n  break;\n}\n"
    );
    let red_ret = "if (a1 != 0) {\n  sub_1(a1);\n  return 0;\n}\nreturn 0;\n";
    assert_eq!(
        select_statements(red_ret, "uint64_t", &[]),
        "if (a1 != 0) {\n  sub_1(a1);\n}\nreturn 0;\n"
    );
    let pre_if = "var1 = 0;\nif (a1 != 0) {\n  sub_1(a1);\n  var1 = a2;\n}\nreturn var1;\n";
    assert_eq!(
        select_statements(pre_if, "uint64_t", &[]),
        "if (a1 != 0) {\n  sub_1(a1);\n  var1 = a2;\n} else {\n  var1 = 0;\n}\nreturn var1;\n"
    );
    let pre_call = "// signature: uint64_t f(uint64_t a2)\nuint64_t var1;\n\nvar1 = a2;\nif (a2 != 0) {\n  var1 = sub_1(var1);\n}\nreturn var1;\n";
    assert_eq!(
        select_statements(pre_call, "uint64_t", &[]),
        "// signature: uint64_t f(uint64_t a2)\nuint64_t var1;\n\nif (a2 != 0) {\n  var1 = sub_1(a2);\n} else {\n  var1 = 0;\n}\nreturn var1;\n"
    );
    let narrow_call = "// signature: uint64_t f(uint64_t a2)\nuint8_t local_8;\n\nlocal_8 = a2;\nif (a2 != 0) {\n  local_8 = sub_1(local_8);\n}\nreturn local_8;\n";
    assert_eq!(select_statements(narrow_call, "uint64_t", &[]), narrow_call);
    let pointer_call = "// signature: uint64_t f(uint64_t a2)\nchar *var1;\n\nvar1 = a2;\nif (a2 != 0) {\n  var1 = sub_1(var1);\n}\nreturn var1;\n";
    assert_eq!(
        select_statements(pointer_call, "uint64_t", &[]),
        pointer_call
    );
    let float_call = "// signature: double f(double a2)\ndouble var1;\n\nvar1 = a2;\nif (a2 != 0) {\n  var1 = sub_1(var1);\n}\nreturn var1;\n";
    assert_eq!(select_statements(float_call, "uint64_t", &[]), float_call);
    let shared_ret = "if (a1 == 0) {\n  sub_1(a2);\n  return var1;\n}\nsub_2(a2);\nreturn var1;\n";
    assert_eq!(
        select_statements(shared_ret, "uint64_t", &[]),
        "if (a1 == 0) {\n  sub_1(a2);\n} else {\n  sub_2(a2);\n}\nreturn var1;\n"
    );
    let dup = "if (a1 != 0) {\n  if (a2 > 0 && a2 < 9) {\n    g32_1000 = a2;\n  } else {\n    sub_1(a1);\n  }\n} else {\n  sub_1(a1);\n}\n";
    assert_eq!(
        select_statements(dup, "uint64_t", &[]),
        "if ((a1 != 0) && (a2 > 0 && a2 < 9)) {\n  g32_1000 = a2;\n} else {\n  sub_1(a1);\n}\n"
    );
}
