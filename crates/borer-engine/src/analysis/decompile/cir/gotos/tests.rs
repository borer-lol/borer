//! Tests of the jump folding.

use super::super::{StmtKind, build, print};
use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};

/// Folds a body's text and prints it back.
///
/// # Arguments
///
/// * `text` - The structurer's text.
fn folded(text: &str) -> String {
    folded_past(text, &BTreeSet::new())
}

/// Folds a body's text, knowing which blocks end in a call that never
/// returns, and prints it back.
///
/// # Arguments
///
/// * `text` - The structurer's text.
/// * `ends` - The start addresses of those blocks.
fn folded_past(text: &str, ends: &BTreeSet<u64>) -> String {
    let mut body = build(text);
    super::fold_jumps(&mut body, ends, super::Tails::Copied);
    print(&body)
}

/// A jump to the label after it is dropped, and the label with it.
#[test]
fn a_jump_to_the_next_label_goes() {
    let got = folded("if (a1 != 0) {\n  a2 = 1;\n  goto L_10;\n}\nL_10:\nreturn a2;\n");
    assert_eq!(got, "if (a1 != 0) {\n  a2 = 1;\n}\nreturn a2;\n");
}

/// A conditional jump over a run is an `if` around it.
#[test]
fn a_jump_over_a_run_is_an_if() {
    let got = folded("if (a1 == 0) goto L_10;\na2 = 1;\nf(a2);\nL_10:\nreturn a2;\n");
    assert_eq!(got, "if (a1 != 0) {\n  a2 = 1;\n  f(a2);\n}\nreturn a2;\n");
}

/// A jump out of a loop is `break`, and one to its end `continue`.
#[test]
fn jumps_out_of_a_loop_are_break_and_continue() {
    let got = folded(
        "while (1) {\n  if (a1 == 0) goto L_20;\n  if (a2 == 0) goto L_10;\n  f(a1);\n  L_10:\n}\nL_20:\nreturn 0;\n",
    );
    assert_eq!(
        got,
        "while (1) {\n  if (a1 == 0) break;\n  if (a2 == 0) continue;\n  f(a1);\n}\nreturn 0;\n"
    );
}

/// The run in front of a label that a nested arm jumps to moves into
/// the arms that fall out, copied into each.
#[test]
fn a_shared_tail_moves_into_the_arms() {
    let got = folded(
        "if (a1 != 0) {\n  a2 = g();\n  if (a2 != 0) {\n    h(a2);\n    goto L_10;\n  }\n}\nlog(a1);\nL_10:\na3 = 1;\nL_20:\nf(a3);\nif (a4 != 0) goto L_20;\nreturn 0;\n",
    );
    assert_eq!(
        got,
        "if (a1 != 0) {\n  a2 = g();\n  if (a2 != 0) {\n    h(a2);\n  } else {\n    log(a1);\n  }\n} else {\n  log(a1);\n}\na3 = 1;\ndo {\n  f(a3);\n} while (a4 != 0);\nreturn 0;\n"
    );
}

/// A jump to where control goes anyway keeps the effect of its guard:
/// `if (a1++ != 0) continue;` at a loop's end still counts.
#[test]
fn a_dropped_jump_keeps_its_guards_effect() {
    let got = folded(
        "while (a1 < 3) {
  if (a1++ != 0) continue;
}
return a1;
",
    );
    assert!(got.contains("a1++"), "{got}");
}

/// A run after a `while (1)` whose `break` leaves a `__try` stays after
/// the loop: in front of that `break` it would run before the
/// `__finally`, and under the region's handler.
#[test]
fn a_loop_exit_run_stays_out_of_a_guarded_region() {
    let got = folded(
        "while (1) {\n  __try {\n    if (a1 == 0) break;\n    if (a2 == 0) goto L_10;\n  } __finally {\n    z();\n  }\n}\ny();\nL_10:\nreturn 0;\n",
    );
    let (y, z) = (got.find("y();"), got.find("z();"));
    assert!(matches!((y, z), (Some(y), Some(z)) if y > z), "{got}");
}

/// The run after a `while (1)` that only its `break` reaches moves in
/// front of the `break`, and the loop's other exit to the label after
/// that run is a `break` too.
#[test]
fn a_loop_exit_run_moves_in_front_of_its_break() {
    let got = folded(
        "while (1) {\n  if (a1 == 0) break;\n  if (a2 == 0) goto L_10;\n  a1 -= 1;\n}\nf(a1);\nL_10:\ng(a2);\nL_20:\nh();\nif (a3 != 0) goto L_20;\nreturn 0;\n",
    );
    assert_eq!(
        got,
        "while (1) {\n  if (a1 == 0) {\n    f(a1);\n    break;\n  }\n  if (a2 == 0) break;\n  a1 -= 1;\n}\ng(a2);\ndo {\n  h();\n} while (a3 != 0);\nreturn 0;\n"
    );
}

/// A line the tree could not read may break out of its loop, so the
/// code after the loop is not dead.
#[test]
fn a_raw_break_keeps_the_code_after_its_loop() {
    let text = "while (1) {\n  if (a1 != 0 /* note */) break;\n  a1 += 1;\n}\nf(a1);\nreturn 0;\n";
    assert_eq!(folded(text), text);
}

/// A block one jump reaches and nothing falls into moves to the jump.
#[test]
fn a_block_one_jump_reaches_moves_there() {
    let got = folded(
        "if (a1 != 0) {\n  if (a2 == 0) goto L_10;\n  f(a2);\n}\nreturn 1;\nL_10:\ng(a1);\nreturn 2;\n",
    );
    assert_eq!(
        got,
        "if (a1 != 0) {\n  if (a2 == 0) {\n    g(a1);\n    return 2;\n  }\n  f(a2);\n}\nreturn 1;\n"
    );
}

/// A short returning tail several jumps reach is copied to each.
#[test]
fn a_short_return_tail_is_copied() {
    let got = folded(
        "if (a1 == 0) goto L_10;\nf(a1);\nif (a2 == 0) goto L_10;\ng(a2);\nreturn 0;\nL_10:\nh();\nreturn -1;\n",
    );
    assert!(!got.contains("goto"), "{got}");
}

/// The run after an `else if` chain whose last arm jumps past it moves
/// into the chain's missing `else`, not into the arm that returns.
#[test]
fn a_chain_without_else_takes_the_run_as_its_else() {
    let got = folded(
        "if (a1 == 1) {
  f(1);
  return 1;
} else if (a1 == 2) {
  f(2);
  goto L_10;
}
f(3);
L_10:
return 0;
",
    );
    assert_eq!(
        got,
        "if (a1 == 1) {
  f(1);
  return 1;
} else if (a1 == 2) {
  f(2);
} else {
  f(3);
}
return 0;
"
    );
}

/// An inner loop's jump to the outer loop's next round is its `break`
/// once the outer loop's own `break` returns in place.
#[test]
fn a_break_to_a_return_returns_in_place() {
    let got = folded(
        "L_10:
while (1) {
  f();
  while (1) {
    if (a1 == 0) goto L_10;
    if (g() != 0) break;
  }
  break;
}
return a2;
",
    );
    assert_eq!(
        got,
        "while (1) {
  f();
  while (1) {
    if (a1 == 0) break;
    if (g() != 0) {
      return a2;
    }
  }
}
"
    );
}

/// A run a later jump goes back to is a loop.
#[test]
fn a_jump_back_is_a_loop() {
    let got = folded("L_10:\na1 += 1;\nif (a1 < 10) goto L_10;\nreturn a1;\n");
    assert_eq!(got, "do {\n  a1 += 1;\n} while (a1 < 10);\nreturn a1;\n");
}

/// Checks a body folds to itself, alone and after an `if` the fold first
/// writes as a ladder.
///
/// The ladder takes one round, so a fold that never settles, two rules
/// undoing each other until the rounds run out, ends on the other text in
/// one of the two.
///
/// # Arguments
///
/// * `text` - The structurer's text, already folded.
fn settled(text: &str) {
    assert_eq!(folded(text), text);
    let got = folded(&format!(
        "if (a8 != 0) {{\n  if (a9 != 0) {{\n    z9();\n  }}\n}} else {{\n  w9();\n}}\n{text}"
    ));
    let ladder = "if (a8 == 0) {\n  w9();\n} else if (a9 != 0) {\n  z9();\n}\n";
    assert_eq!(got, format!("{ladder}{text}"));
}

/// Checks a run after an `if` stays when a jump past it sits in a `switch`.
///
/// The `switch` has no `default`, so it has no place for a copy: copied
/// into both arms the run would leave the jump, and the statement both
/// arms end with would move back out.
#[test]
fn a_run_stays_after_a_switch_that_cannot_hold_it() {
    settled(
        "if (a1 != 0) {\n  f();\n  switch (a2) {\n  case 1: {\n    g();\n    goto L_10;\n  }\n  case 2: {\n    h();\n    break;\n  }\n  }\n} else {\n  k();\n}\ns();\nL_10:\nt();\n",
    );
}

/// Checks a lone `break` after an `if` stays when a jump past it sits in a
/// loop.
///
/// The run breaks, so the loop cannot take it in front of its own `break`:
/// copied into both arms it would leave the jump, and the `break` both arms
/// end with would move back out.
#[test]
fn a_break_stays_after_a_loop_that_cannot_hold_it() {
    settled(
        "while (1) {\n  if (a1 != 0) {\n    f();\n    while (1) {\n      if (a2 == 0) goto L_10;\n      g();\n      if (a3 != 0) break;\n    }\n  } else {\n    k();\n  }\n  break;\n  L_10:\n  x();\n}\n",
    );
    settled(
        "while (a0 != 0) {\n  if (a1 != 0) {\n    f();\n    while (1) {\n      if (a2 != 0) goto L_10;\n      if (a3 != 0) break;\n      g();\n    }\n  } else {\n    k();\n  }\n  break;\n  L_10:\n  t();\n}\n",
    );
}

/// Checks a run after an `if` stays when a jump past it sits in a loop
/// that breaks from inside a guarded region.
///
/// In front of that `break` the run would run under the region's handler,
/// so the loop takes no run: copied into both arms it would leave the
/// jump, and the statement both arms end with would move back out.
#[test]
fn a_run_stays_after_a_loop_that_breaks_from_a_try() {
    settled(
        "while (a0 != 0) {\n  if (a1 != 0) {\n    f();\n    while (1) {\n      __try {\n        if (a3 != 0) break;\n      } __finally {\n        z();\n      }\n      if (a2 != 0) goto L_10;\n      g();\n    }\n  } else {\n    k();\n  }\n  x();\n  L_10:\n  t();\n}\n",
    );
    settled(
        "if (a5 != 0) {\n  while (1) {\n    __try {\n      if (a1 == 0) break;\n      if (a2 == 0) goto L_10;\n    } __finally {\n      z();\n    }\n  }\n} else {\n  w();\n}\nv();\nL_10:\nreturn 0;\n",
    );
}

/// Checks a run that breaks or continues stays after an `if` when the
/// jump past it sits in a `switch` that breaks.
///
/// In front of the `switch`'s `break`s the run's own `break` or `continue`
/// would leave the `switch` instead of the loop.
#[test]
fn a_loose_run_stays_after_a_switch_that_breaks() {
    settled(
        "while (a0 != 0) {\n  if (a1 != 0) {\n    f();\n    switch (a2) {\n    case 1: {\n      g();\n      goto L_10;\n    }\n    case 2: {\n      h();\n      break;\n    }\n    default: {\n      m();\n      break;\n    }\n    }\n  } else {\n    k();\n  }\n  break;\n  L_10:\n  t();\n}\n",
    );
    settled(
        "while (a0 != 0) {\n  if (a1 != 0) {\n    f();\n    switch (a2) {\n    case 1: {\n      g();\n      goto L_10;\n    }\n    case 2: {\n      h();\n      break;\n    }\n    default: {\n      m();\n      break;\n    }\n    }\n  } else {\n    k();\n  }\n  continue;\n  L_10:\n  t();\n}\n",
    );
}

/// Checks a run after an `if` stays when a jump past it sits in a
/// `switch` an arm of which breaks from inside a guarded region.
///
/// In front of that `break` the run would run under the region's handler,
/// so the `switch` takes no run.
#[test]
fn a_run_stays_after_a_switch_that_breaks_from_a_try() {
    settled(
        "while (a0 != 0) {\n  if (a1 != 0) {\n    f();\n    switch (a2) {\n    case 1: {\n      g();\n      goto L_10;\n    }\n    default: {\n      __try {\n        if (a3 != 0) break;\n      } __finally {\n        z();\n      }\n      h();\n      break;\n    }\n    }\n  } else {\n    k();\n  }\n  x();\n  L_10:\n  t();\n}\n",
    );
}

/// Builds a chain of nested `switch`es, each jumping to its own label,
/// followed by a run to each label that the moving rule refuses.
///
/// The run to the first label is empty and every later one holds the
/// label before it.
///
/// # Arguments
///
/// * `depth` - How many `switch`es.
/// * `arms` - Writes the arms of one `switch`, given its indent, the text
///   of the next `switch` and its own label.
fn chain(depth: usize, arms: &dyn Fn(&str, &str, &str) -> String) -> String {
    let mut text = format!("{}f();\n", "  ".repeat(depth));
    for j in (0..depth).rev() {
        let pad = "  ".repeat(j);
        let label = format!("L_{:x}", j + 0x100);
        text = format!(
            "{pad}switch (a1) {{\n{}{pad}}}\n",
            arms(&pad, &text, &label)
        );
    }
    let tail: String = (0..depth)
        .map(|j| format!("L_{:x}:\nx();\n", j + 0x100))
        .collect();
    text + tail.as_str()
}

/// Runs the moving rule once over every list of a chain of `switch`es.
///
/// Checks the outer `switch` reaches every label past a structure that
/// takes only a plain run, and that every run stays.
///
/// # Arguments
///
/// * `text` - The chain ([`chain`]).
/// * `depth` - How many `switch`es it holds.
///
/// # Returns
///
/// How many times a structure was read ([`super::takes`]) and how many
/// times a statement was ([`super::stops`]).
fn read_chain(text: &str, depth: usize) -> (usize, usize) {
    let mut body = build(text);
    assert_eq!(super::goto_count(&body.stmts), depth, "{text}");
    let ends = BTreeSet::new();
    let facts = super::Facts {
        refs: BTreeMap::new(),
        ends: &ends,
        sets: &body.prov,
    };
    let labels: BTreeMap<_, _> = body
        .stmts
        .iter()
        .filter_map(|s| {
            if let StmtKind::Label(l) = s.kind {
                Some((l, super::Reach::Plain))
            } else {
                None
            }
        })
        .collect();
    assert_eq!(labels.len(), depth, "{text}");
    let outer = body
        .stmts
        .iter()
        .find(|s| matches!(s.kind, StmtKind::Switch { .. }));
    assert_eq!(outer.map(|s| super::ways(s, &facts)), Some(labels));
    super::TAKES.with(|n| n.set(0));
    super::STOPS.with(|n| n.set(0));
    let mut waits = false;
    let moved = super::walk(&mut body.stmts, &mut |list, cx| {
        super::sinks(list, cx, &facts, &mut super::Sink::Whole(&mut waits))
    });
    assert!(!moved, "{}", print(&body));
    (super::TAKES.with(Cell::get), super::STOPS.with(Cell::get))
}

/// Checks the moving rule reads each `switch` of a chain once for each
/// structure holding it, not once for each label the chain jumps to, and
/// each statement once for each such structure.
///
/// In one chain every `switch` sits in the first arm of the one before,
/// in the other in the last arm, where whether it stops tells whether the
/// one before does: read from the top, each `switch` read the rest of the
/// chain again.
#[test]
fn a_chain_of_switches_is_read_once_per_structure() {
    const DEPTH: usize = 190;
    let first = chain(DEPTH, &|pad, inner, label| {
        format!(
            "{pad}case 1: {{\n{inner}{pad}}}\n{pad}case 2: break;\n{pad}default: goto {label};\n"
        )
    });
    let last = chain(DEPTH, &|pad, inner, label| {
        format!("{pad}case 1: goto {label};\n{pad}default: {{\n{inner}{pad}}}\n")
    });
    for text in [first, last] {
        let (structures, statements) = read_chain(&text, DEPTH);
        assert!(structures <= DEPTH * DEPTH, "{structures} structure reads");
        assert!(
            statements <= 3 * DEPTH * DEPTH,
            "{statements} statement reads"
        );
    }
}

/// Once the last jump goes, common statements still move out of the
/// arms, but the loop is never surveyed for jumps over a run.
#[test]
fn a_loop_without_jumps_still_hoists_common_statements() {
    super::TAKES.with(|n| n.set(0));
    let got = folded(
        "goto L_10;\nL_10:\nwhile (1) {\n  if (a1) {\n    f();\n    h();\n  } else {\n    g();\n    h();\n  }\n  if (a2) break;\n}\nreturn 0;\n",
    );
    assert_eq!(
        got,
        "while (1) {\n  if (a1) {\n    f();\n  } else {\n    g();\n  }\n  h();\n  if (a2) break;\n}\nreturn 0;\n"
    );
    assert_eq!(super::TAKES.with(Cell::get), 0);
}

/// A nested arm loses its unused label and keeps a statement besides its comment.
#[test]
fn nested_arms_keep_one_statement_besides_comments() {
    let got = folded(concat!(
        "if (a1) {\n  if (a2) {\n    L_20:\n    f();\n    h();\n    // left\n",
        "  } else {\n    f();\n    // right\n    h();\n  }\n}\n",
    ));
    assert_eq!(
        got,
        concat!(
            "if (a1) {\n  if (a2) {\n    f();\n    // left\n",
            "  } else {\n    f();\n    // right\n  }\n  h();\n}\n",
        )
    );
}

/// A guarded jump changed to a `continue` in one round flips in a later one.
#[test]
fn a_new_continue_flips_across_a_comment() {
    let got = folded(
        "L_10:\nwhile (1) {\n  f();\n  if (a1 != 0) goto L_10;\n  // exit\n  break;\n}\nreturn 0;\n",
    );
    assert_eq!(
        got,
        "while (1) {\n  f();\n  if (a1 == 0) break;\n  // exit\n}\nreturn 0;\n"
    );
}

/// A cancelled request folds no jump.
#[test]
fn a_cancelled_fold_leaves_the_jumps() {
    let text = "if (a1 == 0) goto L_10;\na2 = 1;\nL_10:\nreturn a2;\n";
    let cut = crate::cancel::Cancel::new();
    cut.raise();
    assert_eq!(cut.within(|| folded(text)), text);
}

/// A run a jump from outside enters past its start keeps its label.
#[test]
fn a_run_entered_from_outside_stays() {
    let got = folded(
        "if (a1 == 0) goto L_10;\nf(a1);\nL_20:\ng(a1);\nL_10:\nh(a1);\nif (a2 != 0) goto L_20;\nreturn 0;\n",
    );
    assert!(got.contains("L_20:"), "{got}");
}

/// A loop body that ends `if (c) continue; break;` tests the `break`.
#[test]
fn a_closing_continue_flips_into_its_break() {
    let got = folded("while (1) {\n  f();\n  if (a1 != 0) continue;\n  break;\n}\nreturn 0;\n");
    assert_eq!(
        got,
        "while (1) {\n  f();\n  if (a1 == 0) break;\n}\nreturn 0;\n"
    );
}

/// A block that ends in a call the binary never returns from moves to
/// its one jump, and the stack protector's failure call ends nothing.
#[test]
fn a_call_that_never_returns_ends_its_block() {
    let shape = |call: &str| {
        format!(
            "if (a3 != 0) goto L_20;
if (a2 != 0) {{
  if (a1 == 0) goto L_10;
  h();
}}
return 0;
L_10:
f(a1);
{call}();
L_20:
g();
"
        )
    };
    let run = folded_past;
    let ends: BTreeSet<u64> = [0x10].into_iter().collect();
    assert!(!run(&shape("abort"), &ends).contains("goto"));
    assert!(run(&shape("abort"), &BTreeSet::new()).contains("goto"));
    assert!(run(&shape("__stack_chk_fail"), &ends).contains("goto"));
}

/// An error path two checks share, ending in a call that never
/// returns, is a guard after each check.
///
/// The main path is then at the function's level. With the call not
/// known to end its path, a tail longer than
/// [`super::early::EARLY_TAIL_MAX`], or the stack protector's failure call,
/// the checks stay nested. An `if` whose body ends in the call is the
/// guard already and stays, and a body that ends in a call or in a loop
/// with no way out takes no copy.
#[test]
fn a_shared_error_call_is_a_guard_per_check() {
    let shape = |tail: &str| {
        format!(
            "if (a1 < 0) goto L_10;
f();
if (a2 < 0) goto L_10;
g(1);
g(2);
g(3);
return 1;
L_10:
{tail}"
        )
    };
    let run = folded_past;
    let ends: BTreeSet<u64> = [0x10].into_iter().collect();
    assert_eq!(
        run(&shape("h();\nabort();\n"), &ends),
        "if (a1 < 0) {
  h();
  abort();
}
f();
if (a2 < 0) {
  h();
  abort();
}
g(1);
g(2);
g(3);
return 1;
"
    );
    let nested = |tail: &str| {
        format!(
            "if (a1 >= 0) {{
  f();
  if (a2 >= 0) {{
    g(1);
    g(2);
    g(3);
    return 1;
  }}
}}
{tail}"
        )
    };
    let kept = |tail: &str, ends: &BTreeSet<u64>| {
        assert_eq!(run(&shape(tail), ends), nested(tail));
    };
    kept("h();\nabort();\n", &BTreeSet::new());
    kept("h(1);\nh(2);\nh(3);\nabort();\n", &ends);
    kept("h();\n__stack_chk_fail();\n", &ends);
    let guard = "if (a1 == 0) {\n  h(1);\n  h(2);\n  h(3);\n  abort();\n}\nreturn a1;\n";
    assert_eq!(
        run(
            "if (a1 != 0) goto L_20;\nL_10:\nh(1);\nh(2);\nh(3);\nabort();\nL_20:\nreturn a1;\n",
            &ends
        ),
        guard
    );
    for spin in [
        "for (a3 = 0; 1; a3 += 1) {\n    work(a3);\n  }",
        "while (1) {\n    work();\n  }",
    ] {
        let looped = format!("if (a1 >= 0) {{\n  f();\n  g(1);\n  {spin}\n}}\nh();\nabort();\n");
        let labelled = looped.replace("}\nh();", "}\nL_10:\nh();");
        assert_eq!(run(&labelled, &ends), looped);
    }
    let calls = "if (a1 >= 0) {\n  f();\n  g(1);\n  g(2);\n  g(3);\n}\nh();\nabort();\n";
    assert_eq!(
        run(
            "if (a1 < 0) goto L_10;\nf();\ng(1);\ng(2);\ng(3);\nL_10:\nh();\nabort();\n",
            &ends
        ),
        calls
    );
}

/// Drops the jumps to where control goes anyway the way [`super::falls`]
/// did before it moved the kept statements down in one pass: one removal
/// at a time.
///
/// # Arguments
///
/// * `list` - The statements, rewritten in place.
/// * `cx` - What surrounds them.
fn falls_by_removal(list: &mut Vec<super::Stmt>, cx: &super::Cx) -> bool {
    let mut changed = false;
    let mut k = 0;
    while k < list.len() {
        let quiet = || {
            if let StmtKind::Guard { cond, .. } = &list[k].kind {
                !super::has_effect(cond)
            } else {
                true
            }
        };
        let fall = match super::word(&list[k]) {
            Some(StmtKind::Goto(l)) => super::lead(list, k + 1, &cx.after).reaches(*l),
            Some(StmtKind::Continue) => super::lead(list, k + 1, &cx.after).round,
            Some(_) | None => false,
        };
        if fall && quiet() {
            list.remove(k);
            changed = true;
        } else {
            k += 1;
        }
    }
    changed
}

/// One pass drops the jumps that removing them one at a time dropped.
///
/// The lists are seeded: jumps, guarded jumps, labels and statements, under
/// ends that go nowhere, to a label, or to a jump and the next round.
#[test]
fn one_pass_drops_the_jumps_removal_dropped() {
    use crate::analysis::decompile::verify::Rng;
    const LINES: [&str; 11] = [
        "goto L_10;",
        "goto L_20;",
        "L_10:",
        "L_20:",
        "if (a1 != 0) goto L_10;",
        "if (f() != 0) goto L_20;",
        "continue;",
        "if (a1 == 0) continue;",
        "a2 = 1;",
        "// note",
        "return a2;",
    ];
    let ends = [
        super::Lead::default(),
        super::Lead {
            labels: vec![super::Label(0x10)],
            jump: None,
            round: false,
        },
        super::Lead {
            labels: Vec::new(),
            jump: Some(super::Label(0x20)),
            round: true,
        },
    ];
    let mut draw = Rng(0x6661_6c6c);
    let mut dropped = 0;
    for _ in 0..2000 {
        let text: String = (0..draw.below(12))
            .map(|_| format!("{}\n", LINES[draw.below(LINES.len())]))
            .collect();
        let cx = super::Cx {
            after: ends[draw.below(ends.len())].clone(),
            frames: Vec::new(),
        };
        let mut one_pass = build(&text).stmts;
        let mut removed = one_pass.clone();
        let changed = super::falls(&mut one_pass, &cx);
        assert_eq!(changed, falls_by_removal(&mut removed, &cx), "{text}");
        assert_eq!(one_pass, removed, "{text}");
        dropped += usize::from(changed);
    }
    assert!(
        dropped > 200,
        "{dropped} lists lost a jump: the inputs test too little"
    );
}

/// Dropping the jumps to where control goes anyway takes time linear in
/// the statements.
///
/// Each jump went by a removal that moved every statement after it, so a
/// list of many such jumps took the square of its length. Eight times the
/// statements now take about eight times the time, where the removals
/// took sixty-four. The bound, thirty-two, leaves room for a busy machine,
/// and a pause of it in one run is forgiven, as growth shows in all three.
#[test]
fn dropping_many_jumps_takes_linear_time() {
    /// Jumps in the shorter list.
    const JUMPS: usize = 4000;
    let timed = |n: usize| {
        let text: String = (0..n)
            .map(|k| format!("goto L_{k:x};\nL_{k:x}:\n"))
            .collect();
        let mut list = build(&text).stmts;
        #[expect(
            clippy::disallowed_methods,
            reason = "the test bounds the time a long list takes"
        )]
        let started = std::time::Instant::now();
        assert!(super::falls(&mut list, &super::Cx::default()));
        let took = started.elapsed();
        assert_eq!(list.len(), n, "every jump goes, every label stays");
        took
    };
    let runs = [(); 3].map(|()| (timed(JUMPS), timed(8 * JUMPS)));
    assert!(
        runs.iter()
            .any(|(short, long)| *long <= *short * 32 + std::time::Duration::from_millis(100)),
        "{JUMPS} and {} jumps took {runs:?}",
        8 * JUMPS
    );
}

/// Writes a drawn run of statements: values, calls, returns, jumps to three
/// labels, and arms and loops holding more of them.
///
/// # Arguments
///
/// * `draw` - The generator.
/// * `depth` - The nesting depth.
/// * `out` - Receives the text.
fn drawn_run(draw: &mut crate::analysis::decompile::verify::Rng, depth: usize, out: &mut String) {
    let pad = "  ".repeat(depth);
    for _ in 0..=draw.below(4) {
        let name = draw.pick(&["a1", "a2", "a3"]);
        let to = draw.pick(&["L_10", "L_20", "L_30"]);
        match draw.below(if depth < 3 { 9 } else { 5 }) {
            0 => out.push_str(&format!("{pad}{name} = 1;\n")),
            1 => out.push_str(&format!("{pad}f({name});\n")),
            2 | 3 => out.push_str(&format!("{pad}if ({name} != 0) goto {to};\n")),
            4 => {
                out.push_str(&format!("{pad}goto {to};\n"));
                return;
            }
            5 | 6 => {
                out.push_str(&format!("{pad}if ({name} == 2) {{\n"));
                drawn_run(draw, depth + 1, out);
                out.push_str(&format!("{pad}}}\n"));
            }
            7 => {
                out.push_str(&format!("{pad}if ({name} == 3) {{\n"));
                drawn_run(draw, depth + 1, out);
                out.push_str(&format!("{pad}}} else {{\n"));
                drawn_run(draw, depth + 1, out);
                out.push_str(&format!("{pad}}}\n"));
            }
            _ => {
                out.push_str(&format!("{pad}while ({name} != 4) {{\n"));
                drawn_run(draw, depth + 1, out);
                out.push_str(&format!("{pad}}}\n"));
            }
        }
    }
}

/// Returns a `switch` whose cases jump to the first of `levels` tails, each
/// a `switch` of six cases to the next, the last one `f(a1); return 0;`.
///
/// # Arguments
///
/// * `levels` - How many tails there are.
/// * `first` - The cases of the first `switch`.
fn tail_chain(levels: usize, first: usize) -> String {
    let mut text = String::new();
    for level in 1..=levels {
        text.push_str("switch (a1) {\n");
        for case in 1..=(if level == 1 { first } else { 6 }) {
            text.push_str(&format!("case {case}: goto L_{level}0;\n"));
        }
        text.push_str(&format!("}}\nreturn 0;\nL_{level}0:\n"));
    }
    text.push_str("f(a1);\nreturn 0;\n");
    text
}

/// A chain of tails that jump on is copied where the copies fit the body's
/// bound, and undone where they leave more jumps than there were.
///
/// Level `n` is copied to `6^n` places. Three levels are 18 jumps and 258
/// copies, within the 544 the body may get, and all fold. Four levels are
/// 24 jumps, and the last would bring 1,296 copies where 640 are the bound:
/// the third level's 216 copies would leave 1,296 jumps. So the fold goes
/// back to the 24 and copies only the last level, which does not jump on,
/// to its 6 places, and 18 jumps stay.
///
/// With 20 cases in the first `switch` the four levels are 38 jumps, and
/// three of them take 860 of the 864 copies the body may get. The last
/// level needs 6, which it has once those are undone.
#[test]
fn a_chain_of_tails_is_copied_within_a_bound() {
    let three = folded(&tail_chain(3, 6));
    assert!(!three.contains("goto"), "{three}");
    assert_eq!(three.matches("f(a1);").count(), 216);
    for (first, stay) in [(6, 18), (20, 32)] {
        let four = folded(&tail_chain(4, first));
        let held = |what: &str| four.matches(what).count();
        assert_eq!(
            [held("goto"), held("f(a1);"), held("switch")],
            [stay, 6, 4],
            "{four}"
        );
    }
}

/// Writing tails once from the tree the first copy forks at gives what
/// folding the body again from its start gives.
#[test]
fn a_fork_folds_as_a_fold_from_the_start() {
    use super::{Copies, ROUNDS, Tails, Valued, fold_jumps, fold_rounds, goto_count};
    let ends = BTreeSet::new();
    let mut draw = crate::analysis::decompile::verify::Rng(0x666f_726b);
    let mut forks = 0;
    let mut spent = 0;
    for _ in 0..1500 {
        let mut text = String::new();
        drawn_run(&mut draw, 0, &mut text);
        for label in ["L_10", "L_20", "L_30"] {
            text.push_str(&format!("{label}:\n"));
            text.push_str(draw.pick(&["f(a1);\n", "a2 = 1;\n", ""]));
            text.push_str(draw.pick(&["return a2;\n", "return 0;\n", "return;\n", ""]));
        }
        let mut want = build(&text);
        let bound = Copies::of(goto_count(&want.stmts));
        let copied = Tails::Copied;
        let mut left = bound.clone();
        if fold_rounds(&mut want, &ends, copied, ROUNDS, &mut left, Valued::Watched).is_some() {
            forks += 1;
            let mut once = build(&text);
            let mut left = bound.clone();
            fold_rounds(
                &mut once,
                &ends,
                Tails::Once,
                ROUNDS,
                &mut left,
                Valued::Ignored,
            );
            fold_rounds(&mut once, &ends, copied, ROUNDS, &mut left, Valued::Ignored);
            if goto_count(&once.stmts) <= goto_count(&want.stmts) {
                want = once;
            }
        }
        let mut got = build(&text);
        fold_jumps(&mut got, &ends, Tails::Once);
        assert_eq!(got, want, "{text}");
        for rounds in 1..=4 {
            let mut body = build(&text);
            let mut left = bound.clone();
            let fork = fold_rounds(&mut body, &ends, copied, rounds, &mut left, Valued::Watched);
            let Some(mut fork) = fork else {
                continue;
            };
            body.stmts = fork.stmts;
            let once = Tails::Once;
            fold_rounds(
                &mut body,
                &ends,
                once,
                fork.rounds,
                &mut fork.copies,
                Valued::Ignored,
            );
            let mut start = build(&text);
            let mut left = bound.clone();
            fold_rounds(&mut start, &ends, once, rounds, &mut left, Valued::Ignored);
            assert_eq!(body.stmts, start.stmts, "{rounds} rounds of {text}");
            spent += usize::from(rounds > 1 && fork.rounds < rounds);
        }
    }
    assert!(spent > 0, "no body forked after its first round");
    assert!(
        forks > 100,
        "{forks} bodies forked: the inputs test too little"
    );
}
