//! Tests of the jump folding.

use super::super::{build, print};
use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};

thread_local! {
    /// How many times [`super::takes`] ran on this thread.
    pub(super) static TAKES: Cell<usize> = const { Cell::new(0) };
}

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

/// Checks the moving rule reads each `switch` of a chain once for each
/// structure holding it, not once for each label the chain jumps to.
///
/// Every `switch` sits in the first arm of the one before and jumps to its
/// own label, so reading the chain once per label would read it as many
/// times as it is deep.
#[test]
fn a_chain_of_switches_is_read_once_per_structure() {
    const DEPTH: usize = 190;
    let mut text = format!("{}f();\n", "  ".repeat(DEPTH));
    for j in (0..DEPTH).rev() {
        let pad = "  ".repeat(j);
        text = format!(
            "{pad}switch (a1) {{\n{pad}case 1: {{\n{text}{pad}}}\n{pad}case 2: break;\n{pad}default: goto L_{:x};\n{pad}}}\n",
            j + 0x100
        );
    }
    let mut body = build(&text);
    assert_eq!(super::goto_count(&body), DEPTH);
    let ends = BTreeSet::new();
    let facts = super::Facts {
        refs: BTreeMap::new(),
        ends: &ends,
        sets: &body.prov,
    };
    TAKES.with(|n| n.set(0));
    let mut waits = false;
    super::walk(&mut body.stmts, &mut |list, cx| {
        super::sinks(list, cx, &facts, &mut super::Sink::Whole(&mut waits))
    });
    let reads = TAKES.with(Cell::get);
    assert!(reads <= DEPTH * DEPTH, "{reads} reads");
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
