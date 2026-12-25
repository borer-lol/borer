//! The outcome an `if` of the text leaves standing for the `if` right after
//! it ([`Again`]).

use std::collections::BTreeSet;

use super::{Builder, Stmt, unwrapped};
use crate::analysis::decompile::cir::{
    BinOp, ExprKind, LitKind, Prov, expression, raw_taken, raw_writes, register_names, visit_expr,
};
use crate::analysis::decompile::rewrite::invert_condition;
use crate::analysis::decompile::structure::logical_operands;

/// A condition one `if` tested, which the next `if` tests again.
#[derive(Debug)]
pub(super) struct Again {
    /// The condition.
    held: String,
    /// Its negation.
    failed: String,
}

impl Again {
    /// What a part of the next condition says of this one.
    ///
    /// # Arguments
    ///
    /// * `part` - The part, unwrapped ([`unwrapped`]).
    ///
    /// # Returns
    ///
    /// Whether it is the condition (`true`) or its negation (`false`), or
    /// `None` when it is neither.
    pub(super) fn says(&self, part: &str) -> Option<bool> {
        if part == self.held {
            Some(true)
        } else {
            (part == self.failed).then_some(false)
        }
    }
}

impl Builder<'_> {
    /// The condition an `if` tested whose outcome still decides one side of
    /// the `&&` or `||` the `if` right after it tests.
    ///
    /// `if (p) { A } if (!p || q) { B }` never skips `B` without `A`. That
    /// is certain only when `p` reads registers and constants
    /// ([`steady`]), the body takes the address of none of them, and no
    /// line from the one test to the other writes one, is a label a jump
    /// enters by, or is no whole statement.
    ///
    /// # Arguments
    ///
    /// * `before` - The statement right before the second `if`.
    /// * `line` - The second `if`'s 1-based line number.
    /// * `cond` - Its condition.
    ///
    /// # Returns
    ///
    /// The first condition, or `None` when the second test is free.
    pub(super) fn again(&self, before: Option<&Stmt>, line: usize, cond: &str) -> Option<Again> {
        let Some(Stmt::If(first, ..)) = before else {
            return None;
        };
        let (_, parts) = logical_operands(unwrapped(cond))?;
        let tested = self.condition_at(*first, "if (");
        let held = unwrapped(&tested);
        let again = Again {
            held: held.to_owned(),
            failed: unwrapped(&invert_condition(held)).to_owned(),
        };
        parts.iter().find_map(|p| again.says(unwrapped(p)))?;
        let names = steady(held)?;
        let between = self
            .lines
            .get(first.checked_sub(self.base + 1)?..line.checked_sub(self.base)?)?;
        let keeps = |l: &String| {
            let whole = l.is_empty() || l.ends_with([';', '{', '}']) || l.starts_with("case ");
            (whole || l == "default:")
                && !l.starts_with("L_")
                && !names.iter().any(|n| raw_writes(l, n))
        };
        let taken = self.taken.get_or_init(|| {
            let mut out = BTreeSet::new();
            for l in self.lines {
                raw_taken(l, &mut out);
            }
            out
        });
        (between.iter().all(keeps) && names.is_disjoint(taken)).then_some(again)
    }
}

/// The registers a condition reads, when its outcome is theirs alone and
/// its negation is exact.
///
/// The finished text spells a float relation as an integer one, and NaN
/// tells `!(a < b)` from `a >= b`, so an ordering counts only against an
/// integer literal. A string's contents are blanked, so two strings read
/// alike and neither counts.
///
/// # Arguments
///
/// * `cond` - The condition, blanked.
fn steady(cond: &str) -> Option<BTreeSet<String>> {
    if cond.contains('"') {
        return None;
    }
    let read = expression(cond, Prov::ENTRY);
    let mut exact = true;
    visit_expr(&read, &mut |e| {
        if let ExprKind::Binary(BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge, a, b) = &e.kind {
            exact &= [a, b]
                .iter()
                .any(|x| matches!(&x.kind, ExprKind::Lit(l) if l.kind == LitKind::Int));
        }
    });
    exact.then(|| register_names(&read)).flatten()
}

#[cfg(test)]
mod tests {
    use super::super::{Callee, Graph, Names, Node, Side, included, text_graph};
    use crate::fxmap::FxHashMap;

    /// The text of `if (a4 == 1) { first(); if (q) goto L; } run(); L:`
    /// with its jump lifted past the run.
    const LIFTED: &str = concat!(
        "if (a4 == 1) {\n",
        "  first();\n",
        "}\n",
        "if (a4 != 1 || (a3 & 1) == 0) {\n",
        "  run();\n",
        "}\n",
        "L_10:\n",
        "done();\n",
        "return;\n",
    );

    /// How the binary under a text goes on when the first test fails.
    #[derive(Debug, Clone, Copy)]
    enum Failed {
        /// Straight to the run.
        Runs,
        /// To the second test, which may skip the run.
        TestsAgain,
    }

    /// Checks a text against `first`'s test, the test after it, the run and
    /// the block at 0x10.
    ///
    /// # Arguments
    ///
    /// * `text` - The text.
    /// * `failed` - Where the binary's first test goes when it fails.
    ///
    /// # Returns
    ///
    /// The side with a path the other lacks, `None` when they agree.
    ///
    /// # Panics
    ///
    /// When the text does not read or a walk runs out of fuel.
    fn flagged(text: &str, failed: Failed) -> Option<Side> {
        let mut names = Names::default();
        let [first, run, done] = ["first", "run", "done"].map(|n| Callee::Named(names.intern(n)));
        let mut bin = Graph::default();
        let ret = bin.add(Node::Ret, 0x18);
        let head = bin.add(Node::Call(done, ret), 0x10);
        let runs = bin.add(Node::Call(run, head), 0xc);
        let second = bin.add(Node::Go(vec![runs, head]), 0x8);
        let arm = bin.add(Node::Call(first, second), 0x4);
        let other = match failed {
            Failed::Runs => runs,
            Failed::TestsAgain => second,
        };
        let entry = bin.add(Node::Go(vec![arm, other]), 0);
        let blocks = FxHashMap::from_iter([(0x10, 0)]);
        let (txt, start) = text_graph(text, &names, &blocks).expect("the text reads");
        let heads = [(head, 0x10)];
        let claims = included(
            (&txt, start),
            (&bin, entry),
            Some(&heads),
            Side::Text,
            &names,
        );
        let misses = included((&bin, entry), (&txt, start), None, Side::Binary, &names);
        let found = claims.expect("fuel").or(misses.expect("fuel"));
        found.map(|d| d.side)
    }

    /// A second test takes the side the first one decided.
    ///
    /// # Panics
    ///
    /// When the lifted text reads as skipping the run with no `first`.
    #[test]
    fn a_test_repeated_after_the_arms_is_decided_by_them() {
        assert_eq!(flagged(LIFTED, Failed::Runs), None);
        let ordered = LIFTED
            .replace("a4 == 1", "a4 < 9")
            .replace("a4 != 1", "a4 >= 9");
        assert_eq!(flagged(&ordered, Failed::Runs), None);
    }

    /// A lift that tests the wrong side is no path of the binary.
    ///
    /// # Panics
    ///
    /// When the wrong text agrees.
    #[test]
    fn a_repeated_test_with_the_wrong_side_is_flagged() {
        let wrong = LIFTED.replace("a4 != 1 ||", "a4 == 1 ||");
        assert_eq!(flagged(&wrong, Failed::Runs), Some(Side::Text));
    }

    /// A second test stays free where the first may no longer stand.
    ///
    /// The arm writes the name, a jump may enter the arm, the arm holds a
    /// line that is no statement, the name's address is taken, or the
    /// relation may be one of floats.
    ///
    /// # Panics
    ///
    /// When one of the texts reads as decided.
    #[test]
    fn a_repeated_test_is_free_once_the_first_may_not_stand() {
        let arm = |line: &str| LIFTED.replace("  first();\n", &format!("  {line}\n  first();\n"));
        let texts = [
            arm("a4 = 2;"),
            arm("a4++;"),
            arm("L_20:"),
            arm("mov a4, 2"),
            format!("save(&a4);\n{LIFTED}"),
            LIFTED
                .replace("a4 == 1", "a4 < a5")
                .replace("a4 != 1", "a4 >= a5"),
            LIFTED.replace("a4", "local_18"),
        ];
        for text in texts {
            assert_eq!(flagged(&text, Failed::Runs), Some(Side::Text), "{text}");
        }
    }

    /// Both paths of the binary must still be in the text.
    ///
    /// # Panics
    ///
    /// When a text that runs `run` on every path agrees.
    #[test]
    fn a_decided_test_still_owes_the_binarys_paths() {
        let always = LIFTED.replace("  run();\n}\n", "  run();\n} else {\n  run();\n}\n");
        assert_eq!(flagged(&always, Failed::Runs), Some(Side::Binary));
    }

    /// A binary that tests twice as its text does agrees with it, though a
    /// graph blind to data has a path no run takes.
    ///
    /// # Panics
    ///
    /// When the text is flagged.
    #[test]
    fn a_binary_that_tests_again_agrees() {
        let twice = LIFTED.replace("a4 != 1 ||", "a4 == 1 &&");
        assert_eq!(flagged(&twice, Failed::TestsAgain), None);
    }
}
