//! A text's lines as the folding rounds rewrite them.

use std::collections::{BTreeMap, BTreeSet};

use super::super::lexer::Line;
use super::super::traces::blank;
use super::{Parts, declaration, declared, parts};

/// Per split variable, its webs' numbers and names.
pub(super) type FreshNames = BTreeMap<String, Vec<(usize, String)>>;

/// Per body line, byte spans and what replaces each.
type Edits = BTreeMap<usize, Vec<(usize, usize, String)>>;

/// What a pass changes in a body.
#[derive(Debug, Default)]
pub(super) struct Rewrite {
    /// The edits of the lines that stay.
    pub(super) edits: Edits,
    /// The body lines that go.
    pub(super) gone: BTreeSet<usize>,
}

/// A text's header, its declared variables and its body's lines.
#[derive(Debug)]
pub(super) struct Source<'t> {
    /// The lines before the body: header comments and declarations.
    pub(super) head: Vec<&'t str>,
    /// Where the declarations start in `head`.
    decls: usize,
    /// Every declared name's type.
    pub(super) types: BTreeMap<String, String>,
    /// The declared names to analyse, ascending. One the body lost stays,
    /// and has no reads and no definitions.
    pub(super) names: Vec<String>,
    /// Each of `names` with its index.
    pub(super) index: BTreeMap<String, usize>,
    /// The body's lines and their tokens.
    pub(super) lines: Vec<Line<'t>>,
    /// The body's lines as the statement parser reads them ([`blanked`]).
    pub(super) blanked: Vec<String>,
    /// The names that stood on a line since changed or gone.
    left: BTreeSet<&'t str>,
    /// Whether the text ends in a newline.
    newline: bool,
}

/// Returns a line as the statement parser reads it: its strings and
/// comments blanked, an unmodelled instruction as one statement.
///
/// # Arguments
///
/// * `line` - One line of the body.
fn blanked(line: &str) -> String {
    if line.trim_start().starts_with("/* asm") {
        "__asm;".to_owned()
    } else {
        blank(line)
    }
}

impl<'t> Source<'t> {
    /// Reads a text's lines and the declared names `track` accepts.
    ///
    /// # Arguments
    ///
    /// * `text` - A decompiled function.
    /// * `track` - Which declared names are variables to analyse.
    ///
    /// # Returns
    ///
    /// The lines, or `None` when the text has nothing to track.
    pub(super) fn read(text: &'t str, track: fn(&str) -> bool) -> Option<Self> {
        let Parts { head, decls, body } = parts(text)?;
        let types = declared(head.get(decls..)?);
        let names: Vec<String> = types.keys().filter(|n| track(n)).cloned().collect();
        if names.is_empty() {
            return None;
        }
        let index = names
            .iter()
            .enumerate()
            .map(|(i, n)| (n.clone(), i))
            .collect();
        Some(Self {
            head,
            decls,
            types,
            names,
            index,
            lines: body.iter().map(|l| Line::of(l)).collect(),
            blanked: body.iter().map(|l| blanked(l)).collect(),
            left: BTreeSet::new(),
            newline: text.ends_with('\n'),
        })
    }

    /// Tells whether a line changed or went since the text was read.
    pub(super) fn changed(&self) -> bool {
        !self.left.is_empty()
    }

    /// Spells the edited lines that stay.
    ///
    /// # Arguments
    ///
    /// * `edits` - The edits.
    /// * `gone` - The body lines that go.
    ///
    /// # Returns
    ///
    /// Each edited line's index and new text, ascending.
    pub(super) fn respelled(&self, edits: Edits, gone: &BTreeSet<usize>) -> Vec<(usize, String)> {
        edits
            .into_iter()
            .filter(|(i, _)| !gone.contains(i))
            .filter_map(|(i, mut spans)| {
                let mut text = self.lines.get(i)?.text.to_owned();
                spans.sort_unstable_by_key(|e| std::cmp::Reverse(e.0));
                for (at, end, with) in spans {
                    if text.get(at..end).is_some() {
                        text.replace_range(at..end, &with);
                    }
                }
                Some((i, text))
            })
            .collect()
    }

    /// Puts new texts in place of some lines, then drops others.
    ///
    /// # Arguments
    ///
    /// * `respelled` - Lines by index, with their new texts, none of them
    ///   in `gone`.
    /// * `gone` - The lines that go, by index before any goes.
    pub(super) fn change(&mut self, respelled: &'t [(usize, String)], gone: &BTreeSet<usize>) {
        for (i, text) in respelled {
            if let (Some(line), Some(read)) = (self.lines.get_mut(*i), self.blanked.get_mut(*i)) {
                self.left.extend(line.names());
                *line = Line::of(text);
                *read = blanked(text);
            }
        }
        for line in gone.iter().filter_map(|&i| self.lines.get(i)) {
            self.left.extend(line.names());
        }
        let mut stays = (0..).map(|i: usize| !gone.contains(&i));
        self.lines.retain(|_| stays.next() == Some(true));
        let mut stays = (0..).map(|i: usize| !gone.contains(&i));
        self.blanked.retain(|_| stays.next() == Some(true));
    }

    /// Writes the text out, its declarations rewritten to match the body: a
    /// variable split into webs declares their names at its type, and a
    /// name the body no longer mentions is no longer declared.
    ///
    /// # Arguments
    ///
    /// * `fresh_of` - The webs' names.
    pub(super) fn written(&self, fresh_of: &FreshNames) -> String {
        let after: BTreeSet<&str> = self.lines.iter().flat_map(Line::names).collect();
        let gone_name = |n: &str| self.left.contains(n) && !after.contains(n);
        let mut out: Vec<String> = self
            .head
            .iter()
            .take(self.decls)
            .map(|l| (*l).to_owned())
            .collect();
        for line in self.head.iter().skip(self.decls) {
            let global = line
                .split_once("; //")
                .and_then(|(decl, _)| decl.rsplit(' ').next())
                .map(|n| n.trim_start_matches('*'));
            if global.is_some_and(gone_name) {
                continue;
            }
            let Some((ty, items)) = declaration(line) else {
                out.push((*line).to_owned());
                continue;
            };
            let mut fresh: Vec<(usize, String)> = Vec::new();
            let mut kept: Vec<String> = Vec::new();
            for (stars, name) in items {
                for (number, n) in fresh_of.get(name).map_or(&[][..], Vec::as_slice) {
                    if after.contains(n.as_str()) {
                        fresh.push((*number, format!("{stars}{n}")));
                    }
                }
                if !gone_name(name) {
                    kept.push(format!("{stars}{name}"));
                }
            }
            fresh.sort_unstable();
            let all: Vec<String> = fresh.into_iter().map(|(_, n)| n).chain(kept).collect();
            if !all.is_empty() {
                out.push(format!("{ty} {};", all.join(", ")));
            }
        }
        out.push(String::new());
        out.extend(self.lines.iter().map(|l| l.text.to_owned()));
        let mut joined = out.join("\n");
        if self.newline {
            joined.push('\n');
        }
        joined
    }
}

#[cfg(test)]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
mod tests {
    //! The folding rounds on one reading against a reading per round.

    use super::super::{FOLDS, fold, split_webs};
    use crate::analysis::decompile::verify::Rng;

    /// Draws a run of statements over a few variables: constants, copies,
    /// chains, calls, loads, stores, updates, and arms and loops of more.
    ///
    /// # Arguments
    ///
    /// * `draw` - The generator.
    /// * `depth` - The nesting depth.
    /// * `out` - Receives the text.
    fn drawn_run(draw: &mut Rng, depth: usize, out: &mut String) {
        const NAMES: [&str; 8] = [
            "var1", "var2", "var3", "var4", "var5", "rax", "ecx", "local_8",
        ];
        let pad = "  ".repeat(depth);
        for _ in 0..2 + draw.below(6) {
            let (a, b, c) = (draw.pick(&NAMES), draw.pick(&NAMES), draw.pick(&NAMES));
            let line = match draw.below(if depth < 2 { 20 } else { 16 }) {
                0 | 1 => format!("{a} = 5;"),
                2 | 3 => format!("{a} = {b};"),
                4 => format!("{a} = {b} + {c};"),
                5 | 6 => format!("{a} = sub_1({b});"),
                7 => format!("{a} = *(uint64_t*)({b} + 8);"),
                8 => format!("*(uint64_t*){a} = {b};"),
                9 => format!("{a} = {b} = {c};"),
                10 | 11 => format!("sub_2({a}, {b});"),
                12 => format!("{a} += {b};"),
                13 => format!("if ({a} == 0) goto L_10;"),
                14 => draw
                    .pick(&[
                        "sub_3(&var5);",
                        "L_20:",
                        "/* asm cpuid */",
                        "sub_4(\"var1\");",
                    ])
                    .to_owned(),
                15 => format!("if ({a}) return {b};"),
                16 => {
                    out.push_str(&format!("{pad}while ({a} != {b}) {{\n"));
                    drawn_run(draw, depth + 1, out);
                    "}".to_owned()
                }
                17 => {
                    out.push_str(&format!("{pad}if (!{a}) {{\n"));
                    drawn_run(draw, depth + 1, out);
                    out.push_str(&format!("{pad}}} else {{\n"));
                    drawn_run(draw, depth + 1, out);
                    "}".to_owned()
                }
                _ => {
                    out.push_str(&format!("{pad}if ({a} != 0) {{\n"));
                    drawn_run(draw, depth + 1, out);
                    "}".to_owned()
                }
            };
            out.push_str(&format!("{pad}{line}\n"));
        }
    }

    /// Folding on one reading gives what reading the text again for every
    /// round gives, whatever the number of rounds.
    #[test]
    fn rounds_agree_with_reading_the_text_again() {
        let mut draw = Rng(0x0066_6f6c);
        let mut deep = 0;
        for k in 0..4000 {
            let mut text = String::from(
                "// f @ 0x1000: 9 instructions, 1 blocks\n// signature: uint64_t f(uint64_t a1)\n",
            );
            text.push_str(draw.pick(&["", "// hands back rax: two results\n"]));
            text.push_str(
                "uint64_t var1, var2, var3, var6, var7, var8, var9, rax;\nuint32_t ecx, var4;\n",
            );
            text.push_str(draw.pick(&["uint64_t var5;\n", "uint64_t *var5;\n"]));
            text.push_str("uint64_t local_8;\n\n");
            if k.is_multiple_of(8) {
                text.push_str("var1 = a1 + 1;\nvar2 = var1;\nvar3 = var2;\nvar6 = var3;\n");
                text.push_str("var7 = var6;\nvar8 = var7;\nvar9 = var8;\nrax = var9;\n");
                text.push_str("return rax;\n");
            } else {
                drawn_run(&mut draw, 0, &mut text);
                text.push_str("L_10:\nreturn var1;\n");
            }
            for start in [text.clone(), split_webs(&text)] {
                let mut want: Option<String> = None;
                for rounds in 1..=FOLDS {
                    let last = want.as_deref().unwrap_or(start.as_str());
                    let Some(next) = fold(last, 1) else {
                        break;
                    };
                    deep += usize::from(rounds == 3);
                    want = Some(next);
                    assert_eq!(fold(&start, rounds), want, "{rounds} rounds of {start}");
                }
                assert_eq!(fold(&start, FOLDS), want, "{start}");
            }
        }
        assert!(deep > 0, "no text folded three rounds");
    }
}
