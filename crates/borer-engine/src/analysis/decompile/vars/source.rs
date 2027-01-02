//! A text's lines as the folding rounds rewrite them.

use std::collections::{BTreeMap, BTreeSet};

use super::super::lexer::{Lex, Line};
use super::super::line::{header_len, parse_const};
use super::super::origin::LineMap;
use super::super::traces::blank;
use super::{Parts, declaration, is_var_name, parts, return_type};

/// Per variable, the numbers and names it takes: a split register's one per
/// web, a renumbered variable's one.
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

/// Lines a pass rewrote, spelled one after the other.
///
/// The lines that stay as they were are not in it, so its text is never
/// longer than the body the rewrite leaves.
#[derive(Debug, Default)]
pub(super) struct Respelled {
    /// Each rewritten line's index before any line goes, ascending.
    at: Vec<usize>,
    /// The new lines in that order, each ended by a newline.
    text: String,
}

/// A text's header, its declared variables and its body's lines.
///
/// Every line's tokens are those of the text it borrows ([`Line::of`]), and
/// [`Source::change`] alone puts another text in its place, tokens and all.
/// So a `Source` handed on reads as the text it writes would.
#[derive(Debug)]
pub(super) struct Source<'t> {
    /// The lines before the body: header comments and declarations.
    pub(super) head: Vec<&'t str>,
    /// Where the declarations start in `head`.
    decls: usize,
    /// The function's return type, if the signature says.
    pub(super) ret: Option<String>,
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
    /// Input line of each body line, unknown after a fold, empty when untraced.
    original: Vec<Option<usize>>,
    /// The names that stood on a line since changed or gone.
    left: BTreeSet<&'t str>,
    /// Whether a line changed or went since the text was read.
    changed: bool,
    /// Whether the text ends in a newline.
    newline: bool,
}

/// Splits a text's webs, carrying the original lines over the renaming.
///
/// # Arguments
///
/// * `text` - The function, including header and declarations.
///
/// # Returns
///
/// The rewritten text and surviving lines, or `None` if unchanged.
pub(in crate::analysis::decompile) fn split_mapped(text: &str) -> Option<(String, LineMap)> {
    let mut map = LineMap(Vec::new());
    let out = split(text, Some(&mut map))?;
    Some((out, map))
}

/// Writes the split and folded body under its new declarations.
///
/// The first blank line separates the new declarations and body as in
/// [`parts`]. If the last statement went and the file had no final newline,
/// a trailing blank line of the body may no longer be present in `lines()`.
///
/// # Arguments
///
/// * `text` - The function, including header and declarations.
/// * `map` - Receives the lines the body kept when tracing.
///
/// # Returns
///
/// The new text or `None` if the original can be reused.
pub(super) fn split(text: &str, map: Option<&mut LineMap>) -> Option<String> {
    let changed = super::after_split(text, map.is_some(), |source| {
        super::settle(source, super::FOLDS, |folded| {
            folded.changed().then(|| {
                let out = folded.written(&super::renumber(&folded, text));
                (out, folded.original)
            })
        })
    });
    let (out, body) = changed.flatten()?;
    if let Some(map) = map {
        let n = out.lines().count();
        let header = out
            .lines()
            .position(|l| l.trim().is_empty())
            .map_or(n, |i| i + 1);
        map.0.resize(header, None);
        map.0.extend(body);
        map.0.truncate(n);
    }
    Some(out)
}

/// Removes the same body lines from the text, tokens and origin map.
///
/// # Arguments
///
/// * `lines` - One item per body line, in order.
/// * `gone` - Indices of the lines to discard, from zero.
fn remove_lines<T>(lines: &mut Vec<T>, gone: &BTreeSet<usize>) {
    let mut stays = (0..).map(|i: usize| !gone.contains(&i));
    lines.retain(|_| stays.next() == Some(true));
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

/// The names the declarations declare, each with its type; a name
/// declared twice is left out.
///
/// # Arguments
///
/// * `decls` - The declaration lines.
///
/// # Returns
///
/// Name to type, a pointer's stars written after the type (`void *`).
fn declared(decls: &[&str]) -> BTreeMap<String, String> {
    let mut out: BTreeMap<String, String> = BTreeMap::new();
    let mut twice: BTreeSet<String> = BTreeSet::new();
    for d in decls {
        let Some((ty, items)) = declaration(d) else {
            continue;
        };
        for (stars, name) in items {
            let full = if stars.is_empty() {
                ty.to_owned()
            } else {
                format!("{ty} {stars}")
            };
            if out.insert(name.to_owned(), full).is_some() {
                twice.insert(name.to_owned());
            }
        }
    }
    out.retain(|n, _| !twice.contains(n));
    out
}

/// Spells a line, some of its names under new ones.
///
/// # Arguments
///
/// * `line` - The line.
/// * `name` - Returns a name's new one, `None` for one that stays.
/// * `push` - Takes the pieces of the new line, in order.
fn spell<'n>(line: &Line<'_>, name: &impl Fn(&str) -> Option<&'n str>, mut push: impl FnMut(&str)) {
    let mut from = 0;
    for t in line.toks.iter().filter(|t| t.lex == Lex::Name) {
        if let Some(new) = line.text.get(t.at..t.end).and_then(name) {
            push(line.text.get(from..t.at).unwrap_or(""));
            push(new);
            from = t.end;
        }
    }
    push(line.text.get(from..).unwrap_or(""));
}

/// Writes a text out of its header and its body's lines ([`parts`]), some of
/// the body's names under new ones.
///
/// # Arguments
///
/// * `head` - The header and declaration lines.
/// * `lines` - The body's lines.
/// * `newline` - Whether the text ends in a newline.
/// * `name` - Returns a name's new one, `None` for one that stays.
///
/// # Returns
///
/// The text, in a buffer of its own length.
pub(in crate::analysis::decompile) fn written<'n>(
    head: impl IntoIterator<Item = String>,
    lines: &[Line<'_>],
    newline: bool,
    name: impl Fn(&str) -> Option<&'n str>,
) -> String {
    let head: Vec<String> = head.into_iter().collect();
    let mut len = usize::from(newline);
    for line in &head {
        len += line.len() + 1;
    }
    for line in lines {
        len += 1;
        spell(line, &name, |piece| len += piece.len());
    }
    let mut out = String::with_capacity(len);
    for line in head {
        out.push_str(&line);
        out.push('\n');
    }
    for line in lines {
        out.push('\n');
        spell(line, &name, |piece| out.push_str(piece));
    }
    if newline {
        out.push('\n');
    }
    out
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
    /// The lines, or `None` when the text has nothing to track or no body.
    pub(super) fn read(text: &'t str, track: fn(&str) -> bool) -> Option<Self> {
        let Parts { head, decls, body } = parts(text)?;
        let types = declared(head.get(decls..)?);
        if !types.keys().any(|n| track(n)) {
            return None;
        }
        let mut source = Self {
            ret: return_type(&head),
            head,
            decls,
            types,
            names: Vec::new(),
            index: BTreeMap::new(),
            lines: body.iter().map(|l| Line::of(l)).collect(),
            blanked: body.iter().map(|l| blanked(l)).collect(),
            original: Vec::new(),
            left: BTreeSet::new(),
            changed: false,
            newline: text.ends_with('\n'),
        };
        source.track(track);
        Some(source)
    }

    /// Starts recording the input line of each statement after the blank line.
    pub(super) fn trace(&mut self) {
        let first = self.head.len() + 1;
        self.original = (first..).take(self.lines.len()).map(Some).collect();
    }

    /// Clears the origin of each line a fold may have made from several.
    /// Substituting a literal in a return keeps the return instruction's
    /// block. A call or an expression folded into it can span blocks.
    ///
    /// # Arguments
    ///
    /// * `edits` - The lines the fold rewrote, before any deletion.
    pub(super) fn forget_edits(&mut self, edits: &Respelled) {
        if self.original.is_empty() {
            return;
        }
        for (&i, line) in edits.at.iter().zip(edits.text.lines()) {
            if line
                .trim()
                .strip_prefix("return ")
                .and_then(|v| v.strip_suffix(';'))
                .and_then(parse_const)
                .is_some()
            {
                continue;
            }
            if let Some(origin) = self.original.get_mut(i) {
                *origin = None;
            }
        }
    }

    /// Sets which declared names are analysed.
    ///
    /// # Arguments
    ///
    /// * `track` - Which declared names are variables to analyse.
    pub(super) fn track(&mut self, track: fn(&str) -> bool) {
        self.names = self.types.keys().filter(|n| track(n)).cloned().collect();
        self.index = (self.names.iter().enumerate())
            .map(|(i, n)| (n.clone(), i))
            .collect();
    }

    /// Puts the body under another header, whose declarations are then the
    /// text's, with every name they declare still there.
    ///
    /// # Arguments
    ///
    /// * `head` - The header lines and declarations ([`Source::declaring`]).
    pub(super) fn under(self, head: &'t [String]) -> Self {
        let head: Vec<&'t str> = head.iter().map(String::as_str).collect();
        let decls = header_len(&head);
        Self {
            types: declared(head.get(decls..).unwrap_or_default()),
            head,
            decls,
            left: BTreeSet::new(),
            ..self
        }
    }

    /// Tells whether a line changed or went since the text was read.
    pub(super) fn changed(&self) -> bool {
        self.changed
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
    /// The edited lines with their new texts.
    pub(super) fn respelled(&self, edits: Edits, gone: &BTreeSet<usize>) -> Respelled {
        let mut out = Respelled::default();
        for (i, mut spans) in edits.into_iter().filter(|(i, _)| !gone.contains(i)) {
            let Some(line) = self.lines.get(i) else {
                continue;
            };
            let mut text = line.text.to_owned();
            spans.sort_unstable_by_key(|e| std::cmp::Reverse(e.0));
            for (at, end, with) in spans {
                if text.get(at..end).is_some() {
                    text.replace_range(at..end, &with);
                }
            }
            out.at.push(i);
            out.text.push_str(&text);
            out.text.push('\n');
        }
        out.text.shrink_to_fit();
        out
    }

    /// Puts new texts in place of some lines, then drops others.
    ///
    /// # Arguments
    ///
    /// * `respelled` - The lines with their new texts, none of them in
    ///   `gone`.
    /// * `gone` - The lines that go, by index before any goes.
    pub(super) fn change(&mut self, respelled: &'t Respelled, gone: &BTreeSet<usize>) {
        self.changed |= !respelled.at.is_empty() || !gone.is_empty();
        for (&i, text) in respelled
            .at
            .iter()
            .zip(respelled.text.split_terminator('\n'))
        {
            if let (Some(line), Some(read)) = (self.lines.get_mut(i), self.blanked.get_mut(i)) {
                self.left.extend(line.names());
                *line = Line::of(text);
                *read = blanked(text);
            }
        }
        for line in gone.iter().filter_map(|&i| self.lines.get(i)) {
            self.left.extend(line.names());
        }
        remove_lines(&mut self.lines, gone);
        remove_lines(&mut self.blanked, gone);
        remove_lines(&mut self.original, gone);
    }

    /// Spells the header lines, the declarations rewritten to match the
    /// body: a variable split into webs declares their names at its type, a
    /// renumbered one its new name alone, and a name the body no longer
    /// mentions is no longer declared.
    ///
    /// # Arguments
    ///
    /// * `fresh_of` - The names of the webs, which the body holds, or of the
    ///   renumbered variables, which it is yet to be written with.
    pub(super) fn declaring(&self, fresh_of: &FreshNames) -> Vec<String> {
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
                let names = fresh_of.get(name).map_or(&[][..], Vec::as_slice);
                let renumbered = is_var_name(name) && !names.is_empty();
                for (number, n) in names {
                    if renumbered || after.contains(n.as_str()) {
                        fresh.push((*number, format!("{stars}{n}")));
                    }
                }
                if !renumbered && !gone_name(name) {
                    kept.push(format!("{stars}{name}"));
                }
            }
            fresh.sort_unstable();
            let all: Vec<String> = fresh.into_iter().map(|(_, n)| n).chain(kept).collect();
            if !all.is_empty() {
                out.push(format!("{ty} {};", all.join(", ")));
            }
        }
        out
    }

    /// Writes the text out under the declarations its body still needs
    /// ([`Source::declaring`]).
    ///
    /// # Arguments
    ///
    /// * `numbers` - The variables that take a new number, each with it.
    pub(super) fn written(&self, numbers: &FreshNames) -> String {
        let head = self.declaring(numbers);
        written(head, &self.lines, self.newline, |w| {
            Some(numbers.get(w)?.first()?.1.as_str())
        })
    }
}

#[cfg(test)]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
mod tests {
    //! The folding rounds on one reading against a reading per round.

    use super::super::{FOLDS, after_split, fold, foldable, renumber, settle, split_webs};
    use super::{FreshNames, Source};
    use crate::analysis::decompile::verify::Rng;

    /// Dropping a dead write and folding a constant into a call leave the
    /// adjacent renamed statements on their input lines. Neither the folded
    /// call nor the new declaration stands for one input statement.
    #[test]
    fn a_fold_keeps_the_lines_of_the_renamed_statements_beside_it() {
        let text = concat!(
            "// signature: uint64_t f(uint64_t a1)\n",
            "uint64_t rax, rcx;\n\n",
            "rax = 9;\n",
            "rax = 5;\n",
            "sub_2(rax, a1);\n",
            "rcx = sub_1(a1);\n",
            "sub_3(rcx, rcx);\n",
            "return rcx;\n",
        );
        let (out, map) = super::split_mapped(text).expect("a fold");
        assert_eq!(out, split_webs(text));
        let body = "sub_2(5, a1);\nvar1 = sub_1(a1);\nsub_3(var1, var1);\nreturn var1;\n";
        assert!(out.ends_with(body), "{out}");
        assert_eq!(map.0, [None, None, None, None, Some(6), Some(7), Some(8)]);
    }

    /// Removing the entire body of a text without a final newline leaves
    /// the two header lines, with no mapped statement or extra blank line.
    #[test]
    fn an_empty_body_has_no_statement_in_its_map() {
        let text = "// f\n// signature: void f(void)\nuint64_t rax;\n\nrax = 1;";
        let (out, map) = super::split_mapped(text).expect("a fold");
        assert_eq!(out, "// f\n// signature: void f(void)\n");
        assert_eq!(map.0, [None, None]);
    }

    /// A blank before a deleted last line can disappear with that line.
    /// The call before both still follows the header's blank line.
    #[test]
    fn a_lost_trailing_blank_never_moves_the_call_onto_the_header() {
        let text = "// signature: void f(void)\nuint64_t rax;\n\nsub_1();\n\nrax = 1;";
        let (out, map) = super::split_mapped(text).expect("a fold");
        assert_eq!(out, "// signature: void f(void)\n\nsub_1();\n");
        assert_eq!(map.0, [None, None, Some(3)]);
    }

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

    /// Draws a function's text: its header, its declarations and a body.
    ///
    /// # Arguments
    ///
    /// * `draw` - The generator.
    /// * `k` - The draw's number; every eighth body is one long chain of
    ///   copies.
    fn drawn_text(draw: &mut Rng, k: usize) -> String {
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
            drawn_run(draw, 0, &mut text);
            text.push_str("L_10:\nreturn var1;\n");
        }
        text
    }

    /// What the split hands to the fold is what reading the split text
    /// afresh gives: the header, the types, the names, and every line with
    /// its tokens.
    #[test]
    fn the_split_hands_on_the_lines_of_the_text_it_writes() {
        let mut draw = Rng(0x7370_6c69);
        let mut rewritten = 0;
        for k in 0..4000 {
            let text = drawn_text(&mut draw, k);
            let checked = after_split(&text, false, |handed| {
                let written = handed.written(&FreshNames::new());
                let fresh = Source::read(&written, foldable).expect("the text declares names");
                assert_eq!(handed.head, fresh.head, "{text}");
                assert_eq!(handed.decls, fresh.decls, "{text}");
                assert_eq!(handed.types, fresh.types, "{text}");
                assert_eq!(handed.names, fresh.names, "{text}");
                assert_eq!(handed.index, fresh.index, "{text}");
                assert_eq!(handed.lines, fresh.lines, "{text}");
                assert_eq!(handed.blanked, fresh.blanked, "{text}");
                assert_eq!(handed.left, fresh.left, "{text}");
                assert_eq!(handed.newline, fresh.newline, "{text}");
                assert_eq!(handed.changed(), written != text, "{text}");
                rewritten += usize::from(handed.changed());
            });
            assert!(checked.is_some(), "{text}");
        }
        assert!(rewritten > 0, "no text split");
    }

    /// A text with no newline at its end, all of whose lines go, leaves its
    /// header and one newline, though read again it would hold no body.
    #[test]
    fn a_text_whose_lines_all_go_keeps_its_header() {
        let header = "// f @ 0x1000: 1 instructions, 1 blocks\n// signature: void f(void)\n";
        let text = format!("{header}uint64_t rax;\n\nrax = 1;");
        assert_eq!(split_webs(&text), header);
    }

    /// A declaration names the variables the pass made in the order of their
    /// numbers and then the text's own, the one that folded away left out.
    #[test]
    fn a_declaration_lists_the_numbered_variables_and_then_the_texts_own() {
        let header = "// f @ 0x1000: 9 instructions, 1 blocks\n// signature: uint64_t f(uint64_t a1, uint64_t a2)\n";
        let text = format!(
            "{header}uint64_t rax, var9, rcx;\n\nrax = 5;\nsub_2(rax, a1);\nrcx = sub_1(a2);\nsub_2(rcx, rcx);\nvar9 = sub_1(a1);\nsub_2(var9, var9);\nrax = sub_3(a2);\nsub_2(rax, rax);\nreturn 0;\n"
        );
        let want = format!(
            "{header}uint64_t var1, var2, var9;\n\nsub_2(5, a1);\nvar1 = sub_1(a2);\nsub_2(var1, var1);\nvar9 = sub_1(a1);\nsub_2(var9, var9);\nvar2 = sub_3(a2);\nsub_2(var2, var2);\nreturn 0;\n"
        );
        assert_eq!(split_webs(&text), want);
    }

    /// The lines the numbering reads after the folds are those of the text
    /// the folds leave, tokens included, and the numbered text says what
    /// that one does, each variable under its number.
    #[test]
    fn the_folds_hand_on_the_lines_of_the_text_they_leave() {
        let mut draw = Rng(0x6e75_6d62);
        let mut renumbered = 0;
        for k in 0..4000 {
            let text = drawn_text(&mut draw, k);
            let checked = after_split(&text, false, |split| {
                settle(split, FOLDS, |folded| {
                    let left = folded.written(&FreshNames::new());
                    let fresh = Source::read(&left, foldable).expect("the text declares names");
                    assert_eq!(folded.lines, fresh.lines, "{text}");
                    assert_eq!(folded.blanked, fresh.blanked, "{text}");
                    let numbers = renumber(&folded, &text);
                    let numbered = folded.written(&numbers);
                    assert_eq!(numbered.capacity(), numbered.len(), "{text}");
                    let again = Source::read(&numbered, foldable).expect("it still does");
                    for (old, new) in fresh.lines.iter().zip(&again.lines) {
                        let expected: Vec<&str> = (old.names())
                            .map(|w| numbers.get(w).map_or(w, |n| n[0].1.as_str()))
                            .collect();
                        assert_eq!(new.names().collect::<Vec<_>>(), expected, "{text}");
                    }
                    assert_eq!(again.lines.len(), fresh.lines.len(), "{text}");
                    let ty = |name: &str| fresh.types.get(name).cloned();
                    for (name, new) in &numbers {
                        assert_eq!(again.types.get(&new[0].1).cloned(), ty(name), "{text}");
                    }
                    assert_eq!(again.types.len(), fresh.types.len(), "{text}");
                    let steady = renumber(&again, &text);
                    assert!(steady.iter().all(|(name, new)| *name == new[0].1), "{text}");
                    renumbered += usize::from(numbered != left);
                });
            });
            assert!(checked.is_some(), "{text}");
        }
        assert!(renumbered > 0, "no text renumbered");
    }

    /// Folding on one reading gives what reading the text again for every
    /// round gives, whatever the number of rounds.
    #[test]
    fn rounds_agree_with_reading_the_text_again() {
        let mut draw = Rng(0x0066_6f6c);
        let mut deep = 0;
        for k in 0..4000 {
            let text = drawn_text(&mut draw, k);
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
