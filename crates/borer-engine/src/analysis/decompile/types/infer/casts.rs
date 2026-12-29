//! The casts and narrow declarations of a function, read once for every
//! variable of it.

use std::cell::OnceCell;

use super::*;

/// The words a 32-bit cast stands right in front of, on the lines that
/// are not comments, and the narrow declarations of a text, read once for
/// every variable of it.
///
/// [`inferred_type_on`] asks of each variable whether the text casts it
/// to 32 bits and never widens it back, and of each assignment what the
/// destination is declared as, which a search of every line for each
/// variable answered at the cost of the text times its variables.
#[derive(Debug)]
pub(in crate::analysis::decompile) struct Casts<'a> {
    /// The lines the casts are read from, with the lines each word is on
    /// ([`var_reads_are_byte`] reads only those of the variable it asks
    /// about).
    pub(super) text: Text<'a>,
    /// The cast words and declarations, read the first time a
    /// reader asks for them.
    words: OnceCell<CastWords<'a>>,
}

/// The words [`Casts`] reads from a function.
#[derive(Debug, Default)]
pub(super) struct CastWords<'a> {
    /// The word after each `(int64_t)(int32_t)`.
    widened: BTreeSet<&'a str>,
    /// The word after each `(int32_t)` and `(uint32_t)`.
    narrowed: BTreeSet<&'a str>,
    /// Each variable's first narrow declaration ([`declaration`]).
    pub(super) scalars: BTreeMap<&'a str, &'static str>,
    /// The names a line sets to zero, `a = b = 0;`, or a loop starts at it,
    /// `for (i = 0;`, among other text that is no name.
    pub(super) zeroed: BTreeSet<&'a str>,
}

impl<'a> CastWords<'a> {
    /// Reads the cast words and declarations of a function.
    ///
    /// # Arguments
    ///
    /// * `lines` - The function, header lines included.
    fn of(lines: &'a [String]) -> Self {
        let mut casts = Self::default();
        for line in lines.iter().filter(|l| !l.starts_with("//")) {
            for (close, _) in line.match_indices(')') {
                let (Some(head), Some(rest)) = (line.get(..close), line.get(close + 1..)) else {
                    continue;
                };
                let Some(open) = head.strip_suffix("int32_t") else {
                    continue;
                };
                let end = rest.find(|c: char| !is_ident_char(c)).unwrap_or(rest.len());
                let Some(word) = rest.get(..end).filter(|w| !w.is_empty()) else {
                    continue;
                };
                if let Some(before) = open.strip_suffix('(') {
                    casts.narrowed.insert(word);
                    if before.ends_with("(int64_t)") {
                        casts.widened.insert(word);
                    }
                } else if open.ends_with("(u") {
                    casts.narrowed.insert(word);
                }
            }
        }
        for line in lines {
            if let Some((ty, names)) = declaration(line)
                && let Some(w) = scalar_width(ty)
            {
                for n in names {
                    casts.scalars.entry(n).or_insert(w);
                }
            }
            let t = line.trim();
            if t.ends_with(" = 0;") {
                casts.zeroed.extend(t.split(" = "));
            }
            let header = t.strip_prefix("for (").and_then(|h| h.split_once(" = 0;"));
            casts.zeroed.extend(header.map(|(index, _)| index));
        }
        casts
    }
}

impl<'a> Casts<'a> {
    /// Returns a function's casts, not yet read.
    ///
    /// # Arguments
    ///
    /// * `lines` - The function, header lines included.
    pub(in crate::analysis::decompile) fn of(lines: &'a [String]) -> Self {
        Self::on(IndexedLines::new(lines))
    }

    /// Returns the casts of some indexed lines, not yet read.
    ///
    /// # Arguments
    ///
    /// * `indexed` - The function's lines.
    pub(super) fn on(indexed: IndexedLines<'a>) -> Self {
        Self {
            text: Text::on(indexed),
            words: OnceCell::new(),
        }
    }

    /// Returns the cast words and declarations, reading them the first
    /// time.
    pub(super) fn words(&self) -> &CastWords<'a> {
        self.words
            .get_or_init(|| CastWords::of(self.text.indexed.lines()))
    }

    /// Checks casts of a particular variable. Only a nonidentifier
    /// expression needs the more general text search.
    ///
    /// # Arguments
    ///
    /// * `param` - The operand whose width is being inferred.
    ///
    /// # Returns
    ///
    /// Whether a narrowing cast applies to this exact identifier.
    pub(super) fn narrows(&self, param: &str) -> bool {
        if !is_ident(param) {
            return self.cast32(param);
        }
        let words = self.words();
        words.narrowed.contains(param) && !words.widened.contains(param)
    }

    /// Tells whether the text casts `param` to 32 bits and never sign
    /// extends it back to 64: some line not a comment holds `(int32_t)` or
    /// `(uint32_t)` right before the text `param`, and none
    /// `(int64_t)(int32_t)`.
    ///
    /// # Arguments
    ///
    /// * `param` - The variable's name.
    pub(super) fn cast32(&self, param: &str) -> bool {
        let lines = self.text.indexed.lines();
        if param.is_empty() || !param.chars().all(is_ident_char) {
            let on = |cast: &str| {
                let text = format!("{cast}{param}");
                lines
                    .iter()
                    .any(|l| !l.starts_with("//") && l.contains(&text))
            };
            return !on("(int64_t)(int32_t)") && (on("(int32_t)") || on("(uint32_t)"));
        }
        let starts = |words: &BTreeSet<&str>| {
            words
                .range(param..)
                .next()
                .is_some_and(|w| w.starts_with(param))
        };
        let words = self.words();
        !starts(&words.widened) && starts(&words.narrowed)
    }
}
