//! The line vocabulary: the shapes one emitted pseudo-C line takes, read
//! back by every text pass.
//!
//! The emitter writes labels, gotos, guards, loop openers and statements in
//! fixed spellings, and the passes after it re-read those spellings. Each
//! shape is recognized or built here, once, so a pass never re-derives what
//! a `goto` looks like or where a line's indentation ends.

use std::borrow::Cow;
use std::cell::OnceCell;
use std::collections::{BTreeMap, BTreeSet};

use super::lexer;
use super::types::is_declaration;
use super::vars::is_var_name;
use crate::analysis::naming::ANONYMOUS;
use crate::analysis::utypes::{CONTROL_WORDS, FAST_FAIL, TRAP};
use crate::isa::{Isa, rv};
use crate::program::Arch;

/// Tells whether a character can be part of an identifier.
///
/// # Arguments
///
/// * `c` - The character.
pub(super) fn is_ident_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_'
}

/// Tells whether a word is one identifier: non-empty, identifier
/// characters only.
///
/// # Arguments
///
/// * `w` - The word.
pub(super) fn is_ident(w: &str) -> bool {
    !w.is_empty() && w.chars().all(is_ident_char)
}

/// The identifier-shaped words of a text, in order.
///
/// # Arguments
///
/// * `text` - Any text.
pub(super) fn tokens(text: &str) -> impl Iterator<Item = &str> {
    text.split(|c: char| !is_ident_char(c))
        .filter(|w| !w.is_empty())
}

/// Returns the words of a text ([`tokens`]) that are among some names or
/// that `also` takes.
///
/// Each word is looked up in the names alone, so the words nobody asks for
/// are never gathered nor sorted.
///
/// # Arguments
///
/// * `text` - Any text.
/// * `names` - The names asked for; one that is no identifier is never
///   among the words.
/// * `also` - Takes further words by their shape.
pub(super) fn words_among<'t, 'n>(
    text: &'t str,
    names: impl Iterator<Item = &'n str>,
    also: impl Fn(&str) -> bool,
) -> BTreeSet<&'t str> {
    let mut asked: BTreeMap<&str, Option<&'t str>> = names.map(|n| (n, None)).collect();
    let mut found = BTreeSet::new();
    for word in tokens(text) {
        match asked.get_mut(word) {
            Some(seen) => *seen = Some(word),
            None if also(word) => {
                found.insert(word);
            }
            None => {}
        }
    }
    found.extend(asked.into_values().flatten());
    found
}

/// Tells whether a word is a name the text gives an unnamed stack slot:
/// `local_<hex>`, `home_<hex>` or `arg_<hex>`.
///
/// # Arguments
///
/// * `w` - The word.
pub(super) fn is_scratch_slot(w: &str) -> bool {
    crate::analysis::protos::local_depth(w).is_some()
        || w.strip_prefix("home_")
            .or_else(|| w.strip_prefix("arg_"))
            .is_some_and(|d| !d.is_empty() && d.bytes().all(|b| b.is_ascii_hexdigit()))
}

/// Reads an access to part of a variable through its address.
///
/// That is `*(uint32_t*)&local_40`, a constant element's,
/// `*(uint32_t*)&local_8[4]`, or that of bytes in it,
/// `*(uint32_t*)((uint8_t*)&local_8 + 4)`.
///
/// # Arguments
///
/// * `text` - The expression.
///
/// # Returns
///
/// The type accessed, the address and the variable, or `None` when the
/// expression is anything else.
pub(super) fn part_access(text: &str) -> Option<(&str, &str, &str)> {
    let (ty, address) = text.strip_prefix("*(")?.split_once("*)")?;
    let (name, at) = if let Some(place) = address
        .strip_prefix("((uint8_t*)&")
        .and_then(|p| p.strip_suffix(')'))
    {
        place.split_once(" + ")?
    } else {
        let place = address.strip_prefix('&')?;
        place
            .strip_suffix(']')
            .and_then(|p| p.split_once('['))
            .unwrap_or((place, "0"))
    };
    (is_ident(name) && parse_const(at).is_some()).then_some((ty, address, name))
}

/// Each word of a text's lines ([`tokens`]), or of a list of words, with
/// the lines it is on.
///
/// A whole-word search for an indexed identifier ([`word_positions`])
/// finds it only on these lines, so a scan over them reads what one over
/// every line reads. An index of a list ([`WordLines::of_words`]) answers
/// only for the words in that list.
///
/// Each line an indexed word is on is also told a declaration or not
/// ([`is_declaration`]) once, so a pass reading the lines of many names
/// skips a declaration of all of them without reading it once per name.
#[derive(Debug)]
pub(super) struct WordLines<'a> {
    /// Each indexed word with the lines it is on, ascending.
    lines_of: BTreeMap<&'a str, Vec<usize>>,
    /// Whether each line is a declaration, by index; `false` on a line no
    /// indexed word is on.
    declarations: Vec<bool>,
}

impl<'a> WordLines<'a> {
    /// Indexes a text's lines.
    ///
    /// # Arguments
    ///
    /// * `lines` - The text's lines.
    pub(super) fn of<S: AsRef<str>>(lines: &'a [S]) -> Self {
        Self::indexed(lines, |_| true)
    }

    /// Indexes the lines of a text that `words` are on.
    ///
    /// The index answers only for these words: asked for another, it says
    /// that word is on no line, so the caller asks only for words in the
    /// list it passed.
    ///
    /// # Arguments
    ///
    /// * `lines` - The text's lines.
    /// * `words` - The words indexed.
    pub(super) fn of_words<S: AsRef<str>>(lines: &'a [S], words: &[String]) -> Self {
        let wanted: BTreeSet<&str> = words.iter().map(String::as_str).collect();
        Self::indexed(lines, |w| wanted.contains(w))
    }

    /// Indexes the words of a text's lines that `keep` asks for.
    ///
    /// # Arguments
    ///
    /// * `lines` - The text's lines.
    /// * `keep` - Whether a word is indexed; one left out is on no line.
    fn indexed<S: AsRef<str>>(lines: &'a [S], keep: impl Fn(&str) -> bool) -> Self {
        let mut lines_of: BTreeMap<&'a str, Vec<usize>> = BTreeMap::new();
        let mut declarations = Vec::with_capacity(lines.len());
        for (k, l) in lines.iter().enumerate() {
            let mut indexed = false;
            for tok in tokens(l.as_ref()).filter(|t| keep(t)) {
                indexed = true;
                let at = lines_of.entry(tok).or_default();
                if at.last() != Some(&k) {
                    at.push(k);
                }
            }
            declarations.push(indexed && is_declaration(l.as_ref()));
        }
        Self {
            lines_of,
            declarations,
        }
    }

    /// Returns the lines `word` is on.
    ///
    /// # Arguments
    ///
    /// * `word` - A word; one that is no identifier is on no line.
    ///
    /// # Returns
    ///
    /// Their indices, ascending and without repeats.
    pub(super) fn on(&self, word: &str) -> &[usize] {
        self.lines_of.get(word).map_or(&[], Vec::as_slice)
    }

    /// Tells whether line `line` declares variables ([`is_declaration`]).
    ///
    /// # Arguments
    ///
    /// * `line` - A line index [`Self::on`] returned; any other line reads
    ///   as no declaration.
    pub(super) fn declares(&self, line: usize) -> bool {
        self.declarations.get(line).copied().unwrap_or(false)
    }
}

/// Where [`IndexedLines`] has its index from.
#[derive(Debug)]
enum Words<'a> {
    /// The lines themselves, read the first time a reader asks.
    Read(OnceCell<WordLines<'a>>),
    /// An index the caller keeps over several texts of one function.
    Kept(&'a WordLines<'a>),
}

/// A function's lines, with the lines each word is on read the first time
/// a reader asks for them.
#[derive(Debug)]
pub(super) struct IndexedLines<'a> {
    /// The function, header lines included.
    lines: &'a [String],
    /// Each word with the lines it is on.
    words: Words<'a>,
}

impl<'a> IndexedLines<'a> {
    /// Returns a function's lines, not yet indexed.
    ///
    /// # Arguments
    ///
    /// * `lines` - The function, header lines included.
    pub(super) fn new(lines: &'a [String]) -> Self {
        Self {
            lines,
            words: Words::Read(OnceCell::new()),
        }
    }

    /// Returns a function's lines under an index kept from an earlier text of
    /// it.
    ///
    /// Each line must still hold every indexed word it held and be a
    /// declaration or not as it was. A word written since is not found there,
    /// so one that is asked for must not be new to its line.
    ///
    /// # Arguments
    ///
    /// * `lines` - The function, header lines included.
    /// * `words` - The index, of as many lines.
    pub(super) fn kept(lines: &'a [String], words: &'a WordLines<'a>) -> Self {
        Self {
            lines,
            words: Words::Kept(words),
        }
    }

    /// Returns the function's lines.
    ///
    /// # Returns
    ///
    /// The lines, header lines included.
    pub(super) fn lines(&self) -> &'a [String] {
        self.lines
    }

    /// Returns each word with the lines it is on, reading them the first
    /// time.
    ///
    /// # Returns
    ///
    /// The index of [`Self::lines()`].
    pub(super) fn words(&self) -> &WordLines<'a> {
        match &self.words {
            Words::Read(words) => words.get_or_init(|| WordLines::of(self.lines)),
            Words::Kept(words) => words,
        }
    }

    /// Returns the lines that name `word` as a word, in order.
    ///
    /// # Arguments
    ///
    /// * `word` - An identifier; any other text is on no line.
    pub(super) fn naming(&self, word: &str) -> impl Iterator<Item = &'a String> {
        self.naming_at(word).map(|(_, line)| line)
    }

    /// Returns the lines that name `word` as a word, each with its index,
    /// in order.
    ///
    /// # Arguments
    ///
    /// * `word` - An identifier; any other text is on no line.
    pub(super) fn naming_at(&self, word: &str) -> impl Iterator<Item = (usize, &'a String)> {
        let lines = self.lines;
        (self.words().on(word).iter()).filter_map(move |&k| Some((k, lines.get(k)?)))
    }
}

/// Tells whether a word is `prefix` followed by one or more decimal digits.
///
/// # Arguments
///
/// * `w` - The word.
/// * `prefix` - The letters before the number.
fn numbered(w: &str, prefix: &str) -> bool {
    w.strip_prefix(prefix)
        .is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
}

/// Tells whether a word names a parameter, `a<n>`.
///
/// # Arguments
///
/// * `w` - The word.
pub(super) fn is_param_name(w: &str) -> bool {
    numbered(w, "a")
}

/// Tells whether a word names an emission temporary, `tmp_<n>`.
///
/// # Arguments
///
/// * `w` - The word.
pub(super) fn is_temp_name(w: &str) -> bool {
    numbered(w, "tmp_")
}

/// Tells whether a name is one of the machine's registers or a temporary.
///
/// The names are the ones the lifters give their registers: x64's `rax`
/// to `r15` and `xmm<n>`, x86's `eax` to `edi`, arm32's `lr` and `s1` to
/// `s31`, and arm64's `x0` to `x30` and `v0` to `v31`.
///
/// # Arguments
///
/// * `name` - The left side of an assignment.
pub(super) fn is_register_name(name: &str) -> bool {
    if !matches!(
        name.as_bytes().first(),
        Some(b'r' | b'e' | b'x' | b'v' | b't' | b's' | b'l')
    ) {
        return false;
    }
    if is_temp_name(name) || numbered(name, "xmm") {
        return true;
    }
    matches!(
        name,
        "rax"
            | "rbx"
            | "rcx"
            | "rdx"
            | "rsi"
            | "rdi"
            | "rbp"
            | "rsp"
            | "eax"
            | "ebx"
            | "ecx"
            | "edx"
            | "esi"
            | "edi"
            | "ebp"
            | "esp"
            | "lr"
    ) || register_number(name, "r").is_some_and(|n| (8..=15).contains(&n))
        || register_number(name, "s").is_some_and(|n| (1..=31).contains(&n))
        || register_number(name, "x").is_some_and(|n| n <= 30)
        || register_number(name, "v").is_some_and(|n| n <= 31)
}

/// Reads the number of a register name `<prefix><n>`, written as the
/// lifters write it: decimal, without a leading zero.
///
/// # Arguments
///
/// * `name` - The word.
/// * `prefix` - The register bank's letters.
fn register_number(name: &str, prefix: &str) -> Option<u8> {
    let digits = name.strip_prefix(prefix)?;
    if digits.len() > 1 && digits.starts_with('0') {
        return None;
    }
    digits
        .bytes()
        .all(|b| b.is_ascii_digit())
        .then(|| digits.parse().ok())
        .flatten()
}

/// Tells whether a word names a hoisted global, `g<bits>_<hex address>`.
///
/// # Arguments
///
/// * `w` - The word.
pub(super) fn is_global_name(w: &str) -> bool {
    w.strip_prefix('g')
        .and_then(|rest| rest.split_once('_'))
        .is_some_and(|(bits, addr)| {
            !bits.is_empty()
                && bits.chars().all(|c| c.is_ascii_digit())
                && !addr.is_empty()
                && addr.chars().all(|c| c.is_ascii_hexdigit())
        })
}

/// Tells whether `v` names a register, temporary, local or parameter: an
/// identifier that is not a `g{bits}_{addr}` global.
///
/// # Arguments
///
/// * `v` - The text before ` = `.
pub(super) fn is_plain_var(v: &str) -> bool {
    let mut chars = v.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    if !(first.is_ascii_alphabetic() || first == '_') || !chars.all(is_ident_char) {
        return false;
    }
    !is_global_name(v)
}

/// Tells whether `text` contains `ident` as a whole word.
///
/// # Arguments
///
/// * `text` - The text to search.
/// * `ident` - The identifier.
pub(super) fn mentions_ident(text: &str, ident: &str) -> bool {
    tokens(text).any(|w| w == ident)
}

/// Returns the parts of a `for (` header line, split on `; ` without
/// reading string literals, so a literal holding `; ` yields more parts.
///
/// A header written as the text writes it gives its first value, its test
/// and its step, in order.
///
/// # Arguments
///
/// * `t` - A trimmed line.
///
/// # Returns
///
/// The header's parts; nothing for a line that is no `for (` header.
pub(super) fn header_parts(t: &str) -> impl Iterator<Item = &str> {
    t.strip_prefix("for (")
        .and_then(|s| s.strip_suffix(") {"))
        .into_iter()
        .flat_map(|h| h.split("; "))
}

/// The byte positions where `word` occurs as a whole identifier.
///
/// # Arguments
///
/// * `line` - The text.
/// * `word` - The identifier; an empty one occurs nowhere.
pub(super) fn word_positions(line: &str, word: &str) -> Vec<usize> {
    if word.is_empty() {
        return Vec::new();
    }
    line.match_indices(word)
        .map(|(at, _)| at)
        .filter(|&at| {
            let before = line.get(..at).and_then(|h| h.chars().next_back());
            let after = line.get(at + word.len()..).and_then(|t| t.chars().next());
            !before.is_some_and(is_ident_char) && !after.is_some_and(is_ident_char)
        })
        .collect()
}

/// Tells whether a line reads through the name `tail` follows, with `->`,
/// `[` or a member's `.`, which C does before any cast in front of the name.
///
/// # Arguments
///
/// * `tail` - The line after the name.
pub(super) fn reads_through(tail: &str) -> bool {
    tail.starts_with("->") || tail.starts_with(['[', '.'])
}

/// Tells whether the name between `head` and `tail` is used as an address.
///
/// It is where `->`, `[` or a member's `.` reads from it, a `*` loads or stores
/// through it, alone or with constants added to it, or a `&` takes its address.
///
/// `(int32_t)a1->field_0x8`, `*(int16_t*)(a1 + 4) & 0xffff` and
/// `((uint8_t*)a1)[i]` all use `a1` whole: the cast and the mask take the
/// value read, not the name. A name beside another one
/// (`*(uint8_t*)(a2 + a1)`) may be the index, one inside brackets is, and
/// one cut before the read (`*(uint8_t*)(uint32_t)a1`) gives only its low
/// bits, so none of those is one. The text writes a dereference and an
/// address taken against their operand, a product and a mask with spaces.
///
/// # Arguments
///
/// * `head` - The line up to the name.
/// * `tail` - The line after it.
pub(super) fn address_use(head: &str, tail: &str) -> bool {
    let (mut head, mut tail) = (head, tail);
    loop {
        if reads_through(tail) {
            return true;
        }
        while let Some(before) = before_address_cast(head) {
            head = before;
        }
        if head.ends_with(['*', '&']) {
            return true;
        }
        let Some(before) = head.strip_suffix('(') else {
            return false;
        };
        let called = before.ends_with(|c: char| is_ident_char(c) || matches!(c, ']' | '>'))
            || before.ends_with(')') && before_address_cast(before).is_none();
        let Some(after) = past_constants(tail).strip_prefix(')').filter(|_| !called) else {
            return false;
        };
        (head, tail) = (before, after);
    }
}

/// The text before the cast `head` ends with, when that cast keeps a whole
/// address: one to a pointer or to a 64-bit integer.
///
/// # Arguments
///
/// * `head` - The text up to an operand.
fn before_address_cast(head: &str) -> Option<&str> {
    let close = head.strip_suffix(')')?.len();
    let open = opening_paren(head, close)?;
    let ty = head.get(open + 1..close)?;
    let whole = ty.ends_with('*') || matches!(ty, "uint64_t" | "int64_t" | "uintptr_t");
    head.get(..open).filter(|_| whole)
}

/// The text after the constants a sum adds to the operand before it:
/// `) & 0xff` of ` + 4 - 1) & 0xff`.
///
/// # Arguments
///
/// * `tail` - The text after an operand.
fn past_constants(tail: &str) -> &str {
    let mut tail = tail;
    while let Some(rest) = tail
        .strip_prefix(" + ")
        .or_else(|| tail.strip_prefix(" - "))
    {
        let end = rest.find(|c: char| !is_ident_char(c)).unwrap_or(rest.len());
        let (constant, after) = rest.split_at(end);
        if parse_const(constant).is_none() {
            break;
        }
        tail = after;
    }
    tail
}

/// Renames whole identifiers in code and signature parameters, preserving literals and notes.
///
/// # Arguments
///
/// * `line` - The line.
/// * `old` - The identifier replaced.
/// * `new` - What replaces it.
pub(super) fn rename_word(line: &str, old: &str, new: &str) -> String {
    let mut positions = word_positions(line, old);
    if !positions.is_empty() && line.contains(['"', '\'', '/']) {
        let range = super::signature::parameter_range(line).unwrap_or(0..line.len());
        let code = lexer::Line::of(&line[range.clone()]);
        positions.retain(|&at| range.contains(&at) && code.token_at(at - range.start).is_some());
    }
    if positions.is_empty() {
        return line.to_owned();
    }
    let mut out = String::with_capacity(line.len() + positions.len() * new.len());
    let mut last = 0;
    for p in positions {
        out.push_str(&line[last..p]);
        out.push_str(new);
        last = p + old.len();
    }
    out.push_str(&line[last..]);
    out
}

/// Parses a decimal or `0x` hexadecimal number at the start of `s`.
///
/// # Arguments
///
/// * `s` - The text.
///
/// # Returns
///
/// The value and the number of digit bytes it took (the `0x` prefix not
/// counted), or `None`.
pub(super) fn number(s: &str) -> Option<(u64, usize)> {
    let t = s.trim();
    let (digits, radix) = match t.strip_prefix("0x") {
        Some(h) => (h, 16),
        None => (t, 10),
    };
    let len = digits
        .find(|c: char| !c.is_ascii_hexdigit())
        .unwrap_or(digits.len());
    let v = u64::from_str_radix(digits.get(..len)?, radix).ok()?;
    Some((v, len))
}

/// Returns the value as one operand: a name, a constant, a call or a value
/// already in parentheses stays as it is, anything else gains them.
///
/// # Arguments
///
/// * `value` - The value.
pub(super) fn grouped(value: &str) -> String {
    let call = value.find('(').is_some_and(|open| {
        is_ident(&value[..open]) && matching_paren(value, open) == Some(value.len() - 1)
    });
    let wrapped = value.starts_with('(') && matching_paren(value, 0) == Some(value.len() - 1);
    if is_ident(value) || parse_const(value).is_some() || call || wrapped {
        value.to_owned()
    } else {
        format!("({value})")
    }
}

/// Parses a token that is wholly a decimal or `0x` constant, as the code
/// renders one.
///
/// # Arguments
///
/// * `t` - The token.
pub(super) fn parse_const(t: &str) -> Option<u64> {
    let t = t.trim();
    let digits = t.strip_prefix("0x").unwrap_or(t);
    number(t)
        .filter(|&(_, len)| len == digits.len())
        .map(|(v, _)| v)
}

/// Returns the indentation width of a line in spaces.
///
/// # Arguments
///
/// * `line` - One emitted line.
pub(super) fn indent_of(line: &str) -> usize {
    line.len() - line.trim_start().len()
}

/// Returns the indentation of a line, to write another line at its depth.
///
/// # Arguments
///
/// * `line` - One emitted line.
pub(super) fn pad_of(line: &str) -> &str {
    &line[..indent_of(line)]
}

/// Counts the `//` header lines a function's text opens with: where a
/// header line is inserted.
///
/// # Arguments
///
/// * `lines` - The function's lines, header first.
pub(super) fn header_len<S: AsRef<str>>(lines: &[S]) -> usize {
    lines
        .iter()
        .position(|l| !l.as_ref().starts_with("//"))
        .unwrap_or(lines.len())
}

/// Joins lines back into a text, ending in a newline where `like` does.
///
/// # Arguments
///
/// * `lines` - The lines.
/// * `like` - The text they were read from.
pub(super) fn rejoin<S: std::borrow::Borrow<str>>(lines: &[S], like: &str) -> String {
    let mut joined = lines.join("\n");
    if like.ends_with('\n') {
        joined.push('\n');
    }
    joined
}

/// The label of the block starting at `va`: `L_<va>:`.
///
/// # Arguments
///
/// * `va` - The block's start address.
pub(super) fn label(va: u64) -> String {
    format!("L_{va:x}:")
}

/// A jump to the block starting at `va`: `goto L_<va>;`.
///
/// # Arguments
///
/// * `va` - The block's start address.
pub(super) fn goto(va: u64) -> String {
    format!("goto L_{va:x};")
}

/// Tells whether a line is a block label (`L_<addr>:`).
///
/// # Arguments
///
/// * `line` - One emitted line.
pub(super) fn is_label(line: &str) -> bool {
    label_name(line).is_some()
}

/// The name a block label line declares, without its colon.
///
/// # Arguments
///
/// * `line` - One emitted line.
pub(super) fn label_name(line: &str) -> Option<&str> {
    line.trim()
        .strip_suffix(':')
        .filter(|name| name.starts_with("L_"))
}

/// Tells whether a trimmed line is a plain `goto`.
///
/// # Arguments
///
/// * `t` - The line without indentation.
pub(super) fn is_goto(t: &str) -> bool {
    t.starts_with("goto ")
}

/// The label a line's trailing `goto` names: `goto L;`, `if (c) goto L;`
/// or `case 3: goto L;`.
///
/// # Arguments
///
/// * `line` - One emitted line.
pub(super) fn goto_target(line: &str) -> Option<&str> {
    line.trim()
        .rsplit_once("goto ")
        .and_then(|(_, target)| target.strip_suffix(';'))
}

/// The address a line's trailing `goto L_<va>;` jumps to.
///
/// # Arguments
///
/// * `line` - One emitted line.
///
/// # Returns
///
/// The address, or `None` for a line without a goto or with a computed one.
pub(super) fn goto_address(line: &str) -> Option<u64> {
    label_address(goto_target(line)?)
}

/// Returns the block address a label's name holds, `L_<va>`.
///
/// # Arguments
///
/// * `name` - The label's name, without its colon.
///
/// # Returns
///
/// The address, or `None` for a name that is no label's.
pub(super) fn label_address(name: &str) -> Option<u64> {
    u64::from_str_radix(name.strip_prefix("L_")?, 16).ok()
}

/// The condition and label of an `if (COND) goto LABEL;` line.
///
/// # Arguments
///
/// * `t` - The line without indentation.
pub(super) fn conditional_goto(t: &str) -> Option<(&str, &str)> {
    let (cond, target) = t.strip_prefix("if (")?.rsplit_once(") goto ")?;
    Some((cond, target.strip_suffix(';')?))
}

/// Indexes the lines carrying a `goto` by the label each names.
///
/// # Arguments
///
/// * `lines` - The body lines.
pub(super) fn goto_index(lines: &[String]) -> BTreeMap<String, Vec<usize>> {
    let mut jumps: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    for (i, l) in lines.iter().enumerate() {
        if let Some(target) = goto_target(l) {
            jumps.entry(target.to_owned()).or_default().push(i);
        }
    }
    jumps
}

/// Tells whether every jump to each of `labels` lies strictly inside
/// `(from, to)`, so nothing enters that run from outside.
///
/// # Arguments
///
/// * `jumps` - The goto index ([`goto_index`]).
/// * `labels` - The labels declared inside the run.
/// * `from` - The line before the run.
/// * `to` - The line after the run.
pub(super) fn jumps_contained(
    jumps: &BTreeMap<String, Vec<usize>>,
    labels: &[String],
    from: usize,
    to: usize,
) -> bool {
    labels.iter().all(|l| {
        jumps
            .get(l)
            .is_some_and(|sites| sites.iter().all(|&f| f > from && f < to))
    })
}

/// Tells whether a trimmed line begins with the keyword `kw` as a whole
/// word: `return;` and `return x;` begin with `return`, a call to a
/// function named `returnBuffer` does not.
///
/// Function names come from the binary (exports, debug information,
/// asserts), so a prefix test without the word boundary lets a hostile name
/// pass for a keyword.
///
/// # Arguments
///
/// * `t` - The line without indentation.
/// * `kw` - The keyword.
pub(super) fn starts_with_keyword(t: &str, kw: &str) -> bool {
    t.strip_prefix(kw)
        .is_some_and(|rest| !rest.starts_with(is_ident_char))
}

/// Tells whether a trimmed line is a `return` statement.
///
/// # Arguments
///
/// * `t` - The line without indentation.
pub(super) fn is_return(t: &str) -> bool {
    starts_with_keyword(t, "return")
}

/// Tells whether a line leaves unconditionally (nothing textually after it runs).
///
/// A trap or a fast fail ([`traps`]) leaves as a `return` does, only as
/// the whole statement the lifter writes on its own line.
///
/// # Arguments
///
/// * `line` - One emitted line.
pub(super) fn transfers(line: &str) -> bool {
    let t = line.trim();
    is_goto(t) || is_return(t) || t == "break;" || t == "continue;" || traps(t)
}

/// Returns the control word ([`CONTROL_WORDS`]) a name opens with as a
/// whole word, and the rest of the name.
///
/// The name is read as [`transfers`] reads a line, trimmed and through
/// [`starts_with_keyword`]: a name so spelled would make the line that
/// starts with it read as a statement that leaves or branches. `return`,
/// ` __fastfail`, `__fastfail(` (a name from the binary may hold a
/// parenthesis), `return::x` and `goto L` all open with one, `returns`,
/// `goto_end` and `Return` do not.
///
/// # Arguments
///
/// * `name` - The name as the text would print it.
///
/// # Returns
///
/// The word and what follows it, or `None` for a name that opens with
/// none.
pub(crate) fn opening_control_word(name: &str) -> Option<(&'static str, &str)> {
    let body = name.trim_start();
    CONTROL_WORDS
        .iter()
        .find(|w| starts_with_keyword(body, w))
        .map(|w| (*w, body.get(w.len()..).unwrap_or("")))
}

/// Returns a name as the text prints it, clear of control words.
///
/// One that opens with a control word ([`opening_control_word`]) takes
/// `_` after the word and keeps whatever leads it, as a generated SDK
/// header renames a C keyword; any other name is unchanged. A name from
/// the binary (an import, an export, a symbol, debug information) is the
/// binary's to choose, so `__fastfail` or `return` spelled as a callee or
/// a variable would read as the lifter's own line.
///
/// # Arguments
///
/// * `name` - The name as the text would otherwise print it.
pub(super) fn unreserved(name: Cow<'_, str>) -> Cow<'_, str> {
    match opening_control_word(&name) {
        Some((word, rest)) => {
            let lead = name
                .get(..name.len() - name.trim_start().len())
                .unwrap_or("");
            Cow::Owned(format!("{lead}{word}_{rest}"))
        }
        None => name,
    }
}

/// Tells whether a word has the form of a name the lifter gives a variable
/// of its own: a parameter, a temporary, a register or a stack slot.
///
/// The words the passes take for one ([`is_register_name`]) are so on every
/// machine, the other registers only on their own.
///
/// # Arguments
///
/// * `w` - The word.
/// * `arch` - What the code runs on.
fn is_own_name(w: &str, arch: Arch) -> bool {
    let bank = |prefix, size| register_number(w, prefix).is_some_and(|n| n < size);
    is_param_name(w)
        || is_var_name(w)
        || is_register_name(w)
        || is_scratch_slot(w)
        || matches!(w, "this" | "result" | "retaddr")
        || match arch.isa() {
            Some(Isa::X86 { .. }) => {
                matches!(w, "es" | "cs" | "ss" | "ds" | "fs" | "gs")
                    || bank("st", 8)
                    || bank("mm", 8)
                    || bank("k", 8)
            }
            Some(Isa::A64) => matches!(w, "sp" | "xzr"),
            Some(Isa::A32) => {
                matches!(w, "sp" | "pc") || bank("r", 16) || bank("s", 32) || bank("d", 32)
            }
            Some(Isa::Rv(_)) => (0..32).any(|n| {
                [rv::Reg::X(n), rv::Reg::F(n)]
                    .iter()
                    .any(|&r| rv::name(r) == w)
            }),
            None => false,
        }
}

/// Returns a name of the file or the user as the text prints it, apart from
/// the lifter's own variables.
///
/// One of their form ([`is_own_name`]) takes a `_` after it, and so does one
/// of that form with `_` already after it: `a1` is `a1_` and `a1_` is `a1__`,
/// so two names stay two without a look at the others.
///
/// # Arguments
///
/// * `arch` - What the code runs on.
/// * `name` - The name.
pub(super) fn apart(arch: Arch, name: Cow<'_, str>) -> Cow<'_, str> {
    if is_own_name(name.trim_end_matches('_'), arch) {
        Cow::Owned(format!("{name}_"))
    } else {
        name
    }
}

/// Returns the name the debug information or the user gives a parameter or a
/// stack local, as the text prints it.
///
/// It is clear of control words ([`unreserved`]) and of every other
/// variable's name ([`apart`]). The one the lifter gives this very variable
/// stays as it is, and so does `this` for the first parameter, and `result`
/// where the text calls no parameter so.
///
/// # Arguments
///
/// * `arch` - What the code runs on.
/// * `name` - The name.
/// * `own` - What the text calls the variable when nothing names it.
/// * `lists_result` - Whether the function takes the address of its result,
///   which its text calls `result`; asked only of a name spelled so.
pub(crate) fn variable_name<'n>(
    arch: Arch,
    name: &'n str,
    own: &str,
    lists_result: impl FnOnce() -> bool,
) -> Cow<'n, str> {
    if name == own || (name == "this" && own == "a1") || (name == "result" && !lists_result()) {
        return name.into();
    }
    apart(arch, unreserved(name.into()))
}

/// Tells whether a trimmed line ends the program where it stands.
///
/// It is the whole statement `__builtin_trap();`, or a whole [`FAST_FAIL`]
/// call statement: the line starts with `__fastfail(` and the `)` that
/// closes that `(`, read by the lexer ([`lexer::lex`]), is followed only by
/// the final `;`. A store to a name spelled so (`__fastfail(0) = f();`),
/// an assignment (`x = __fastfail(1);`), a qualified or longer name
/// (`ns::__fastfail(1);`, `__fastfail_count(7);`), a literal or comment
/// that spells it, and a statement under a condition or a label
/// (`if (c) __fastfail(7);`, `case 3: __fastfail(7);`) all run on.
///
/// A missed fast fail costs a structure check, a false one deletes the
/// text after it, so the rule errs toward missing: an argument holding a
/// name with a quote (`` `anonymous namespace'::g ``) opens a literal the
/// lexer never closes, and that line is no fast fail.
///
/// # Arguments
///
/// * `t` - The line without indentation.
pub(super) fn traps(t: &str) -> bool {
    if t.strip_suffix("();") == Some(TRAP) {
        return true;
    }
    let opens = t
        .strip_prefix(FAST_FAIL)
        .is_some_and(|call| call.starts_with('('));
    if !opens || !t.ends_with(");") {
        return false;
    }
    let line = lexer::Line::of(t);
    line.closing(1)
        .is_some_and(|close| close + 2 == line.toks.len() && line.is(close + 1, ";"))
}

/// Tells whether a trimmed line breaks out, bare or under a condition or a
/// case label.
///
/// # Arguments
///
/// * `t` - The line without indentation.
pub(super) fn breaks(t: &str) -> bool {
    t == "break;" || t.ends_with(" break;")
}

/// Tells whether a trimmed line continues a loop, bare or under a
/// condition.
///
/// # Arguments
///
/// * `t` - The line without indentation.
pub(super) fn continues(t: &str) -> bool {
    t == "continue;" || t.ends_with(" continue;")
}

/// The condition of an `if (COND) {` line.
///
/// # Arguments
///
/// * `t` - The line without indentation.
pub(super) fn if_opener(t: &str) -> Option<&str> {
    t.strip_prefix("if (")?.strip_suffix(") {")
}

/// The condition of an `if (COND) {` or `} else if (COND) {` line.
///
/// # Arguments
///
/// * `t` - The line without indentation.
pub(super) fn guard_opener(t: &str) -> Option<&str> {
    t.strip_prefix("} else if (")
        .or_else(|| t.strip_prefix("if ("))?
        .strip_suffix(") {")
}

/// The value a `switch (VALUE) {` line dispatches on.
///
/// # Arguments
///
/// * `t` - The line without indentation.
pub(super) fn switch_opener(t: &str) -> Option<&str> {
    t.strip_prefix("switch (")?.strip_suffix(") {")
}

/// Tells whether a trimmed line opens a loop: `while (...) {`, `for (...)
/// {` or `do {`.
///
/// # Arguments
///
/// * `t` - The line without indentation.
pub(super) fn opens_loop(t: &str) -> bool {
    t.ends_with('{') && (t == "do {" || t.starts_with("while (") || t.starts_with("for ("))
}

/// Tells whether a trimmed line opens a `switch`.
///
/// # Arguments
///
/// * `t` - The line without indentation.
pub(super) fn opens_switch(t: &str) -> bool {
    t.ends_with('{') && t.starts_with("switch (")
}

/// A braced block the text holds open, as the nesting scans track it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Scope {
    /// `while`, `for` or `do`: what `break` and `continue` bind to.
    Loop,
    /// `switch`: what `break` binds to and `continue` passes through.
    Switch,
    /// Any other block: an `if` or `else` arm, a `case` arm.
    Block,
}

/// Tells whether a trimmed line closes the innermost open block: it begins
/// with `}` (`}`, `} else {`, `} while (...);`).
///
/// # Arguments
///
/// * `t` - The line without indentation.
pub(super) fn closes_scope(t: &str) -> bool {
    t.starts_with('}')
}

/// The block a trimmed line opens: a line ending in `{` opens one, a loop,
/// a `switch` or any other block (`if`, `} else {`, `case 3: {`).
///
/// The emitter writes one brace per line edge, so a statement (which ends
/// in `;`) never opens a block, whatever braces its string literals hold.
///
/// # Arguments
///
/// * `t` - The line without indentation.
///
/// # Returns
///
/// The block opened, or `None` when the line opens none.
pub(super) fn opens_scope(t: &str) -> Option<Scope> {
    if !t.ends_with('{') || t.starts_with("//") {
        return None;
    }
    Some(if opens_loop(t) {
        Scope::Loop
    } else if opens_switch(t) {
        Scope::Switch
    } else {
        Scope::Block
    })
}

/// Tells whether a trimmed line is a `case N:` or `default:` label.
///
/// # Arguments
///
/// * `t` - The line without indentation.
pub(super) fn is_case(t: &str) -> bool {
    t.starts_with("case ") || t == "default:"
}

/// The net number of blocks a line opens: its `{` count less its `}`
/// count.
///
/// # Arguments
///
/// * `t` - The line.
pub(super) fn brace_delta(t: &str) -> i32 {
    i32::try_from(t.matches('{').count()).unwrap_or(0)
        - i32::try_from(t.matches('}').count()).unwrap_or(0)
}

/// Tells whether a line stands in the loop being emitted, keeping the blocks
/// the text opens on the way in `open`.
///
/// `break` binds to the innermost loop or switch around it, so a jump to
/// this loop's exit written inside a loop or switch the body itself opens
/// has to stay a jump.
///
/// # Arguments
///
/// * `line` - The line being scanned, in order.
/// * `open` - The blocks still open, innermost last; starts empty.
///
/// # Returns
///
/// Whether the line is in this loop rather than in a nested one.
pub(super) fn at_loop_level(line: &str, open: &mut Vec<Scope>) -> bool {
    at_level(line, open, Nesting::LoopsAndSwitches)
}

/// Tells whether a `continue` written on a line would continue the loop
/// being emitted, keeping the blocks the text opens on the way in `open`.
///
/// `continue` binds to the innermost loop around it and passes through a
/// switch, so a jump to this loop's head or latch inside a switch arm the
/// body opens is a `continue`, where a jump to its exit there has to stay
/// a jump ([`at_loop_level`]).
///
/// # Arguments
///
/// * `line` - The line being scanned, in order.
/// * `open` - The blocks still open, innermost last; starts empty.
///
/// # Returns
///
/// Whether the line is in this loop rather than in a nested one.
pub(super) fn at_continue_level(line: &str, open: &mut Vec<Scope>) -> bool {
    at_level(line, open, Nesting::Loops)
}

/// What opens a nesting level for [`at_level`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Nesting {
    /// Loops only: what a `continue` passes through.
    Loops,
    /// Loops and switches: what a `break` binds to.
    LoopsAndSwitches,
}

/// The scan behind [`at_loop_level`] and [`at_continue_level`].
///
/// Nesting is read from the braces, never from indentation: a `switch`
/// writes its `case N: {` arms and their closing braces at its own
/// indentation, so an indentation scan takes the first arm's `}` for the
/// switch's and reads every later arm as standing in the loop, where a
/// `break` leaves the switch instead.
///
/// # Arguments
///
/// * `line` - The line being scanned, in order.
/// * `open` - The blocks still open, innermost last.
/// * `nesting` - Whether a `switch` opens a level.
///
/// # Returns
///
/// Whether no loop (or switch, for [`Nesting::LoopsAndSwitches`]) is open
/// around the line; a line opening or closing one is in neither.
fn at_level(line: &str, open: &mut Vec<Scope>, nesting: Nesting) -> bool {
    let binds = |s: Scope| match nesting {
        Nesting::Loops => s == Scope::Loop,
        Nesting::LoopsAndSwitches => s != Scope::Block,
    };
    let t = line.trim();
    let mut edge = false;
    if closes_scope(t) {
        edge |= open.pop().is_some_and(binds);
    }
    let inside = open.iter().copied().any(binds);
    if let Some(s) = opens_scope(t) {
        edge |= binds(s);
        open.push(s);
    }
    !inside && !edge
}

/// Splits a plain assignment line `lhs = rhs;`.
///
/// # Arguments
///
/// * `line` - One emitted line.
///
/// # Returns
///
/// `(lhs, rhs)` when the left side is one identifier and the right side is
/// not itself an assignment (compound assignments and comparisons excluded).
pub(super) fn plain_assignment(line: &str) -> Option<(&str, &str)> {
    let t = line.trim().strip_suffix(';')?;
    let (l, r) = t.split_once(" = ")?;
    if !is_ident(l) || r.contains(" = ") || r.starts_with('=') {
        return None;
    }
    Some((l, r))
}

/// Tells whether a line writes `var`: an assignment, a compound one, an
/// increment, or an assignment nested in a condition or a chain.
///
/// # Arguments
///
/// * `t` - The trimmed line.
/// * `var` - The variable.
pub(super) fn writes_var(t: &str, var: &str) -> bool {
    if !t.contains(var) {
        return false;
    }
    let mut assigned = BTreeMap::new();
    super::fields::note_line_writes(t, &mut assigned);
    assigned.contains_key(var)
}

/// Tells whether a line takes the address of `var`, after which a callee
/// may change it.
///
/// # Arguments
///
/// * `line` - The line.
/// * `var` - The variable.
pub(super) fn takes_address(line: &str, var: &str) -> bool {
    if !line.contains('&') || !line.contains(var) {
        return false;
    }
    let code = lexer::Line::of(line);
    (0..code.toks.len()).any(|i| {
        code.is(i, "&")
            && code.word(i + 1) == var
            && (i == 0
                || code.word(i - 1) == "return"
                || code.toks[i - 1].lex == lexer::Lex::Punct
                    && !matches!(code.word(i - 1), "]" | "++" | "--"))
    })
}

/// Tells whether an expression may do something besides produce a value.
///
/// A call is impure: dropping it would drop what it does. Everything the
/// renderer writes with a name followed by `(`, and every indirect call
/// through a vtable slot, counts. A template instantiation's `(` follows the
/// `>` that closes its argument list (`Class::method<T>(...)`), so that too is
/// a call site; missing it dropped a whole tail call from a `void` function.
/// An operator's name ends in its symbol or its type
/// (`Array<int>::operator =(...)`, `operator ()(...)`,
/// `Ptr<T>::operator T *(...)`), so the first `(` after `operator` is one
/// too. A call through a pointer, `(*rax)(rcx)`, opens its arguments after
/// the parenthesized pointer read, where a cast's parentheses hold a type.
/// A cast through a volatile pointer can make the read itself observable.
///
/// # Arguments
///
/// * `rhs` - The right side of an assignment, without its semicolon.
pub(super) fn impure(rhs: &str) -> bool {
    if rhs.contains("volatile") && mentions_ident(rhs, "volatile") {
        return true;
    }
    let bytes = rhs.as_bytes();
    rhs.char_indices().any(|(i, c)| {
        c == '('
            && i > 0
            && (bytes.get(i - 1).is_some_and(|b| {
                b.is_ascii_alphanumeric() || *b == b'_' || *b == b']' || *b == b'>'
            }) || ends_in_operator(rhs.get(..i).unwrap_or(""))
                || (bytes.get(i - 1) == Some(&b')')
                    && opening_paren(rhs, i - 1)
                        .is_some_and(|o| rhs.get(o..).is_some_and(|t| t.starts_with("(*")))))
    })
}

/// Returns the qualified callee name ending right before the `(` at `paren`.
///
/// Identifier characters, `::`, balanced template brackets, an anonymous
/// namespace's scope and a call operator's `()` belong to the name;
/// anything else ends it. Keywords such as `if` and `while` return a name
/// too, which no signature matches.
///
/// # Arguments
///
/// * `line` - The line.
/// * `paren` - Byte index of the opening parenthesis.
pub(crate) fn callee_before(line: &str, paren: usize) -> Option<&str> {
    let head = line.get(..paren)?;
    let named = head
        .strip_suffix("()")
        .map(str::trim_end)
        .filter(|n| n.ends_with("::operator"))
        .unwrap_or(head);
    let mut depth = 0i32;
    let mut start = named.len();
    for (i, c) in named.char_indices().rev() {
        match c {
            '>' => depth += 1,
            '<' => depth -= 1,
            '(' if depth > 0 => depth -= 1,
            ')' if depth > 0
                || named
                    .get(..=i)
                    .is_some_and(|scope| scope.ends_with(ANONYMOUS)) =>
            {
                depth += 1;
            }
            _ if depth > 0 => {}
            c if c.is_ascii_alphanumeric() || c == '_' || c == ':' || c == '~' => {}
            _ => break,
        }
        start = i;
    }
    let name = head.get(start..)?;
    (name.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_') || name.starts_with(ANONYMOUS))
        .then_some(name)
}

/// The index of the `(` the `)` at `close` closes.
///
/// # Arguments
///
/// * `text` - The line.
/// * `close` - Index of the closing parenthesis.
pub(crate) fn opening_paren(text: &str, close: usize) -> Option<usize> {
    let mut depth = 0i32;
    for (i, c) in text.get(..=close)?.char_indices().rev() {
        match c {
            ')' => depth += 1,
            '(' => {
                depth -= 1;
                if depth == 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
    }
    None
}

/// Tells whether text ends in an operator's name: `operator` and its symbol
/// or type, `operator =`, `operator ()`, `operator T *`, which a call's `(`
/// follows.
///
/// # Arguments
///
/// * `head` - The text before a `(`.
pub(super) fn ends_in_operator(head: &str) -> bool {
    head.rfind("operator").is_some_and(|k| {
        let rest = head.get(k + "operator".len()..).unwrap_or("");
        !head.get(..k).unwrap_or("").ends_with(is_ident_char)
            && !rest.starts_with(is_ident_char)
            && (rest.trim() == "()" || !rest.contains(['(', ')', ',', ';']))
    })
}

/// Tells whether `head` ends in an assignment, plain or compound (`<<=`), and
/// not in a comparison that ends in `=` too.
///
/// # Arguments
///
/// * `head` - The text up to and including the operator.
pub(crate) fn ends_in_assignment(head: &str) -> bool {
    let ends = |ops: &[&str]| ops.iter().any(|op| head.ends_with(op));
    head.ends_with('=') && (ends(&["<<=", ">>="]) || !ends(&["==", "!=", "<=", ">="]))
}

/// The index of the `)` closing the `(` at `open`.
///
/// # Arguments
///
/// * `text` - The line.
/// * `open` - Index of the opening parenthesis.
pub(crate) fn matching_paren(text: &str, open: usize) -> Option<usize> {
    let mut depth = 0i32;
    for (i, c) in text.char_indices().skip(open) {
        match c {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
    }
    None
}

/// Splits a call's argument text at the commas outside strings and brackets.
///
/// # Arguments
///
/// * `args` - The text between the call's parentheses.
///
/// # Returns
///
/// The trimmed arguments in order; one empty argument for empty text.
pub(super) fn split_arguments(args: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let (mut depth, mut in_string, mut escaped, mut start) = (0usize, false, false, 0);
    for (i, c) in args.char_indices() {
        if in_string {
            if escaped {
                escaped = false;
            } else if c == '\\' {
                escaped = true;
            } else if c == '"' {
                in_string = false;
            }
            continue;
        }
        match c {
            '"' => in_string = true,
            '(' | '[' => depth += 1,
            ')' | ']' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                out.push(args[start..i].trim());
                start = i + 1;
            }
            _ => {}
        }
    }
    out.push(args[start..].trim());
    out
}

/// Returns `count` lines of words drawn from `pool` by a generator seeded
/// with `seed`, three to six words a line, for tests that compare an index
/// with a scan of every line.
///
/// # Arguments
///
/// * `pool` - The words, not empty.
/// * `seed` - The generator's seed, not zero.
/// * `count` - How many lines.
#[cfg(test)]
pub(super) fn drawn_lines(pool: &[&str], seed: u64, count: usize) -> Vec<String> {
    let mut rng = super::verify::Rng(seed);
    (0..count)
        .map(|_| (0..3 + rng.below(4)).map(|_| rng.pick(pool)).collect())
        .collect()
}

#[cfg(test)]
mod tests {
    use super::{
        IndexedLines, address_use, callee_before, drawn_lines, ends_in_assignment, impure,
        is_scratch_slot, tokens, word_positions, words_among,
    };
    use std::collections::BTreeSet;

    /// The words among some names are the ones a set of every word holds,
    /// over drawn texts and names.
    ///
    /// # Panics
    ///
    /// When a word is lost or one nobody asked for is kept.
    #[test]
    fn the_words_among_names_are_those_of_the_whole_text() {
        let pool = [
            "rax",
            "local_10",
            "local_m8",
            "arg_",
            "home_18",
            " = ",
            "ns::var1",
            "(",
            "0x10",
            "é",
            "var1",
            "if ",
            ";",
            "local_xyz",
        ];
        let names = ["rax", "local_10", "ns::var1", "é", "absent", "", "0x10"];
        for seed in 1..=40 {
            let text = drawn_lines(&pool, seed, 12).join("\n");
            for asked in [&names[..], &names[..2], &[]] {
                let expected: BTreeSet<&str> = tokens(&text)
                    .filter(|w| asked.contains(w) || is_scratch_slot(w))
                    .collect();
                let found = words_among(&text, asked.iter().copied(), is_scratch_slot);
                assert_eq!(found, expected, "{text}");
            }
        }
    }

    /// A name is an address where the line reads through it, whatever cast or
    /// mask the value read takes, and not where it is an index, an argument,
    /// a factor or cut first.
    ///
    /// # Panics
    ///
    /// When a use is taken for the other kind.
    #[test]
    fn a_name_the_line_reads_through_is_an_address() {
        for (line, expected) in [
            ("x = (int32_t)v->field_0x8;", true),
            ("v->vtable[11](a1);", true),
            ("x = v[2];", true),
            ("x = *(uint8_t*)v & 0xff;", true),
            ("x = (int32_t)*(uint16_t*)(v + 4);", true),
            ("x = (*(int16_t*)(v + 4) & 0xffffffff) + a2;", true),
            ("x = *(uint32_t*)((uint8_t*)v + 0x10 - 4);", true),
            ("x = ((uint8_t*)v)[a2];", true),
            ("x = ((Node*)(v + 8))->next;", true),
            ("*v = 0;", true),
            ("x = *(uint32_t*)&v & 0xff;", true),
            ("x = a2 & v;", false),
            ("x = *(uint8_t*)(a2 + v);", false),
            ("x = *(uint8_t*)(v + a2);", false),
            ("x = a1[v];", false),
            ("x = *(uint8_t*)(uint32_t)v;", false),
            ("x = *(uint8_t*)((v + 4) & 0xffffffff);", false),
            ("x = *(uint8_t*)get(v);", false),
            ("x = (*var1)(v)[2];", false),
            ("x = a2 * v;", false),
            ("x = (v + 4) & 0xffff;", false),
            ("x = (uint8_t*)v;", false),
        ] {
            for at in word_positions(line, "v") {
                let (head, tail) = (&line[..at], &line[at + 1..]);
                assert_eq!(address_use(head, tail), expected, "{line}");
            }
        }
    }

    /// A callee is read whole from its call, the parentheses its name holds
    /// included.
    ///
    /// # Panics
    ///
    /// When a name is cut or runs past its start.
    #[test]
    fn a_callee_keeps_the_parentheses_of_its_name() {
        for (before, name) in [
            ("x = f(ns::Pool::Add", "ns::Pool::Add"),
            ("(anonymous namespace)::Load", "(anonymous namespace)::Load"),
            (
                "f(ns::(anonymous namespace)::Load",
                "ns::(anonymous namespace)::Load",
            ),
            ("x = ns::Less::operator()", "ns::Less::operator()"),
            ("x = ns::Less::operator ()", "ns::Less::operator ()"),
            ("f(Bind<void (int)>::Run", "Bind<void (int)>::Run"),
        ] {
            let line = format!("{before}(this + 8);");
            assert_eq!(callee_before(&line, before.len()), Some(name), "{line}");
        }
        assert_eq!(callee_before("(uint64_t)(a1)", 10), None);
    }

    /// The lines the index names a word on are the lines a search of every
    /// line finds it on as a word, in order: names that are prefixes of each
    /// other, names inside strings, inside longer words and after `->`.
    #[test]
    #[expect(
        clippy::missing_panics_doc,
        reason = "assertions are the point of a test"
    )]
    fn the_lines_naming_a_word_are_the_lines_a_scan_finds() {
        let pool = [
            "local_10",
            "local_100",
            "xlocal_10",
            "local_10x",
            "\"local_10\"",
            "a1",
            "a10",
            " = ",
            " += 4",
            "++",
            "for (",
            "; ",
            ") {",
            "// ",
            "p->local_10",
            "*(uint8_t*)(",
            ")",
            ";",
            " ",
        ];
        for seed in [0x2545_f491_4f6c_dd1d, 3, 0x9e37_79b9_7f4a_7c15] {
            let lines = drawn_lines(&pool, seed, 300);
            let text = IndexedLines::new(&lines);
            for word in ["local_10", "local_100", "a1", "a10", "p", "x"] {
                let scanned: Vec<&String> = lines
                    .iter()
                    .filter(|l| !word_positions(l, word).is_empty())
                    .collect();
                let named: Vec<&String> = text.naming(word).collect();
                assert_eq!(named, scanned, "{word} with {seed:#x}");
            }
        }
    }

    /// An empty word occurs nowhere, where it once matched at every byte
    /// without moving on and grew the list until memory ran out.
    #[test]
    #[expect(
        clippy::missing_panics_doc,
        reason = "assertions are the point of a test"
    )]
    fn an_empty_word_occurs_nowhere() {
        assert!(word_positions("#define FILE struct _IO_FILE", "").is_empty());
        assert_eq!(word_positions("a ab a", "a"), [0, 5]);
    }

    /// A word inside a longer one is passed over, and the search goes on
    /// after each match, so a match overlapping an earlier one (`a.a` at 2
    /// in `a.a.a`) is not found.
    #[test]
    #[expect(
        clippy::missing_panics_doc,
        reason = "assertions are the point of a test"
    )]
    fn a_word_inside_a_longer_one_is_passed_over() {
        assert_eq!(word_positions("aaa aa", "aa"), [4]);
        assert_eq!(word_positions("aa_aa (aa)aa", "aa"), [7, 10]);
        assert!(word_positions("aaaa", "aa").is_empty());
        assert_eq!(word_positions("a.a.a", "a.a"), [0]);
    }

    /// A call to an operator is impure, whatever symbol ends its name.
    ///
    /// `Util::Array<int>::operator =(a1 + 8, a2 + 8)` is a tail call a
    /// `void` function makes; read as pure, its `return` dropped the call
    /// and the text claimed the function only copied a field.
    #[test]
    #[expect(
        clippy::missing_panics_doc,
        reason = "assertions are the point of a test"
    )]
    fn an_operator_call_counts_as_impure() {
        assert!(impure("Util::Array<int>::operator =(a1 + 8, a2 + 8)"));
        assert!(impure("Util::SubscriberNoParam<void>::operator ()(rcx)"));
        assert!(impure("Foo::operator ==(a1, a2)"));
        assert!(impure(
            "Core::Ptr<Game::GameActor>::operator Game::GameActor *(rcx)"
        ));
        assert!(!impure("(rax == operand) + 1"));
        assert!(!impure("rax + (rcx)"));
    }

    /// `<<=` and `>>=` assign, though they end in the text of a comparison.
    #[test]
    #[expect(
        clippy::missing_panics_doc,
        reason = "assertions are the point of a test"
    )]
    fn a_comparison_is_no_assignment() {
        for op in [
            "=", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<=", ">>=",
        ] {
            assert!(ends_in_assignment(&format!("a1 {op}")), "{op}");
        }
        for op in ["==", "!=", "<=", ">=", "<", ">", "+", ""] {
            assert!(!ends_in_assignment(&format!("a1 {op}")), "{op}");
        }
    }

    /// A call through a pointer is impure: `(*rax)(rcx)` and
    /// `(*(a1 + 8))(a1)` call what the pointer holds.
    ///
    /// A `void` function's `return (*rax)(rcx);` read as pure dropped the
    /// call whole and returned. A cast's parentheses (`(uint32_t)(a1)`) are
    /// no call.
    #[test]
    #[expect(
        clippy::missing_panics_doc,
        reason = "assertions are the point of a test"
    )]
    fn a_call_through_a_pointer_counts_as_impure() {
        assert!(impure("(*rax)(rcx)"));
        assert!(impure("(*(a1 + 8))(a1)"));
        assert!(impure("1 + (*rax)()"));
        assert!(!impure("(uint32_t)(a1)"));
        assert!(!impure("(uint8_t*)(a1 + 4)"));
    }
}
