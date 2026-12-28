//! Where a line shows the sign of a load that a named field may give one.
//!
//! The lifter reads a field through an unsigned load, `*(uint32_t*)(a1 + 4)`.
//! Named, it has the type its structure declares: `a1->kind` of an `enum` or
//! a `LONG` is an `int`, which C shifts, divides, compares and widens by its
//! sign.

use std::ops::Range;

use super::c_width;
use crate::analysis::decompile::helper::Helper;
use crate::analysis::decompile::interp::header::global_name;
use crate::analysis::decompile::kept::LINE_MAX;
use crate::analysis::decompile::lexer::{Lex, Line};
use crate::analysis::decompile::line::{is_param_name, is_register_name, parse_const};
use crate::analysis::decompile::vars::is_var_name;

/// How a load is named by a field that may be signed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Naming {
    /// By the field alone: its sign changes nothing.
    Bare,
    /// By the field cast to the load's type.
    Cast,
    /// Not at all: C computes in the type of the target of a `>>=`, a `/=` or
    /// a `%=`, and a target takes no cast. A line past [`LINE_MAX`] is not read.
    Kept,
}

/// Decides how a load is named by a field that may be signed.
///
/// Arithmetic takes the cast too: it is done in the field's type, where it may
/// overflow, and what reads the result reads its sign. An argument handed on
/// whole takes none, as a variable does not.
///
/// # Arguments
///
/// * `line` - The line.
/// * `load` - The load's bytes, from its `*` past its last parenthesis.
/// * `bits` - The load's width.
/// * `word` - The machine word in bits.
pub(super) fn naming(line: &str, load: &Range<usize>, bits: u8, word: u8) -> Naming {
    if line.len() > LINE_MAX {
        return Naming::Kept;
    }
    let l = Line::of(line);
    let Some(first) = l.token_at(load.start) else {
        return Naming::Bare;
    };
    let past = l.toks.partition_point(|t| t.at < load.end);
    let takes_address = line.get(..load.start).is_some_and(|h| h.ends_with('&'));
    if matches!(l.word(past), ">>=" | "/=" | "%=") {
        Naming::Kept
    } else if !takes_address && Value::of(&l, first..past).shows_sign(bits, word) {
        Naming::Cast
    } else {
        Naming::Bare
    }
}

/// A value of a line, the parentheses that hold it alone included.
#[derive(Debug)]
struct Value<'l> {
    /// The line.
    line: &'l Line<'l>,
    /// Its tokens.
    toks: Range<usize>,
}

impl<'l> Value<'l> {
    /// Returns the value some tokens spell.
    ///
    /// The parentheses of a call or of an `if` are not the value's.
    ///
    /// # Arguments
    ///
    /// * `line` - The line.
    /// * `toks` - The tokens.
    fn of(line: &'l Line<'l>, toks: Range<usize>) -> Self {
        let mut value = Self { line, toks };
        while value.before(1) == "(" && value.after(0) == ")" && !value.is_called() {
            value.toks = value.toks.start - 1..value.toks.end + 1;
        }
        value
    }

    /// Returns the `k`th token before the value, empty past the line's start.
    ///
    /// # Arguments
    ///
    /// * `k` - The distance, from 1.
    fn before(&self, k: usize) -> &str {
        let at = self.toks.start.checked_sub(k);
        at.map_or("", |at| self.line.word(at))
    }

    /// Returns the `k`th token after the value, empty past the line's end.
    ///
    /// # Arguments
    ///
    /// * `k` - The distance, from 0.
    fn after(&self, k: usize) -> &str {
        self.line.word(self.toks.end + k)
    }

    /// Tells whether a name stands before the parenthesis before the value: a
    /// callee, or a keyword that takes a condition.
    fn is_called(&self) -> bool {
        let name = (self.toks.start.checked_sub(2)).and_then(|at| self.line.toks.get(at));
        name.is_some_and(|t| t.lex == Lex::Name) && self.before(2) != "return"
    }

    /// Tells whether what reads the value sees its sign.
    ///
    /// # Arguments
    ///
    /// * `bits` - The value's width.
    /// * `word` - The machine word in bits.
    fn shows_sign(&self, bits: u8, word: u8) -> bool {
        let widened = |to: Option<u8>| to.is_some_and(|to| to > bits);
        match (self.before(1), self.after(0)) {
            (_, "=" | "+=" | "-=" | "*=" | "&=" | "|=" | "^=" | "<<=" | "++" | "--")
            | ("!" | "++" | "--", _)
            | ("(" | "=" | "return" | "&&" | "||", "&&" | "||" | "?")
            | ("&&" | "||", ")") => false,
            (")", _) => {
                let cast = c_width(self.before(2)).filter(|_| self.before(3) == "(");
                cast.is_none_or(|to| to.letter.starts_with('f') || widened(to.ty.bits(word)))
            }
            ("return", ";") | ("[", "]") => widened(Some(word)),
            ("=", ";") => widened(self.target_bits(word)),
            ("(", ")") if matches!(self.before(2), "if" | "while") => false,
            ("(", ")") if self.before(2) == "switch" => bits < 32,
            ("(" | ",", ")" | ",") => self.is_helper_argument(),
            (before, "==" | "!=") if opens(before) => {
                !(closes(self.after(2)) && self.constant().is_some_and(|c| c >> (bits - 1) == 0))
            }
            (before, "&") if opens(before) => {
                let cuts = |c: u64| c.checked_shr(u32::from(bits)).unwrap_or(0) == 0;
                !(closes(self.after(2)) && self.constant().is_some_and(cuts))
                    || Self::of(self.line, self.toks.start..self.toks.end + 2).computes()
            }
            _ => true,
        }
    }

    /// Returns the constant behind the operator after the value.
    fn constant(&self) -> Option<u64> {
        parse_const(self.after(1))
    }

    /// Tells whether something computes with the value, which is not below
    /// zero, rather than tests it, shifts it right or takes it whole.
    fn computes(&self) -> bool {
        let read = closes(self.after(0)) || matches!(self.after(0), "==" | "!=" | ">>");
        !opens(self.before(1)) || !read || self.is_helper_argument()
    }

    /// Tells whether the value is an argument of a helper, which C may choose
    /// by its type.
    fn is_helper_argument(&self) -> bool {
        let open = enclosing(self.line, self.toks.start);
        let callee = open.and_then(|open| open.checked_sub(1));
        callee.is_some_and(|at| Helper::parse(self.line.word(at)).is_some())
    }

    /// Returns the bits of what the value is assigned to.
    ///
    /// A register's variable, a parameter and a stack slot are machine words
    /// before they are typed, and so is a target of another shape.
    ///
    /// # Arguments
    ///
    /// * `word` - The machine word in bits.
    ///
    /// # Returns
    ///
    /// The bits, or `None` for a field or a name whose width the line does not
    /// say.
    fn target_bits(&self, word: u8) -> Option<u8> {
        let name = self.before(2);
        let of_type = |ty: &str| c_width(ty).and_then(|to| to.ty.bits(word));
        if matches!(self.before(3), "->" | ".") {
            return None;
        }
        if self.before(3) == ")" && self.before(4) == "*" {
            return of_type(self.before(5)).or(Some(word));
        }
        if name == ")" {
            let close = self.toks.start.saturating_sub(2);
            let address = Self {
                line: self.line,
                toks: enclosing(self.line, close).unwrap_or(0)..close,
            };
            let stores = address.before(1) == ")" && address.before(2) == "*";
            return of_type(address.before(3)).filter(|_| stores).or(Some(word));
        }
        if let Some((_, ty)) = global_name(name) {
            return ty.bits(word);
        }
        let held = is_var_name(name)
            || is_param_name(name)
            || is_register_name(name)
            || name.starts_with("local_")
            || name == "]";
        held.then_some(word)
    }
}

/// Returns the bracket a token is inside.
///
/// # Arguments
///
/// * `line` - The line.
/// * `inside` - The token.
fn enclosing(line: &Line<'_>, inside: usize) -> Option<usize> {
    let mut depth = 0usize;
    (0..inside).rev().find(|&k| match line.punct(k) {
        ")" | "]" => {
            depth += 1;
            false
        }
        "(" | "[" if depth > 0 => {
            depth -= 1;
            false
        }
        "(" | "[" => true,
        _ => false,
    })
}

/// Tells whether a token before a value leaves a comparison or an `&` behind
/// it to that value alone.
///
/// # Arguments
///
/// * `before` - The token, empty at the line's start.
fn opens(before: &str) -> bool {
    matches!(
        before,
        "" | "(" | "," | "=" | "return" | "&&" | "||" | "?" | ":"
    )
}

/// Tells whether a token behind a constant leaves it to the operator before it.
///
/// # Arguments
///
/// * `after` - The token, empty at the line's end.
fn closes(after: &str) -> bool {
    matches!(
        after,
        "" | ")" | "]" | "," | ";" | "&&" | "||" | "?" | ":" | "|" | "^"
    )
}

#[cfg(test)]
mod tests {
    use super::{LINE_MAX, Naming, naming};

    /// Loads of 32 bits and how each is named in 64-bit text.
    const LOADS: [(&str, Naming); 41] = [
        ("return @ >> 1;", Naming::Cast),
        ("return @ / 3;", Naming::Cast),
        ("return @ % 3;", Naming::Cast),
        ("return @ < 3;", Naming::Cast),
        ("if (a2 >= @) {", Naming::Cast),
        ("return ((@ - 1) & 0xffffffff) >> 1;", Naming::Cast),
        ("return (uint64_t)@ << 4;", Naming::Cast),
        ("return (uint64_t)(@) << 4;", Naming::Cast),
        ("return (double)@;", Naming::Cast),
        ("return (float)@;", Naming::Cast),
        ("return @;", Naming::Cast),
        ("var1 = @;", Naming::Cast),
        ("*(uint64_t*)(a2 + 8) = @;", Naming::Cast),
        ("*(uint64_t*)a2 = @;", Naming::Cast),
        ("g64_140003000 = @;", Naming::Cast),
        ("return ((uint8_t*)a2)[@];", Naming::Cast),
        ("return @ == a2;", Naming::Cast),
        ("return @ == 0xffffffff;", Naming::Cast),
        ("return lzcnt(@);", Naming::Cast),
        ("return ((@ & 0xff) - 1) >> 1;", Naming::Cast),
        ("return a2 + @ & 3;", Naming::Cast),
        ("return a2 & @;", Naming::Cast),
        ("@ >>= 1;", Naming::Kept),
        ("@ /= 3;", Naming::Kept),
        ("@ %= 3;", Naming::Kept),
        ("@ = 5;", Naming::Bare),
        ("@ += 1;", Naming::Bare),
        ("@++;", Naming::Bare),
        ("return &@;", Naming::Bare),
        ("*(uint32_t*)(a2 + 8) = @;", Naming::Bare),
        ("*(uint8_t*)a2 = @;", Naming::Bare),
        ("a2->kind = @;", Naming::Bare),
        ("g32_140003000 = @;", Naming::Bare),
        ("return (int32_t)@ < 0;", Naming::Bare),
        ("if (@ == 1) {", Naming::Bare),
        ("if (@ != 0 && a2 == 1) {", Naming::Bare),
        ("if (@) {", Naming::Bare),
        ("return !@;", Naming::Bare),
        ("switch (@) {", Naming::Bare),
        ("return f(a2, @, 3);", Naming::Bare),
        ("return ((@ & 0xff) >> 1);", Naming::Bare),
    ];

    /// Returns how a line names the load an `@` stands for.
    ///
    /// # Arguments
    ///
    /// * `line` - The line.
    /// * `bits` - The load's width.
    /// * `word` - The machine word in bits.
    fn named(line: &str, bits: u8, word: u8) -> Naming {
        let load = format!("*(uint{bits}_t*)(a1 + 4)");
        let at = line.find('@').unwrap_or_default();
        let text = line.replace('@', &load);
        naming(&text, &(at..at + load.len()), bits, word)
    }

    /// A load keeps its unsigned type where the line shows the field's sign,
    /// and nowhere else.
    ///
    /// # Panics
    ///
    /// When a load is named another way.
    #[test]
    fn a_load_is_cast_only_where_its_sign_shows() {
        for (line, expected) in LOADS {
            assert_eq!(named(line, 32, 64), expected, "{line}");
        }
    }

    /// The machine word and the load's width decide what widens it, and a line
    /// too long to read keeps its load.
    ///
    /// # Panics
    ///
    /// When a load is named another way.
    #[test]
    fn a_widening_depends_on_the_word_and_the_width() {
        for (line, bits, word, expected) in [
            ("return @;", 32, 32, Naming::Bare),
            ("var1 = @;", 32, 32, Naming::Bare),
            ("return @;", 8, 32, Naming::Cast),
            ("return @;", 64, 64, Naming::Bare),
            ("return @ >> 1;", 64, 64, Naming::Cast),
            ("return (int32_t)@;", 8, 64, Naming::Cast),
            ("if (@ == 0x7f) {", 8, 64, Naming::Bare),
            ("if (@ == 0x80) {", 8, 64, Naming::Cast),
            ("switch (@) {", 8, 64, Naming::Cast),
            ("return (@ & 0xf0) == 0x80;", 8, 64, Naming::Bare),
        ] {
            assert_eq!(
                named(line, bits, word),
                expected,
                "{line}, {bits} of {word}"
            );
        }
        let long = format!("return @ + {};", "1".repeat(LINE_MAX));
        assert_eq!(named(&long, 32, 64), Naming::Kept);
    }
}
