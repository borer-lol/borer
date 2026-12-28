//! Where a line shows the sign of a load that a named field may give one.
//!
//! The lifter reads a field through an unsigned load, `*(uint32_t*)(a1 + 4)`.
//! Named, it has the type its structure declares: `a1->kind` of an `enum` or
//! a `LONG` is an `int`, which C shifts, divides, compares and widens by its
//! sign.

use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;

use super::{Stated, TypedFields, Width, c_width, letter_width};
use crate::analysis::decompile::data_model::DataModel;
use crate::analysis::decompile::helper::Helper;
use crate::analysis::decompile::interp::header::{RESULT, global_name};
use crate::analysis::decompile::kept::{Declared, LINE_MAX};
use crate::analysis::decompile::lexer::{Lex, Line};
use crate::analysis::decompile::line::{is_ident_char, is_temp_name, parse_const};
use crate::analysis::decompile::vars::is_var_name;

/// The most bits a function returns whole: in 32-bit text two registers' worth.
const RESULT_BITS_MAX: u8 = 64;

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
/// overflow, and what reads the result reads its sign. An argument of 32 bits
/// handed on whole takes none, as a variable does not. A narrower one does,
/// since a parameter is rarely as narrow.
///
/// # Arguments
///
/// * `line` - The line, no field on it named yet: a load spells its width and a
///   field does not.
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

/// The C type of a field if it is signed, then if it is not: one type twice
/// where its declaration says which.
pub(crate) type SignedOrNot = [&'static str; 2];

/// How a body reads the fields its typed pointers name.
#[derive(Debug, Default, Clone)]
pub(crate) struct FieldReads {
    /// The casts that hide the sign of a field, each with its field
    /// ([`sign_casts`]).
    pub(crate) casts: BTreeSet<String>,
    /// The C types each field may have ([`field_types`]).
    pub(crate) types: BTreeMap<String, SignedOrNot>,
}

impl FieldReads {
    /// Returns the heap bytes it holds.
    pub(crate) fn bytes(&self) -> usize {
        name_bytes(&self.casts)
            + name_bytes(self.types.keys())
            + self.types.len() * size_of::<SignedOrNot>()
    }
}

/// Returns the heap bytes a sorted collection of names holds, its nodes' spare
/// room left out.
///
/// # Arguments
///
/// * `names` - The names.
pub(in crate::analysis::decompile) fn name_bytes<'n>(
    names: impl IntoIterator<Item = &'n String>,
) -> usize {
    let held = |name: &String| size_of::<String>() + name.capacity();
    names.into_iter().map(held).sum()
}

/// Returns how a body reads the fields of some typed pointers.
///
/// # Arguments
///
/// * `body` - The body, its fields named.
/// * `typed` - The typed pointers and their fields.
pub(in crate::analysis::decompile) fn field_reads(
    body: &str,
    typed: &[(String, TypedFields)],
) -> FieldReads {
    FieldReads {
        casts: sign_casts(body, typed),
        types: field_types(body, typed),
    }
}

/// Returns the C types each field a body names may have: `a1->hits` is a
/// `uint32_t`, `a1->kind` that or an `int32_t`.
///
/// The fields of a numbered variable (`var1`, `tmp_1`) are not typed: a later
/// pass may give its name to another. A name two fields of different types share
/// is left out, as is a pointer.
///
/// # Arguments
///
/// * `body` - The body, its fields named.
/// * `typed` - The typed pointers and their fields.
fn field_types(body: &str, typed: &[(String, TypedFields)]) -> BTreeMap<String, SignedOrNot> {
    let mut types: BTreeMap<String, Option<SignedOrNot>> = BTreeMap::new();
    let lasting = |var: &str| !is_var_name(var) && !is_temp_name(var);
    for (var, fields) in typed.iter().filter(|(var, _)| lasting(var)) {
        let read = format!("{var}->");
        let named: BTreeSet<&str> = body
            .match_indices(&read)
            .filter(|&(at, _)| !body[..at].ends_with(is_ident_char))
            .map(|(at, _)| {
                let tail = &body[at + read.len()..];
                let end = tail.find(|c| !is_ident_char(c)).unwrap_or(tail.len());
                &tail[..end]
            })
            .collect();
        for (name, load) in fields.values().filter(|(n, _)| named.contains(n.as_str())) {
            let unsigned = letter_width(load.letter).map(|w| w.c);
            let signed = match load.stated {
                Stated::Own => unsigned,
                Stated::Signed(_) => letter_width(&load.letter.replace('u', "i")).map(|w| w.c),
                Stated::Pointer => None,
            };
            let ty = signed
                .zip(unsigned)
                .map(|(signed, unsigned)| [signed, unsigned]);
            types
                .entry(format!("{read}{name}"))
                .and_modify(|known| *known = known.filter(|known| Some(*known) == ty))
                .or_insert(ty);
        }
    }
    types
        .into_iter()
        .filter_map(|(field, ty)| Some((field, ty?)))
        .collect()
}

/// Returns the casts a body gives fields that may be signed, each spelled with
/// its field: `(uint32_t)a1->kind`.
///
/// # Arguments
///
/// * `body` - The body, its fields named.
/// * `typed` - The typed pointers and their fields.
fn sign_casts(body: &str, typed: &[(String, TypedFields)]) -> BTreeSet<String> {
    let mut casts = BTreeSet::new();
    for (var, fields) in typed {
        let read = format!("){var}->");
        for (at, _) in body.match_indices(&read) {
            let (head, tail) = (&body[..at], &body[at + read.len()..]);
            let end = tail.find(|c| !is_ident_char(c)).unwrap_or(tail.len());
            let name = &tail[..end];
            let width = head.rsplit_once('(').and_then(|(_, ty)| c_width(ty));
            let signed = |w: &Width| {
                let mut named = fields.values().filter(|(n, _)| n == name);
                named.any(|(_, load)| load.signed_in().is_some() && load.letter == w.letter)
            };
            if let Some(width) = width.filter(|w| signed(w)) {
                casts.insert(format!("({}{read}{name}", width.c));
            }
        }
    }
    casts
}

/// Drops the cast of a field where a variable or the result takes the value
/// whole and is an integer no wider than it.
///
/// Cut to that width, the field and its cast are the same bits.
///
/// # Arguments
///
/// * `text` - A decompiled function, its locals typed.
/// * `casts` - The casts to drop ([`sign_casts`]), all of integer fields.
/// * `model` - What the names of the types mean.
pub(in crate::analysis::decompile) fn drop_sign_casts(
    text: String,
    casts: &BTreeSet<String>,
    model: DataModel<'_>,
) -> String {
    if casts.is_empty() {
        return text;
    }
    let mut lines: Vec<String> = text.lines().map(str::to_owned).collect();
    let declared = Declared::read(&lines, model);
    let mut dropped = false;
    for line in &mut lines {
        if let Some(cast) = idle_cast(line, casts, &declared) {
            line.replace_range(cast, "");
            dropped = true;
        }
    }
    if dropped {
        lines.join("\n") + "\n"
    } else {
        text
    }
}

/// Finds the cast on a line that what takes the value makes idle.
///
/// # Arguments
///
/// * `line` - The line.
/// * `casts` - The casts of fields.
/// * `declared` - The types the text gives its names.
///
/// # Returns
///
/// The cast's bytes, its parentheses included.
fn idle_cast(
    line: &str,
    casts: &BTreeSet<String>,
    declared: &Declared<'_>,
) -> Option<Range<usize>> {
    let statement = line.strip_suffix(';')?;
    let (target, value) = match statement.trim_start().strip_prefix("return ") {
        Some(value) => (RESULT, value),
        None => statement.trim_start().split_once(" = ")?,
    };
    let (ty, _) = casts.get(value)?.strip_prefix('(')?.split_once(')')?;
    let bits = c_width(ty)?.ty.bits(declared.word)?;
    let start = statement.len() - value.len();
    declared
        .fits(target, bits)
        .then_some(start..start + ty.len() + 2)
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
        match (self.before(1), self.after(0)) {
            (_, "=" | "+=" | "-=" | "*=" | "&=" | "|=" | "^=" | "<<=" | "++" | "--")
            | ("!" | "++" | "--", _)
            | ("(" | "=" | "return" | "&&" | "||", "&&" | "||" | "?")
            | ("&&" | "||", ")") => false,
            (")", _) => {
                let cast = c_width(self.before(2)).filter(|_| self.before(3) == "(");
                cast.is_none_or(|to| {
                    to.letter.starts_with('f') || to.ty.bits(word).is_some_and(|to| to > bits)
                })
            }
            ("return", ";") => bits < RESULT_BITS_MAX,
            ("[", "]") => word > bits,
            ("=", ";") => self.target_bits(word) > bits,
            ("(", ")") if matches!(self.before(2), "if" | "while") => false,
            ("(", ")") if self.before(2) == "switch" => bits < 32,
            ("(" | ",", ")" | ",") => bits < 32 || self.is_helper_argument(),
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
    ///
    /// A `|`, a `^` and the arms of a `?` give their result the value's type.
    fn computes(&self) -> bool {
        let read = match self.after(0) {
            "|" | "^" | ":" => false,
            "==" | "!=" | ">>" => true,
            after => closes(after),
        };
        let whole = opens(self.before(1)) && !matches!(self.before(1), "?" | ":");
        !whole || !read || self.is_helper_argument()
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
    /// A target the line does not size, a field already named or a name the
    /// program gives, may be as wide as the machine word, as a register's
    /// variable is before it is typed.
    ///
    /// # Arguments
    ///
    /// * `word` - The machine word in bits.
    fn target_bits(&self, word: u8) -> u8 {
        let name = self.before(2);
        let of_type = |ty: &str| c_width(ty).and_then(|to| to.ty.bits(word));
        let stated = if name == ")" {
            let close = self.toks.start.saturating_sub(2);
            let address = Self {
                line: self.line,
                toks: enclosing(self.line, close).unwrap_or(0)..close,
            };
            let stores = address.before(1) == ")" && address.before(2) == "*";
            of_type(address.before(3)).filter(|_| stores)
        } else if self.before(3) == ")" && self.before(4) == "*" {
            of_type(self.before(5))
        } else if matches!(self.before(3), "->" | ".") {
            None
        } else {
            global_name(name).and_then(|(_, ty)| ty.bits(word))
        };
        stated.unwrap_or(word)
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
    use super::super::{FieldLoad, Stated};
    use super::{
        DataModel, FieldReads, LINE_MAX, Naming, SignedOrNot, drop_sign_casts, field_reads, naming,
    };
    use std::collections::{BTreeMap, BTreeSet};

    /// Loads of 32 bits and how each is named in 64-bit text.
    const LOADS: [(&str, Naming); 47] = [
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
        ("return ((@ & 0xff) | a2) >> 1;", Naming::Cast),
        ("return (@ & 0xff ^ a2) >> 1;", Naming::Cast),
        ("return (a3 ? @ & 0xff : a2) >> 1;", Naming::Cast),
        ("return (a3 ? a2 : (@ & 0xff)) >> 1;", Naming::Cast),
        ("a2->kind = @;", Naming::Cast),
        ("count = @;", Naming::Cast),
        ("arg_8 = @;", Naming::Cast),
        ("@ >>= 1;", Naming::Kept),
        ("@ /= 3;", Naming::Kept),
        ("@ %= 3;", Naming::Kept),
        ("@ = 5;", Naming::Bare),
        ("@ += 1;", Naming::Bare),
        ("@++;", Naming::Bare),
        ("return &@;", Naming::Bare),
        ("*(uint32_t*)(a2 + 8) = @;", Naming::Bare),
        ("*(uint8_t*)a2 = @;", Naming::Bare),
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

    /// A field loses its cast where an integer no wider takes the value whole:
    /// a local, a global the text declares or the result.
    ///
    /// # Panics
    ///
    /// When a line reads another way.
    #[test]
    fn a_cast_goes_where_a_type_as_narrow_takes_the_value() {
        let casts = ["(uint32_t)a1->kind", "(uint8_t)a1->tag"].map(str::to_owned);
        let casts = BTreeSet::from(casts);
        let after = |result: &str, line: &str| {
            let head = format!(
                "// signature: {result} f(Item *a1)\nint32_t x;\nuint8_t b;\nuint64_t w;\nfloat r;\nlong l;"
            );
            let out = drop_sign_casts(
                format!("{head}\n\n{line}\n"),
                &casts,
                DataModel::unknown(64),
            );
            let body = out.strip_prefix(&head).expect("the header stays");
            body.trim_matches('\n').to_owned()
        };
        for (result, line, want) in [
            ("void", "x = (uint32_t)a1->kind;", "x = a1->kind;"),
            ("void", "  b = (uint32_t)a1->kind;", "  b = a1->kind;"),
            ("void", "b = (uint8_t)a1->tag;", "b = a1->tag;"),
            ("void", "x = (uint8_t)a1->tag;", "x = (uint8_t)a1->tag;"),
            ("void", "w = (uint32_t)a1->kind;", "w = (uint32_t)a1->kind;"),
            ("void", "r = (uint32_t)a1->kind;", "r = (uint32_t)a1->kind;"),
            ("void", "l = (uint32_t)a1->kind;", "l = (uint32_t)a1->kind;"),
            ("void", "q = (uint32_t)a1->kind;", "q = (uint32_t)a1->kind;"),
            ("void", "x = (uint32_t)a1->rate;", "x = (uint32_t)a1->rate;"),
            (
                "void",
                "x = (uint32_t)a1->kind >> 1;",
                "x = (uint32_t)a1->kind >> 1;",
            ),
            ("uint32_t", "return (uint32_t)a1->kind;", "return a1->kind;"),
            (
                "uint64_t",
                "return (uint32_t)a1->kind;",
                "return (uint32_t)a1->kind;",
            ),
            (
                "uint32_t",
                "return (uint8_t)a1->tag;",
                "return (uint8_t)a1->tag;",
            ),
        ] {
            assert_eq!(after(result, line), want, "{result}");
        }
    }

    /// Only the casts the body holds are kept, and only those of a field that may
    /// be signed at the width it is read.
    ///
    /// A field is typed when the body names it through a lasting name and its
    /// load has its type.
    ///
    /// # Panics
    ///
    /// When another cast is kept, or another field typed.
    #[test]
    fn only_the_fields_of_the_body_are_kept() {
        let signed = |letter| FieldLoad {
            letter,
            stated: Stated::Signed(64),
        };
        let next = FieldLoad {
            letter: "u64",
            stated: Stated::Pointer,
        };
        let fields = BTreeMap::from([
            (0, ("size".to_owned(), FieldLoad::plain("u32"))),
            (4, ("kind".to_owned(), signed("u32"))),
            (8, ("tag".to_owned(), signed("u8"))),
            (16, ("next".to_owned(), next)),
            (24, ("either".to_owned(), FieldLoad::plain("u32"))),
            (28, ("either".to_owned(), FieldLoad::plain("f32"))),
            (32, ("unread".to_owned(), FieldLoad::plain("u32"))),
        ]);
        let body = "x = (uint32_t)a1->kind;\ny = (uint32_t)a1->size + (uint16_t)a1->tag;\n\
                    z = (uint32_t)a1->kinds + (uint32_t)a2->kind + a1->tag;\n\
                    return a1->next == var1->size && a1->either == item->size;\n";
        let typed = ["a1", "item", "var1"].map(|var| (var.to_owned(), fields.clone()));
        let reads = field_reads(body, &typed);
        let casts = BTreeSet::from(["(uint32_t)a1->kind".to_owned()]);
        assert_eq!(reads.casts, casts);
        let types = [
            ("a1->size", ["uint32_t"; 2]),
            ("a1->kind", ["int32_t", "uint32_t"]),
            ("a1->tag", ["int8_t", "uint8_t"]),
            ("item->size", ["uint32_t"; 2]),
        ];
        let types = BTreeMap::from(types.map(|(field, types)| (field.to_owned(), types)));
        assert_eq!(reads.types, types);
    }

    /// A memo is told of every name the reads hold.
    ///
    /// # Panics
    ///
    /// When one is not counted.
    #[test]
    fn the_names_of_the_fields_are_weighed() {
        let reads = FieldReads {
            casts: BTreeSet::from(["(uint32_t)a1->kind".to_owned()]),
            types: BTreeMap::from([("a1->size".to_owned(), ["uint32_t"; 2])]),
        };
        let names = "(uint32_t)a1->kind".len() + "a1->size".len();
        let held = 2 * size_of::<String>() + size_of::<SignedOrNot>() + names;
        assert_eq!(reads.bytes(), held);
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
            ("return @;", 32, 32, Naming::Cast),
            ("var1 = @;", 32, 32, Naming::Bare),
            ("return @;", 8, 32, Naming::Cast),
            ("return @;", 64, 64, Naming::Bare),
            ("return @ >> 1;", 64, 64, Naming::Cast),
            ("return (int32_t)@;", 8, 64, Naming::Cast),
            ("if (@ == 0x7f) {", 8, 64, Naming::Bare),
            ("if (@ == 0x80) {", 8, 64, Naming::Cast),
            ("switch (@) {", 8, 64, Naming::Cast),
            ("*(uint32_t*)(a1 + 0x10) = @;", 8, 64, Naming::Cast),
            ("return f(@);", 8, 64, Naming::Cast),
            ("return f(a2, @);", 16, 32, Naming::Cast),
            ("a2->kind = @;", 32, 32, Naming::Bare),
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
