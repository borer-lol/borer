//! The callees whose arguments C hands over unconverted: those of a variadic
//! list, and those of a callee the text leaves undeclared.
//!
//! C converts an argument to the type its parameter is declared with. Without
//! one it passes a `uint32_t` as 32 bits, whatever the callee reads. A format
//! says what `printf` reads of each argument, so one it reads whole is cast to
//! 64 bits, as is a negative constant the machine set 64 bits of ([`widened`]).

use std::borrow::Cow;
use std::collections::BTreeMap;
use std::ops::Range;

use super::ctext::{Ast, Un};
use super::data_model::DataModel;
use super::format::{Arg, Format, characters};
use super::kept::{Declared, LINE_MAX, Wide};
use super::lexer::{Lex, Line};
use super::line::opening_paren;
use crate::program::{Arch, BinaryFormat};

/// A callee with arguments no declaration converts.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct Open {
    /// How many arguments its declaration converts, none without one.
    pub(super) fixed: usize,
    /// What says how it reads the others.
    pub(super) rest: Rest,
}

/// What says how a callee reads the arguments no declaration converts.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Rest {
    /// They are a variadic list, which a format reads if the callee takes one.
    Listed(Option<Format>),
    /// Nothing: it is an import no library states, which may well declare them.
    Unstated,
    /// Its own code, for a function of the image the text calls undeclared.
    Undeclared,
}

impl Open {
    /// Returns the format the callee takes, if it takes one.
    fn format(&self) -> Option<Format> {
        match self.rest {
            Rest::Listed(format) => format,
            Rest::Unstated | Rest::Undeclared => None,
        }
    }
}

/// What of an argument its callee reads.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Reads {
    /// What C hands over: a declared parameter converts the argument, or the
    /// callee reads no more than an `int`.
    Taken,
    /// 64 bits, which a narrower argument does not have.
    Whole,
    /// A pointer, which is 64 bits too.
    Pointer,
    /// Nothing says, of an argument C hands over in 32 bits.
    Unknown,
    /// Nothing says, nor whether the callee declares a parameter for it.
    Unstated,
    /// What the callee's own code reads of the register or the stack slot. A
    /// `mov` of 32 bits clears the rest of a register, and leaves the rest of a
    /// slot (the fifth Win64 argument) as it was, which a run takes for zeros.
    Undeclared,
}

impl Reads {
    /// Tells whether the callee reads what C hands over ([`Reads::Taken`]).
    pub(super) fn taken(self) -> bool {
        match self {
            Self::Taken => true,
            Self::Whole | Self::Pointer | Self::Unknown | Self::Unstated | Self::Undeclared => {
                false
            }
        }
    }
}

/// The callees of a text with arguments no declaration converts, by the names
/// the text calls them.
#[derive(Debug)]
pub(super) struct Callees {
    /// The file's format, which gives the width of a `long`.
    system: BinaryFormat,
    /// The file's instruction set, which says what setting an `int` leaves above
    /// it.
    arch: Arch,
    /// The callees.
    open: BTreeMap<String, Open>,
}

/// What the callee of one call reads of its arguments.
#[derive(Debug)]
pub(super) struct CallReads {
    /// The file's format, which gives the width of a `long`.
    system: BinaryFormat,
    /// How many arguments the callee's declaration converts.
    fixed: usize,
    /// What the format the call passes asks for past those, nothing where the
    /// call passes none that reads.
    asked: Vec<Arg>,
    /// What the callee reads of an argument no format asks for.
    others: Reads,
}

impl CallReads {
    /// Returns what the callee reads of the argument at a position from zero.
    ///
    /// # Arguments
    ///
    /// * `place` - The position.
    pub(super) fn of(&self, place: usize) -> Reads {
        let Some(variable) = place.checked_sub(self.fixed) else {
            return Reads::Taken;
        };
        match self.asked.get(variable) {
            Some(Arg::Int | Arg::Double) => Reads::Taken,
            Some(Arg::CLong) if self.system == BinaryFormat::Pe => Reads::Taken,
            Some(Arg::CLong | Arg::Word | Arg::Long) => Reads::Whole,
            Some(Arg::Pointer) => Reads::Pointer,
            None => self.others,
        }
    }
}

impl Callees {
    /// Returns the callees of a text.
    ///
    /// # Arguments
    ///
    /// * `system` - The file's format.
    /// * `arch` - The file's instruction set.
    /// * `open` - The callees, by name.
    pub(super) fn new(system: BinaryFormat, arch: Arch, open: BTreeMap<String, Open>) -> Self {
        Self { system, arch, open }
    }

    /// Tells whether a constant with all 64 bits set is no `int`.
    ///
    /// A 32-bit write clears the upper half on every 64-bit target but RISC-V,
    /// which sign-extends an `int` into its register: `li a1, -5` sets either.
    fn sets_wide(&self) -> bool {
        match self.arch {
            Arch::RiscV64 => false,
            Arch::X86 | Arch::X86_64 | Arch::Arm | Arch::Arm64 | Arch::RiscV32 | Arch::Unknown => {
                true
            }
        }
    }

    /// Tells whether one of the callees has this last name: `Log` for
    /// `ns::Log`.
    ///
    /// # Arguments
    ///
    /// * `last` - The last name.
    pub(super) fn lists(&self, last: &str) -> bool {
        let mut names = self.open.keys().filter_map(|name| name.rsplit("::").next());
        names.any(|name| name == last)
    }

    /// Reads the format a call passes, or returns `None` where the callee's
    /// declaration converts every argument.
    ///
    /// # Arguments
    ///
    /// * `callee` - The callee's name.
    /// * `argument` - Returns the argument at a position, if it reads.
    pub(super) fn call<'e>(
        &self,
        callee: &str,
        argument: impl Fn(usize) -> Option<&'e Ast>,
    ) -> Option<CallReads> {
        let open = self.open.get(callee)?;
        let asked = open.format().and_then(|format| {
            let Some(Ast::Str(bytes)) = argument(format.at) else {
                return None;
            };
            format.arguments(&characters(bytes, format.wide))
        });
        Some(CallReads {
            system: self.system,
            fixed: open.fixed,
            asked: asked.unwrap_or_default(),
            others: match open.rest {
                Rest::Listed(_) => Reads::Unknown,
                Rest::Unstated => Reads::Unstated,
                Rest::Undeclared => Reads::Undeclared,
            },
        })
    }
}

/// Returns the name of the function a call of a second result names: `f` for
/// `f__rdx(a1)`, which reads what `f(a1)` left in `rdx`. `None` for any other
/// name.
///
/// # Arguments
///
/// * `callee` - The name called.
pub(super) fn first_result(callee: &str) -> Option<&str> {
    callee.strip_suffix("__rdx").filter(|name| !name.is_empty())
}

/// Tells whether a line may hand a call a negative constant, `f(-5)` or
/// `f(a1, -5)`.
///
/// # Arguments
///
/// * `line` - The line.
fn hands_negative(line: &str) -> bool {
    line.match_indices('-').any(|(at, _)| {
        let (head, tail) = (line.get(..at), line.get(at + 1..));
        head.is_some_and(|head| head.ends_with('(') || head.ends_with(", "))
            && tail.is_some_and(|tail| tail.starts_with(|c: char| c.is_ascii_digit()))
    })
}

/// Tells whether a text may hand a callee something [`Callees`] decides: a string
/// literal with a conversion, or a sign extension or a negative constant inside a
/// call.
///
/// # Arguments
///
/// * `text` - The function.
pub(super) fn may_matter(text: &str) -> bool {
    let formats = |line: &str| {
        let literal = line.split_once('"');
        literal.is_some_and(|(_, rest)| rest.contains('%'))
    };
    let extends = |line: &str| {
        let head = line.rsplit_once(Wide::Int64.cast()).map(|(head, _)| head);
        head.is_some_and(|head| {
            let mut pairs = head.bytes().zip(head.bytes().skip(1));
            pairs.any(|(name, open)| open == b'(' && (name == b'_' || name.is_ascii_alphanumeric()))
        })
    };
    text.lines()
        .any(|line| formats(line) || extends(line) || hands_negative(line))
}

/// A call of a named callee.
#[derive(Debug, PartialEq, Eq)]
pub(super) struct Call<'t> {
    /// The callee, with its namespaces.
    pub(super) name: &'t str,
    /// The bytes each argument takes in the line.
    pub(super) args: Vec<Range<usize>>,
}

/// A bracket still open: the callee's name where it opens a call, where the
/// argument being read starts, and the arguments before it.
type Level<'t> = (Option<&'t str>, usize, Vec<Range<usize>>);

/// Returns the calls a line makes of named callees, an inner one first.
///
/// A member's (`p->f(a1)`) and one of a name after a template's or an
/// anonymous namespace's `::` are left out, and so is every call of a line
/// longer than [`LINE_MAX`].
///
/// # Arguments
///
/// * `text` - The line.
pub(super) fn calls(text: &str) -> Vec<Call<'_>> {
    let mut out = Vec::new();
    if text.len() > LINE_MAX || !text.contains('(') {
        return out;
    }
    let line = Line::of(text);
    let mut levels: Vec<Level<'_>> = Vec::new();
    for (k, tok) in line.toks.iter().enumerate() {
        match line.punct(k) {
            "(" => levels.push((called(text, &line, k), tok.end, Vec::new())),
            "[" | "{" => levels.push((None, tok.end, Vec::new())),
            "," => {
                if let Some((_, from, args)) = levels.last_mut() {
                    args.push(*from..tok.at);
                    *from = tok.end;
                }
            }
            ")" | "]" | "}" => {
                let Some((Some(name), from, mut args)) = levels.pop() else {
                    continue;
                };
                let last = text.get(from..tok.at).unwrap_or("");
                if !args.is_empty() || !last.trim().is_empty() {
                    args.push(from..tok.at);
                }
                out.push(Call { name, args });
            }
            _ => {}
        }
    }
    out
}

/// Returns the name before a call's parenthesis, with its namespaces, or `None`
/// when the callee is no plain name.
///
/// # Arguments
///
/// * `text` - The line.
/// * `line` - Its tokens.
/// * `open` - The parenthesis among them.
fn called<'t>(text: &'t str, line: &Line<'_>, open: usize) -> Option<&'t str> {
    let named = |k: usize| line.toks.get(k).filter(|t| t.lex == Lex::Name);
    let mut first = open.checked_sub(1)?;
    let end = named(first)?.end;
    while let Some(outer) = first.checked_sub(2)
        && line.is(first - 1, "::")
        && named(outer).is_some()
    {
        first = outer;
    }
    let before = first.checked_sub(1).map_or("", |k| line.punct(k));
    if matches!(before, "::" | "." | "->") {
        return None;
    }
    text.get(named(first)?.at..end)
}

/// Casts to 64 bits each argument that C passes narrower than the format says
/// its callee reads, and each negative constant nothing converts.
///
/// Such a constant goes to a callee of the image that reads it by its own code, or
/// that takes it in `...` with no format. One of a 32-bit write is spelled
/// `0xfffffffb`, so `-5` is one the machine set all 64 bits of. On RISC-V that
/// is how an `int` is set too, and it stays as it is.
///
/// The cast keeps the argument's sign, so it hands over the value the text
/// gives it. A zero read as a pointer is spelled `nullptr`, which C passes as one
/// where `NULL` may be an `int`. An argument the text gives no type is left as it
/// is, and so is any other whose reading nothing says: the machine moves any 32-bit
/// value with a zero-extending write, which shows no 64-bit read.
///
/// # Arguments
///
/// * `text` - The finished function.
/// * `model` - What the names of the types mean, and the callees.
pub(super) fn widened(text: &str, model: DataModel<'_>) -> String {
    let Some(callees) = model.callees else {
        return text.to_owned();
    };
    let head: Vec<String> = text.lines().map(str::to_owned).collect();
    let declared = Declared::read(&head, model);
    text.split_inclusive('\n')
        .map(|line| widened_line(line, callees, &declared))
        .collect()
}

/// Casts the arguments of one line ([`widened`]).
///
/// # Arguments
///
/// * `line` - The line.
/// * `callees` - The callees.
/// * `declared` - The function's types.
fn widened_line<'t>(line: &'t str, callees: &Callees, declared: &Declared<'_>) -> Cow<'t, str> {
    if !line.contains('%') && !hands_negative(line) {
        return Cow::Borrowed(line);
    }
    let mut edits: Vec<(Range<usize>, String)> = Vec::new();
    for call in calls(line) {
        if !callees.open.contains_key(call.name) {
            continue;
        }
        let read = |span: &Range<usize>| declared.expression(line.get(span.clone())?);
        let values: Vec<Option<Ast>> = call.args.iter().map(read).collect();
        let argument = |at: usize| values.get(at)?.as_ref();
        let Some(reads) = callees.call(call.name, argument) else {
            continue;
        };
        for (place, span) in call.args.iter().enumerate() {
            let Some(value) = argument(place) else {
                continue;
            };
            let pointer = match reads.of(place) {
                Reads::Unknown | Reads::Undeclared if callees.sets_wide() && is_negative(value) => {
                    false
                }
                Reads::Taken | Reads::Unknown | Reads::Unstated | Reads::Undeclared => continue,
                Reads::Whole => false,
                Reads::Pointer => true,
            };
            let Some(ty) = declared.narrow_type(value) else {
                continue;
            };
            let text = line.get(span.clone()).unwrap_or("");
            let start = span.end - text.trim_start().len();
            let end = span.start + text.trim_end().len();
            if pointer && matches!(value, Ast::Int(0, _)) {
                edits.push((start..end, "nullptr".to_owned()));
                continue;
            }
            let wide = if ty.signed() {
                Wide::Int64
            } else {
                Wide::Uint64
            };
            if binds_loosely(value) && !enclosed(text.trim()) {
                edits.push((start..start, format!("{}(", wide.cast())));
                edits.push((end..end, ")".to_owned()));
            } else {
                edits.push((start..start, wide.cast().to_owned()));
            }
        }
    }
    if edits.is_empty() {
        return Cow::Borrowed(line);
    }
    edits.sort_by_key(|(span, _)| span.start);
    let mut out = String::with_capacity(line.len() + edits.len() * Wide::Uint64.cast().len());
    let mut from = 0;
    for (span, piece) in &edits {
        out.push_str(line.get(from..span.start).unwrap_or(""));
        out.push_str(piece);
        from = span.end;
    }
    out.push_str(line.get(from..).unwrap_or(""));
    Cow::Owned(out)
}

/// Tells whether an expression is a negative constant, `-5`.
///
/// # Arguments
///
/// * `e` - The expression.
fn is_negative(e: &Ast) -> bool {
    matches!(e, Ast::Un(Un::Neg, x) if matches!(**x, Ast::Int(..)))
}

/// Tells whether a cast before an expression would take its first operand only.
///
/// # Arguments
///
/// * `e` - The expression.
fn binds_loosely(e: &Ast) -> bool {
    match e {
        Ast::Bin(..) | Ast::Logic(..) | Ast::Pick(..) | Ast::Assign(..) => true,
        Ast::Int(..)
        | Ast::Float(..)
        | Ast::Str(_)
        | Ast::Name(_)
        | Ast::Un(..)
        | Ast::Cast(..)
        | Ast::Call(..)
        | Ast::Index(..)
        | Ast::Arrow(..)
        | Ast::Step(..) => false,
    }
}

/// Tells whether one pair of parentheses holds a whole expression.
///
/// # Arguments
///
/// * `text` - The expression.
fn enclosed(text: &str) -> bool {
    let inner = text.strip_suffix(')');
    inner.is_some_and(|inner| opening_paren(text, inner.len()) == Some(0))
}

#[cfg(test)]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
mod tests {
    use super::{Callees, Open, Rest, calls, may_matter, widened};
    use crate::analysis::decompile::data_model::DataModel;
    use crate::analysis::decompile::format::Format;
    use crate::analysis::typelib;
    use crate::program::{Arch, BinaryFormat};

    /// A callee's name and the text of its arguments.
    type Read<'t> = (&'t str, &'t [&'t str]);

    /// A string, a comment and a nested call hide no argument, a namespace is
    /// part of the name, and a member or a cast is no named callee.
    #[test]
    fn calls_are_read_with_their_arguments() {
        const CASES: &[(&str, &[Read<'_>])] = &[
            (r#"f("(,", a1);"#, &[("f", &[r#""(,""#, " a1"])]),
            (
                "ns::Log(g(a1, 2), a3[b, c]);",
                &[
                    ("g", &["a1", " 2"]),
                    ("ns::Log", &["g(a1, 2)", " a3[b, c]"]),
                ],
            ),
            ("v = f();", &[("f", &[])]),
            ("f(a1 /* , */);", &[("f", &["a1 /* , */"])]),
            ("p->f(a1); x.f(a1); T<int>::f(a1); (*a2)(a1);", &[]),
            ("// f(a1)", &[]),
        ];
        for (line, expected) in CASES {
            let read = calls(line);
            let read: Vec<(&str, Vec<&str>)> = read
                .iter()
                .map(|c| {
                    (
                        c.name,
                        c.args.iter().filter_map(|a| line.get(a.clone())).collect(),
                    )
                })
                .collect();
            let expected: Vec<(&str, Vec<&str>)> =
                expected.iter().map(|(n, a)| (*n, a.to_vec())).collect();
            assert_eq!(read, expected, "{line}");
        }
    }

    /// The callees are read for a format or a sign extension handed to a call,
    /// not for a remainder or an extension no call takes.
    #[test]
    fn the_callees_are_read_only_where_they_may_matter() {
        for (text, expected) in [
            (r#"printf("a\"b %d", a1);"#, true),
            ("var1 = g(a1, (int64_t)a2);", true),
            ("var1 = g(a1, 2 * (int64_t)a2);", true),
            ("var1 = g(a1, -5);", true),
            ("g(-5);", true),
            ("var1 = a1 - 5;\ng(a1 -5, -a1);", false),
            ("var1 = a1 % 10;\ng(var1);", false),
            (r#"puts("done");"#, false),
            ("return (int64_t)a1 / 2;", false),
            ("if ((int64_t)a1 < 0) {\n    g(a1);", false),
        ] {
            assert_eq!(may_matter(text), expected, "{text}");
        }
    }

    /// A negative constant is cast where nothing converts it, and not where the
    /// callee declares the parameter or may, where it has 64 bits, or where it is
    /// spelled as the 32 bits the machine set.
    #[test]
    fn a_negative_constant_nothing_converts_is_cast() {
        const HEAD: &str = "// signature: void f(uint64_t a1)\n\n";
        for (rest, line, expected) in [
            (Rest::Undeclared, "g(a1, -5);", "g(a1, (int64_t)-5);"),
            (Rest::Undeclared, "g(a1, 0xfffffffb);", "g(a1, 0xfffffffb);"),
            (Rest::Undeclared, "g(a1, 5);", "g(a1, 5);"),
            (
                Rest::Undeclared,
                "g(a1, -4294967291);",
                "g(a1, -4294967291);",
            ),
            (Rest::Listed(None), "g(-1, -5);", "g(-1, (int64_t)-5);"),
            (Rest::Unstated, "g(a1, -5);", "g(a1, -5);"),
        ] {
            let system = BinaryFormat::Pe;
            let callees = Callees::new(
                system,
                Arch::X86_64,
                [("g".to_owned(), Open { fixed: 1, rest })].into(),
            );
            let model = DataModel {
                format: system,
                callees: Some(&callees),
                ..DataModel::unknown(64)
            };
            let text = widened(&format!("{HEAD}{line}\n"), model);
            assert_eq!(text, format!("{HEAD}{expected}\n"), "{rest:?}");
        }
    }

    /// Each argument a format reads at 64 bits is cast by its own sign, and one
    /// it reads as an `int`, one already as wide and a fixed one are not. A
    /// `long` is as wide as the file's system has it.
    #[test]
    fn an_argument_a_format_reads_whole_is_cast() {
        const HEAD: &str = "// signature: void f(uint32_t a1, int32_t a2, uint64_t a3)\n\n";
        let (pe, elf) = (BinaryFormat::Pe, BinaryFormat::Elf);
        for (system, line, expected) in [
            (
                pe,
                r#"printf("%llu", a1);"#,
                r#"printf("%llu", (uint64_t)a1);"#,
            ),
            (
                pe,
                r#"printf("%lld", a2);"#,
                r#"printf("%lld", (int64_t)a2);"#,
            ),
            (
                pe,
                r#"printf("%d %x", a1, a2);"#,
                r#"printf("%d %x", a1, a2);"#,
            ),
            (pe, r#"printf("%p", a3);"#, r#"printf("%p", a3);"#),
            (
                pe,
                r#"printf("%s %p %llu %d", 0, 0, 0, 0);"#,
                r#"printf("%s %p %llu %d", nullptr, nullptr, (int64_t)0, 0);"#,
            ),
            (pe, r#"printf("%lu", a1);"#, r#"printf("%lu", a1);"#),
            (
                elf,
                r#"printf("%lu", a1);"#,
                r#"printf("%lu", (uint64_t)a1);"#,
            ),
            (
                pe,
                r#"printf("(%d) %zu\n", a1, a1 + 1);"#,
                r#"printf("(%d) %zu\n", a1, (uint64_t)(a1 + 1));"#,
            ),
            (
                pe,
                r#"printf("%zu", (a1 + 1));"#,
                r#"printf("%zu", (uint64_t)(a1 + 1));"#,
            ),
            (
                pe,
                r#"printf("%zu", *(uint32_t*)a3);"#,
                r#"printf("%zu", (uint64_t)*(uint32_t*)a3);"#,
            ),
            (pe, "printf(a3, a1);", "printf(a3, a1);"),
        ] {
            let printf = typelib::declared("printf", system).expect("the library has it");
            let format = Format::of(printf);
            assert!(format.is_some());
            let open = Open {
                fixed: 1,
                rest: Rest::Listed(format),
            };
            let callees = Callees::new(system, Arch::X86_64, [("printf".to_owned(), open)].into());
            let model = DataModel {
                format: system,
                callees: Some(&callees),
                ..DataModel::unknown(64)
            };
            let text = widened(&format!("{HEAD}{line}\n"), model);
            assert_eq!(text, format!("{HEAD}{expected}\n"), "{system:?}");
        }
    }
}
