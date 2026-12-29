//! Names and types from evidence.
//!
//! The variables the webs pass made (`var1` to `varN`, [`super::vars`])
//! are named and typed by what the text shows they hold, the constants an
//! API takes are named by the group its declaration gives, and the test of
//! a call that answers yes or no is spelled as the call.
//!
//! First match wins, as a reader names them: the parameter of a declared
//! API a variable is passed to whole (`hKey`), the field a variable is
//! loaded from (`count` from `p->count`), and what its type says it holds
//! (`fp` for a C stream, `hFile` for the handle `CreateFileW` hands back).
//! A `for` loop's counter no line outside the loop names is `i`, `j` or
//! `k` by how deep the loop nests. A name the text already holds takes a
//! number or the next letter, so nothing shadows a function, a global or
//! a parameter, and a variable no evidence names keeps its number. Names
//! are spelling: no line reads anything else for them.

use std::borrow::Cow;
use std::cell::LazyCell;

use super::lexer::{Lex, Line};
use super::vars::source::written;
use super::vars::{PREFIX, Parts, declaration, is_var_name, parts};
use super::*;
use crate::analysis::typelib::{self, Decl, Os, Pass};
use crate::program::BinaryFormat;

/// The kinds of evidence, strongest first.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Rank {
    /// Passed whole as a declared API's parameter.
    Param,
    /// Loaded from a named field.
    Field,
    /// Holding a C stream or a handle, by the API's declared types.
    Type,
}

/// The names a loop counter takes, by how deep its loop nests, the next
/// one when the text already holds the first.
const COUNTERS: [&str; 5] = ["i", "j", "k", "m", "n"];

/// The verbs a handle API's name opens with, whose rest names the handle.
const HANDLE_VERBS: [&str; 6] = ["Create", "Open", "Get", "Duplicate", "Find", "Load"];

/// The type a C stream has, as the type library spells it.
const STREAM: &str = "FILE *";

/// The handle types a run reads as a pointer to nothing: what one holds
/// and how it compares are a machine word's.
const VOID_POINTERS: [&str; 8] = [
    "HANDLE",
    "HMODULE",
    "HINSTANCE",
    "HKEY",
    "PVOID",
    "LPVOID",
    "LPCVOID",
    "void *",
];

/// Words a name may not be: C's keywords and the type words a cast spells.
const RESERVED: [&str; 34] = [
    "if", "else", "while", "for", "do", "switch", "case", "default", "return", "goto", "break",
    "continue", "sizeof", "this", "int", "char", "short", "long", "void", "float", "double",
    "signed", "unsigned", "const", "struct", "union", "enum", "static", "uint64_t", "int64_t",
    "size_t", "bool", "true", "false",
];

/// The formats whose rows a text of unknown platform reads, in order: a
/// Windows binary's, else a POSIX one's.
const ANY_FORMAT: [BinaryFormat; 2] = [BinaryFormat::Pe, BinaryFormat::Elf];

/// The declaration of a function the text calls, whose parameter names
/// name what it is passed. The C library's rows name their parameters `s`
/// and `n`, which tell a reader nothing, so they give no names.
///
/// # Arguments
///
/// * `name` - The callee's name.
/// * `formats` - The formats whose rows to read, first match wins.
fn decl(name: &str, formats: &[BinaryFormat]) -> Option<&'static Decl> {
    any_decl(name, formats)
        .map(|(d, _)| d)
        .filter(|d| d.os != Os::C)
}

/// Any declaration of a function the text calls, the C library's rows
/// included, with the format whose rows it is.
///
/// # Arguments
///
/// * `name` - The callee's name.
/// * `formats` - The formats whose rows to read, first match wins.
fn any_decl(name: &str, formats: &[BinaryFormat]) -> Option<(&'static Decl, BinaryFormat)> {
    formats
        .iter()
        .find_map(|&f| typelib::declared(name, f).map(|d| (d, f)))
}

/// Tells whether a word can name a variable: an identifier no pass reads
/// as a register, a parameter, a slot, a temporary, a keyword, a type or
/// a constant.
///
/// # Arguments
///
/// * `w` - The word.
fn nameable(w: &str) -> bool {
    is_ident(w)
        && w.starts_with(|c: char| c.is_ascii_alphabetic())
        && !is_register_name(w)
        && !is_param_name(w)
        && !is_global_name(w)
        && !is_var_name(w)
        && !w
            .bytes()
            .all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_')
        && !["local_", "home_", "arg_", "field_", "sub_", "tmp_"]
            .iter()
            .any(|p| w.starts_with(p))
        && narrow_type(w).is_none()
        && !RESERVED.contains(&w)
}

/// The call a whole argument at token `k` is passed to, and its position.
///
/// # Arguments
///
/// * `l` - The line.
/// * `k` - The token.
///
/// # Returns
///
/// The callee's name, the argument's index from zero and the call's `(`
/// token, or `None` when the token is not a whole argument of a call by a
/// plain name.
pub(super) fn argument_of<'t>(l: &Line<'t>, k: usize) -> Option<(&'t str, usize, usize)> {
    let prev = k.checked_sub(1)?;
    if !(l.is(prev, "(") || l.is(prev, ",")) || !(l.is(k + 1, ")") || l.is(k + 1, ",")) {
        return None;
    }
    let (mut depth, mut commas, mut p) = (0usize, 0usize, k);
    let open = loop {
        p = p.checked_sub(1)?;
        if l.is(p, ")") || l.is(p, "]") {
            depth += 1;
        } else if l.is(p, "(") || l.is(p, "[") {
            if depth == 0 {
                break p;
            }
            depth -= 1;
        } else if depth == 0 && l.is(p, ",") {
            commas += 1;
        }
    };
    let c = open.checked_sub(1)?;
    let t = l.toks.get(c)?;
    let qualified = c
        .checked_sub(1)
        .is_some_and(|q| l.is(q, "::") || l.is(q, "->") || l.is(q, "."));
    (l.is(open, "(") && t.lex == Lex::Name && !qualified)
        .then(|| (l.text.get(t.at..t.end).unwrap_or(""), commas, open))
}

/// A whole-line assignment to one variable: `v = rhs;`.
///
/// # Arguments
///
/// * `line` - The line.
///
/// # Returns
///
/// The variable and the right side, or `None`.
fn assignment(line: &str) -> Option<(&str, &str)> {
    let (lhs, rhs) = line.trim().strip_suffix(';')?.split_once(" = ")?;
    (is_var_name(lhs) && !rhs.contains(" = ")).then_some((lhs, rhs))
}

/// The handle or pointer type a declared API hands back.
///
/// # Arguments
///
/// * `call` - One call and nothing else ([`lone_call`]).
/// * `formats` - The formats whose declarations the calls read, first
///   match wins ([`any_decl`]).
///
/// # Returns
///
/// The type, or `None` for any other result and any other callee.
fn pointer_result(call: &str, formats: &[BinaryFormat]) -> Option<&'static str> {
    let (callee, _) = call.split_once('(')?;
    any_decl(callee, formats)
        .map(|(d, _)| d.ret)
        .filter(|r| VOID_POINTERS.contains(r) || typelib::struct_pointer(r))
}

/// Names and types the variables the webs pass made from the evidence the
/// text holds, names the constants declared APIs take, and spells the
/// tests of yes-or-no APIs as the call.
///
/// # Arguments
///
/// * `text` - A decompiled function after the webs pass and the typing.
/// * `word` - The machine word in bits (32 or 64).
/// * `format` - The binary's format, whose platform's declarations the
///   calls read (a POSIX `write` names no Windows parameters); `None`, for
///   a text of no known platform (a raw image's), reads a Windows row,
///   else a POSIX one.
///
/// # Returns
///
/// The text renamed, or unchanged when no evidence says anything.
pub(super) fn name_vars(text: &str, word: u8, format: Option<BinaryFormat>) -> String {
    let one = format.map(|f| [f]);
    let formats = one.as_ref().map_or(&ANY_FORMAT[..], |f| &f[..]);
    let named = type_and_name(text, word, formats).unwrap_or_else(|| text.to_owned());
    let constants = name_constants(&named, word, formats).unwrap_or(named);
    bool_tests(&constants, formats).unwrap_or(constants)
}

/// Types the variables and names them ([`retype`], [`names`]) on one
/// reading of the body, whose lines the typing leaves as they are.
///
/// The body is split into tokens whole only for a text that changes: the
/// evidence is on few of its lines, and most texts hold none.
///
/// # Arguments
///
/// * `text` - A decompiled function.
/// * `word` - The machine word in bits.
/// * `formats` - The formats whose declarations the calls read, first
///   match wins ([`any_decl`]).
///
/// # Returns
///
/// The text, or `None` when nothing changes.
fn type_and_name(text: &str, word: u8, formats: &[BinaryFormat]) -> Option<String> {
    let p = parts(text)?;
    if rename_candidates(p.head.get(p.decls..)?).0.is_empty() {
        return None;
    }
    let retyped = retype(&p, word, formats);
    let head: Vec<&str> = match &retyped {
        Some(head) => head.iter().map(String::as_str).collect(),
        None => p.head,
    };
    let lines: LazyCell<Vec<Line<'_>>, _> =
        LazyCell::new(|| p.body.iter().map(|t| Line::of(t)).collect());
    let names = names(&head, &p.body, formats, || taken_names(&head, &lines));
    if retyped.is_none() && names.is_empty() {
        return None;
    }
    let name = |w: &str| names.get(w).map(String::as_str);
    let head = head.into_iter().map(|h| {
        let Some((ty, items)) = declaration(h) else {
            return h.to_owned();
        };
        let items: Vec<String> = (items.into_iter())
            .map(|(stars, n)| format!("{stars}{}", name(n).unwrap_or(n)))
            .collect();
        format!("{ty} {};", items.join(", "))
    });
    Some(written(head, &lines, text.ends_with('\n'), name))
}

/// Types the variables whose every value is a handle or pointer API's
/// result, of one type, by that type (`HANDLE` where `uint64_t` said only
/// how wide).
///
/// A variable takes the type only when every write is `v = Api(...)` with
/// that declared result, it is declared at the machine word (a narrower
/// declaration says its uses read part of it), and every read hands the
/// value on whole (an argument, a return, an assignment, a test against
/// zero), where a pointer to nothing and a word read the same. A pointer
/// to a library's tagged struct (`struct passwd *` from `getpwnam`) types
/// the same way: no line reads its fields, so their layout is never
/// claimed.
///
/// Only a variable some line assigns such a result can take a type, so
/// only the lines that name one are split into tokens.
///
/// # Arguments
///
/// * `p` - A decompiled function.
/// * `word` - The machine word in bits.
/// * `formats` - The formats whose declarations the calls read, first
///   match wins ([`any_decl`]).
///
/// # Returns
///
/// The header and the declarations retyped, or `None` when none changes.
fn retype(p: &Parts<'_>, word: u8, formats: &[BinaryFormat]) -> Option<Vec<String>> {
    let word_ty = if word == 32 { "uint32_t" } else { "uint64_t" };
    let handed: BTreeSet<&str> = (p.body.iter().filter_map(|t| assignment(t)))
        .filter(|(_, rhs)| lone_call(rhs) && pointer_result(rhs, formats).is_some())
        .map(|(var, _)| var)
        .collect();
    let mut found: BTreeMap<&str, Option<&'static str>> = BTreeMap::new();
    for d in p.head.get(p.decls..)? {
        if let Some((_, items)) = declaration(d).filter(|(ty, _)| *ty == word_ty) {
            for (stars, n) in items {
                if stars.is_empty() && handed.contains(n) {
                    found.insert(n, None);
                }
            }
        }
    }
    if found.is_empty() {
        return None;
    }
    let mut refused: BTreeSet<&str> = BTreeSet::new();
    let names_one = |t: &&&str| tokens(t).any(|w| found.contains_key(w));
    let lines: Vec<Line<'_>> = (p.body.iter().filter(names_one))
        .map(|t| Line::of(t))
        .collect();
    for l in &lines {
        let def = assignment(l.text).filter(|(_, rhs)| lone_call(rhs));
        for (k, tok) in l.toks.iter().enumerate() {
            let Some(w) = l
                .text
                .get(tok.at..tok.end)
                .filter(|w| found.contains_key(w))
            else {
                continue;
            };
            if k == 0 && def.is_some_and(|(v, _)| v == w) {
                let ret = def.and_then(|(_, rhs)| pointer_result(rhs, formats));
                match (ret, found.get(w).copied().flatten()) {
                    (Some(r), None) => {
                        found.insert(w, Some(r));
                    }
                    (Some(r), Some(seen)) if r == seen => {}
                    (Some(_) | None, _) => {
                        refused.insert(w);
                    }
                }
                continue;
            }
            if !whole_read(l, k) {
                refused.insert(w);
            }
        }
    }
    let typed: BTreeMap<&str, &str> = found
        .into_iter()
        .filter(|(n, _)| !refused.contains(n))
        .filter_map(|(n, r)| Some((n, r?)))
        .collect();
    (!typed.is_empty()).then(|| emit_retyped_decls(&p.head, p.decls, word_ty, &typed))
}

/// Rewrites the declaration section for [`retype`], moving retyped names
/// onto their new declaration lines before any address-annotated globals.
///
/// # Arguments
///
/// * `head` - The header and declaration lines.
/// * `decls` - Index of the first declaration line.
/// * `word_ty` - The word type (`uint32_t` or `uint64_t`).
/// * `typed` - Map from variable name to its new type.
fn emit_retyped_decls(
    head: &[&str],
    decls: usize,
    word_ty: &str,
    typed: &BTreeMap<&str, &str>,
) -> Vec<String> {
    let mut out: Vec<String> = head.iter().take(decls).map(|l| (*l).to_owned()).collect();
    let mut globals: Vec<String> = Vec::new();
    for d in head.iter().skip(decls) {
        match declaration(d) {
            Some((ty, items)) if ty == word_ty => {
                let kept: Vec<String> = items
                    .iter()
                    .filter(|(_, n)| !typed.contains_key(n))
                    .map(|(stars, n)| format!("{stars}{n}"))
                    .collect();
                if !kept.is_empty() {
                    out.push(format!("{ty} {};", kept.join(", ")));
                }
            }
            Some(_) => out.push((*d).to_owned()),
            None if d.contains("// @") => globals.push((*d).to_owned()),
            None => out.push((*d).to_owned()),
        }
    }
    let mut by_type: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    for (n, ty) in typed {
        by_type.entry(ty).or_default().push(n);
    }
    for (ty, names) in by_type {
        if ty == "char *" {
            for name in names {
                out.push(format!("char* {name};"));
            }
        } else {
            out.push(match ty.strip_suffix('*') {
                Some(base) => format!("{} *{};", base.trim_end(), names.join(", *")),
                None => format!("{ty} {};", names.join(", ")),
            });
        }
    }
    out.extend(globals);
    out
}

/// Tells whether the read at token `k` hands the value on whole: an
/// argument, a returned value, an assignment's right side, a test, or a
/// comparison with a non-negative literal or another value.
///
/// # Arguments
///
/// * `l` - The line.
/// * `k` - The token.
pub(super) fn whole_read(l: &Line<'_>, k: usize) -> bool {
    const BEFORE: [&str; 11] = [
        "(", ",", "=", "==", "!=", "!", "&&", "||", "?", ":", "return",
    ];
    const AFTER: [&str; 9] = [")", ",", ";", "==", "!=", "&&", "||", "?", ":"];
    let before = k.checked_sub(1).is_none_or(|p| BEFORE.contains(&l.word(p)));
    let after = AFTER.contains(&l.word(k + 1)) || k + 1 == l.toks.len();
    let negative = (l.is(k + 1, "==") || l.is(k + 1, "!=")) && l.is(k + 2, "-");
    let prev_cmp = k
        .checked_sub(1)
        .is_some_and(|p| l.is(p, "==") || l.is(p, "!="))
        && k.checked_sub(2).is_some_and(|p| l.is(p, "-"));
    before && after && !negative && !prev_cmp
}

/// Tells whether a comment may open inside a line, where the tokens beside it
/// are not beside each other in the text.
///
/// # Arguments
///
/// * `line` - The line.
fn holds_comment(line: &str) -> bool {
    line.split('/').skip(1).any(|rest| rest.starts_with('*'))
}

/// Tells whether a line may pass a word asked for as a whole argument, as
/// every line [`argument_of`] answers for does.
///
/// # Arguments
///
/// * `line` - The line. One with a comment inside may always.
/// * `asked` - Whether a word is asked for.
fn may_pass(line: &str, asked: impl Fn(&str) -> bool) -> bool {
    let whole = |(at, _): (usize, &str)| {
        let argument = line.get(at + 1..).unwrap_or("").trim_start();
        let rest = argument.trim_start_matches(is_ident_char);
        let word = argument.strip_suffix(rest).unwrap_or("");
        asked(word) && rest.trim_start().starts_with([')', ','])
    };
    line.match_indices(['(', ',']).any(whole) || holds_comment(line)
}

/// Tells whether a line may pass a number or a named constant as a whole
/// argument, as every line [`name_constants`] rewrites does.
///
/// # Arguments
///
/// * `line` - The line. One with a comment inside may always.
fn passes_constant(line: &str) -> bool {
    may_pass(line, |w| {
        w.starts_with(|c: char| c.is_ascii_digit() || c.is_ascii_uppercase())
    })
}

/// Splits a line into tokens when it may pass a name asked for as a whole
/// argument ([`argument_of`]).
///
/// # Arguments
///
/// * `line` - The line.
/// * `asked` - Whether a name is asked for.
///
/// # Returns
///
/// The line, or `None` when it passes no such name.
///
/// # Panics
///
/// In a debug build, when a line it leaves unread passes one.
pub(super) fn passing(line: &str, asked: impl Fn(&str) -> bool) -> Option<Line<'_>> {
    if may_pass(line, &asked) {
        return Some(Line::of(line));
    }
    debug_assert!(
        {
            let l = Line::of(line);
            (0..l.toks.len()).all(|k| !asked(l.word(k)) || argument_of(&l, k).is_none())
        },
        "a line left unread passes a name: {line}"
    );
    None
}

/// Names the constants a declared API takes by the group its parameter
/// gives them, where the text spells a number or a guess.
///
/// The lifter names the bare numbers it passes; a constant the webs pass
/// folded into the call later, and a status name the renderer guessed for
/// a value it saw alone (`STATUS_DATATYPE_MISALIGNMENT` for an `HKEY` of
/// `0x80000002`), are named here: by the parameter's group, else `NULL`
/// for a zero pointer. A guess passed as a pointer or a status name
/// passed as a plain 32-bit integer reads as its number.
///
/// # Arguments
///
/// * `text` - A decompiled function.
/// * `word` - The machine word in bits.
/// * `formats` - The formats whose declarations the calls read, first
///   match wins ([`any_decl`]).
///
/// # Returns
///
/// The text with the constants named, or `None` when none changes.
fn name_constants(text: &str, word: u8, formats: &[BinaryFormat]) -> Option<String> {
    let mut changed = false;
    let mut out: Vec<Cow<'_, str>> = Vec::new();
    let mut in_body = false;
    for line in text.lines() {
        if !in_body || !passes_constant(line) {
            in_body |= line.trim().is_empty();
            out.push(Cow::Borrowed(line));
            continue;
        }
        let l = Line::of(line);
        let mut edits: Vec<(usize, usize, String)> = Vec::new();
        for (k, tok) in l.toks.iter().enumerate() {
            let w = l.text.get(tok.at..tok.end).unwrap_or("");
            let (value, guessed) = match tok.lex {
                Lex::Number => (parse_const(w), false),
                Lex::Name => (crate::winconst::value(w).map(u64::from), true),
                Lex::Literal | Lex::Punct => (None, false),
            };
            let Some(v) = value else {
                continue;
            };
            if k.checked_sub(1).is_some_and(|p| l.is(p, "-")) {
                continue;
            }
            let Some((callee, i, _)) = argument_of(&l, k) else {
                continue;
            };
            let Some((d, format)) = any_decl(callee, formats) else {
                continue;
            };
            let Some(param) = d.params.get(i) else {
                continue;
            };
            let pass = typelib::pass_of(param.ty, word, format);
            let bits = pass.map_or(word, |p| p.bits(word)).max(8);
            let named = match (param.group.and_then(typelib::group), pass) {
                (Some(g), _) if guessed => typelib::render(g, v, bits)
                    .or_else(|| typelib::render(g, crate::num::sext32(v), bits)),
                (Some(g), _) => typelib::render(g, v, bits),
                (None, Some(Pass::Pointer)) if v == 0 && !guessed => Some("NULL".to_owned()),
                (None, Some(Pass::Pointer)) if guessed => Some(format!("{v:#x}")),
                (None, Some(Pass::Int { bits: 32, .. }))
                    if guessed && w.starts_with("STATUS_") && param.ty != "NTSTATUS" =>
                {
                    Some(format!("{v:#x}"))
                }
                (None, _) => None,
            };
            if let Some(n) = named.filter(|n| n != w) {
                edits.push((tok.at, tok.end, n));
            }
        }
        let mut s = Cow::Borrowed(line);
        for (at, end, with) in edits.into_iter().rev() {
            if s.get(at..end).is_some() {
                s.to_mut().replace_range(at..end, &with);
                changed = true;
            }
        }
        out.push(s);
    }
    if !changed {
        return None;
    }
    Some(rejoin(&out, text))
}

/// Tells whether a line may compare a call with zero, as every line
/// [`bool_tests`] rewrites does.
///
/// # Arguments
///
/// * `line` - The line. One with a comment inside may always.
fn tests_call(line: &str) -> bool {
    compares(line, |left, right| {
        left.ends_with(')') && right.starts_with('0')
    }) || holds_comment(line)
}

/// Spells the test of a call that answers yes or no (a declared `BOOL`,
/// `BOOLEAN` or `bool` result) as the call: `if (Api(..) != 0)` as
/// `if (Api(..))` and `if (Api(..) == 0)` as `if (!Api(..))`.
///
/// The same value is tested either way: a condition reads any scalar as
/// its comparison with zero.
///
/// # Arguments
///
/// * `text` - A decompiled function.
/// * `formats` - The formats whose declarations the calls read, first
///   match wins ([`any_decl`]).
///
/// # Returns
///
/// The text respelled, or `None` when it holds no such test.
fn bool_tests(text: &str, formats: &[BinaryFormat]) -> Option<String> {
    let mut changed = false;
    let mut out: Vec<Cow<'_, str>> = Vec::new();
    for line in text.lines() {
        let t = line.trim_start();
        let cond = ["if (", "} else if (", "while (", "} while ("]
            .iter()
            .any(|p| t.starts_with(p));
        if !cond || !tests_call(line) {
            out.push(Cow::Borrowed(line));
            continue;
        }
        let l = Line::of(line);
        let mut edits: Vec<(usize, usize, &str)> = Vec::new();
        for c in 0..l.toks.len() {
            if !l.is(c + 1, "(") {
                continue;
            }
            let yes_no = any_decl(l.word(c), formats)
                .is_some_and(|(d, _)| matches!(d.ret, "BOOL" | "BOOLEAN" | "bool"));
            let Some(close) = l.closing(c + 1).filter(|_| yes_no) else {
                continue;
            };
            let eq = l.is(close + 1, "==");
            let tested = (eq || l.is(close + 1, "!=")) && l.word(close + 2) == "0";
            let ends = ["", ")", "&&", "||"].contains(&l.word(close + 3));
            let opens = c
                .checked_sub(1)
                .is_none_or(|b| l.is(b, "(") || l.is(b, "&&") || l.is(b, "||"));
            let (Some(end), Some(zero), Some(callee)) =
                (l.toks.get(close), l.toks.get(close + 2), l.toks.get(c))
            else {
                continue;
            };
            if tested && ends && opens {
                edits.push((end.end, zero.end, ""));
                if eq {
                    edits.push((callee.at, callee.at, "!"));
                }
            }
        }
        if edits.is_empty() {
            out.push(Cow::Borrowed(line));
            continue;
        }
        changed = true;
        edits.sort_unstable_by_key(|e| std::cmp::Reverse(e.0));
        let mut s = line.to_owned();
        for (at, end, with) in edits {
            if s.get(at..end).is_some() {
                s.replace_range(at..end, with);
            }
        }
        out.push(Cow::Owned(s));
    }
    if !changed {
        return None;
    }
    Some(rejoin(&out, text))
}

/// Collects the candidate variables [`names`] may name and the sole
/// `int32_t` stack local when the function declares only one `local_*`.
///
/// # Arguments
///
/// * `decls` - The declaration lines.
#[expect(
    clippy::type_complexity,
    reason = "internal pair of candidate table and optional sole stack slot"
)]
fn rename_candidates<'t>(
    decls: &[&'t str],
) -> (BTreeMap<&'t str, Option<(Rank, String)>>, Option<&'t str>) {
    let mut vars: BTreeMap<&'t str, Option<(Rank, String)>> = BTreeMap::new();
    let mut local_count = 0usize;
    let mut sole_int_local: Option<&'t str> = None;
    for d in decls {
        let Some((ty, items)) = declaration(d) else {
            continue;
        };
        for (stars, n) in items {
            if n.starts_with("local_") {
                local_count += 1;
                if ty == "int32_t" && stars.is_empty() {
                    sole_int_local = Some(n);
                }
            }
            let arm32_int_reg = ty == "int32_t"
                && stars.is_empty()
                && n.strip_prefix('r')
                    .and_then(|d| d.parse::<u8>().ok())
                    .is_some_and(|idx| idx <= 7);
            if is_var_name(n) || arm32_int_reg {
                vars.insert(n, None);
            }
        }
    }
    let sole_local = (local_count == 1).then_some(sole_int_local).flatten();
    if let Some(n) = sole_local {
        vars.insert(n, None);
    }
    (vars, sole_local)
}

/// Picks the names the evidence gives the variables.
///
/// # Arguments
///
/// * `head` - The header and declaration lines.
/// * `body` - The body's lines.
/// * `formats` - The formats whose declarations the calls read, first
///   match wins ([`any_decl`]).
/// * `taken` - Returns the names the text spells ([`taken_names`]), asked
///   for once some variable may take a name.
///
/// # Returns
///
/// Each variable that takes a name, with it.
fn names<'t>(
    head: &[&'t str],
    body: &[&'t str],
    formats: &[BinaryFormat],
    taken: impl FnOnce() -> BTreeSet<String>,
) -> BTreeMap<&'t str, String> {
    let decls = head.get(header_len(head)..).unwrap_or_default();
    let (mut vars, sole_local) = rename_candidates(decls);
    let mut offer = |var: &str, rank: Rank, name: &str| {
        if let Some(slot) = vars.get_mut(var)
            && nameable(name)
            && slot.as_ref().is_none_or(|(r, _)| rank < *r)
        {
            *slot = Some((rank, name.to_owned()));
        }
    };
    offer_names(decls, body, formats, &mut offer);
    let counters = loop_counters(body, sole_local);
    if counters.is_empty() && vars.values().all(Option::is_none) {
        return BTreeMap::new();
    }
    let mut taken = taken();
    let mut order: Vec<(usize, &str)> = vars
        .iter()
        .filter(|(_, e)| e.is_some())
        .filter_map(|(v, _)| Some((v.strip_prefix("var")?.parse::<usize>().ok()?, *v)))
        .collect();
    order.sort_unstable();
    let mut renames: BTreeMap<&str, String> = BTreeMap::new();
    for (_, var) in order {
        let Some(Some((_, base))) = vars.get(var) else {
            continue;
        };
        let mut name = base.clone();
        let mut n = 2usize;
        while taken.contains(&name) {
            name = format!("{base}{n}");
            n += 1;
        }
        taken.insert(name.clone());
        renames.insert(var, name);
    }
    for (var, depth) in counters {
        if !matches!(vars.get(var), Some(None)) {
            continue;
        }
        let free = COUNTERS.iter().skip(depth).find(|c| !taken.contains(**c));
        if let Some(c) = free {
            taken.insert((*c).to_owned());
            renames.insert(var, (*c).to_owned());
        }
    }
    renames
}

/// Offers each variable the names the text gives evidence for: the
/// declared parameter it is passed as, the field it is loaded from, and a
/// stream or handle by the API that hands it over.
///
/// # Arguments
///
/// * `decls` - The declaration lines.
/// * `body` - The body's lines.
/// * `formats` - The formats whose declarations the calls read, first
///   match wins ([`any_decl`]).
/// * `offer` - Takes a variable, the evidence's rank and the name.
fn offer_names(
    decls: &[&str],
    body: &[&str],
    formats: &[BinaryFormat],
    offer: &mut impl FnMut(&str, Rank, &str),
) {
    let handles: BTreeSet<&str> = decls
        .iter()
        .filter_map(|d| declaration(d))
        .filter(|(ty, _)| *ty == "HANDLE")
        .flat_map(|(_, items)| items.into_iter().map(|(_, n)| n))
        .collect();
    for line in body.iter().filter(|l| l.contains(PREFIX)) {
        let passing = passing(line, is_var_name);
        for (l, k) in (passing.iter()).flat_map(|l| (0..l.toks.len()).map(move |k| (l, k))) {
            let w = l.word(k);
            let Some((callee, i, _)) = argument_of(l, k).filter(|_| is_var_name(w)) else {
                continue;
            };
            if let Some(param) = decl(callee, formats).and_then(|d| d.params.get(i)) {
                offer(w, Rank::Param, param.name);
            }
            if any_decl(callee, formats)
                .and_then(|(d, _)| d.params.get(i))
                .is_some_and(|param| param.ty == STREAM)
            {
                offer(w, Rank::Type, "fp");
            }
        }
        if let Some((var, rhs)) = assignment(line)
            && let Some((_, field)) = rhs.rsplit_once("->")
            && !rhs.contains(['(', ' ', '['])
            && !field.starts_with("field_")
        {
            offer(var, Rank::Field, field);
        }
        if let Some((var, rhs)) = assignment(line).filter(|(_, rhs)| lone_call(rhs))
            && let Some((callee, _)) = rhs.split_once('(')
            && let Some((d, _)) = any_decl(callee, formats)
        {
            if d.ret == STREAM {
                offer(var, Rank::Type, "fp");
            } else if d.ret == "HANDLE" && handles.contains(var) {
                offer(var, Rank::Type, &handle_name(callee));
            }
        }
    }
}

/// Every name the text already spells, which a new name must not be: the
/// header's words and the body's identifiers that are not fields.
///
/// # Arguments
///
/// * `head` - The header and declaration lines.
/// * `lines` - The body's lines.
fn taken_names(head: &[&str], lines: &[Line<'_>]) -> BTreeSet<String> {
    let mut taken: BTreeSet<String> = BTreeSet::new();
    for h in head {
        taken.extend(tokens(h).map(str::to_owned));
    }
    for l in lines {
        for (k, t) in l.toks.iter().enumerate() {
            let field = k
                .checked_sub(1)
                .is_some_and(|q| l.is(q, "->") || l.is(q, "."));
            if t.lex == Lex::Name && !field {
                taken.insert(l.word(k).to_owned());
            }
        }
    }
    taken
}

/// The name of the handle a handle API hands back.
///
/// It is `h` and the API's name after its verb, without a trailing `A` or
/// `W` or `Handle`: `hFile` from `CreateFileW`, `hProcess` from
/// `OpenProcess`.
///
/// # Arguments
///
/// * `callee` - The API's name.
fn handle_name(callee: &str) -> String {
    let base = callee
        .strip_suffix(['A', 'W'])
        .filter(|b| b.ends_with(|c: char| c.is_ascii_lowercase()))
        .unwrap_or(callee);
    let rest = HANDLE_VERBS
        .iter()
        .find_map(|v| {
            base.strip_prefix(v)
                .filter(|r| r.starts_with(|c: char| c.is_ascii_uppercase()))
        })
        .unwrap_or(base);
    let rest = rest
        .strip_suffix("Handle")
        .filter(|r| !r.is_empty())
        .unwrap_or(rest);
    format!("h{rest}")
}

/// The counters of the `for` loops whose counter no line outside the
/// loop names, each with how many such loops enclose its own.
///
/// A counter is the variable a header starts (`for (v = 0; ...`) and steps
/// by one (`v += 1`, `v++`, `v -= 1`, `v--`), named by its condition, and
/// named by no line before the header or after the loop's closing brace:
/// the loop is its whole life, which is what `i` says.
///
/// # Arguments
///
/// * `body` - The body's lines.
/// * `sole_local` - The function's sole `int32_t` stack slot, when it has only one.
///
/// # Returns
///
/// The counters in the order their loops open.
fn loop_counters<'t>(body: &[&'t str], sole_local: Option<&str>) -> Vec<(&'t str, usize)> {
    let mut loops: Vec<(&'t str, usize, usize)> = Vec::new();
    for (a, l) in body.iter().enumerate() {
        let Some(header) = l
            .trim()
            .strip_prefix("for (")
            .and_then(|h| h.strip_suffix(") {"))
        else {
            continue;
        };
        let clauses: Vec<&str> = header.split("; ").collect();
        let [init, cond, step] = clauses.as_slice() else {
            continue;
        };
        let Some((var, _)) = init.split_once(" = ") else {
            continue;
        };
        let after = step.strip_prefix(var);
        let stepped = after.is_some_and(|op| matches!(op, " += 1" | "++" | " -= 1" | "--"))
            || matches!(step.strip_suffix(var), Some("++" | "--"));
        let named = is_var_name(var) || Some(var) == sole_local;
        if !(stepped && named) || word_positions(cond, var).is_empty() {
            continue;
        }
        let pad = indent_of(l);
        let Some(b) = (a + 1..body.len()).find(|&b| {
            body.get(b)
                .is_some_and(|e| indent_of(e) == pad && e.trim_start().starts_with('}'))
        }) else {
            continue;
        };
        loops.push((var, a, b));
    }
    if loops.is_empty() {
        return Vec::new();
    }
    let counters: Vec<String> = loops.iter().map(|(var, ..)| (*var).to_owned()).collect();
    let uses = WordLines::of_words(body, &counters);
    loops.retain(|&(var, a, b)| {
        uses.on(var).iter().all(|&k| {
            let returned = Some(var) == sole_local
                && k == b + 1
                && body[k].trim_start().starts_with("return ");
            (a..=b).contains(&k) || returned
        })
    });
    loops
        .iter()
        .map(|&(var, a, b)| {
            let depth = loops
                .iter()
                .filter(|&&(_, oa, ob)| oa < a && b <= ob)
                .count();
            (var, depth)
        })
        .collect()
}

#[cfg(test)]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
mod tests {
    use super::{
        ANY_FORMAT, Lex, Line, argument_of, loop_counters, may_pass, name_vars, parts,
        passes_constant, retype, tests_call, type_and_name, written,
    };
    use crate::analysis::decompile::line::word_positions;
    use crate::analysis::decompile::verify::Rng;
    use crate::program::BinaryFormat;

    /// The machine word the tests read as.
    const WORD: u8 = 64;

    /// A function text: a header, the declarations, a blank line, the body.
    ///
    /// # Arguments
    ///
    /// * `decls` - The declaration lines.
    /// * `body` - The body lines.
    fn function(decls: &[&str], body: &[&str]) -> String {
        let mut out = String::from(
            "// f @ 0x1000: 9 instructions, 1 blocks\n// signature: uint64_t f(uint64_t a1, uint64_t a2)\n",
        );
        for l in decls.iter().chain(&[""]).chain(body) {
            out.push_str(l);
            out.push('\n');
        }
        out
    }

    /// The body of a function text: the lines after the first blank one.
    ///
    /// # Arguments
    ///
    /// * `text` - The text.
    fn body(text: &str) -> Vec<&str> {
        text.lines().skip_while(|l| !l.is_empty()).skip(1).collect()
    }

    /// A call reads its own platform's declaration.
    ///
    /// On an ELF, `write` is POSIX's (`fd`, `buf`, `count`), not the
    /// Windows C runtime's (`FileHandle`, `Buf`, `MaxCharCount`), which a
    /// text of unknown platform still reads first.
    #[test]
    fn a_call_reads_the_binarys_own_platform() {
        let t = function(
            &["uint64_t var1, var2;"],
            &[
                "var1 = sub_1(a1);",
                "var2 = strlen(var1);",
                "write(2, var1, var2);",
            ],
        );
        let elf = name_vars(&t, WORD, Some(BinaryFormat::Elf));
        assert_eq!(
            body(&elf),
            [
                "buf = sub_1(a1);",
                "count = strlen(buf);",
                "write(2, buf, count);"
            ]
        );
        let unknown = name_vars(&t, WORD, None);
        assert!(unknown.contains("MaxCharCount"), "{unknown}");
    }

    /// A line left unread holds no token its reader would write: no constant
    /// passed whole, no call compared with zero, no name asked for.
    #[test]
    fn a_line_left_unread_holds_nothing_to_respell() {
        const PIECES: [&str; 18] = [
            "f", "(", ")", "(", ")", ",", " ", "0", "0x10", "-", "E_FAIL", "a1", "==", "!=", "[",
            "\"s(0)\"", "/* 1 */", "&&",
        ];
        let mut rng = Rng(0x756e_7265);
        let (mut constants, mut calls, mut names) = (0, 0, 0);
        for _ in 0..20_000 {
            let line: String = (0..1 + rng.below(12)).map(|_| rng.pick(&PIECES)).collect();
            let l = Line::of(&line);
            let passed = (0..l.toks.len()).any(|k| {
                let constant = l.toks[k].lex == Lex::Number || l.word(k) == "E_FAIL";
                constant && argument_of(&l, k).is_some()
            });
            let tested = (0..l.toks.len()).any(|k| {
                let compared = l.is(k + 1, "==") || l.is(k + 1, "!=");
                l.is(k, ")") && compared && l.word(k + 2) == "0"
            });
            let named =
                (0..l.toks.len()).any(|k| l.word(k) == "a1" && argument_of(&l, k).is_some());
            assert!(passes_constant(&line) || !passed, "{line}");
            assert!(may_pass(&line, |w| w == "a1") || !named, "{line}");
            assert!(tests_call(&line) || !tested, "{line}");
            constants += usize::from(passed);
            calls += usize::from(tested);
            names += usize::from(named);
        }
        assert!(constants > 100 && calls > 100, "{constants} {calls}");
        assert!(names > 5, "{names}");
    }

    /// The lines the naming reads after the typing are those of the typed
    /// text, tokens included, and the text comes out as when the typed one
    /// is read afresh to be named.
    #[test]
    fn the_typing_hands_on_the_lines_of_the_text_it_types() {
        const POOL: [&str; 11] = [
            "var1 = GetProcessHeap();",
            "var2 = GetProcessHeap();",
            "CloseHandle(var1);",
            "CloseHandle(var2);",
            "var3 = lstrlenW(a1);",
            "sub_1(var1, var3);",
            "var3 = var2;",
            "sub_2(\"var1\"); // var2",
            "for (local_8 = 0; local_8 < 4; local_8++) {",
            "}",
            "return var1;",
        ];
        let mut rng = Rng(0x7479_7065);
        let (mut typed, mut named) = (0, 0);
        for _ in 0..4000 {
            let body: Vec<&str> = (0..1 + rng.below(6)).map(|_| rng.pick(&POOL)).collect();
            let text = function(&["uint64_t var1, var2, var3;", "int32_t local_8;"], &body);
            let p = parts(&text).expect("a header and a body");
            let lines: Vec<Line<'_>> = p.body.iter().map(|t| Line::of(t)).collect();
            let Some(head) = retype(&p, WORD, &ANY_FORMAT) else {
                continue;
            };
            let after = written(head.clone(), &lines, true, |_| None);
            let fresh = parts(&after).expect("a header and a body");
            assert_eq!(fresh.head, head, "{text}");
            let again: Vec<Line<'_>> = fresh.body.iter().map(|t| Line::of(t)).collect();
            assert_eq!(lines, again, "{text}");
            let want = type_and_name(&after, WORD, &ANY_FORMAT);
            named += usize::from(want.is_some());
            typed += 1;
            let want = want.unwrap_or(after);
            assert_eq!(
                type_and_name(&text, WORD, &ANY_FORMAT),
                Some(want),
                "{text}"
            );
        }
        assert!(typed > 100 && named > 100, "{typed} typed, {named} named");
    }

    /// A variable a handle API assigns takes its type only when no other
    /// line refuses it, wherever that line is: one in a string or a longer
    /// name is no use of it.
    #[test]
    fn every_line_naming_a_handle_has_its_say() {
        let typed = |line: &str| {
            let body = ["var2 = sub_1(a1);", "var1 = GetProcessHeap();", line];
            let text = function(&["uint64_t var1, var2;"], &body);
            let p = parts(&text).expect("a header and a body");
            retype(&p, WORD, &ANY_FORMAT).is_some()
        };
        for line in ["sub_2(var1);", "var2 = var11 + 1;", "sub_2(\"var1 + 1\");"] {
            assert!(typed(line), "{line}");
        }
        for line in ["var2 = var1 + 1;", "var1 = 7;", "var1 = sub_2(a1);"] {
            assert!(!typed(line), "{line}");
        }
    }

    /// A variable passed whole to a declared API takes the parameter's
    /// name. A handle result is named for what its API opens; a length
    /// keeps its number.
    #[test]
    fn apis_name_what_they_take_and_hand_back() {
        let t = function(
            &["uint64_t var1, var2, var3;"],
            &[
                "var1 = GetProcessHeap();",
                "var2 = lstrlenW(a1);",
                "var3 = sub_1(a2);",
                "CloseHandle(var3);",
                "sub_2(var1, var2);",
                "return 0;",
            ],
        );
        let out = name_vars(&t, WORD, None);
        assert_eq!(
            body(&out),
            [
                "hProcessHeap = GetProcessHeap();",
                "var2 = lstrlenW(a1);",
                "hObject = sub_1(a2);",
                "CloseHandle(hObject);",
                "sub_2(hProcessHeap, var2);",
                "return 0;",
            ],
            "{out}"
        );
        assert!(
            out.contains(
                "uint64_t var2, hObject;
HANDLE hProcessHeap;"
            ),
            "{out}"
        );
    }

    /// Nested counters keep the numbers the text gave them.
    #[test]
    fn counters_are_named_by_depth() {
        let t = function(
            &["uint64_t var1, var2, var3;"],
            &[
                "var1 = 0;",
                "while (var1 < a1) {",
                "  var2 = 0;",
                "  while (var2 < a2) {",
                "    var3 = sub_1(var1, var2);",
                "    sub_2(var3);",
                "    var2 += 1;",
                "  }",
                "  var1 += 1;",
                "}",
                "return 0;",
            ],
        );
        let out = name_vars(&t, WORD, None);
        assert_eq!(
            body(&out),
            [
                "var1 = 0;",
                "while (var1 < a1) {",
                "  var2 = 0;",
                "  while (var2 < a2) {",
                "    var3 = sub_1(var1, var2);",
                "    sub_2(var3);",
                "    var2 += 1;",
                "  }",
                "  var1 += 1;",
                "}",
                "return 0;",
            ],
            "{out}"
        );
    }

    /// The counters found from the lines each is on are those a search of
    /// every line outside each loop finds.
    #[test]
    fn a_counter_agrees_with_a_search_of_every_line() {
        const POOL: [&str; 12] = [
            "for (var1 = 0; var1 < a1; var1 += 1) {",
            "for (var2 = 9; var2 > var1; --var2) {",
            "for (local_8 = 0; local_8 < 4; local_8++) {",
            "for (var12 = 0; var12 < 4; var12 += 2) {",
            "}",
            "}",
            "}",
            "// var1",
            "var12 = xvar1;",
            "f(\"var2\");",
            "return local_8;",
            "f(a1);",
        ];
        let mut rng = Rng(77);
        let mut named = 0;
        for _ in 0..4000 {
            let text: Vec<&str> = (0..2 + rng.below(7)).map(|_| rng.pick(&POOL)).collect();
            let sole = rng.pick(&[None, Some("local_8")]);
            let mut want = Vec::new();
            for (a, line) in text.iter().enumerate() {
                let header = line.strip_prefix("for (").filter(|h| !h.contains("+= 2"));
                let (Some((var, _)), Some(len)) = (
                    header.and_then(|h| h.split_once(" = ")),
                    text[a + 1..].iter().position(|l| *l == "}"),
                ) else {
                    continue;
                };
                let b = a + 1 + len;
                let alone = text.iter().enumerate().all(|(k, l)| {
                    (a..=b).contains(&k)
                        || word_positions(l, var).is_empty()
                        || sole == Some(var) && k == b + 1 && l.starts_with("return ")
                });
                if alone && (var.starts_with("var") || sole == Some(var)) {
                    want.push(var);
                }
            }
            let found: Vec<&str> = loop_counters(&text, sole)
                .into_iter()
                .map(|(var, _)| var)
                .collect();
            assert_eq!(found, want, "{sole:?} {text:#?}");
            named += found.len();
        }
        assert!(named > 400, "{named} counters");
    }

    /// A `for` header's counter no line outside the loop names is `i`, a
    /// nested one `j`, and a later loop at the first depth takes the next
    /// free letter. A counter read after its loop keeps its number.
    #[test]
    fn a_for_counter_is_i() {
        let t = function(
            &["uint64_t var1, var2, var3, var4;"],
            &[
                "for (var1 = 0; var1 < a1; var1 += 1) {",
                "  for (var2 = a2; var2 < a1; var2++) {",
                "    sub_1(var1, var2);",
                "  }",
                "}",
                "for (var3 = 0; var3 < a2; var3 += 1) {",
                "  sub_1(var3);",
                "}",
                "for (var4 = 0; var4 < a2; var4 += 1) {",
                "  sub_1(var4);",
                "}",
                "return var4;",
            ],
        );
        let out = name_vars(&t, WORD, None);
        assert_eq!(
            body(&out),
            [
                "for (i = 0; i < a1; i += 1) {",
                "  for (j = a2; j < a1; j++) {",
                "    sub_1(i, j);",
                "  }",
                "}",
                "for (k = 0; k < a2; k += 1) {",
                "  sub_1(k);",
                "}",
                "for (var4 = 0; var4 < a2; var4 += 1) {",
                "  sub_1(var4);",
                "}",
                "return var4;",
            ],
            "{out}"
        );
    }

    /// A C stream is `fp`, by the API that opens it or one it is passed
    /// to, and a handle typed by the API that hands it back is named for
    /// what that API opens.
    #[test]
    fn streams_and_handles_are_named_by_their_types() {
        let t = function(
            &["uint64_t var1, var2, var3;"],
            &[
                "var1 = fopen(a1, \"r\");",
                "var2 = sub_1(a2);",
                "fclose(var2);",
                "var3 = CreateFileW(a1, 0, 0, 0, 3, 0, 0);",
                "sub_2(var3);",
                "return var1;",
            ],
        );
        let out = name_vars(&t, WORD, None);
        assert!(out.contains("fp = fopen(a1, \"r\");"), "{out}");
        assert!(out.contains("fclose(fp2);"), "{out}");
        assert!(out.contains("hFile = CreateFileW("), "{out}");
        assert!(out.contains("HANDLE hFile;"), "{out}");
    }

    /// A field names what is loaded from it. A length keeps its number
    /// beside a `len` the text already declared.
    #[test]
    fn names_never_shadow() {
        let t = function(
            &["uint64_t var1, var2, len;"],
            &[
                "var1 = a1->count;",
                "var2 = strlen(a2);",
                "len = var1 + var2;",
                "return len;",
            ],
        );
        let out = name_vars(&t, WORD, None);
        assert_eq!(
            body(&out),
            [
                "count = a1->count;",
                "var2 = strlen(a2);",
                "len = count + var2;",
                "return len;",
            ],
            "{out}"
        );
        assert!(out.contains("uint64_t count, var2, len;"), "{out}");
    }

    /// A variable holding only one handle API's results is declared by
    /// that type and named for what the API opens; one read in arithmetic
    /// keeps its width and its number.
    #[test]
    fn handles_are_typed_by_their_api() {
        let t = function(
            &["uint64_t var1, var2;"],
            &[
                "var1 = OpenProcess(a1, 0, a2);",
                "var2 = GetProcessHeap();",
                "sub_1(var1, var2 + 8);",
                "return 0;",
            ],
        );
        let out = name_vars(&t, WORD, None);
        assert!(out.contains("uint64_t var2;\nHANDLE hProcess;"), "{out}");
        assert!(!out.contains("HANDLE Process;"), "{out}");
    }

    /// A variable holding only a library's struct pointer, read whole, is
    /// declared by it; one whose field is read keeps its word.
    #[test]
    fn a_library_struct_pointer_types_its_variable() {
        let t = function(
            &["uint64_t var1, var2;"],
            &[
                "var1 = getpwnam(a1);",
                "var2 = getgrnam(a1);",
                "if (var1 == 0) {",
                "  return 0;",
                "}",
                "return *(uint32_t*)(var2 + 0x10);",
            ],
        );
        let out = name_vars(&t, WORD, Some(BinaryFormat::Elf));
        assert!(out.contains("struct passwd *var1;"), "{out}");
        assert!(out.contains("uint64_t var2;"), "{out}");
    }

    /// A constant folded into a declared API's call, or guessed as a
    /// status, reads by the parameter's group.
    #[test]
    fn constants_read_by_the_parameters_group() {
        let t = function(
            &["uint64_t local_8;"],
            &[
                "RegOpenKeyExW(STATUS_DATATYPE_MISALIGNMENT, L\"Software\", 0, 0x20019, &local_8);",
                "CloseHandle(0);",
                "return 0;",
            ],
        );
        let out = name_vars(&t, WORD, None);
        assert_eq!(
            body(&out),
            [
                "RegOpenKeyExW(HKEY_LOCAL_MACHINE, L\"Software\", REG_OPTION_NON_VOLATILE, KEY_READ, &local_8);",
                "CloseHandle(NULL);",
                "return 0;",
            ],
            "{out}"
        );
    }

    /// A yes-or-no API's test reads as the call; a count's test does not.
    #[test]
    fn yes_or_no_tests_read_as_the_call() {
        let t = function(
            &[],
            &[
                "if (CloseHandle(a1) == 0) {",
                "  return 1;",
                "}",
                "if (CloseHandle(a2) != 0 && GetFileSize(a1, 0) == 0) {",
                "  return 2;",
                "}",
                "return 0;",
            ],
        );
        let out = name_vars(&t, WORD, None);
        assert_eq!(
            body(&out),
            [
                "if (!CloseHandle(a1)) {",
                "  return 1;",
                "}",
                "if (CloseHandle(a2) && GetFileSize(a1, NULL) == 0) {",
                "  return 2;",
                "}",
                "return 0;",
            ],
            "{out}"
        );
    }

    /// A sole `int32_t` loop slot is named `i`; a register that only mirrors
    /// the real counter in a loop header is not.
    #[test]
    fn sole_slot_counters_are_named() {
        let sole = function(
            &["int32_t local_c;"],
            &[
                "for (local_c = 0; local_c < 10; local_c += 1) {",
                "  if (a1 == local_c) {",
                "    return local_c;",
                "  }",
                "}",
                "return local_c;",
            ],
        );
        let out_sole = name_vars(&sole, WORD, None);
        assert!(out_sole.contains("int32_t i;"), "{out_sole}");
        assert!(
            out_sole.contains("for (i = 0; i < 10; i += 1) {"),
            "{out_sole}"
        );

        let mirror = function(
            &["uint32_t local_c, local_1c;", "int32_t r2;"],
            &[
                "local_c = 0;",
                "for (r2 = local_c; r2 < (int32_t)local_1c; r2 = local_c) {",
                "  local_c += 1;",
                "}",
                "return 0;",
            ],
        );
        let out_mirror = name_vars(&mirror, 32, None);
        assert!(!out_mirror.contains("int32_t i;"), "{out_mirror}");
    }
}
