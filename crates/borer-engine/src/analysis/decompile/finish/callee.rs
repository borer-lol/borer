//! The pointer types the functions a parameter is passed to give their own
//! parameters.
//!
//! `sub_621f(a1, ...)` says nothing of `a1` until `sub_621f`'s own body
//! does: it hands its first parameter to `strcmp`, so its signature reads
//! `char *a1`, and so is the value passed to it. The notes are
//! `// callee sub_621f: char *|-` lines, one type per parameter of the
//! callee (`-` for one that is no pointer to a named type), for the type
//! pass to read and then drop.
//!
//! A callee's types come from its own text with these notes left out, so
//! they are what its body shows of its parameters and no caller's guess
//! is passed on, and no text waits on one that waits on it.

use super::super::lexer::{Lex, Line};
use super::*;
use crate::analysis::typelib;

/// Most callees one function's notes name.
const CALLEES_MAX: usize = 8;

/// Most instructions a callee may have for its own text to be built for a
/// caller's notes, through the memo ([`decompiled_cached`]).
pub(in crate::analysis::decompile) const CALLEE_INSTRUCTIONS_MAX: usize = 1024;

/// The keywords that open a tagged type's spelling.
const TAGS: [&str; 3] = ["struct", "union", "enum"];

/// Bytes a callee's parameter types are charged in the memo.
const TYPES_WEIGHT: usize = 256;

/// Checks the width the callee returns before dropping a zero-test cast.
///
/// A caller can read just the low dword of a 64-bit sum. The width
/// inferred from callers alone cannot establish that the high bits are
/// zero. Use a small callee's own header or an import's declaration.
/// When more than one target shares the name, keep the cast.
///
/// # Arguments
///
/// * `scope` - The caller and its image, analysis and names.
pub(super) fn result_fits(scope: Subject<'_>) -> impl FnMut(&str, u8) -> bool {
    let (program, analysis, overlay, caller) = scope;
    let imports = lift::LiftImports::default();
    let mut remaining = CALLEES_MAX;
    move |name, bits| {
        let ix = unit::index(program, analysis, overlay);
        crate::analysis::reads::note_name(name);
        if ix.shared.contains(name) {
            return false;
        }
        let entry = ix.functions.get(name).copied();
        let thunk = entry.and_then(|e| analysis.function(e)?.thunk);
        let slot = match ix.imports.get(name) {
            Some(Some(slot)) if entry.is_none() || thunk == Some(*slot) => Some(*slot),
            Some(_) => return false,
            None => thunk,
        };
        if let Some(slot) = slot {
            let (names, memo) = &imports;
            let names = names.get_or_init(|| lift::import_tables(program, analysis));
            let pass = lift::declared_at(program, analysis, overlay, names, memo, slot)
                .and_then(|d| d.ret_pass(overlay, word_width(bitness(program)), program.format));
            return matches!(pass, Some(typelib::Pass::Int { bits: width, .. }) if width <= bits);
        }
        let Some(entry) = entry else {
            return false;
        };
        if entry == caller || remaining == 0 || !fits(analysis, entry, unit::BODY_INSTRUCTIONS_MAX)
        {
            return false;
        }
        remaining -= 1;
        sweep::result_width((program, analysis, overlay, entry)).is_some_and(|width| width <= bits)
    }
}

/// Writes the callee notes under the signature line.
///
/// A callee is named when one of the function's parameters still typed
/// only by its width (the machine word or `void *`) is passed to it
/// whole, the callee is a function of the image (not one the type library
/// declares, nor the function itself), and its own text gives one of its
/// parameters a pointer to a named type.
///
/// # Arguments
///
/// * `text` - The function as the type pass is about to read it.
/// * `word` - The machine word's type.
/// * `callers` - The image, the analysis, the names in force and the
///   function. `None` leaves the text as it is.
///
/// # Returns
///
/// The text with one note per callee that types a parameter.
pub(super) fn noted(text: &str, word: &str, callers: Option<Subject<'_>>) -> String {
    let Some(scope) = callers else {
        return text.to_owned();
    };
    let notes = callee_lines(text, word, scope);
    if notes.is_empty() {
        return text.to_owned();
    }
    let mut out = String::with_capacity(text.len().saturating_add(notes.len().saturating_mul(64)));
    let mut placed = false;
    for line in text.lines() {
        out.push_str(line);
        out.push('\n');
        if !placed && line.starts_with("// signature: ") {
            for note in &notes {
                out.push_str(note);
                out.push('\n');
            }
            placed = true;
        }
    }
    if placed { out } else { text.to_owned() }
}

/// Returns each body line that could hold a call, with the part after
/// its first `(` where an argument would have to occur.
///
/// # Arguments
///
/// * `text` - The function, header lines included.
fn call_lines(text: &str) -> impl Iterator<Item = (&str, &str)> {
    text.lines()
        .filter(|l| !l.starts_with("//"))
        .filter_map(|line| Some((line, line.split_once('(')?.1)))
}

/// The callee notes of a text ([`noted`]).
///
/// # Arguments
///
/// * `text` - The function, header lines included.
/// * `word` - The machine word's type.
/// * `scope` - What the notes are built from.
///
/// # Returns
///
/// The notes, in the order the text first passes a parameter to each
/// callee.
fn callee_lines(text: &str, word: &str, scope: Subject<'_>) -> Vec<String> {
    let (program, analysis, overlay, entry) = scope;
    let untyped: Vec<String> = signature_params(text)
        .into_iter()
        .filter(|(_, ty)| ty == word || ty == "void *")
        .map(|(name, _)| name)
        .collect();
    if untyped.is_empty() {
        return Vec::new();
    }
    let mut named = Vec::new();
    let mut seen = BTreeSet::new();
    'lines: for (line, args) in call_lines(text) {
        if !untyped.iter().any(|name| args.contains(name)) {
            continue;
        }
        let l = Line::of(line);
        for (k, t) in l.toks.iter().enumerate() {
            if t.lex != Lex::Name || !untyped.iter().any(|p| p == l.word(k)) {
                continue;
            }
            let Some((callee, _, _)) = evidence::argument_of(&l, k) else {
                continue;
            };
            if !seen.insert(callee) || typelib::declared(callee, program.format).is_some() {
                continue;
            }
            if let Some(g) =
                unit::function_named(program, analysis, overlay, callee).filter(|&g| g != entry)
            {
                named.push((callee, g));
                if named.len() == CALLEES_MAX {
                    break 'lines;
                }
            }
        }
    }
    named
        .into_iter()
        .filter_map(|(name, g)| {
            let types = pointer_params(program, analysis, overlay, g);
            types.iter().any(Option::is_some).then(|| {
                let spelled: Vec<&str> =
                    types.iter().map(|t| t.as_deref().unwrap_or("-")).collect();
                format!("// callee {name}: {}", spelled.join("|"))
            })
        })
        .collect()
}

/// Returns the pointer types the functions of the image a text passes its
/// own parameters to agree on with it, for the unit to declare them with
/// ([`super::super::unit::close`]).
///
/// `sub_6346(char *a1)` calls `sub_621f(a1, ..)`; when `sub_621f`'s own
/// text also reads its first parameter as `char *`, the declaration
/// `extern uint64_t sub_621f(char *, uint64_t);` states what both texts
/// show, where its ABI facts said only `uint64_t`. A slot takes the type
/// only when every call in the text passes it a parameter of that type:
/// one call passing anything else (a variable, an expression), a callee
/// text that types the slot otherwise or not at all, keeps its ABI type.
/// Nor does a pointer to a tagged type (`struct z_stream_s *`): a tag a
/// prototype names first is scoped to that prototype, so the caller's
/// pointer would not be the type it declares.
///
/// # Arguments
///
/// * `text` - The finished function, signature line included.
/// * `scope` - The image, the analysis, the names in force and the
///   function.
///
/// # Returns
///
/// Per callee name, its parameter slots (from zero) and their types; at
/// most [`CALLEES_MAX`] callees, none the type library declares, no
/// runtime helper and not the function itself.
pub(in crate::analysis::decompile) fn agreed_params(
    text: &str,
    scope: Subject<'_>,
) -> BTreeMap<String, BTreeMap<usize, String>> {
    let (program, analysis, overlay, entry) = scope;
    let typed: Vec<(String, String)> = signature_params(text)
        .into_iter()
        .filter(|(_, ty)| named_pointer(ty) && !ty.split_whitespace().any(|w| TAGS.contains(&w)))
        .collect();
    if typed.is_empty() {
        return BTreeMap::new();
    }
    let mut passed: BTreeMap<&str, BTreeMap<usize, Vec<Option<&str>>>> = BTreeMap::new();
    for (line, _) in call_lines(text) {
        let l = Line::of(line);
        for (c, t) in l.toks.iter().enumerate() {
            if t.lex != Lex::Name || !l.is(c + 1, "(") {
                continue;
            }
            let Some(close) = l.closing(c + 1) else {
                continue;
            };
            let name = line.get(t.at..t.end).unwrap_or("");
            let slots = passed.entry(name).or_default();
            let (mut slot, mut from, mut depth) = (0usize, c + 2, 0usize);
            for k in c + 2..=close {
                if l.is(k, "(") || l.is(k, "[") {
                    depth += 1;
                } else if (l.is(k, ")") || l.is(k, "]")) && k != close {
                    depth = depth.saturating_sub(1);
                } else if depth == 0 && (l.is(k, ",") || k == close) {
                    let whole = (k == from + 1).then(|| l.word(from));
                    let ty = whole.and_then(|w| typed.iter().find(|(p, _)| p == w));
                    slots
                        .entry(slot)
                        .or_default()
                        .push(ty.map(|(_, t)| t.as_str()));
                    slot += 1;
                    from = k + 1;
                }
            }
        }
    }
    passed
        .into_iter()
        .filter(|(_, slots)| slots.values().flatten().any(Option::is_some))
        .filter(|(callee, _)| {
            typelib::declared(callee, program.format).is_none()
                && crate::analysis::runtime::helper(callee).is_none()
        })
        .filter_map(|(callee, slots)| {
            let g =
                unit::function_named(program, analysis, overlay, callee).filter(|&g| g != entry)?;
            Some((callee, g, slots))
        })
        .take(CALLEES_MAX)
        .map(|(callee, g, slots)| {
            let own = pointer_params(program, analysis, overlay, g);
            let agreed = slots
                .into_iter()
                .filter_map(|(i, tys)| {
                    let first = (*tys.first()?)?;
                    let same = tys.iter().all(|t| *t == Some(first));
                    let theirs = own.get(i)?.as_deref()?;
                    (same && theirs == first).then(|| (i, first.to_owned()))
                })
                .collect();
            (callee.to_owned(), agreed)
        })
        .collect()
}

/// The pointer to a named type a function's own text gives each of its
/// parameters, built once per function under the names in force through
/// [`Analysis::derived`].
///
/// The text is the function's own, polished up to its parameter types
/// with the callee notes left out ([`Begun`]), so its types are what its
/// body shows. A sweep files them for the function's callers
/// ([`filed_types`]).
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `analysis` - Its functions.
/// * `overlay` - The names in force, and the passes left out.
/// * `entry` - The callee's entry.
///
/// # Returns
///
/// One entry per parameter: the type as the signature spells it, or
/// `None` for one that is no pointer to a named type. Empty for a callee
/// too large to build a text for, or one with no text.
fn pointer_params(
    program: &Program,
    analysis: &Analysis,
    overlay: &Overlay,
    entry: u64,
) -> std::sync::Arc<Vec<Option<String>>> {
    let names = overlay.fingerprint();
    analysis.derived.get_or_build_item(
        "callee_pointers",
        names,
        entry,
        || {
            if !fits(analysis, entry, CALLEE_INSTRUCTIONS_MAX) {
                return Vec::new();
            }
            let callee = (program, analysis, overlay, entry);
            let typed = |text: &str, shown: &Shown| {
                Begun::new(Traced::new(text.to_owned(), None), callee, shown).pointer_types()
            };
            filed_types(callee)
                .or_else(|| {
                    let d = decompiled_cached(program, analysis, overlay, names, entry);
                    d.as_ref().as_ref().map(|d| typed(&d.text, &d.shown))
                })
                .unwrap_or_default()
        },
        |_| TYPES_WEIGHT,
    )
}

/// Returns the pointer to a named type a text's signature gives each
/// parameter, `None` for a parameter that is none.
///
/// # Arguments
///
/// * `text` - The function with its parameters typed.
pub(super) fn pointer_types(text: &str) -> Vec<Option<String>> {
    signature_params(text)
        .into_iter()
        .map(|(_, ty)| named_pointer(&ty).then_some(ty))
        .collect()
}

/// Returns whether a function starts at `entry` and has at most
/// `instructions_max` instructions.
///
/// # Arguments
///
/// * `analysis` - Its functions.
/// * `entry` - The function's entry.
/// * `instructions_max` - The most instructions it may have.
pub(in crate::analysis::decompile) fn fits(
    analysis: &Analysis,
    entry: u64,
    instructions_max: usize,
) -> bool {
    analysis
        .function(entry)
        .is_some_and(|f| f.instr_count <= instructions_max)
}

/// Tells whether a signature gives a parameter a pointer to a named type.
///
/// # Arguments
///
/// * `ty` - The trimmed type from [`signature_params`].
fn named_pointer(ty: &str) -> bool {
    ty.ends_with('*') && !ty.contains('(') && ty.trim_end_matches(['*', ' ']) != "void"
}

/// Only a whole argument prompts a read of the callee's types, even in a
/// nested call after an earlier mention of the callee on a non-call line.
///
/// # Panics
///
/// When either scan reads a non-call or overlooks the nested call.
#[test]
fn only_whole_arguments_read_a_callee() {
    let p = Program::raw_x64(&[0xc3]); // ASM: ret
    let a = Analysis::compute(&p);
    let o = Overlay::default();
    let scope = (&p, &a, &o, 0x2000);
    let text = "// signature: void f(uint64_t a1, char *a2)\n\
                // sub_1000(a1, a2)\n\
                target = sub_1000;\n\
                a1 = sub_1000(a10);\n\
                a2 = (char *)a1;\n";
    assert!(callee_lines(text, "uint64_t", scope).is_empty());
    assert!(agreed_params(text, scope).is_empty());
    assert_eq!(a.derived.held("callee_pointers"), 0);
    let called = format!("{text}outer(sub_1000(0, /* arg */ a1, a2));\n");
    assert!(callee_lines(&called, "uint64_t", scope).is_empty());
    assert_eq!(a.derived.held("callee_pointers"), 1);
    assert!(agreed_params(&called, scope).contains_key("sub_1000"));
}
