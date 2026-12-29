//! The types parameters and locals take from hand-written text.

use super::{
    Casts, DECLARATIONS_READ, Declared, Slot, Text, Typing, api_pointer, declaration, global_words,
    inferred_type_on, integer_bits, is_declaration, known_slot, parameter_typing, pointed_at,
    refine_locals, retype, rewrites, scalar_width, signature_result, slot_at, var_reads_are_byte,
    without_field_zero,
};
use crate::analysis::decompile::asserts::assigned_values;
use crate::analysis::decompile::lexer::Line;
use crate::analysis::decompile::line::{IndexedLines, drawn_lines, word_positions};
use std::collections::BTreeSet;

/// The result type stands before the function's whole name.
#[test]
fn a_parenthesized_name_keeps_its_result_type() {
    let lines = ["// signature: float (anonymous namespace)::f(void)".to_owned()];
    assert_eq!(signature_result(&lines), Some("float"));
}

/// Returns the parameters a test function's signature, its first line,
/// declares, each with its declared type.
///
/// # Arguments
///
/// * `text` - The function's lines, the signature first.
fn declared_params(text: &[String]) -> Vec<(String, String)> {
    let sig = text.first().map_or("", String::as_str);
    sig.split(['(', ',', ')'])
        .skip(1)
        .filter_map(|p| p.trim().rsplit_once(' '))
        .map(|(ty, name)| (ty.trim().to_owned(), name.to_owned()))
        .collect()
}

/// Returns `text` typed one parameter at a time, as a plain reference
/// for [`super::type_parameters`]: the casts read afresh for every
/// parameter, and every line that holds its name read for each.
///
/// # Arguments
///
/// * `text` - A function, its signature first, with no notes.
/// * `word` - The machine word's type.
fn typed_per_parameter(text: &str, word: &str) -> String {
    let mut lines = lines(text);
    let mut types = Declared::read(&lines, integer_bits(word).unwrap_or(64));
    for (declared, param) in declared_params(&lines) {
        let Some(typing) = parameter_typing(&Casts::of(&lines), word, &declared, &param, false)
        else {
            continue;
        };
        if let Some(ty) = typing.declares(&declared) {
            types.retype(&param, ty);
            retype(&mut lines[0], &declared, &param, ty);
        }
        for line in lines
            .iter_mut()
            .filter(|l| !l.starts_with("//") && l.contains(param.as_str()))
        {
            if let Some(written) = typing.body_line(line, &param, word, &types) {
                *line = written;
            }
        }
    }
    let mut out = lines.join("\n");
    out.push('\n');
    out
}

/// A function of several integer parameters is typed as the plain
/// reference types it.
///
/// The parameters come with and without casts to the 64-bit word, on a
/// 32-bit and a 64-bit word. The reads that go through the index of a
/// parameter's lines answer what reads of every line answer.
///
/// # Panics
///
/// When the typed texts or a read differ.
#[test]
fn parameters_typed_from_one_reading_agree_with_a_reading_per_parameter() {
    let texts = [
        "// signature: uint64_t f(uint64_t a1, uint64_t a2, uint64_t a3, int32_t a4)
x = (uint64_t)a1 + a2;
*(uint8_t*)0x1000 = a3;
return (uint64_t)(int32_t)a4 + (int64_t)(int32_t)a2;
",
        "// signature: uint64_t f(uint64_t a1, uint64_t a2, uint64_t a3)
sub_1000(a1, a2);
if ((a3 & 0xff) == 0) {
  return (uint64_t)a1;
}
return a2 + a3;
",
        "// signature: uint64_t f(uint64_t a1, uint64_t a2, int16_t a3, uint64_t a4)
// layout a4: 0x0 u32
exit(a1);
x = (int64_t)(int16_t)a3 + (uint64_t)a2;
a2 = a2 + 1;
local_10 = a4->field_0x0;
return strlen(a2) + (uint64_t)a10;
",
    ];
    for word in ["uint32_t", "uint64_t"] {
        for text in texts {
            let text = text.replace("uint64_t a", &format!("{word} a"));
            assert_eq!(
                super::type_parameters(&text, word, &BTreeSet::new()),
                typed_per_parameter(&text, word),
                "{word}: {text}"
            );
            let all = lines(&text);
            let casts = Casts::of(&all);
            for (_, param) in declared_params(&all) {
                let p = param.as_str();
                assert_eq!(
                    inferred_type_on(&casts, casts.text.indexed.naming(p), p),
                    inferred_type_on(&casts, all.iter(), p),
                    "{word}: {p} in {text}"
                );
                assert_eq!(
                    assigned_values(casts.text.indexed.naming(p), p),
                    assigned_values(&all, p),
                    "{word}: {p} in {text}"
                );
            }
        }
    }
}

/// Several parameters typed over one index of the lines are typed as over a
/// fresh one for each, on drawn bodies.
///
/// # Panics
///
/// When two texts differ, or too few bodies have two parameters written.
#[test]
fn parameters_typed_over_one_index_agree_with_a_fresh_one_for_each() {
    const TYPES: [&str; 6] = ["W", "uint32_t", "int32_t", "uint8_t", "void *", "int16_t"];
    let pool = [
        "a1",
        "a2",
        "a3",
        "a1->field_0x0",
        "a2->field_0x0",
        "(uint64_t)a1",
        "(uint64_t)a2",
        "(int32_t)a1",
        "(int64_t)(int32_t)a2",
        "(uint32_t)a3",
        "(a1 & 0xff)",
        "(a2 & 0xffffffff)",
        "(uint8_t)a3",
        "*(uint8_t*)a1",
        "*(uint32_t*)(a2 + 4)",
        "x = ",
        "local_10 = ",
        "local_10",
        "a3 = ",
        "return ",
        "strlen(a1)",
        "strlen(a2)",
        " + ",
        " + ",
        ", ",
        ";",
        ";",
    ];
    let mut several = 0;
    for word in ["uint32_t", "uint64_t"] {
        for seed in 1..=1_200 {
            let [t1, t2, t3] = [seed, seed / 6, seed / 36]
                .map(|at| TYPES[usize::try_from(at % 6).expect("a small number")]);
            let sig = format!("// signature: W f({t1} a1, {t2} a2, {t3} a3)").replace('W', word);
            let body = drawn_lines(&pool, seed, 8).join(";\n");
            let text = format!("{sig}\n{word} x;\nint32_t local_10;\n\n{body};\n");
            let typed = super::type_parameters(&text, word, &BTreeSet::new());
            assert_eq!(typed, typed_per_parameter(&text, word), "{text}");
            let (was, now) = (
                declared_params(&lines(&text)),
                declared_params(&lines(&typed)),
            );
            several += usize::from(was.iter().zip(&now).filter(|(a, b)| a != b).count() > 1);
        }
    }
    assert!(several > 20, "{several}");
}

/// A parameter whose typing changes no line has nothing to write, so
/// the casts read for it serve the next parameter.
///
/// That is a word one on a 32-bit target, a word one with no cast to
/// the 64-bit word, and a narrow one with nothing to strip.
///
/// # Panics
///
/// When such a parameter keeps its type, or has a line to write.
#[test]
fn a_parameter_that_changes_no_line_writes_nothing() {
    let cases = [
        (
            "uint32_t",
            "// signature: uint32_t f(uint32_t a1, uint32_t a2)
x = a1 + a2;
y = (uint64_t)a2;
sub_1000(a1, a2);
",
        ),
        (
            "uint64_t",
            "// signature: uint64_t f(uint64_t a1, uint64_t a2, int32_t a3)
uint64_t x;

x = a1 + a2;
sub_1000(a1, a3);
return x + a3;
",
        ),
    ];
    for (word, text) in cases {
        let all = lines(text);
        let casts = Casts::of(&all);
        let types = Declared::read(&all, integer_bits(word).unwrap_or(64));
        for (declared, param) in declared_params(&all) {
            let typing = parameter_typing(&casts, word, &declared, &param, false);
            assert!(
                match &typing {
                    Some(Typing::Narrowed(ty)) => *ty == declared,
                    other => matches!(other, Some(Typing::WordCastsDropped)),
                },
                "{word}: {param} gives {typing:?}"
            );
            if let Some(typing) = typing {
                assert_eq!(
                    rewrites(
                        &casts.text.indexed,
                        0,
                        word,
                        &declared,
                        &param,
                        &typing,
                        &types
                    ),
                    Vec::new(),
                    "{word}: {param}"
                );
            }
        }
    }
}

/// Returns what [`slot_at`] says of the name at byte `at` of `line`.
///
/// # Arguments
///
/// * `line` - The line.
/// * `at` - The byte the name starts at.
fn slot(line: &str, at: usize) -> Option<Slot> {
    let l = Line::of(line);
    l.token_at(at).and_then(|k| slot_at(&l, k))
}

/// Every mention on a line read from one split into tokens says what
/// a fresh split per mention says.
///
/// The fresh split cuts the `->field_0x0` from the text for that
/// mention alone. The mentions are whole arguments, a field after the
/// name (one that runs into more word bytes too), a name inside a
/// string, a `printf` conversion and a format a `gettext` assigned.
///
/// # Panics
///
/// When the two readings of a mention disagree, or the readings miss
/// a kind of slot the line holds.
#[test]
fn mentions_read_from_one_split_agree_with_a_split_per_mention() {
    let unit = "sub_1000(a1, a1->field_0x0); strlen(a1->field_0x0); \
                    printf(\"%s %d a1\", a1, a1->field_0x0); error(0, 0, format, a1); \
                    puts(\"a1\"); strlen(a1->field_0x0b); a1 = a1->field_0x0 + a1; ";
    let text = lines(&format!(
        "// callee sub_1000: FILE *|-\nformat = gettext(\"%s\");\n{}\n{}",
        unit.repeat(40),
        unit.repeat(3)
    ));
    let indexed = Text::new(&text);
    let mut seen = Vec::new();
    for (before, line) in text.iter().enumerate().skip(2) {
        let l = Line::of(line);
        for at in word_positions(line, "a1") {
            let cut_at = at + "a1".len();
            let field_zero = line
                .get(cut_at..)
                .is_some_and(|r| r.starts_with("->field_0x0"));
            let k = l.token_at(at);
            let cut = k.filter(|_| field_zero).map(|k| without_field_zero(&l, k));
            let read = k.and_then(|k| known_slot(&indexed, cut.as_ref().unwrap_or(&l), k, before));
            let mut stripped = line.clone();
            if field_zero {
                stripped.replace_range(cut_at..cut_at + "->field_0x0".len(), "");
            }
            let fresh = Line::of(&stripped);
            let reference = fresh
                .toks
                .iter()
                .position(|t| t.at == at)
                .and_then(|k| known_slot(&indexed, &fresh, k, before));
            assert_eq!(read, reference, "a1 at byte {at} of line {before}");
            seen.push(read);
        }
    }
    for kind in [
        Some(Slot::Pointer("FILE *".to_owned())),
        Some(Slot::Pointer("char *".to_owned())),
        Some(Slot::Narrow("int32_t")),
        None,
    ] {
        assert!(seen.contains(&kind), "no mention reads as {kind:?}");
    }
}

/// Returns what [`api_pointer`] finds of `param` in `lines`.
///
/// # Arguments
///
/// * `lines` - The function, header lines included.
/// * `param` - The parameter name.
fn pointer_of(lines: &[String], param: &str) -> Option<String> {
    api_pointer(&Text::new(lines), param)
}

/// The lines the index gives a name are the lines a search of every
/// line finds it on as a word, in order: names that are prefixes of each
/// other, names inside strings and inside longer words.
///
/// # Panics
///
/// When the index and the search disagree on a name.
#[test]
fn the_word_index_finds_the_lines_a_scan_finds() {
    let pool = [
        "var1",
        "var10",
        "avar1",
        "var1_x",
        "\"var1 \"",
        "(uint8_t)",
        " = ",
        " & 0xff",
        ";",
        "// ",
        "var2",
        "*(uint8_t*)",
        "(var10)",
        " ",
        "v",
        "x->var1",
    ];
    for seed in [0x2545_f491_4f6c_dd1d, 7, 0x9e37_79b9_7f4a_7c15] {
        let lines = drawn_lines(&pool, seed, 200);
        let casts = Casts::of(&lines);
        for name in ["var1", "var10", "var2", "v", "x", "avar1", "var1_x"] {
            let scanned: Vec<usize> = (0..lines.len())
                .filter(|&k| !word_positions(&lines[k], name).is_empty())
                .collect();
            assert_eq!(
                casts.text.indexed.words().on(name),
                scanned,
                "{name} with {seed:#x}"
            );
        }
    }
}

/// Returns the narrow integer the first line to give `name` one declares it,
/// a search of every line.
///
/// # Arguments
///
/// * `lines` - The function, declarations included.
/// * `name` - The variable.
fn declared_scalar(lines: &[String], name: &str) -> Option<&'static str> {
    lines.iter().find_map(|l| {
        let (ty, mut names) = declaration(l)?;
        names.any(|n| n == name).then(|| scalar_width(ty)).flatten()
    })
}

/// The narrow declarations read once give each name what a search of
/// every line for its first narrow declaration gives.
///
/// # Panics
///
/// When the two disagree on a name.
#[test]
fn declared_widths_read_once_agree_with_a_search() {
    let pool = [
        "uint8_t var1;",
        "uint64_t var1, var10;",
        "int8_t var10, var2;",
        "char *var2;",
        "// uint8_t var3;",
        "uint16_t var3;",
        "bool var1;",
        "var1 = 0;",
        "uint8_t var2 // x;",
    ];
    for seed in [3, 0x51_7cc1_b727_220a] {
        for lines in drawn_lines(&pool, seed, 40).iter().map(|l| vec![l.clone()]) {
            let casts = Casts::of(&lines);
            for name in ["var1", "var10", "var2", "var3", "var"] {
                assert_eq!(
                    casts.words().scalars.get(name).copied(),
                    declared_scalar(&lines, name)
                );
            }
        }
        let pooled: Vec<String> = pool.iter().map(|l| (*l).to_owned()).collect();
        let casts = Casts::of(&pooled);
        for name in ["var1", "var10", "var2", "var3", "var"] {
            assert_eq!(
                casts.words().scalars.get(name).copied(),
                declared_scalar(&pooled, name)
            );
        }
    }
}

/// The names set to zero, read once, are those a search of every line for a
/// name finds set to zero.
///
/// # Panics
///
/// When the two disagree on a name.
#[test]
fn zeroed_names_read_once_agree_with_a_search() {
    let pool = [
        "var1",
        "var10",
        " = ",
        " = 0;",
        "for (",
        "  ",
        "(",
        " + 1",
        "0;",
        "// ",
        "; var2 < 4; var2++) {",
        "var2",
    ];
    for seed in [3, 0x51_7cc1_b727_220a] {
        for lines in drawn_lines(&pool, seed, 400)
            .iter()
            .map(|l| vec![l.clone()])
        {
            let casts = Casts::of(&lines);
            for index in ["var1", "var10", "var2", "var"] {
                let searched = lines.iter().any(|l| {
                    let t = l.trim();
                    (t.ends_with(" = 0;") && t.split(" = ").any(|lhs| lhs == index))
                        || t.starts_with(&format!("for ({index} = 0;"))
                });
                let zeroed = casts.words().zeroed.contains(index);
                assert_eq!(zeroed, searched, "{index} in {lines:?}");
            }
        }
    }
    let chain = lines("var1 = var10 = 0;\nfor (var2 = 0; var2 < 4; var2++) {");
    let casts = Casts::of(&chain);
    let zeroed = |name: &str| casts.words().zeroed.contains(name);
    assert!(zeroed("var1") && zeroed("var10") && zeroed("var2") && !zeroed("var"));
}

/// Twice the stores past the last field offset read the declarations of
/// twice the lines, not of every line for each store.
///
/// Each such store asks whether its offset is a narrow variable added to the
/// parameter. A search of every line answered it, so the 4,096 such stores of
/// a 168 KB function read 100 million lines.
///
/// # Panics
///
/// When the reads grow faster than the stores.
#[test]
fn stores_past_the_field_offsets_read_the_declarations_once() {
    let read = |stores: usize| {
        let mut text = lines("// signature: void f(uint64_t a1, uint64_t a2)\nuint32_t var1;\n");
        text.extend(
            (0..stores).map(|k| format!("*(uint32_t*)(a1 + {:#x}) = a2;", 0x1_0000 + 4 * k)),
        );
        DECLARATIONS_READ.with(|c| c.set(0));
        assert_eq!(pointed_at(&Casts::of(&text), "a1"), None);
        DECLARATIONS_READ.with(std::cell::Cell::get)
    };
    let (once, twice) = (read(100), read(200));
    assert!(
        (100..=2 * once).contains(&twice),
        "{once} and {twice} lines"
    );
}

/// A copy read only as a byte reads as one, and a longer name that
/// starts with it, read wider, does not make it wider.
///
/// # Panics
///
/// When a copy's reads are misread.
#[test]
fn a_copy_read_as_a_byte_is_told_from_a_longer_name() {
    let text = lines(concat!(
        "uint64_t var1, var10;\n",
        "var1 = a1;\n",
        "var10 = a1;\n",
        "*(uint8_t*)a2 = var1;\n",
        "*(uint32_t*)a3 = var10;\n",
        "puts(\"var1 var10\");\n",
    ));
    let casts = Casts::of(&text);
    assert!(!var_reads_are_byte(&casts, "var1", 1));
    assert!(!var_reads_are_byte(&casts, "var10", 1));
    let quiet = text.get(..5).unwrap_or_default().to_vec();
    let casts = Casts::of(&quiet);
    assert!(var_reads_are_byte(&casts, "var1", 1));
    assert!(!var_reads_are_byte(&casts, "var10", 1));
    assert!(!var_reads_are_byte(&casts, "var2", 1));
}

/// Returns what a search of every line not a comment says of `name`:
/// cast to 32 bits and never sign extended back.
///
/// # Arguments
///
/// * `text` - The lines.
/// * `name` - The text searched for right after each cast.
fn searched(text: &[String], name: &str) -> bool {
    let on = |cast: &str| {
        let t = format!("{cast}{name}");
        text.iter().any(|l| !l.starts_with("//") && l.contains(&t))
    };
    !on("(int64_t)(int32_t)") && (on("(int32_t)") || on("(uint32_t)"))
}

/// The casts read once say of each name what a search of every line
/// for it says: the text right after a cast, a longer name's included,
/// comment lines left out.
///
/// # Panics
///
/// When the two disagree on a name.
#[test]
fn casts_read_once_agree_with_a_search_per_name() {
    let text: Vec<String> = [
        "// (int32_t)var3",
        "uint64_t var1, var10, var2, var3;",
        "x = (int32_t)var10;",
        "y = (uint32_t)(var2) + (uint32_t)var2;",
        "z = (int64_t)(int32_t)var20;",
        "w = (int32_t)var2;",
    ]
    .map(str::to_owned)
    .into();
    let casts = Casts::of(&text);
    for name in [
        "var1", "var10", "var2", "var20", "var3", "var", "v", "va r", "",
    ] {
        assert_eq!(casts.cast32(name), searched(&text, name), "{name}");
    }
    assert!(casts.cast32("var1") && !casts.cast32("var2"));
}

/// The casts read off each closing parenthesis say what a search does.
///
/// A longer type with the same ending (`sint32_t`, `xuint32_t`) is no
/// cast, and only `(int64_t)` right before `(int32_t)` sign extends.
///
/// # Panics
///
/// When the casts disagree with a search of every line for a name.
#[test]
fn casts_read_once_tell_a_cast_from_a_longer_type() {
    let text: Vec<String> = [
        "a = (sint32_t)var4 + (xuint32_t)var7;",
        "b = (int64_t)(uint32_t)var5 + (uint64_t)(int32_t)var8;",
        "c = f(int32_t)var6 + (int32_t)) + (int32_t)var9(int64_t)(int32_t)var9;",
        "d = (int64_t) (int32_t)var11 + (uint32_t)var12;",
    ]
    .map(str::to_owned)
    .into();
    let casts = Casts::of(&text);
    for name in [
        "var4", "var5", "var6", "var7", "var8", "var9", "var11", "var12",
    ] {
        assert_eq!(casts.cast32(name), searched(&text, name), "{name}");
    }
    assert!(!casts.cast32("var4") && !casts.cast32("var7"));
    assert!(casts.cast32("var5") && casts.cast32("var8"));
    assert!(!casts.cast32("var9") && casts.cast32("var11"));
}

/// Splits a text into owned lines.
///
/// # Arguments
///
/// * `text` - The text.
fn lines(text: &str) -> Vec<String> {
    text.lines().map(str::to_owned).collect()
}

/// A whole argument takes the declared parameter's type, and a
/// `printf` argument the conversion's; a parameter the two platforms
/// declare differently (`connect`'s socket) says nothing.
#[test]
fn declared_parameters_type_their_arguments() {
    assert_eq!(slot("exit(a1);", 5), Some(Slot::Narrow("int32_t")));
    assert_eq!(
        slot("strlen(a1);", 7),
        Some(Slot::Pointer("char *".to_owned()))
    );
    let line = "fprintf(stderr, \"%s: %*d %lu %u\", a1, a2, a3, a4, a5);";
    let at = |w: &str| line.find(w).unwrap_or(0);
    assert_eq!(
        slot(line, at("a1")),
        Some(Slot::Pointer("char *".to_owned()))
    );
    assert_eq!(slot(line, at("a2")), Some(Slot::Narrow("int32_t")));
    assert_eq!(slot(line, at("a3")), Some(Slot::Narrow("int32_t")));
    assert_eq!(slot(line, at("a4")), Some(Slot::Other));
    assert_eq!(slot(line, at("a5")), Some(Slot::Narrow("uint32_t")));
    assert_eq!(slot("strlen(a1 + 1);", 7), None);
    assert_eq!(slot("connect(a1, a2, a3);", 8), None);
    let line = "printf(\"%m %s %d\", a1, a2);";
    let at = |w: &str| line.find(w).unwrap_or(0);
    assert_eq!(
        slot(line, at("a1")),
        Some(Slot::Pointer("char *".to_owned()))
    );
    assert_eq!(slot(line, at("a2")), Some(Slot::Narrow("int32_t")));
    let masked = lines(
        "uint64_t var1;

var1 = strlen(a1);
if ((a1 & 7) == 0) {
  return var1;
}",
    );
    assert_eq!(pointer_of(&masked, "a1"), None);
    let positional = "printf(\"%1$s\", a1);";
    assert_eq!(slot(positional, positional.find("a1").unwrap_or(0)), None);
}

/// A format hidden in `gettext` types its operands from the literal.
/// An unknown message stays a word, and the callers' literals type the
/// operand only when every one of them agrees.
#[test]
fn a_translated_format_types_its_operand() {
    let text = lines(
        "format = dcgettext(NULL, a1, 5);
error(0, 0, format, a2);",
    );
    assert_eq!(pointer_of(&text, "a2"), None);
    let text = lines(
        "// formats a1: \"%lu\"
format = gettext(a1);
error(0, 0, format, a2);",
    );
    assert_eq!(pointer_of(&text, "a2"), None);
    let text = lines(
        "// formats a1: \"%s\" \"%d\"
format = gettext(a1);
error(0, 0, format, a2);",
    );
    assert_eq!(pointer_of(&text, "a2"), None);
    let text = lines(
        "// formats a1: \"%s\" \"%I64u\"
format = gettext(a1);
error(0, 0, format, a2);",
    );
    assert_eq!(pointer_of(&text, "a2"), None);
    let text = lines(
        "// formats a1: \"missing operand after '%s'\" \"too many file label options\"
format = dcgettext(NULL, a1, 5);
error(0, 0, format, a2);",
    );
    assert_eq!(pointer_of(&text, "a2"), Some("char *".to_owned()));
    let text = lines(
        "format = dcgettext(NULL, \"%s: pass %lu/%lu (%s)...\", 5);
error(0, 0, format, a3, a7, a8, name);",
    );
    assert_eq!(pointer_of(&text, "a3"), Some("char *".to_owned()));
    assert_eq!(pointer_of(&text, "a7"), None);
    assert_eq!(pointer_of(&text, "a8"), None);
    let text = lines(
        "format = gettext(\"%d\");
error(0, 0, format, a1);",
    );
    assert_eq!(pointer_of(&text, "a1"), None);
    let text = lines(
        "format = gettext(a1);
error(0, 0, format, a2, a3);",
    );
    assert_eq!(pointer_of(&text, "a2"), None);
    let text = lines(
        "format = dcgettext(NULL, a1, 5);
error(0, 0, format, a2);
a2 = 0;",
    );
    assert_eq!(pointer_of(&text, "a2"), None);
    let text = lines(
        "format = gettext(\"%s %lu\") + 3;
printf(format, a1);",
    );
    assert_eq!(pointer_of(&text, "a1"), None);
    let text = lines(
        "// formats a1: \"%s %lu\"
a1 += 3;
format = gettext(a1);
error(0, 0, format, a2);",
    );
    assert_eq!(pointer_of(&text, "a2"), None);
    let text = lines(
        "uint64_t g64_1000; // @ 0x1000
printf(g64_1000, a1);
g64_1000 = gettext(\"%s\");",
    );
    assert_eq!(pointer_of(&text, "a1"), None);
    let text = lines(
        "printf(format, a1);
format = gettext(\"%s\");",
    );
    assert_eq!(pointer_of(&text, "a1"), None);
    let text = lines(
        "format = gettext(\"%s %lu\");
format += 3;
printf(format, a1);",
    );
    assert_eq!(pointer_of(&text, "a1"), None);
    let text = lines(
        "format = gettext(\"%s\");
format++;
printf(format, a1);",
    );
    assert_eq!(pointer_of(&text, "a1"), None);
    let plain = "// signature: void f(char *a1, uint64_t a2)\nformat = gettext(a1);\nerror(0, 0, format, a2);\n";
    let typed = super::type_parameters(plain, "uint64_t", &BTreeSet::new());
    assert!(typed.contains("f(char *a1, uint64_t a2)"), "{typed}");
    let noted = "// signature: void f(char *a1, uint64_t a2)\n// formats a1: \"missing operand after '%s'\" \"too many file label options\"\nformat = gettext(a1);\nerror(0, 0, format, a2);\n";
    let typed = super::type_parameters(noted, "uint64_t", &BTreeSet::new());
    assert!(typed.contains("f(char *a1, char *a2)"), "{typed}");
    assert!(!typed.contains("// formats"), "{typed}");
}

/// An integer format on one call stops a pointer learned from another.
///
/// `%u` is evidence. Dropping it lets the `%s` call type the shared
/// operand `char *`.
#[test]
fn an_integer_format_stops_a_pointer_from_another_call() {
    let text = lines(
        "// formats a1: \"%s\"
// formats a2: \"%u\"
f1 = gettext(a1);
printf(f1, a3);
f2 = gettext(a2);
printf(f2, a3);",
    );
    assert_eq!(pointer_of(&text, "a3"), None);
}

/// A narrow parameter loses every cast of a stack the promotion makes
/// redundant and the mask to its width, not only the innermost.
#[test]
fn a_narrow_parameter_loses_a_stack_of_casts() {
    let text = "// signature: uint32_t f(int8_t a1, uint8_t a2)
if ((int32_t)(int64_t)(int8_t)a1 < 0 && (int32_t)(a2 & 0xff) > 200) {
  return 1;
}
return 0;
";
    let typed = super::type_parameters(text, "uint32_t", &BTreeSet::new());
    assert!(typed.contains("if (a1 < 0 && a2 > 200) {"), "{typed}");
    let text = "// signature: uint32_t f(uint8_t a1)
return (uint32_t)a1;
";
    let typed = super::type_parameters(text, "uint32_t", &BTreeSet::new());
    assert!(typed.contains("return (uint32_t)a1;"), "{typed}");
}

/// A cast or sign extension of a longer name must not change how a
/// masked comparison of the shorter name contributes to its type.
///
/// # Panics
///
/// If a longer identifier inherits another variable's cast.
#[test]
fn narrow_inference_uses_the_entire_cast_operand() {
    let text = lines("v = (int32_t)x1;\nif ((x & 0xff) == 3) {");
    assert_eq!(
        inferred_type_on(&Casts::of(&text), text.iter(), "x"),
        Some("uint8_t")
    );
    let text = lines("v = (int64_t)(int32_t)x1;\nw = (int32_t)x;\nif ((x & 0xff) == 3) {");
    assert_eq!(
        inferred_type_on(&Casts::of(&text), text.iter(), "x"),
        Some("int32_t")
    );
}

/// A mask over a read through a name's address leaves the name as wide as
/// that read.
#[test]
fn a_masked_read_through_an_address_taken_types_nothing() {
    let text = lines("v = *(uint32_t*)&a1 & 0xff;");
    assert_eq!(inferred_type_on(&Casts::of(&text), text.iter(), "a1"), None);
}

/// A parameter only passed to `exit` and stored to a 32-bit global is
/// an `int`; one compared unsigned and closed as a descriptor is too.
#[test]
fn narrow_uses_agree_on_an_int() {
    let text = lines("uint32_t g32_10; // @ 0x10\n\ng32_10 = a1;\nexit(a1);");
    assert_eq!(
        inferred_type_on(&Casts::of(&text), text.iter(), "a1"),
        Some("int32_t")
    );
    let text = lines("if ((uint32_t)a1 != 5) {\n  close(a1);\n}");
    assert_eq!(
        inferred_type_on(&Casts::of(&text), text.iter(), "a1"),
        Some("int32_t")
    );
    let text = lines("exit(a1);\nfree(a1);");
    assert_eq!(inferred_type_on(&Casts::of(&text), text.iter(), "a1"), None);
}

/// A string the calls agree on is a `char *`, whatever else reads it;
/// a stream is a `FILE *` only while every use passes it on whole.
#[test]
fn declared_pointers_type_parameters() {
    let text = lines("if (strlen(a1) > 4) {\n  *(uint8_t*)(a1 + 4) = 0;\n}");
    assert_eq!(pointer_of(&text, "a1"), Some("char *".to_owned()));
    let text = lines("fputs(\"x\", a1);\nfclose(a1);");
    assert_eq!(pointer_of(&text, "a1"), Some("FILE *".to_owned()));
    let text = lines("fputs(\"x\", a1);\nv = *(uint32_t*)(a1 + 8);");
    assert_eq!(pointer_of(&text, "a1"), None);
    let text = lines("strlen(a1);\nexit(a1);");
    assert_eq!(pointer_of(&text, "a1"), None);
}

/// A callee note types what is passed whole where it says, and says
/// nothing at a `-`; a byte pointer it names agrees with a library's
/// `char *`, and another pointer does not.
#[test]
fn callee_notes_type_parameters() {
    let text = lines("// callee sub_10: FILE *|-\nsub_10(a1, a2);");
    assert_eq!(pointer_of(&text, "a1"), Some("FILE *".to_owned()));
    assert_eq!(pointer_of(&text, "a2"), None);
    let text = lines("// callee sub_10: uint8_t *\nsub_10(a1);\nstrlen(a1);");
    assert_eq!(pointer_of(&text, "a1"), Some("char *".to_owned()));
    let text = lines("// callee sub_10: FILE *\nsub_10(a1);\nstrlen(a1);");
    assert_eq!(pointer_of(&text, "a1"), None);
}

/// A parameter copied into the home an unoptimized build keeps it in
/// takes what the copy shows: bytes walked through it, or a string
/// passed on.
#[test]
fn copies_type_the_parameter_they_hold() {
    let text = lines("local_10 = a1;\nwhile (*(uint8_t*)local_10 != 0) {\n  local_10 += 1;\n}");
    assert_eq!(pointed_at(&Casts::of(&text), "a1"), Some("uint8_t *"));
    let text = lines("local_10 = a1;\nputs(local_10);");
    assert_eq!(pointer_of(&text, "a1"), Some("char *".to_owned()));
    let text = lines("local_10 = a1;\nlocal_10 = 0;\nputs(local_10);");
    assert_eq!(pointer_of(&text, "a1"), None);
    let text = "// signature: uint32_t f(void *a1)\nvar2 = a1;\nwhile (*(uint8_t*)var2 != 0) {\n  var2 += 1;\n}\n";
    let typed = super::type_parameters(text, "uint64_t", &BTreeSet::new());
    assert!(typed.contains("f(uint8_t *a1)"), "{typed}");
    let arm_byte = "// signature: void f(uint32_t a1, uint32_t a2)\nuint8_t local_5;\nlocal_5 = a1;\ng(local_5, a2);\n";
    let typed = super::type_parameters(arm_byte, "uint64_t", &BTreeSet::new());
    assert!(typed.contains("f(uint8_t a1, uint32_t a2)"), "{typed}");
    let arm_ptr = "// signature: void f(uint32_t a1, uint32_t a2)\nuint32_t local_8;\nlocal_8 = a2;\ng(*(uint8_t*)local_8);\n";
    let typed = super::type_parameters(arm_ptr, "uint64_t", &BTreeSet::new());
    assert!(typed.contains("f(uint32_t a1, uint8_t *a2)"), "{typed}");
    let argv = "// signature: uint32_t f(uint64_t a1, void *a2)\n// layout a2: 0x0 u64, 0x8 u64\nuint32_t g32_10; // @ 0x10\ng32_10 = a1 - 1;\nstrrchr(a2->field_0x0, 47);\nif ((int32_t)a1 > 1 && strcmp(a2->field_0x8, \"--help\") == 0) {\n  return 0;\n}\nreturn 1;\n";
    let typed = super::type_parameters(argv, "uint64_t", &BTreeSet::new());
    assert!(typed.contains("f(int32_t a1, char **a2)"), "{typed}");
    let mixed_struct = "// signature: uint32_t f(void *a2)\n// layout a2: 0x0 u32, 0x8 u64\nif (strcmp(a2->field_0x8, \"--help\") == 0) {\n  return 0;\n}\nreturn 1;\n";
    let typed = super::type_parameters(mixed_struct, "uint64_t", &BTreeSet::new());
    assert!(typed.contains("f(void *a2)"), "{typed}");
    let call_only_field = "// signature: uint32_t f(void *a2)\n// layout a2: 0x0 u64, 0x8 u64\nfclose(a2->field_0x8);\nif (strcmp(a2->field_0x0, \"x\") == 0) {\n  return 0;\n}\nreturn 1;\n";
    let typed = super::type_parameters(call_only_field, "uint64_t", &BTreeSet::new());
    assert!(!typed.contains("char **a2"), "{typed}");
}

/// The wide place is counted over the signature's own parameters, so a
/// template name's commas do not move the veto onto another one.
#[test]
fn a_wide_place_is_counted_past_a_template_name() {
    let text = concat!(
        "// signature: void Pair<int, int>::f(uint64_t a1, uint64_t a2)\n",
        "*(uint32_t*)0x1000 = a1;\n",
        "*(uint32_t*)0x1004 = a2;\n",
    );
    let typed = super::type_parameters(text, "uint64_t", &BTreeSet::from([1]));
    assert!(typed.contains("f(uint32_t a1, uint64_t a2)"), "{typed}");
}

/// The wide places are read before a 32-bit double's high half leaves
/// the signature, so dropping it moves no veto onto the next parameter.
#[test]
fn a_wide_place_survives_a_dropped_high_half() {
    let text = concat!(
        "// signature: void f(double a1, uint32_t a2, uint32_t a3, uint32_t a4)\n",
        "*(uint8_t*)0x1000 = a3;\n",
        "*(uint8_t*)0x1004 = a4;\n",
    );
    let typed = super::type_parameters(text, "uint32_t", &BTreeSet::from([2]));
    assert!(
        typed.contains("f(double a1, uint32_t a3, uint8_t a4)"),
        "{typed}"
    );
}

/// Returns the one right-hand side assigned to `name` before line
/// `before`, as a plain reference for [`Text::sole_rhs`]: every earlier
/// line that names it read for each use.
///
/// # Arguments
///
/// * `text` - The function.
/// * `name` - The variable.
/// * `before` - The line index of the use.
fn sole_rhs_read_per_use<'a>(
    text: &IndexedLines<'a>,
    name: &str,
    before: usize,
) -> Option<&'a str> {
    let holding: Vec<&'a String> = text.naming(name).collect();
    let earlier: Vec<&'a String> = text
        .naming_at(name)
        .take_while(|&(k, _)| k < before)
        .map(|(_, l)| l)
        .filter(|l| !is_declaration(l))
        .collect();
    let mut found = None;
    for line in earlier.iter().filter(|l| !l.starts_with("//")) {
        let code = line.split("//").next().unwrap_or("").trim();
        let Some((lhs, rhs)) = code.strip_suffix(';').and_then(|c| c.split_once(" = ")) else {
            continue;
        };
        if lhs.trim() != name {
            continue;
        }
        if found.is_some() {
            return None;
        }
        found = Some(rhs.trim());
    }
    let global = holding
        .iter()
        .any(|l| global_words(l).is_some_and(|mut words| words.any(|w| w == name)));
    found.filter(|_| !global && assigned_values(earlier, name) == 1)
}

/// The right-hand side read once per name answers, for every use, what
/// a reading of the earlier lines per use answers.
///
/// The drawn lines hold plain, chained, nested and compound assignments,
/// increments before and after the name, `for` headers, stores through
/// it, literals, comments, address comments, declarations and several
/// statements on a line, and many lines of a single statement.
///
/// # Panics
///
/// When an answer differs, or no use finds a right-hand side.
#[test]
fn the_sole_rhs_read_once_agrees_with_a_reading_per_use() {
    let pool = [
        "x",
        "x1",
        "g",
        " = ",
        "0",
        ";",
        " ",
        "x = 0;",
        "x = y;",
        "x = y = 0;",
        "x1 = x;",
        "g = 5;",
        "x += 2;",
        "x++;",
        "--x;",
        "for (x = 0; x < 4; x++) {",
        "if ((x = f()) != 0) {",
        "*(int *)x = 0;",
        "\"x = 1\"",
        "// ",
        "// x = 3;",
        "g; // @0x4000",
        "int ",
        "uint32_t x;",
        "f(x);",
        "",
        "",
        "",
        "",
        "",
        "",
        "",
        "",
        "",
        "",
        "",
        "",
    ];
    let mut found = 0;
    for seed in 1..=40 {
        let lines = drawn_lines(&pool, seed, 40);
        let text = Text::new(&lines);
        for name in ["x", "x1", "g", "y"] {
            for before in 0..=lines.len() {
                let read = sole_rhs_read_per_use(&text.indexed, name, before);
                found += usize::from(read.is_some());
                assert_eq!(
                    text.sole_rhs(name, before),
                    read,
                    "{name} before {before} with {seed}"
                );
            }
        }
    }
    assert!(found > 0, "no use found a right-hand side");
}

/// Asserts that a text, its stack locals retyped, holds each declaration
/// as a line of its own.
///
/// # Arguments
///
/// * `text` - A function, header lines included.
/// * `declared` - The declarations expected.
fn assert_refines_to(text: &str, declared: &[&str]) {
    let mut lines = lines(text);
    refine_locals(&mut lines);
    for line in declared {
        assert!(lines.iter().any(|l| l == line), "{line}: {lines:?}");
    }
}

/// Returns a function handing `local_10 + step` to `puts` through
/// `local_18`.
///
/// # Arguments
///
/// * `step` - The operand added to `local_10`.
fn sum_put(step: &str) -> String {
    format!(
        "// signature: void f(char *a1, uint64_t a2)\n\
         uint64_t local_10, local_18;\n\
         \n\
         local_10 = k();\n\
         local_18 = local_10 + {step};\n\
         puts(local_18);\n"
    )
}

/// An index added to a `char *` parameter in the first value of a `for`
/// header keeps its word.
#[test]
fn an_index_added_to_a_pointer_in_a_for_header_keeps_its_word() {
    let text = concat!(
        "// signature: void f(char *a1)\n",
        "uint64_t local_10, local_18;\n",
        "\n",
        "local_10 = k();\n",
        "for (local_18 = local_10 + a1; g(local_18) != 0; local_18 = local_18 + 1) {\n",
        "}\n",
    );
    assert_refines_to(text, &["uint64_t local_10;", "char* local_18;"]);
}

/// A local an integer or a constant is added to is the pointer the sum
/// steps from: both take `char*`.
#[test]
fn a_local_stepped_by_an_integer_takes_the_type_of_the_sum() {
    for step in ["a2", "1"] {
        assert_refines_to(&sum_put(step), &["char* local_10;", "char* local_18;"]);
    }
}

/// A `char*` local a product, a call's integer or a longer sum is added
/// to stays a `char*`.
#[test]
fn a_pointer_stepped_by_an_expression_stays_a_pointer() {
    for step in ["a2 * 4", "strlen(local_10)", "1 + a2"] {
        let text = format!(
            "// signature: void f(char *a1, uint64_t a2)\n\
             uint64_t local_10, local_18;\n\
             \n\
             local_10 = k();\n\
             local_18 = local_10 + {step};\n\
             puts(local_10);\n"
        );
        assert_refines_to(&text, &["char* local_10;"]);
    }
}

/// Asserts what adding `local_20` to `local_10` makes of both `local_10`
/// and the sum, `local_20` and `local_28` written by some lines first.
///
/// # Arguments
///
/// * `writes` - The lines that write `local_20` and `local_28`.
/// * `declared` - The declarations expected.
fn assert_sum_refines_to(writes: &str, declared: &[&str]) {
    let text = format!(
        "// signature: void f(char *a1, uint64_t a2)\n\
         uint64_t local_10, local_18;\n\
         uint64_t local_20, local_28;\n\
         \n\
         {writes}\n\
         local_10 = k();\n\
         local_18 = local_10 + local_20;\n\
         puts(local_18);\n"
    );
    assert_refines_to(&text, declared);
}

/// A local that starts at a `char *` parameter and only steps itself, in
/// any spelling, is the pointer of a sum: what it is added to keeps its
/// word.
#[test]
fn an_index_added_to_a_stepped_pointer_keeps_its_word() {
    for step in [
        "local_20 += 1;",
        "local_20 += a2;",
        "local_20 -= 1;",
        "local_20++;",
        "--local_20;",
        "local_20 = local_20 + 1;",
        "local_20 = local_20 - 1;",
        "local_20 = a1 + 4;",
        "for (local_20 = a1; g() != 0; local_20 += 1) {\n}",
    ] {
        assert_sum_refines_to(
            &format!("local_20 = a1;\n{step}"),
            &["uint64_t local_10;", "char* local_18;"],
        );
    }
}

/// A local that starts at a `char *` parameter but also takes a value
/// that may be an integer is no known pointer: the sum steps from the
/// other local, and both take `char*`.
#[test]
fn a_pointer_local_also_written_an_integer_is_no_known_pointer() {
    for write in [
        "local_20 = k();",
        "local_20 -= a2;",
        "local_20 &= 7;",
        "if ((local_20 = k()) != 0) {\n}",
        "g(&local_20);",
    ] {
        assert_sum_refines_to(
            &format!("local_20 = a1;\nlocal_20 += 1;\n{write}"),
            &["char* local_10;", "char* local_18;"],
        );
    }
}

/// Two locals stepping each other are pointers when one starts at a
/// `char *` parameter, and unknown when neither does or one also takes a
/// call's result.
#[test]
fn locals_stepping_each_other_are_pointers_when_one_starts_at_one() {
    let cycle = "local_20 = local_28 + 1;\nlocal_28 = local_20 + 1;";
    assert_sum_refines_to(
        &format!("{cycle}\nlocal_28 = a1;"),
        &["uint64_t local_10;", "char* local_18;"],
    );
    for writes in [
        cycle.to_owned(),
        format!("{cycle}\nlocal_28 = a1;\nlocal_28 = k();"),
    ] {
        assert_sum_refines_to(&writes, &["char* local_10;", "char* local_18;"]);
    }
}
