//! The skeleton view: control flow and calls only, with repeated and elided
//! statements folded.

use super::*;

/// Reduces pseudo-C to its skeleton: header, control flow, calls, returns.
///
/// The `// signature:` line folds into the header (`// T name(params) @
/// address: ...`) and `// note:` lines go. Declarations, assignments and
/// stores without a call are dropped; a run of dropped lines inside a block
/// leaves one `...` at its indentation so the reader knows work was elided.
/// An assert reads `assert(expr);` whether its helper is guarded by an `if`
/// or called outright with the expression, message, source path and line.
/// Labels, `goto`, `break`, `continue`,
/// `if`/`else`/`while`/`for`/`switch`/`case` lines and block closers stay.
/// String literals longer than [`SKELETON_STRING_MAX`] characters are clipped
/// (an assert's file path says nothing an agent triaging needs) and template
/// argument lists shrink to `<..>` (`Util::Array<..>::Alloc`). An agent
/// reads this first and asks for the full text only when it matters.
///
/// # Arguments
///
/// * `text` - Output of [`decompile`].
///
/// # Returns
///
/// The skeleton, ending in a newline.
///
/// # Examples
///
/// ```
/// use borer_engine::analysis::decompile::skeleton;
///
/// let full = "// f @ 0x1000\nuint64_t rax;\n\nrax = a1 + 1;\nif (rax != 0) {\n  *(uint64_t*)a2 = rax;\n  g(rax, \"a long literal that runs past the clip\");\n}\nreturn rax;\n";
/// assert_eq!(
///     skeleton(full),
///     "// f @ 0x1000\n...\nif (rax != 0) {\n  ...\n  g(rax, \"a long literal that runs past...\");\n}\nreturn rax;\n"
/// );
/// ```
pub fn skeleton(text: &str) -> String {
    let mut out: Vec<String> = Vec::new();
    let mut elided: Option<usize> = None;
    for line in text.lines() {
        let t = line.trim();
        if t.is_empty() || t.starts_with("// note: ") {
            continue;
        }
        if let Some(sig) = t.strip_prefix("// signature: ")
            && out.len() == 1
            && let Some(merged) = out
                .first()
                .and_then(|head| head.split_once(" @ 0x"))
                .map(|(_, tail)| format!("// {sig} @ 0x{tail}"))
            && let Some(head) = out.first_mut()
        {
            *head = merged;
            continue;
        }
        if keeps_in_skeleton(t) {
            if let Some(ind) = elided.take() {
                out.push(format!("{}...", " ".repeat(ind)));
            }
            out.push(fold_assert_call(line).unwrap_or_else(|| line.to_owned()));
        } else if elided.is_none() {
            elided = Some(indent_of(line));
        }
    }
    if let Some(ind) = elided {
        out.push(format!("{}...", " ".repeat(ind)));
    }
    fold_asserts(&mut out);
    fold_guarded_runs(&mut out);
    fold_repeated_statements(&mut out);
    fold_elided_blocks(&mut out);
    for line in &mut out {
        clip_strings(line);
        if line.contains('<') {
            *line = elide_templates(line);
        }
        clip_statement(line);
    }
    let mut s = out.join("\n");
    s.push('\n');
    s
}

/// The line the declarations at the top of a decompiled function end on.
///
/// The text opens with its `//` header lines, then the declarations of
/// its translation unit (helper definitions, prototypes, the bodies of
/// small callees, tables) and of every variable the body names, a type
/// and names to a line, before the first statement. On optimized code that block runs to hundreds of lines, so
/// the first page of a long function can be mostly declarations; the line
/// it ends on is where a reader who wants statements starts.
///
/// # Arguments
///
/// * `text` - A decompiled function, its header lines first.
///
/// # Returns
///
/// The 1-based number of the last declaration line, or `None` when the
/// text declares nothing before its first statement.
///
/// # Examples
///
/// ```
/// use borer_engine::analysis::decompile::declarations_end;
///
/// let text = "// f @ 0x1000\n// signature: void f(void)\nuint64_t rax;\nPlayer *p;\n\nrax = 1;\n";
/// assert_eq!(declarations_end(text), Some(4));
/// assert_eq!(declarations_end("// f\n\nreturn;\n"), None);
/// let unit = "// f\nextern uint64_t g(uint64_t);\nuint64_t x;\n\nreturn g(x);\n";
/// assert_eq!(declarations_end(unit), Some(3));
/// ```
#[must_use]
pub fn declarations_end(text: &str) -> Option<usize> {
    let declares = |line: &str| {
        line.ends_with(';')
            && !line.starts_with(' ')
            && !line.contains(['=', '('])
            && line.split_whitespace().count() >= 2
            && !["return ", "goto "].iter().any(|w| line.starts_with(w))
            || helper::defines(line)
            || ["static ", "typedef "].iter().any(|w| line.starts_with(w))
    };
    text.lines()
        .enumerate()
        .skip_while(|(_, l)| l.starts_with("//"))
        .take_while(|(_, l)| declares(l))
        .last()
        .map(|(i, _)| i + 1)
}

/// Reads the guarded single-call statement that starts at `i`, if one does.
///
/// The shape is three lines: `if (...) {`, one call statement, and `}`.
///
/// # Arguments
///
/// * `lines` - The skeleton's lines.
/// * `i` - Index of the candidate `if`.
///
/// # Returns
///
/// `(indent of the guard, called name)`, or `None` when the three lines are
/// not that shape.
pub(super) fn guarded_call(lines: &[String], i: usize) -> Option<(usize, String)> {
    let open = lines.get(i)?;
    let body = lines.get(i + 1)?;
    let close = lines.get(i + 2)?;
    let o = open.trim_start();
    if if_opener(o).is_none() || close.trim() != "}" {
        return None;
    }
    let b = body.trim();
    let name = b.split_once('(')?.0;
    if !b.ends_with(");") || name.is_empty() || name.contains(' ') {
        return None;
    }
    Some((indent_of(open), name.to_owned()))
}

/// Collapses runs of guarded single-call statements that repeat one call.
///
/// A C++ function holding many objects ends in one inlined destructor per
/// object, each an `if (p != &buf) { release(p); }` over a different local.
/// Forty in a row state one thing forty times and bury the logic between
/// them; the run renders as the call it repeats and how many times, which
/// keeps the call in the text while dropping the repetition.
///
/// A run is only folded when every guard holds the same call and nothing
/// labelled sits inside it, so no `goto` can land in what was removed.
///
/// # Arguments
///
/// * `lines` - The skeleton's lines, folded in place.
pub(super) fn fold_guarded_runs(lines: &mut Vec<String>) {
    /// Shortest run worth folding.
    const MIN_RUN: usize = 3;
    let mut i = 0;
    while i + MIN_RUN * 3 <= lines.len() {
        let Some((ind, name)) = guarded_call(lines, i) else {
            i += 1;
            continue;
        };
        let mut end = i;
        while guarded_call(lines, end).is_some_and(|(d, n)| d == ind && n == name) {
            end += 3;
        }
        let runs = (end - i) / 3;
        if runs < MIN_RUN {
            i += 1;
            continue;
        }
        lines.splice(
            i..end,
            [format!(
                "{}// {runs} guarded {name}(...) calls elided",
                " ".repeat(ind)
            )],
        );
        i += 1;
    }
}

/// Collapses a run of identical statements into one and a count.
///
/// A C++ function that builds strings carries one cold throw site per
/// operation, and a compiler emits them next to each other, so a skeleton
/// shows `throw_logic_error("basic_string::append")` thirty times over.
/// Repeating a statement says nothing the first one did not.
///
/// Only byte-identical statements fold. Compare them before clipping
/// literals, since distinct arguments can share the same prefix. A label
/// ends the run, so nothing a `goto` names is ever inside what was removed.
///
/// # Arguments
///
/// * `lines` - The skeleton's lines, folded in place.
pub(super) fn fold_repeated_statements(lines: &mut Vec<String>) {
    let mut kept = 0;
    let mut i = 0;
    while i < lines.len() {
        let line = &lines[i];
        let mut end = i + 1;
        if line.trim_end().ends_with(");") && !line.trim_start().starts_with("//") {
            while lines.get(end) == Some(line) {
                end += 1;
            }
        }
        let more = end - i - 1;
        if more > 0 {
            let _ = write!(lines[i], "   // and {more} more the same");
        }
        lines.swap(kept, i);
        kept += 1;
        i = end;
    }
    lines.truncate(kept);
}

/// Puts a block whose whole body was elided back on one line.
///
/// A skeleton keeps the shape of the code and drops the detail, so a block
/// holding nothing but detail renders as three lines that together say one
/// thing: there was a body here. `if (c) { ... }` says it in one, and on a
/// function of five hundred lines the difference is most of the page.
///
/// # Arguments
///
/// * `lines` - The skeleton's lines, folded in place.
pub(super) fn fold_elided_blocks(lines: &mut Vec<String>) {
    let mut i = 0;
    while i + 2 < lines.len() {
        let open = lines[i].clone();
        let closes = lines[i + 2].trim().starts_with('}');
        let body_is_all_elided = lines[i + 1].trim() == "...";
        if !open.trim_end().ends_with('{') || !body_is_all_elided || !closes {
            i += 1;
            continue;
        }
        if indent_of(&lines[i + 2]) != indent_of(&open) {
            i += 1;
            continue;
        }
        let folded = format!("{} ... {}", open.trim_end(), lines[i + 2].trim());
        lines.splice(i..=i + 2, [folded]);
        i += 1;
    }
}

/// Cuts an over-long skeleton statement in place, keeping a trailing `goto`.
///
/// A plain cut takes the tail, and on a conditional jump the tail is the
/// destination, so `goto L_14000a58f;` becomes `goto L_140...;` and names
/// nowhere. The `goto` clause is reserved out of the budget and the
/// condition pays for it instead.
///
/// # Arguments
///
/// * `line` - The rendered statement; untouched unless it is over
///   [`SKELETON_LINE_MAX`] and ends in `;`.
pub(super) fn clip_statement(line: &mut String) {
    if line.len() <= SKELETON_LINE_MAX || !line.ends_with(';') {
        return;
    }
    let goto = line.rfind(" goto ").map(|i| line[i..].to_owned());
    let budget = SKELETON_LINE_MAX.saturating_sub(goto.as_ref().map_or(0, String::len) + 4);
    let cut = line
        .char_indices()
        .map(|(i, _)| i)
        .take_while(|i| *i <= budget)
        .last()
        .unwrap_or(0);
    line.truncate(cut);
    match &goto {
        Some(g) => {
            line.push_str("...");
            line.push_str(g);
        }
        None => line.push_str("...;"),
    }
}

/// Longest string literal a skeleton line keeps in full.
pub(super) const SKELETON_STRING_MAX: usize = 32;
/// Longest statement line a skeleton keeps in full.
///
/// A line cut to this length loses its tail, and on a conditional jump the
/// tail is the destination: `goto L_140...;` names nowhere. A line ending in
/// a `goto` therefore spends the budget on the condition and keeps the label
/// whole.
pub(super) const SKELETON_LINE_MAX: usize = 120;

/// Replaces each guarded assert (`if (c) { helper("expr", ..., __FUNCSIG__...); }`)
/// in skeleton lines with `assert(expr);` at the `if`'s indentation.
///
/// # Arguments
///
/// * `lines` - Skeleton lines, edited in place.
pub(super) fn fold_asserts(lines: &mut Vec<String>) {
    let mut i = 0;
    while i + 2 < lines.len() {
        let head = lines[i].trim_start();
        let call = lines[i + 1].trim();
        let close = lines[i + 2].trim();
        let is_assert = if_opener(head).is_some()
            && call.contains("__FUNCSIG__")
            && call.ends_with(");")
            && close == "}";
        if !is_assert {
            i += 1;
            continue;
        }
        let expr = call
            .split_once('"')
            .and_then(|(_, rest)| rest.split_once('"'))
            .map_or("...", |(e, _)| e);
        let folded = format!("{}assert({expr});", pad_of(&lines[i]));
        lines.splice(i..i + 3, [folded]);
        i += 1;
    }
}

/// Source file extensions that mark an assert helper's path argument.
pub(super) const SOURCE_EXTENSIONS: [&str; 7] = [".cc", ".cpp", ".cxx", ".c", ".h", ".hpp", ".inl"];

/// Folds an assert helper called outright into `assert(expr);`.
///
/// Such a helper takes the expression text, a message, the source path and
/// the line: `f("n == 1", "n must be one", "src/a.cc", 0x1c2);`. The fold
/// keeps the expression, as [`fold_asserts`] does for guarded helpers.
///
/// # Arguments
///
/// * `line` - One pseudo-C line, indentation included.
///
/// # Returns
///
/// The folded line at the same indentation, or `None` when the line is not
/// such a call statement.
pub(super) fn fold_assert_call(line: &str) -> Option<String> {
    let t = line.trim_start();
    let (callee, rest) = t.split_once('(')?;
    if callee.is_empty() || callee.contains([' ', '=']) {
        return None;
    }
    let args = rest.strip_suffix(");")?;
    let [expr, message, path, line_no] = split_arguments(args)[..] else {
        return None;
    };
    let expr = expr.strip_prefix('"')?.strip_suffix('"')?;
    let path = path.strip_prefix('"')?.strip_suffix('"')?;
    if !message.starts_with('"')
        || !SOURCE_EXTENSIONS.iter().any(|e| path.ends_with(e))
        || parse_const(line_no).is_none()
    {
        return None;
    }
    Some(format!("{}assert({expr});", pad_of(line)))
}

/// Returns the prefix of a long literal that fits before the ellipsis.
///
/// Read one character past the cut. The character or escape that consumes
/// it must stay out, as must any escape the reader cannot finish.
///
/// # Arguments
///
/// * `text` - The literal between its quotes.
///
/// # Returns
///
/// The prefix, or `None` if the literal fits in full.
fn clipped_prefix(text: &str) -> Option<&str> {
    text.chars().nth(SKELETON_STRING_MAX)?;
    let (cut, next) = text.char_indices().nth(SKELETON_STRING_MAX - 3)?;
    let mut chars = text[..cut + next.len_utf8()].char_indices().peekable();
    while let Some((at, c)) = chars.next() {
        if (c == '\\' && ctext::escape(&mut chars).is_none()) || chars.peek().is_none() {
            return Some(&text[..at]);
        }
    }
    None
}

/// Clips long string literals inside their quotes at whole escapes.
///
/// The lexer skips quotes in comments and character literals. Only a
/// line with a clipped literal needs a new buffer.
///
/// # Arguments
///
/// * `line` - One skeleton line.
fn clip_strings(line: &mut String) {
    if line.len() <= SKELETON_STRING_MAX || !line.contains('"') {
        return;
    }
    let mut out = String::new();
    let mut kept = 0;
    for (piece, span) in lexer::scan(line, 0) {
        if piece != lexer::Piece::Token(lexer::Lex::Literal) {
            continue;
        }
        let Some((prefix, text)) = line[span.clone()]
            .strip_suffix('"')
            .and_then(|s| s.split_once('"'))
        else {
            continue;
        };
        let Some(shown) = clipped_prefix(text) else {
            continue;
        };
        out.push_str(&line[kept..span.start + prefix.len() + 1]);
        out.push_str(shown);
        out.push_str("...");
        kept = span.end - 1;
    }
    if kept > 0 {
        out.push_str(&line[kept..]);
        *line = out;
    }
}

/// Shrinks every template argument list in a skeleton line to `<..>`.
///
/// A `<` right after an identifier character opens a list that runs to its
/// balanced `>`; a list of two characters or fewer stays, since the mark is
/// no shorter. String literals are skipped, and `<=` and `<<` are operators.
///
/// # Arguments
///
/// * `line` - One skeleton line.
///
/// # Returns
///
/// The line with `Util::Array<Util::KeyValuePair<unsigned int,T> >::Alloc`
/// reading `Util::Array<..>::Alloc`.
pub(super) fn elide_templates(line: &str) -> String {
    let b = line.as_bytes();
    let mut out = String::with_capacity(line.len());
    let mut kept = 0;
    let mut in_string = false;
    let mut i = 0;
    while i < b.len() {
        let c = b[i];
        if in_string {
            if c == b'\\' {
                i += 1;
            } else if c == b'"' {
                in_string = false;
            }
        } else if c == b'"' {
            in_string = true;
        } else if c == b'<'
            && i > 0
            && (b[i - 1].is_ascii_alphanumeric() || b[i - 1] == b'_')
            && b.get(i + 1)
                .is_some_and(|n| !matches!(n, b'=' | b'<' | b' '))
        {
            let mut depth = 0usize;
            let mut j = i;
            while j < b.len() {
                match b[j] {
                    b'<' => depth += 1,
                    b'>' => {
                        depth = depth.saturating_sub(1);
                        if depth == 0 {
                            break;
                        }
                    }
                    _ => {}
                }
                j += 1;
            }
            if j < b.len() && j - i > 3 {
                out.push_str(&line[kept..=i]);
                out.push_str("..");
                kept = j;
                i = j;
                continue;
            }
        }
        i += 1;
    }
    out.push_str(&line[kept..]);
    out
}

/// Tells whether a trimmed pseudo-C line belongs in the skeleton.
///
/// # Arguments
///
/// * `t` - The line without indentation.
pub(super) fn keeps_in_skeleton(t: &str) -> bool {
    const HEADS: [&str; 13] = [
        "//", "if (", "} else", "else", "while", "for (", "switch", "case ", "default:", "return",
        "goto ", "do {", "} while",
    ];
    if t == "}" || t == "break;" || t == "continue;" || is_label(t) {
        return true;
    }
    if HEADS.iter().any(|h| t.starts_with(h)) {
        return true;
    }
    let Some((head, _)) = t.split_once('(') else {
        return false;
    };
    head.ends_with(|c| is_ident_char(c) || matches!(c, '>' | ':'))
        && !head.split_once([' ', '\t', '*']).is_some_and(|(ty, _)| {
            matches!(ty, "int" | "uint") || ctext::named_type(ty, 64).is_some()
        })
}
