//! Width casts in integer comparisons against zero.

use std::cell::LazyCell;

use super::{infer, is_ident, operand_is_whole, tests_zero};

/// Drops a width cast from a zero test when the declaration already says it.
///
/// Standalone text has no image to ask about calls. The register tested
/// after a call is taken as the call's result width in that case.
///
/// # Arguments
///
/// * `text` - A decompiled function, types already applied.
pub(in crate::analysis::decompile) fn quiet_zero_tests(text: &str) -> String {
    quiet_zero_tests_with(text, |_, _| true)
}

/// Keeps the cast when a call can set bits above the field tested.
///
/// # Arguments
///
/// * `text` - The typed function.
/// * `fits` - Whether a call result fits the test width.
pub(in crate::analysis::decompile) fn quiet_zero_tests_with(
    text: &str,
    mut fits: impl FnMut(&str, u8) -> bool,
) -> String {
    let widths = LazyCell::new(|| infer::integer_widths(text));
    let mut out = String::with_capacity(text.len());
    for line in text.lines() {
        if line.starts_with("//") || !line.contains("= 0") || line.contains('"') {
            out.push_str(line);
        } else {
            strip_zero_casts(&mut out, line, |name| widths.get(name).copied(), &mut fits);
        }
        out.push('\n');
    }
    out
}

/// Reads one of the fixed-width casts the renderer writes.
///
/// # Arguments
///
/// * `text` - The text starting at a possible cast.
fn cast_at(text: &str) -> Option<(&'static str, u8)> {
    const CASTS: [(&str, u8); 8] = [
        ("(uint32_t)", 32),
        ("(int32_t)", 32),
        ("(uint16_t)", 16),
        ("(int16_t)", 16),
        ("(uint8_t)", 8),
        ("(int8_t)", 8),
        ("(uint64_t)", 64),
        ("(int64_t)", 64),
    ];
    CASTS.into_iter().find(|&(cast, _)| text.starts_with(cast))
}

/// Appends a line, keeping the narrowest field tested for zero.
///
/// Extending an integer preserves whether it is zero. Only simplify
/// the entire operand, because an enclosing addition may use the sign.
///
/// # Arguments
///
/// * `out` - The text so far.
/// * `line` - One line, without string literals.
/// * `width` - The declared width of a name, when known.
/// * `fits` - Whether a named call returns no more bits than the test reads.
fn strip_zero_casts(
    out: &mut String,
    line: &str,
    width: impl Fn(&str) -> Option<u8>,
    mut fits: impl FnMut(&str, u8) -> bool,
) {
    let mut rest = line;
    while let Some((at, (mut field, mut bits))) = rest
        .match_indices('(')
        .find_map(|(at, _)| Some((at, cast_at(rest.get(at..)?)?)))
    {
        let start = rest.get(at..).unwrap_or("");
        let mut after = start.get(field.len()..).unwrap_or("");
        while after.starts_with('(')
            && let Some((cast, size)) = cast_at(after)
        {
            if size <= bits {
                (field, bits) = (cast, size);
            }
            after = after.get(cast.len()..).unwrap_or("");
        }
        let casts = start.get(..start.len() - after.len()).unwrap_or("");
        out.push_str(rest.get(..at).unwrap_or(""));
        let Some(end) = operand_end(after) else {
            out.push_str(casts);
            rest = after;
            continue;
        };
        let operand = after.get(..end).unwrap_or("");
        rest = after.get(end..).unwrap_or("");
        let mut keep = casts;
        if bits < 64
            && tests_zero(rest.trim_start())
            && operand_is_whole(line.get(..line.len() - start.len()).unwrap_or(""))
        {
            if is_ident(operand) {
                match width(operand) {
                    Some(w) if w > bits => keep = field,
                    None if casts != field => (),
                    _ => keep = "",
                }
            } else if casts == field
                && let Some((name, _)) = operand.split_once('(')
                && !name.is_empty()
                && fits(name, bits)
            {
                keep = "";
            }
        }
        out.push_str(keep);
        out.push_str(operand);
    }
    out.push_str(rest);
}

/// The end of a name, a call, or a parenthesized expression at the start of
/// `text`.
///
/// # Arguments
///
/// * `text` - The text after a cast.
fn operand_end(text: &str) -> Option<usize> {
    let bytes = text.as_bytes();
    if bytes.first() == Some(&b'(') {
        return balanced_end(text);
    }
    let mut i = 0;
    if bytes
        .first()
        .is_none_or(|c| !c.is_ascii_alphabetic() && *c != b'_')
    {
        return None;
    }
    while bytes
        .get(i)
        .is_some_and(|c| c.is_ascii_alphanumeric() || *c == b'_' || *c == b':')
    {
        i += 1;
    }
    if bytes.get(i) == Some(&b'(') {
        i += balanced_end(text.get(i..)?)?;
    }
    Some(i)
}

/// The index just past the `)` that closes a `(` at the start of `text`.
///
/// # Arguments
///
/// * `text` - An expression starting with `(`.
fn balanced_end(text: &str) -> Option<usize> {
    let mut depth = 0i32;
    for (i, c) in text.char_indices() {
        match c {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    return Some(i + c.len_utf8());
                }
            }
            _ => {}
        }
    }
    None
}
