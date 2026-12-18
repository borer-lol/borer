//! The byte budget every answer is cut to, shared by the MCP server and the app's chat so an
//! agent and a model in the chat get the same cut, with the same note on how to page.
//!
//! The budget is read from the environment (`BORER_BUDGET`) the same way by both.

/// Environment variable capping every answer at this many bytes, cut at a
/// line with a note saying how to get the rest; unset for
/// [`BUDGET_DEFAULT`], `0` for no cap.
const BUDGET_ENV: &str = "BORER_BUDGET";
/// The byte budget when `BORER_BUDGET` sets none.
///
/// It is under the 25,000 tokens Claude Code takes from one MCP answer,
/// at about three bytes a token of pseudo-C, so a whole `decompile` of a
/// huge function is cut with a note rather than refused whole by the host.
pub const BUDGET_DEFAULT: usize = 72_000;

/// How the reader of an answer asks for less of it, for the note under a
/// cut.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Narrow {
    /// A tool call, which takes a filter, an offset and a limit.
    Tool,
    /// A resource URI, which pages a listing by `!offset=` and `!limit=`
    /// and narrows by its filter where the resource takes one.
    Uri,
}

/// Caps an answer at the byte budget `BORER_BUDGET` sets, cut at the last
/// line that fits, with a note on what was left out ([`cut_to`]).
///
/// # Arguments
///
/// * `text` - The answer.
/// * `narrow` - How its reader asks for less.
pub fn budgeted(text: String, narrow: Narrow) -> String {
    match budget() {
        Some(budget) => cut_to(text, budget, narrow),
        None => text,
    }
}

/// Returns the byte budget `BORER_BUDGET` sets ([`budget_of`]), `None` for no cap.
#[must_use]
pub fn budget() -> Option<usize> {
    budget_of(std::env::var(BUDGET_ENV).ok().as_deref())
}

/// Reads a `BORER_BUDGET` value.
///
/// # Arguments
///
/// * `value` - The variable's value, `None` when it is unset.
///
/// # Returns
///
/// [`BUDGET_DEFAULT`] when unset or not a number, `None` (no cap) at `0`,
/// else the number.
#[must_use]
pub fn budget_of(value: Option<&str>) -> Option<usize> {
    match value.map(|v| v.trim().parse::<usize>()) {
        Some(Ok(0)) => None,
        Some(Ok(bytes)) => Some(bytes),
        Some(Err(_)) | None => Some(BUDGET_DEFAULT),
    }
}

/// Whether an answer of `len` bytes is past the byte budget, and so cut
/// ([`budgeted`]).
///
/// # Arguments
///
/// * `len` - The answer's length in bytes.
pub fn over_budget(len: usize) -> bool {
    budget().is_some_and(|b| len > b)
}

/// Cuts an answer to `budget` bytes at the last whole line, with a note on
/// what was left out; an answer within the budget is kept whole.
///
/// The answer's `# since=` (or `%% since=`) line stays last so the reader
/// can pass the tag back. Blank lines after a tag stay only when the
/// tag and its padding fit the longest tag line.
/// The note says how this reader narrows by tool parameters or URI suffixes.
///
/// # Arguments
///
/// * `text` - The answer.
/// * `budget` - Most bytes kept, the tag line included.
/// * `narrow` - How its reader asks for less.
pub fn cut_to(text: String, budget: usize, narrow: Narrow) -> String {
    /// Longest tag line in bytes, including a CRLF.
    const TAG_MAX: usize = "%% since=00000000\r\n".len();
    if text.len() <= budget {
        return text;
    }
    let content = text.trim_end();
    let last_at = content
        .bytes()
        .rev()
        .take(TAG_MAX + 1)
        .position(|b| b == b'\n')
        .map_or(0, |trailing| content.len() - trailing);
    let last = &content[last_at..];
    let valid = |value: &str| {
        let digits = value.trim();
        (1..=8).contains(&digits.len()) && u32::from_str_radix(digits, 16).is_ok()
    };
    let (body, tag, mark) = if last.len() <= TAG_MAX
        && let Some((mark @ ("#" | "%%"), value)) = last.split_once(" since=")
        && valid(value)
    {
        let tail = &text[last_at..];
        let tag = if tail.len() <= TAG_MAX { tail } else { last };
        (&text[..last_at], tag, mark)
    } else {
        (text.as_str(), "", "#")
    };
    let mut end = budget.saturating_sub(tag.len()).min(body.len());
    while !body.is_char_boundary(end) {
        end -= 1;
    }
    let cut = body[..end].rfind('\n').map_or(0, |i| i + 1);
    let kept = body[..cut].bytes().filter(|&b| b == b'\n').count();
    let total = kept + body[cut..].lines().count();
    let how = match narrow {
        Narrow::Tool => "narrow with a filter or page with an offset",
        Narrow::Uri => {
            "page with !offset=<n> and !limit=<n> on the URI, or narrow it by its filter where the resource takes one"
        }
    };
    format!(
        "{}{mark} cut at {cut} of {} bytes ({kept} of {total} lines) by {BUDGET_ENV}; {how}\n{tag}",
        &body[..cut],
        text.len()
    )
}

#[cfg(test)]
mod tests {
    use super::{Narrow, cut_to};

    /// A final line that resembles a tag still counts toward the byte budget.
    ///
    /// # Panics
    ///
    /// Panics if a non-tag displaces a whole line or survives the cut.
    #[test]
    fn a_since_prefix_alone_does_not_keep_a_line() {
        for line in [
            "# since=",
            "# since=today",
            "%% since=123456789",
            "# since=0000beef and more",
        ] {
            let cut = cut_to(format!("one\n{line}\n"), 4, Narrow::Tool);
            assert!(cut.starts_with("one\n# cut at 4 of "), "{cut}");
            assert!(cut.contains("(1 of 2 lines)"), "{cut}");
            assert!(!cut.contains("since="), "{cut}");
        }
    }

    /// A cut preserves the tag line exactly, including its line ending.
    ///
    /// # Panics
    ///
    /// Panics if the cut drops a line that fits, changes a tag or counts it as text.
    #[test]
    fn a_since_tag_keeps_its_spelling_and_line_ending() {
        for tag in ["# since=A", "# since=deadbeef\n", "%% since=0000beef\r\n"] {
            let cut = cut_to(format!("one\né\n{tag}"), 4 + tag.len(), Narrow::Uri);
            assert!(cut.starts_with("one\n"), "{cut}");
            assert!(cut.contains("(1 of 2 lines)"), "{cut}");
            assert!(cut.ends_with(tag), "{cut}");
        }
    }

    /// Blank lines leave the last tag visible without keeping excess padding.
    ///
    /// # Panics
    ///
    /// Panics if a cut loses the tag or keeps an oversized tail.
    #[test]
    fn a_since_tag_survives_trailing_blank_lines() {
        let cut = cut_to("one\né\n# since=A\n\n".to_owned(), 15, Narrow::Tool);
        assert!(
            cut.starts_with("one\n# cut at 4 of 18 bytes (1 of 2 lines)"),
            "{cut}"
        );
        assert!(cut.ends_with("\n# since=A\n\n"), "{cut}");
        let padded = format!("one\né\n%% since= +A\r\n{}", " \r\n".repeat(256));
        let cut = cut_to(padded, 18, Narrow::Uri);
        assert!(cut.starts_with("one\n%% cut at 4 of "), "{cut}");
        assert!(cut.ends_with("\n%% since= +A"), "{cut}");
    }
}
