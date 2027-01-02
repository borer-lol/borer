//! Grep results and paged listings of an index.

use borer_engine::analysis::{Analysis, Overlay, name_of};
use borer_engine::table::Window;
use rayon::prelude::*;

use super::hits::matching_lines;
use super::{CodeIndex, GrepHit, Matcher, render_grep};

/// Finds every pseudo-C line `matcher` accepts, in entry then line order.
///
/// A literal query is prefetched through the postings: the functions whose
/// folded texts hold the sampled trigrams of the literal's runs are the only ones
/// whose lines are scanned, and they are scanned in stripes. An
/// expression, or a literal too short to spell a trigram, scans every
/// function the name filter leaves.
///
/// A function whose statements hit loses its declaration-line hits
/// ([`super::hits::function_hits`]).
///
/// # Arguments
///
/// * `index` - The index to scan.
/// * `matcher` - The text or expression a line must hold.
/// * `function_filter` - Case-insensitive substring of the function name;
///   empty for every function.
///
/// # Returns
///
/// The matching lines, every one of them; callers page.
#[must_use]
pub fn grep(index: &CodeIndex, matcher: &Matcher, function_filter: &str) -> Vec<GrepHit> {
    matching_lines(index, matcher, function_filter)
        .map(|hit| GrepHit {
            entry: hit.function.entry,
            name: hit.function.name.clone(),
            line_no: hit.line_no,
            line: hit.line.to_owned(),
        })
        .collect()
}

/// Renders a grep as a `#`-headed table, paged, with names from the overlay.
///
/// The hits of one function come with the `if`/`else`/loop/`switch`/`case`
/// headers enclosing them, read from the function's whole text in the index
/// ([`borer_engine::analysis::render::scope_headers`]): each header once,
/// in line order before the hits it encloses. A `^N` line number marks
/// context. A function's rows keep their indentation relative to its
/// least indented row, so the nesting shows. Most pseudo-C lines run only
/// under a condition the line does not carry, and a bare hit states it as
/// unconditional.
///
/// # Arguments
///
/// * `index` - The index scanned.
/// * `analysis` - For the names in force.
/// * `overlay` - Names in force; a renamed function shows its new name.
/// * `pattern` - The text matched, or `re:` and an expression.
/// * `function_filter` - The function-name filter applied.
/// * `window` - The hits shown, and the URI naming the next page.
///
/// # Errors
///
/// When the pattern opens an expression that does not parse.
pub fn grep_tsv(
    index: &CodeIndex,
    analysis: &Analysis,
    overlay: &Overlay,
    pattern: &str,
    function_filter: &str,
    window: Window<'_>,
) -> Result<String, String> {
    render_grep(index, pattern, function_filter, window, |entry| {
        Some(name_of(analysis, overlay, entry))
    })
}

/// Renders [`grep_tsv`] from the names stored in a cached index.
///
/// # Arguments
///
/// * `index` - The index built under the empty overlay.
/// * `overlay` - User names to show in place of stored names.
/// * `pattern` - The text matched, or `re:` and an expression.
/// * `function_filter` - Case-insensitive substring of the stored function name.
/// * `window` - The hits shown, and the URI naming the next page.
///
/// # Errors
///
/// When the regular expression does not parse.
pub fn grep_cached_tsv(
    index: &CodeIndex,
    overlay: &Overlay,
    pattern: &str,
    function_filter: &str,
    window: Window<'_>,
) -> Result<String, String> {
    render_grep(index, pattern, function_filter, window, |entry| {
        overlay.names.get(&entry)
    })
}
