//! Borrowed matches shared by the full grep and the paged listing.

use rayon::prelude::*;

use super::{CodeIndex, IndexedFunction, Matcher, TRIGRAMS, trigram_ids};

/// A grep result borrowing its text until the caller chooses what to show.
pub(super) struct MatchedLine<'a> {
    /// Function whose text contains the match.
    pub(super) function: &'a IndexedFunction,
    /// One-based line number.
    pub(super) line_no: usize,
    /// Trimmed line in the indexed text.
    pub(super) line: &'a str,
}

/// Walks the matching lines without cloning names or text for off-page hits.
///
/// # Arguments
///
/// * `index` - The index to scan.
/// * `matcher` - Literal or expression to find.
/// * `function_filter` - Name filter as for [`super::grep`].
pub(super) fn matching_lines<'a>(
    index: &'a CodeIndex,
    matcher: &'a Matcher,
    function_filter: &str,
) -> impl ParallelIterator<Item = MatchedLine<'a>> {
    let q = function_filter.to_lowercase();
    let candidates = match matcher.literal().and_then(|lit| literal_scope(index, lit)) {
        Some(ids) => rayon::iter::Either::Left(ids.filter_map(move |i| index.functions.get(i))),
        None if matcher.matches_nothing() => rayon::iter::Either::Right([].par_iter()),
        None => rayon::iter::Either::Right(index.functions.par_iter()),
    };
    candidates
        .filter(move |f| q.is_empty() || f.name.to_lowercase().contains(&q))
        .flat_map_iter(move |f| function_hits(f, matcher))
}

/// The lines of one function `matcher` accepts, less its declaration lines
/// when a statement hits too.
///
/// A function whose statements hit loses its declaration-line hits: the
/// line declaring every local names each of them, and repeated it in every
/// answer for a `local_N`. A hit only the declarations hold stays.
///
/// # Arguments
///
/// * `f` - The function.
/// * `matcher` - The text or expression a line must hold.
///
/// # Returns
///
/// The kept lines, in line order.
pub(super) fn function_hits<'a>(f: &'a IndexedFunction, matcher: &Matcher) -> Vec<MatchedLine<'a>> {
    let mut hits: Vec<_> = f
        .text
        .lines()
        .map(str::trim)
        .enumerate()
        .filter(|(_, line)| matcher.is_match(line))
        .map(|(i, line)| MatchedLine {
            function: f,
            line_no: i + 1,
            line,
        })
        .collect();
    if hits.len() > 1
        && let Some(end) = borer_engine::analysis::decompile::declarations_end(&f.text)
    {
        let declares = |h: &MatchedLine<'_>| h.line_no <= end && !h.line.starts_with("//");
        if hits.iter().any(|h| !declares(h)) {
            hits.retain(|h| !declares(h));
        }
    }
    hits
}

/// Yields function indices that could contain a literal, in index order.
///
/// Only the shortest posting list needs walking. The prefilter takes at
/// most one alphabet's worth of trigrams even for a long repeated query.
/// The line check still matches the entire literal.
///
/// # Arguments
///
/// * `index` - The index whose postings are intersected.
/// * `literal` - The text every matching line contains.
///
/// # Returns
///
/// The intersection, or `None` when there is no index or no trigram.
pub(super) fn literal_scope(
    index: &CodeIndex,
    literal: &str,
) -> Option<impl ParallelIterator<Item = usize>> {
    let lists = &index.postings.lists;
    if lists.len() != TRIGRAMS {
        return None;
    }
    let mut needed: Vec<_> = trigram_ids(literal).take(TRIGRAMS).collect();
    needed.sort_unstable();
    needed.dedup();
    needed.sort_unstable_by_key(|&id| lists[id].len());
    let first = &lists[*needed.first()?];
    Some(
        first
            .par_iter()
            .filter(move |i| {
                needed[1..]
                    .iter()
                    .all(|&id| lists[id].binary_search(i).is_ok())
            })
            .filter_map(|&i| usize::try_from(i).ok()),
    )
}
