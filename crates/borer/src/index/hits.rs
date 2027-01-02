//! Borrowed matches shared by the full grep and the paged listing.

use rayon::prelude::*;

use super::{CodeIndex, IndexedFunction, Matcher, TRIGRAMS, Window, trigram_ids};

/// A grep result borrowing its text until the caller chooses what to show.
#[derive(Clone, Copy)]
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
    matching_functions(index, matcher, function_filter)
        .flat_map_iter(move |f| function_hits(f, matcher))
}

/// Walks the records that pass the trigram and function-name filters.
///
/// # Arguments
///
/// * `index` - The index to scan.
/// * `matcher` - The query.
/// * `function_filter` - The name substring as for [`super::grep`].
fn matching_functions<'a>(
    index: &'a CodeIndex,
    matcher: &'a Matcher,
    function_filter: &str,
) -> impl ParallelIterator<Item = &'a IndexedFunction> {
    let q = function_filter.to_lowercase();
    let candidates = match matcher.literal().and_then(|lit| literal_scope(index, lit)) {
        Some(ids) => rayon::iter::Either::Left(ids.filter_map(move |i| index.functions.get(i))),
        None if matcher.matches_nothing() => rayon::iter::Either::Right([].par_iter()),
        None => rayon::iter::Either::Right(index.functions.par_iter()),
    };
    candidates.filter(move |f| q.is_empty() || f.name.to_lowercase().contains(&q))
}

/// Counts all matching lines and adjacent entries, keeping only the page.
///
/// The parallel scan returns one count per matching record, in index order.
/// Only records on the page need a second walk for their line numbers.
/// Records sharing an entry count once but keep their own text.
///
/// # Arguments
///
/// * `index` - The index to scan.
/// * `matcher` - The query.
/// * `function_filter` - The name substring as for [`super::grep`].
/// * `window` - The requested offset and limit.
///
/// # Returns
///
/// The records and zero-based line numbers shown, total hits and entry count.
pub(super) fn page<'a>(
    index: &'a CodeIndex,
    matcher: &'a Matcher,
    function_filter: &str,
    window: Window<'_>,
) -> (Vec<(&'a IndexedFunction, usize)>, usize, usize) {
    let counts: Vec<_> = matching_functions(index, matcher, function_filter)
        .filter_map(|f| {
            let count = function_hits(f, matcher).count();
            (count > 0).then_some((f, count))
        })
        .collect();
    let mut page = Vec::new();
    let (mut total, mut functions, mut previous) = (0usize, 0, None);
    for (f, count) in counts {
        functions += usize::from(previous.replace(f.entry) != Some(f.entry));
        let skip = window.skip.saturating_sub(total);
        total += count;
        if page.len() < window.limit && skip < count {
            let keep = function_hits(f, matcher)
                .skip(skip)
                .take(window.limit - page.len());
            page.extend(keep.map(|h| (f, h.line_no - 1)));
        }
    }
    (page, total, functions)
}

/// The lines of one function `matcher` accepts, less its declaration lines
/// when a statement hits too.
///
/// A function whose statements hit loses its declaration-line hits: the
/// line declaring every local names each of them, and repeated it in every
/// answer for a `local_N`. A hit only the declarations hold stays. A
/// lookahead keeps the first statement hit ready to yield. If it finds
/// none, only the matching declarations need another walk.
///
/// # Arguments
///
/// * `f` - The function.
/// * `matcher` - The text or expression a line must hold.
///
/// # Returns
///
/// The kept lines, in line order.
pub(super) fn function_hits<'a>(
    f: &'a IndexedFunction,
    matcher: &'a Matcher,
) -> impl Iterator<Item = MatchedLine<'a>> {
    let mut hits = f
        .text
        .lines()
        .map(str::trim)
        .enumerate()
        .filter(move |(_, line)| matcher.is_match(line))
        .map(move |(i, line)| MatchedLine {
            function: f,
            line_no: i + 1,
            line,
        })
        .peekable();
    let first = hits.peek();
    let end = first
        .and_then(|_| borer_engine::analysis::decompile::declarations_end(&f.text))
        .unwrap_or(0);
    let declares = move |h: &MatchedLine<'_>| h.line_no <= end && !h.line.starts_with("//");
    if first.is_some_and(declares) {
        let mut body = hits.clone();
        let mut count = 0;
        while body.next_if(declares).is_some() {
            count += 1;
        }
        if body.peek().is_none() {
            return rayon::iter::Either::Left(hits.take(count));
        }
        hits = body;
    }
    rayon::iter::Either::Right(hits.filter(move |h| !declares(h)))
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
    if lists.count() == 0 {
        return None;
    }
    let mut needed: Vec<_> = trigram_ids(literal).take(TRIGRAMS).collect();
    needed.sort_unstable();
    needed.dedup();
    needed.sort_unstable_by_key(|&id| lists.get(id).len());
    let first = lists.get(*needed.first()?);
    Some(
        first
            .par_iter()
            .filter(move |i| {
                needed[1..]
                    .iter()
                    .all(|&id| lists.get(id).binary_search(i).is_ok())
            })
            .filter_map(|&i| usize::try_from(i).ok()),
    )
}

#[cfg(test)]
mod tests {
    use super::super::{Analysis, IndexKey, Overlay, Postings, grep_tsv, trigram_postings};
    use super::*;

    /// Builds matching records in entry order, including two with one entry.
    fn records() -> CodeIndex {
        let functions: Vec<_> = [
            (0x1000, "uint32_t item;\n\nitem = 1;\nitem = 2;\n"),
            (0x1000, "item = 3;\n"),
            (0x2000, "item = 4;\nitem = 5;\n"),
        ]
        .into_iter()
        .map(|(entry, text)| IndexedFunction {
            entry,
            name: format!("F{entry:x}"),
            text: text.to_owned(),
        })
        .collect();
        CodeIndex {
            key: IndexKey {
                program: 1,
                engine: 2,
            },
            postings: trigram_postings(&functions),
            functions,
        }
    }

    /// A long run without a hit leaves just the declarations unless a
    /// comment or the final statement also matches.
    ///
    /// # Panics
    ///
    /// When a match is lost, repeated or hidden incorrectly.
    #[test]
    fn declaration_hits_depend_on_comments_and_late_statements() {
        let f = IndexedFunction {
            entry: 1,
            name: "f".to_owned(),
            text: format!(
                "// item\nuint32_t item;\nuint32_t count;\n\n{}return count;\n",
                "step();\n".repeat(4096)
            ),
        };
        let lines = |pattern: &str| {
            let matcher = Matcher::parse(pattern).expect("a valid pattern");
            function_hits(&f, &matcher)
                .map(|h| h.line_no)
                .collect::<Vec<_>>()
        };
        assert!(lines("missing").is_empty());
        assert_eq!(lines("item;"), [2]);
        assert_eq!(lines("item"), [1]);
        assert_eq!(lines("uint32_t"), [2, 3]);
        assert_eq!(lines("re:count"), [4101]);
        assert_eq!(lines("return"), [4101]);
    }

    /// A page crossing records with the same entry keeps each record's own
    /// lines, hides declarations, and counts the tail for the next link.
    ///
    /// # Panics
    ///
    /// When a listing differs with or without the trigram prefilter.
    #[test]
    fn a_page_crosses_records_and_counts_the_unshown_tail() {
        let mut index = records();
        let (analysis, overlay) = (Analysis::default(), Overlay::default());
        let window = Window {
            skip: 1,
            limit: 3,
            again: Some("grep/item"),
        };
        let check = |index: &CodeIndex| {
            let out = grep_tsv(index, &analysis, &overlay, "item", "f", window).expect("literal");
            assert_eq!(
                out,
                "# 5 lines in 2 functions contain 'item', showing 3 from 1\n\
                 entry\tfunction\tline\ttext\n\
                 0x1000\tsub_1000\t4\titem = 2;\n\
                 0x1000\tsub_1000\t1\titem = 3;\n\
                 0x2000\tsub_2000\t1\titem = 4;\n\
                 # 1 more; grep/item!offset=4 for the next page\n"
            );
        };
        check(&index);
        index.postings = Postings::default();
        check(&index);
    }

    /// Counts are independent of offsets, limits and empty pages.
    ///
    /// # Panics
    ///
    /// When a window changes the totals or skips the wrong lines.
    #[test]
    fn a_large_offset_never_sizes_the_page() {
        let mut index = records();
        index.functions[0].text = "item = 1;\n".repeat(8192);
        let matcher = Matcher::parse("re:^item").expect("pattern");
        for (skip, limit, shown) in [
            (0, 0, 0),
            (8191, 1, 1),
            (8192, usize::MAX, 3),
            (8195, 1, 0),
            (usize::MAX, usize::MAX, 0),
        ] {
            let window = Window {
                skip,
                limit,
                again: None,
            };
            let (rows, total, functions) = page(&index, &matcher, "", window);
            assert_eq!((rows.len(), total, functions), (shown, 8195, 2));
        }
        let empty = Matcher::parse("").expect("literal");
        assert_eq!(
            page(&index, &empty, "", Window::first(usize::MAX)),
            (vec![], 0, 0)
        );
    }
}
