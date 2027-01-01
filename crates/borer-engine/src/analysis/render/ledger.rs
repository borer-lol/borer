//! The session's ledger: the names, stated fields, findings and open
//! questions an overlay holds, as `annotations` and `borer://annotations`
//! list them.

use crate::analysis::{Overlay, edit};
use crate::text::Filter;

/// Rows one page of the ledger holds when no limit is asked.
pub const LEDGER_ROWS_DEFAULT: usize = 200;

/// Most rows one page of the ledger holds.
pub const LEDGER_ROWS_MAX: usize = 1000;

/// Lists an overlay's entries: names, then the fields stated of classes,
/// then findings, then open questions, a page at a time.
///
/// A comment opening with a question mark is a hypothesis, not a finding.
/// Separating the two is what makes the overlay a ledger an agent can
/// return to: a conclusion it proved is worth building on, and one it
/// guessed at is worth checking before it does. The ledger grows with the
/// session, so it pages like every list: the header says `showing N of M`
/// of the rows the filter keeps, and only the page asked for is held while
/// the rows are counted.
///
/// # Arguments
///
/// * `o` - The overlay.
/// * `filter` - Keeps the rows holding it.
/// * `offset` - Rows the filter keeps to skip.
/// * `limit` - Most rows shown, capped at [`LEDGER_ROWS_MAX`]. Zero requests a count.
/// * `count_only` - The count line alone.
#[must_use]
pub fn annotations_tsv(
    o: &Overlay,
    filter: &Filter,
    offset: usize,
    limit: usize,
    count_only: bool,
) -> String {
    let limit = if count_only {
        0
    } else {
        limit.min(LEDGER_ROWS_MAX)
    };
    let mut page = crate::table::RowPage::new(filter, offset, limit);
    for (va, name) in &o.names {
        page.push(|| format!("{va:<#12x} name: {name}"));
    }
    let mut stated = 0;
    for (class, fields) in &o.fields {
        stated += fields.len();
        for (off, field) in fields {
            page.push(|| {
                let at = format!("{class}+{off:#x}");
                format!("{at:<12} field: {}", field.spell())
            });
        }
    }
    let mut open = 0;
    for (va, c) in &o.comments {
        if edit::open_question(c).is_some() {
            open += 1;
        } else {
            page.push(|| format!("{va:<#12x} found: {c}"));
        }
    }
    if open != 0 {
        for (va, c) in &o.comments {
            if let Some(question) = edit::open_question(c) {
                page.push(|| {
                    let claim = question.trim_start_matches('?').trim_start();
                    format!("{va:<#12x} open:  {claim}")
                });
            }
        }
    }
    let total = page.total;
    let counts = format!(
        "{} names, {} findings, {} open question(s){}",
        o.names.len(),
        o.comments.len() - open,
        open,
        match stated {
            0 => String::new(),
            n => format!(", {n} stated field(s)"),
        }
    );
    if limit == 0 {
        return format!("# {total} annotations ({counts})\n");
    }
    let mut out = format!(
        "# showing {} of {total} annotations ({counts})\n# addr annotation\n",
        page.shown
    );
    out.push_str(&page.body);
    if !o.comments.is_empty() {
        out.push_str(
            "# a comment opening with ? is an open question; drop the ? once it is proved\n",
        );
    }
    out
}

/// Keeps findings ahead of open questions across page boundaries.
///
/// # Panics
///
/// If the address padding, counts, or comment order change.
#[test]
fn annotation_pages_preserve_question_order_and_spacing() {
    let mut o = Overlay::default();
    o.names.insert(1, "example".to_owned());
    o.comments.insert(2, "  ?? pending".to_owned());
    o.comments.insert(3, "verified".to_owned());
    let page = annotations_tsv(&o, &Filter::new(None), 1, 2, false);
    assert!(
        page.starts_with("# showing 2 of 3 annotations (1 names, 1 findings, 1 open question(s))")
    );
    assert!(page.contains("0x3          found: verified\n0x2          open:  pending\n"));
    let filtered = annotations_tsv(&o, &Filter::new(Some("PENDING")), 0, 1, true);
    assert!(filtered.starts_with("# 1 annotations (1 names, 1 findings, 1 open question(s))"));
}

/// Checks that direct callers get the same row cap and a count for zero.
///
/// # Panics
///
/// When a page exceeds its cap or loses the count at zero limit.
#[test]
fn the_ledger_caps_oversized_pages_and_counts_zero_limit_rows() {
    let mut o = Overlay::default();
    for i in 0..=LEDGER_ROWS_MAX {
        o.names
            .insert(crate::num::from_usize(i), format!("name{i}"));
    }
    let page = |limit, count| annotations_tsv(&o, &Filter::new(None), 0, limit, count);
    assert_eq!(page(0, false), page(10, true));
    let full = page(usize::MAX, false);
    assert!(full.starts_with("# showing 1000 of 1001 annotations"));
    assert_eq!(full.lines().count(), LEDGER_ROWS_MAX + 2);
}
