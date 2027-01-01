//! Function and symbol tables, one function's detail, and whole-function
//! disassembly.

use super::*;
use crate::analysis::NameSource;
use crate::analysis::qt::QtMethodKind;
use crate::isa::{Isa, a64};
use crate::num::lo8;

/// The order a function listing is in.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum FunctionOrder {
    /// By entry address, ascending.
    #[default]
    Address,
    /// By size in bytes, the largest first, ties by entry: the biggest
    /// functions of a 94,000-function image without paging through it.
    Size,
}

/// The functions a listing's filter selects, and what it left out.
#[derive(Debug, Clone)]
pub struct Selection<'a> {
    /// The functions selected, in address order.
    pub functions: Vec<&'a Function>,
    /// What the selected are, for a header: `functions`, or `import
    /// thunks` or `exception funclets` under the filter that lists only
    /// them.
    pub noun: &'static str,
    /// The import thunks and exception funclets left out.
    pub left_out: LeftOut,
}

/// The import thunks and exception funclets a listing left out, which its
/// header says after its counts ([`std::fmt::Display`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct LeftOut {
    /// Import thunks left out; zero under the `thunk` filter.
    pub thunks: usize,
    /// Exception funclets left out; zero under the `funclet` filter.
    pub funclets: usize,
}

impl std::fmt::Display for LeftOut {
    /// Spells `; N import thunks left out, filter=thunk lists them` and the
    /// same of the funclets, each only when some were; nothing when none
    /// were.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if self.thunks > 0 {
            write!(
                f,
                "; {} import thunks left out, filter=thunk lists them",
                self.thunks
            )?;
        }
        if self.funclets > 0 {
            write!(
                f,
                "; {} exception funclets left out, filter=funclet lists them",
                self.funclets
            )?;
        }
        Ok(())
    }
}

/// Selects the functions a filter names, for every listing and batch that
/// takes one.
///
/// An import thunk, `jmp [slot]` under an address of the program's own, is
/// left out unless the filter is `thunk`, which selects only them: 272 of
/// one Qt launcher's 2,233 discovered functions are thunks, and a count or
/// a filtered page that holds them says less about the program's code. An
/// exception funclet is left out the same way, and `funclet` selects only
/// them.
///
/// # Arguments
///
/// * `a` - The analysis.
/// * `o` - User names, which the filter matches ahead of a symbol's.
/// * `filter` - Case-insensitive substring matched against the name or the
///   entry hex, which is also matched with a leading `0x` stripped; `None`
///   for every function that is neither a thunk nor a funclet.
#[must_use]
pub fn select_functions<'a>(a: &'a Analysis, o: &Overlay, filter: Option<&str>) -> Selection<'a> {
    let mut functions = Vec::new();
    let (noun, left_out) = visit_selected(a, o, filter, |_, f| functions.push(f));
    Selection {
        functions,
        noun,
        left_out,
    }
}

/// Visits selected functions in table order without collecting the entire selection.
///
/// # Arguments
///
/// * `a` - The analysis.
/// * `o` - User names, which override the symbol names.
/// * `filter` - The filter as read by [`select_functions`].
/// * `visit` - Receives the original table index and each matching function.
///
/// # Returns
///
/// The listing's noun and counts of omitted thunks and funclets.
fn visit_selected<'a>(
    a: &'a Analysis,
    o: &Overlay,
    filter: Option<&str>,
    mut visit: impl FnMut(usize, &'a Function),
) -> (&'static str, LeftOut) {
    let q = filter.map(str::to_lowercase);
    let only_thunks = q.as_deref() == Some("thunk");
    let only_funclets = q.as_deref() == Some("funclet");
    let hex_q = q
        .as_deref()
        .map_or("", |q| q.strip_prefix("0x").unwrap_or(q));
    let mut left_out = LeftOut::default();
    a.functions
        .iter()
        .enumerate()
        .filter(|(_, f)| {
            if only_thunks {
                return f.thunk.is_some();
            }
            if only_funclets {
                return f.funclet.is_some();
            }
            if f.thunk.is_some() {
                left_out.thunks += 1;
                return false;
            }
            if f.funclet.is_some() {
                left_out.funclets += 1;
                return false;
            }
            match &q {
                Some(q) => function_matches(f, o, q, hex_q),
                None => true,
            }
        })
        .for_each(|(index, f)| visit(index, f));
    let noun = if only_thunks {
        "import thunks"
    } else if only_funclets {
        "exception funclets"
    } else {
        "functions"
    };
    (noun, left_out)
}

/// One row of the function table: the facts its line spells.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FunctionRow {
    /// Entry address.
    pub entry: u64,
    /// Bytes of code its blocks hold ([`Function::size`]).
    pub size: u64,
    /// Basic blocks.
    pub blocks: usize,
    /// Decoded instructions.
    pub instrs: usize,
    /// Functions that call it.
    pub callers: usize,
    /// Distinct near call targets it calls.
    pub callees: usize,
    /// Where the name came from ([`RowSource::code`] spells it).
    pub src: RowSource,
    /// The name in force ([`name_of`]).
    pub name: String,
}

impl FunctionRow {
    /// Builds one row of the function table from `f` under `a` and `o`.
    ///
    /// # Arguments
    ///
    /// * `a` - The analysis, for resolving `f`'s name.
    /// * `o` - User names, which override symbol names and mark `src` as `usr`.
    /// * `f` - The discovered function.
    ///
    /// # Returns
    ///
    /// The function's table row, with `size` summed over its blocks.
    #[must_use]
    pub fn of(a: &Analysis, o: &Overlay, f: &Function) -> Self {
        Self::with_size(a, o, f, f.size())
    }

    /// Builds a visible row with the size already computed for ranking.
    ///
    /// # Arguments
    ///
    /// * `a` - The analysis owning the function.
    /// * `o` - The user's names.
    /// * `f` - The selected function.
    /// * `size` - The sum of its block lengths.
    fn with_size(a: &Analysis, o: &Overlay, f: &Function, size: u64) -> Self {
        Self {
            entry: f.entry,
            size,
            blocks: f.blocks.len(),
            instrs: f.instr_count,
            callers: f.callers.len(),
            callees: f.callees.len(),
            src: RowSource::of(o, f),
            name: name_of(a, o, f.entry),
        }
    }
}

/// Where the name a function row shows came from.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RowSource {
    /// A user's name in the overlay.
    User,
    /// The analysis's own name, from this source ([`Function::name_source`]).
    Found(NameSource),
}

impl RowSource {
    /// Returns where the name `f` goes by under `o` came from.
    ///
    /// # Arguments
    ///
    /// * `o` - User names, which win over the analysis's.
    /// * `f` - The function.
    #[must_use]
    pub fn of(o: &Overlay, f: &Function) -> Self {
        if o.names.contains_key(&f.entry) {
            RowSource::User
        } else {
            RowSource::Found(f.name_source)
        }
    }

    /// Returns the tag the function table prints: `usr` for a user's name,
    /// else [`NameSource::code`].
    #[must_use]
    pub fn code(self) -> &'static str {
        match self {
            RowSource::User => "usr",
            RowSource::Found(source) => source.code(),
        }
    }
}

/// One page of the function table, with what its header counts.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FunctionRows {
    /// Functions the filter selected, on every page.
    pub total: usize,
    /// What the selected are ([`Selection::noun`]).
    pub noun: &'static str,
    /// The order the rows are in.
    pub order: FunctionOrder,
    /// Every import thunk and exception funclet left out, counted whether or
    /// not the filter matches it ([`Selection::left_out`]); none under
    /// `thunk` and `funclet`.
    pub left_out: LeftOut,
    /// The walk ran out of instruction budget ([`Analysis::incomplete`]), so
    /// the table may be short.
    pub incomplete: bool,
    /// The page's rows, in [`FunctionRows::order`].
    pub rows: Vec<FunctionRow>,
}

impl FunctionRows {
    /// Returns the page as the `functions` tool and the CLI print it.
    ///
    /// # Returns
    ///
    /// A `# showing N of M functions` line (`import thunks` or
    /// `exception funclets` in place of `functions` under the filter that
    /// lists only them, then `, largest first` under
    /// [`FunctionOrder::Size`] and what was left out), the
    /// [`INCOMPLETE_NOTE`] line when the walk ran out of budget, a column
    /// header, a `# src sig:` (and `# src trc:`) line saying what a name
    /// inferred from a signature (or a trace) string rests on when the page
    /// shows one, then one `entry size blocks instrs
    /// callers callees src name` line per row.
    #[must_use]
    pub fn spell(&self) -> String {
        self.spell_with_ends(None)
    }

    /// Prints the page with an optional exclusive end address after each entry.
    ///
    /// # Arguments
    ///
    /// * `analysis` - The analysis that produced the rows, or `None` for the usual columns.
    ///
    /// # Returns
    ///
    /// The table as in [`Self::spell`], with `end` from [`function_detail`] when
    /// requested. A row absent from the supplied analysis shows `?` for its end.
    #[must_use]
    pub fn spell_with_ends(&self, analysis: Option<&Analysis>) -> String {
        let mut out = format!("# {}\n{}", self.showing(), incomplete_line(self.incomplete));
        out.push_str(if analysis.is_some() {
            "# entry end"
        } else {
            "# entry"
        });
        out.push_str(" size blocks instrs callers callees src name\n");
        for source in [NameSource::Signature, NameSource::Trace] {
            if self.rows.iter().any(|r| r.src == RowSource::Found(source)) {
                let (code, why) = (source.code(), source.describe());
                let _ = writeln!(out, "# src {code}: inferred from {why}");
            }
        }
        for r in &self.rows {
            let _ = write!(out, "{:#x}", r.entry);
            if let Some(a) = analysis {
                if let Some(f) = a.function(r.entry) {
                    let _ = write!(out, " {:#x}", f.end);
                } else {
                    out.push_str(" ?");
                }
            }
            let _ = writeln!(
                out,
                " {} {} {} {} {} {} {}",
                r.size,
                r.blocks,
                r.instrs,
                r.callers,
                r.callees,
                r.src.code(),
                r.name
            );
        }
        out
    }

    /// Returns the `count_only` answer: the page's header without its page.
    ///
    /// # Returns
    ///
    /// One `# M functions` line (`import thunks` or `exception funclets` in
    /// place of `functions` under the filter that lists only them), with the
    /// order and what was left out as [`FunctionRows::spell`] says them,
    /// followed by [`INCOMPLETE_NOTE`] when the walk ran out of budget.
    #[must_use]
    pub fn counted(&self) -> String {
        format!("# {}\n{}", self.counts(), incomplete_line(self.incomplete))
    }

    /// Returns what the page header counts: `showing N of` the page's rows,
    /// then [`FunctionRows::counts`].
    #[must_use]
    pub fn showing(&self) -> String {
        format!("showing {} of {}", self.rows.len(), self.counts())
    }

    /// Returns what both headers count: the total, what the selected are,
    /// the order and the thunks and funclets left out.
    ///
    /// # Returns
    ///
    /// `M functions`, `M import thunks` or `M exception funclets`
    /// ([`FunctionRows::noun`]), then `, largest first` under
    /// [`FunctionOrder::Size`], then [`FunctionRows::left_out`].
    #[must_use]
    pub fn counts(&self) -> String {
        let order = match self.order {
            FunctionOrder::Address => "",
            FunctionOrder::Size => ", largest first",
        };
        format!("{} {}{order}{}", self.total, self.noun, self.left_out)
    }
}

/// Returns one page of the function table as rows: the functions a filter
/// selects ([`select_functions`]), in an order.
///
/// Address pages collect visible rows as they pass. Once a size page has
/// enough candidates, its last key can only improve. Reject worse keys
/// immediately and refresh the cutoff whenever the buffer doubles.
/// The original table index breaks ties between duplicate entries.
///
/// # Arguments
///
/// * `a` - The analysis.
/// * `o` - User names, applied to the `name` column and the filter.
/// * `filter` - The filter, as [`select_functions`] reads it.
/// * `order` - By entry, or the largest first.
/// * `offset` - Matches to skip first (paging).
/// * `limit` - Maximum rows.
///
/// # Returns
///
/// The page's rows, with the total the filter selected and what the header
/// says of it.
#[must_use]
pub fn function_rows(
    a: &Analysis,
    o: &Overlay,
    filter: Option<&str>,
    order: FunctionOrder,
    offset: usize,
    limit: usize,
) -> FunctionRows {
    let mut total = 0;
    let mut rows = Vec::new();
    let mut ranked = Vec::new();
    let mut cutoff = None;
    let end = offset.saturating_add(limit);
    let (noun, left_out) = visit_selected(a, o, filter, |index, f| {
        total += 1;
        if limit == 0 || offset >= a.functions.len() {
            return;
        }
        if order == FunctionOrder::Address {
            if total > offset && total <= end {
                rows.push(FunctionRow::of(a, o, f));
            }
            return;
        }
        let key = (std::cmp::Reverse(f.size()), f.entry, index);
        if cutoff.is_some_and(|last| key >= last) {
            return;
        }
        ranked.push(key);
        if ranked.len() == end {
            cutoff = ranked.iter().copied().max();
        } else if ranked.len() / 2 >= end {
            cutoff = Some(*ranked.select_nth_unstable(end - 1).1);
            ranked.truncate(end);
        }
    });
    if offset < ranked.len() {
        if end < ranked.len() {
            ranked.select_nth_unstable(end);
            ranked.truncate(end);
        }
        if offset != 0 {
            ranked.select_nth_unstable(offset);
        }
        let visible = &mut ranked[offset..];
        visible.sort_unstable();
        rows.extend(visible.iter().map(|&(std::cmp::Reverse(size), _, i)| {
            FunctionRow::with_size(a, o, &a.functions[i], size)
        }));
    }
    FunctionRows {
        total,
        noun,
        order,
        left_out,
        incomplete: a.incomplete,
        rows,
    }
}

/// The digits `{:x}` spells a value with.
const HEX_DIGITS: &[u8; 16] = b"0123456789abcdef";

/// Whether one function passes [`select_functions`]'s lowered filter,
/// testing nothing a row would have to build.
///
/// A filtered listing tests every function, so the test borrows the overlay
/// or symbol name where it lies and folds case in place, and spells the
/// entry's hex into one stack buffer: no `name_of` clone, no lowered copy,
/// no `format!` per function. It answers exactly what testing [`name_of`]'s
/// spelling lowered against `q`, and the entry's hex against `hex_q`,
/// answered; the `sub_` spelling is that of a nameless function only.
///
/// # Arguments
///
/// * `f` - The function tested.
/// * `o` - User names, which win over the symbol name.
/// * `q` - The lowered filter.
/// * `hex_q` - The filter with a leading `0x` stripped, for the hex test.
///
/// # Returns
/// Whether the function is listed.
fn function_matches(f: &Function, o: &Overlay, q: &str, hex_q: &str) -> bool {
    let name = f.name_in_force(o);
    if name.is_some_and(|n| lower_contains(n, q)) {
        return true;
    }
    let mut buf = [0u8; 20];
    buf[..4].copy_from_slice(b"sub_");
    let digits = hex_written(f.entry, &mut buf[4..]);
    (name.is_none() && ascii_lower_contains(&buf[..4 + digits], q.as_bytes()))
        || ascii_lower_contains(&buf[4..4 + digits], hex_q.as_bytes())
}

/// Case-insensitive substring test, what `hay.to_lowercase().contains(needle)`
/// answers, without the lowered copy of `hay`.
///
/// Short filters compare ASCII bytes in place. Long ones use the standard
/// substring search to avoid comparing an unbounded prefix at every offset.
/// The needle is already lowered by the caller.
///
/// # Arguments
///
/// * `hay` - The text searched.
/// * `needle` - The lowered substring sought.
///
/// # Returns
/// Whether `needle` appears in `hay` in any case.
pub(in crate::analysis) fn lower_contains(hay: &str, needle: &str) -> bool {
    if needle.is_empty() {
        return true;
    }
    /// Most bytes compared at each offset by the sliding window.
    const WINDOW_MAX: usize = 32;
    if needle.len() <= WINDOW_MAX && hay.is_ascii() {
        return ascii_lower_contains(hay.as_bytes(), needle.as_bytes());
    }
    hay.to_lowercase().contains(needle)
}

/// Case-insensitive substring test over ASCII bytes.
///
/// # Arguments
///
/// * `hay` - The ASCII bytes searched.
/// * `needle` - The bytes sought, already in the case compared.
///
/// # Returns
/// Whether `needle` appears in `hay` case-folded; `true` for an empty
/// needle.
fn ascii_lower_contains(hay: &[u8], needle: &[u8]) -> bool {
    needle.is_empty()
        || hay
            .windows(needle.len())
            .any(|w| w.iter().zip(needle).all(|(a, b)| a.eq_ignore_ascii_case(b)))
}

/// Spells `v` as lowercase hex at the start of `buf`, the digits
/// `format!("{v:x}")` prints.
///
/// # Arguments
///
/// * `v` - The value to spell.
/// * `buf` - Receives the digits, 16 bytes for a `u64`'s worst case.
///
/// # Returns
/// How many bytes were written; one for zero itself.
fn hex_written(v: u64, buf: &mut [u8]) -> usize {
    let n = if v == 0 {
        1
    } else {
        usize::try_from(64 - v.leading_zeros())
            .unwrap_or(64)
            .div_ceil(4)
    };
    for (i, slot) in buf.iter_mut().enumerate().take(n) {
        let shift = (n - 1 - i) * 4;
        *slot = HEX_DIGITS[usize::from(lo8((v >> shift) & 0xf))];
    }
    n
}

/// Most blocks one page of a function's block table lists.
pub const FUNCTION_BLOCKS_MAX: usize = 300;

/// Renders one function's detail with one page of its basic-block table.
///
/// A block's end is the next row's start in all but the last row, so a row
/// carries the block's size instead, and the table pages at
/// [`FUNCTION_BLOCKS_MAX`] blocks: a 2,900-block dispatcher printed 76 KB
/// at once.
///
/// # Arguments
///
/// * `a` - The analysis.
/// * `o` - User names for the function and its callers/callees.
/// * `entry` - The function's entry address.
/// * `offset` - Blocks to skip first (paging).
///
/// # Returns
///
/// Name, entry, range, counts, callees, callers, then a `# showing N of M
/// blocks` line, which says the offset of the next page when there is one,
/// and one `start size term successors` row per block of the page; `None`
/// when no function starts at `entry`.
pub fn function_detail(a: &Analysis, o: &Overlay, entry: u64, offset: usize) -> Option<String> {
    let f = a.function(entry)?;
    let names = |v: &[u64]| -> String {
        v.iter()
            .map(|&e| name_of(a, o, e))
            .collect::<Vec<_>>()
            .join(", ")
    };
    let thunk = f.thunk.map_or(String::new(), |slot| {
        format!("thunk:   jmp [{slot:#x}], the import under an address of the program's own\n")
    });
    let funclet = f.funclet.map_or(String::new(), |fl| {
        format!(
            "funclet: {} of {}, run on that function's frame\n",
            fl.role.describe(),
            name_of(a, o, fl.parent)
        )
    });
    let mut out = format!(
        "name:    {}\n{thunk}{funclet}entry:   {:#x}\nrange:   {:#x}..{:#x} ({} bytes)\ninstrs:  {}  blocks: {}\ncallees: {}\ncallers: {}\n",
        name_of(a, o, f.entry),
        f.entry,
        f.start,
        f.end,
        f.size(),
        f.instr_count,
        f.blocks.len(),
        names(&f.callees),
        names(&f.callers)
    );
    let total = f.blocks.len();
    let page_end = offset.saturating_add(FUNCTION_BLOCKS_MAX).min(total);
    let shown = page_end.saturating_sub(offset.min(page_end));
    let _ = write!(out, "# showing {shown} of {total} blocks");
    if page_end < total {
        let _ = write!(out, "; offset={page_end} for the next page");
    }
    out.push_str("\n# start size term successors\n");
    for b in f.blocks.iter().skip(offset).take(FUNCTION_BLOCKS_MAX) {
        let _ = write!(
            out,
            "{:#x} {} {}",
            b.start,
            b.end.saturating_sub(b.start),
            b.term.name()
        );
        for s in &b.successors {
            let _ = write!(out, " {s:#x}");
        }
        out.push('\n');
    }
    Some(out)
}

/// Lists the classes `moc` described: signals, slots, methods and
/// properties, each method with the function it maps to when known.
///
/// # Arguments
///
/// * `a` - The analysis.
///
/// # Returns
///
/// A header counting classes and methods, then one block per class.
pub fn qt_tsv(a: &Analysis) -> String {
    let methods: usize = a.qt.iter().map(|c| c.methods.len()).sum();
    let mapped: usize =
        a.qt.iter()
            .flat_map(|c| c.methods.iter())
            .filter(|m| m.entry.is_some())
            .count();
    let mut out = format!(
        "# {} Qt classes from moc metadata: {methods} signals/slots/methods, {mapped} mapped to functions\n",
        a.qt.len()
    );
    for c in &a.qt {
        let parent = c
            .parent
            .as_deref()
            .map_or(String::new(), |p| format!(" : {p}"));
        let dispatcher = c
            .metacall
            .map_or(String::new(), |m| format!(", qt_static_metacall {m:#x}"));
        let _ = writeln!(
            out,
            "class {}{parent}  (staticMetaObject {:#x}{dispatcher})",
            c.name, c.meta_object
        );
        for kind in QtMethodKind::ALL {
            let rows: Vec<String> = c
                .methods
                .iter()
                .filter(|m| m.kind == kind)
                .map(|m| match m.entry {
                    Some(e) => format!("{}@{e:#x}", m.name),
                    None => m.name.clone(),
                })
                .collect();
            if !rows.is_empty() {
                let _ = writeln!(out, "  {}s: {}", kind.word(), rows.join(", "));
            }
        }
        if !c.properties.is_empty() {
            let _ = writeln!(out, "  properties: {}", c.properties.join(", "));
        }
    }
    out
}

/// Ranks functions by what every binary can answer: the distinct string
/// literals and imports each one references.
///
/// The evidence ranking looks for what a protected program does, packing,
/// hidden strings, keystreams, and an ordinary program has none of it; the
/// function that references a hundred strings and a dozen imports is still
/// the one to read first, and that count is free. A call through an import
/// thunk counts as the import.
///
/// # Arguments
///
/// * `p` - The loaded image.
/// * `a` - The analysis.
/// * `skip` - Functions already listed.
/// * `take` - Most functions to return.
///
/// # Returns
///
/// `(entry, reasons)` pairs, the widest function first; a function with
/// fewer than [`EVERYDAY_MIN`] references combined is not listed.
pub(super) fn everyday_reading_list(
    p: &Program,
    a: &Analysis,
    skip: &BTreeSet<u64>,
    take: usize,
) -> Vec<(u64, Vec<Reason>)> {
    let slots: BTreeSet<u64> = p
        .symbols
        .iter()
        .filter(|s| s.kind == SymbolKind::Import && s.addr != 0)
        .map(|s| s.addr)
        .collect();
    let mut scored: Vec<(usize, usize, u64)> = Vec::new();
    for f in &a.functions {
        if skip.contains(&f.entry) || f.thunk.is_some() || f.funclet.is_some() {
            continue;
        }
        let mut strings: BTreeSet<u64> = BTreeSet::new();
        let mut imports: BTreeSet<u64> = BTreeSet::new();
        for (target, _) in a.refs_from(f.entry) {
            if slots.contains(&target) {
                imports.insert(target);
            } else if let Some((start, _)) = string_literal(p, target, 8) {
                strings.insert(start);
            }
        }
        for c in &f.callees {
            if let Some(slot) = a.function(*c).and_then(|g| g.thunk) {
                imports.insert(slot);
            }
        }
        if strings.len() + imports.len() >= EVERYDAY_MIN {
            scored.push((strings.len(), imports.len(), f.entry));
        }
    }
    scored.sort_by(|l, r| (r.0 + r.1).cmp(&(l.0 + l.1)).then(l.2.cmp(&r.2)));
    scored
        .into_iter()
        .take(take)
        .map(|(strings, imports, entry)| (entry, vec![Reason::References { strings, imports }]))
        .collect()
}

/// Fewest strings and imports combined that make a function worth listing.
pub(super) const EVERYDAY_MIN: usize = 3;

/// Makes a name safe inside a quoted mermaid node label.
///
/// The characters mermaid reads inside a quoted label, the angle brackets
/// of a template and the quote itself, become the entity codes it defines
/// for them, so `Core::Ptr<UI::Canvas>::operator ->` stays legible; the
/// rest of a C++ name passes through, and anything else becomes `_`.
///
/// # Arguments
///
/// * `s` - Any name.
pub(super) fn sanitize_label(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        match c {
            '<' => out.push_str("#lt;"),
            '>' => out.push_str("#gt;"),
            '"' => out.push_str("#quot;"),
            '&' => out.push_str("#amp;"),
            c if c.is_ascii_alphanumeric()
                || matches!(
                    c,
                    ' ' | '_'
                        | '.'
                        | '?'
                        | ':'
                        | '@'
                        | '$'
                        | '-'
                        | '+'
                        | '('
                        | ')'
                        | ','
                        | '*'
                        | '~'
                        | '!'
                        | '='
                        | '/'
                        | '\''
                ) =>
            {
                out.push(c);
            }
            _ => out.push('_'),
        }
    }
    out
}

/// Bytes around an address whose entropy decides the packed caveat: enough
/// for a byte histogram to tell code (about 6) from ciphertext (about 8).
const PACKED_WINDOW: u64 = 4096;

/// Says when a listing starts where no code runs.
///
/// A byte sequence in `.rdata` decodes as x86 like any other, and a
/// `cpuid` read out of a lookup table looks like an anti-VM check to a
/// reader who was not told the section never executes. Executable bytes a
/// packer has not decrypted yet do not disassemble to anything real either,
/// so the caveat says so rather than let confident garbage stand as if it
/// were the program's code. The packed test reads the [`PACKED_WINDOW`]
/// bytes around the address, not the whole section: one section can hold
/// ordinary code and an encrypted blob side by side, and the blob's
/// megabytes would outvote the code and call plain code "packed". The section is looked up in the full table, not
/// through [`Program::section_at`], so a protector's virtual-only section
/// that the file backs with no bytes (`.themida`) is found.
///
/// # Arguments
///
/// * `p` - The loaded image, for the section's permissions.
/// * `a` - The analysis, for the discovered functions.
/// * `va` - Where the listing starts.
///
/// # Returns
///
/// A sentence for a non-executable section (`0x42c0ba is in .rdata (r--),
/// which never executes: the bytes decode, nothing runs them`) or for an
/// executable address no discovered function covers (`0x401800 is outside
/// every discovered function`, said only where functions are discovered),
/// and an empty string for code inside one.
pub fn listing_caveat(p: &Program, a: &Analysis, va: u64) -> String {
    let covering = p.sections.iter().find(|s| s.holds(va));
    if let Some(s) = covering {
        if !s.executable {
            return format!(
                "{va:#x} is in {} ({}), which never executes: the bytes decode, nothing runs them",
                s.name,
                s.perms()
            );
        }
        if s.file_size == 0 {
            return format!(
                "{va:#x} is in {} ({}), which the file backs with no bytes: packed, nothing is here \
                 until the program unpacks itself at run time. Try unpack.",
                s.name,
                s.perms()
            );
        }
        let backed_end = s.va.0.saturating_add(s.file_size);
        let to = va
            .saturating_sub(PACKED_WINDOW / 2)
            .max(s.va.0)
            .saturating_add(PACKED_WINDOW)
            .min(backed_end);
        let from = to.saturating_sub(PACKED_WINDOW).max(s.va.0);
        let e = p
            .read_va(from, usize::try_from(to.saturating_sub(from)).unwrap_or(0))
            .map_or(0.0, crate::entropy::shannon);
        if e >= PACKED_ENTROPY {
            return format!(
                "{va:#x} is in {} ({}), whose bytes around it are packed (entropy {e:.2}): they \
                 decode, but this is not the original code until it is unpacked. Try unpack, or \
                 the live debugger.",
                s.name,
                s.perms()
            );
        }
    }
    if p.arch.supports(Feature::Discover) && a.function_at(va).is_none() {
        return format!("{va:#x} is outside every discovered function");
    }
    String::new()
}

/// Finds the instruction boundary at or before `va` inside its function.
///
/// A byte search lands on an operand, not on an instruction, and decoding
/// from the operand yields confident garbage; the function's block already
/// says where the instructions start, so the last one starting at or before
/// `va` is where a listing should begin. Every arm64 instruction is an
/// aligned word, so there the boundary is `va` aligned down, with no block
/// to ask.
///
/// # Arguments
///
/// * `p` - The loaded image.
/// * `a` - The analysis, for the block holding `va`.
/// * `va` - Any address.
///
/// # Returns
///
/// The boundary; `None` for x86 when no discovered block covers `va`, and
/// for an architecture borer does not disassemble.
pub fn instruction_at_or_before(p: &Program, a: &Analysis, va: u64) -> Option<u64> {
    let bitness = match p.isa_for(Feature::Disasm).ok()? {
        Isa::X86 { bits } => bits,
        Isa::A64 => return Some(va - va % from_usize(a64::INSN_LEN)),
        isa @ (Isa::A32 | Isa::Rv(_)) => {
            let Some((_, b)) = a.block_at(va) else {
                return Some(va & !1);
            };
            let len = usize::try_from(b.end - b.start).ok()?;
            let code = p.read_va(b.start, len)?;
            return disasm::disassemble_program(p, code, b.start, isa, len)
                .iter()
                .map(|l| l.va)
                .take_while(|&at| at <= va)
                .last();
        }
    };
    let (_, b) = a.block_at(va)?;
    let len = usize::try_from(b.end - b.start).ok()?;
    let code = p.read_va(b.start, len)?;
    let mut decoder = Decoder::with_ip(bitness, code, b.start, DecoderOptions::NONE);
    let mut at = b.start;
    while decoder.can_decode() {
        let i = decoder.decode();
        if i.ip() > va {
            break;
        }
        at = i.ip();
    }
    Some(at)
}

/// The bytes past an instruction's start that hold all of it, on every
/// architecture borer decodes.
const INSN_SPAN: usize = 16;

/// Returns the addresses of a block's instructions that start at or before
/// `va`, in order, decoding the block no further than the instruction at
/// `va`.
///
/// Unlike [`instruction_at_or_before`], it reads the block it is given,
/// not the one [`Analysis::block_at`] finds, and decodes on every
/// architecture.
///
/// # Arguments
///
/// * `p` - The loaded image, for the block's bytes and instruction set.
/// * `b` - The block.
/// * `va` - Where the walk stops; at or past the block's end it walks the
///   whole block.
///
/// # Returns
///
/// The addresses; empty when the architecture has no disassembler or the
/// block's bytes are not mapped.
#[must_use]
pub fn block_instructions(p: &Program, b: &BasicBlock, va: u64) -> Vec<u64> {
    let len = usize::try_from(b.end.saturating_sub(b.start)).unwrap_or(0);
    let upto = usize::try_from(va.saturating_sub(b.start))
        .ok()
        .and_then(|off| off.checked_add(INSN_SPAN))
        .map_or(len, |n| n.min(len))
        .max(1);
    let (Ok(isa), Some(code)) = (p.isa_for(Feature::Disasm), p.read_va_upto(b.start, upto)) else {
        return Vec::new();
    };
    disasm::disassemble_program(p, code, b.start, isa, upto)
        .into_iter()
        .map(|l| l.va)
        .take_while(|&at| at <= va)
        .collect()
}

/// Returns where a linear sweep starting at `va` runs out of code.
///
/// Bytes that no block of the containing function covers are not code. A
/// compiler embeds a string by pointing a `lea` just past an unconditional
/// jump, and sweeping into it prints instructions that were never there:
/// `"127.0.0.1"` decodes as `xor [rdx],esi`, `(bad)`, `xor [rsi],ch`. The
/// function walker already stops at the jump, so its blocks say where the
/// code ends.
///
/// # Arguments
///
/// * `a` - The analysis.
/// * `va` - Where the sweep starts.
///
/// # Returns
///
/// The end of the run of blocks covering `va`, or `None` when `va` is not
/// inside a discovered function, where a sweep has nothing better to go on.
///
/// Alignment padding between two blocks of the function (`nop` forms and
/// `int3`, at most 15 bytes) does not end the run: a compiler
/// aligns a loop head that way, and the sweep stopped there and called the
/// rest of the function data.
///
/// # Arguments
///
/// * `p` - The loaded image, whose bytes say what a gap holds.
/// * `a` - The analysis.
/// * `va` - Where the sweep starts.
pub fn sweep_limit(p: &Program, a: &Analysis, va: u64) -> Option<u64> {
    /// Most bytes of padding a sweep crosses between two blocks.
    const PAD_MAX: u64 = 15;
    let f = a.function_at(va)?;
    let padding = |from: u64, to: u64| {
        let (Some(bits), Some(code)) = (
            p.arch.bitness(),
            usize::try_from(to - from)
                .ok()
                .and_then(|n| p.read_va(from, n)),
        ) else {
            return false;
        };
        let mut d = Decoder::with_ip(bits, code, from, DecoderOptions::NONE);
        d.can_decode()
            && d.iter()
                .all(|i| matches!(i.mnemonic(), Mnemonic::Nop | Mnemonic::Int3))
    };
    let mut limit = va;
    for b in &f.blocks {
        if b.end <= limit || b.start >= b.end {
            continue;
        }
        if b.start > limit && (b.start - limit > PAD_MAX || !padding(limit, b.start)) {
            break;
        }
        limit = b.end;
    }
    (limit > va).then_some(limit)
}

#[cfg(test)]
pub(super) mod tests {
    use super::*;
    use crate::analysis::NameSource;

    /// Builds a single function from sorted block spans for a sweep.
    ///
    /// # Arguments
    ///
    /// * `spans` - Start and exclusive end of each block.
    fn sweep_blocks(spans: &[(u64, u64)]) -> Analysis {
        let mut f = bare(0x1000, None);
        f.end = spans.iter().map(|s| s.1).max().unwrap_or(f.entry);
        f.blocks = spans
            .iter()
            .map(|&(start, end)| BasicBlock {
                start,
                end,
                term: BlockTerm::Ret,
                successors: smallvec::SmallVec::new(),
            })
            .collect();
        let mut a = Analysis::default();
        a.functions.push(f);
        a.index_functions();
        a
    }

    /// A contained block must not shorten a sweep across adjacent blocks.
    ///
    /// # Panics
    ///
    /// When a contained block shortens the sweep.
    #[test]
    fn sweeps_keep_the_furthest_end_across_overlapping_blocks() {
        let a = sweep_blocks(&[(0x1000, 0x1008), (0x1001, 0x1003), (0x1008, 0x1010)]);
        assert_eq!(
            sweep_limit(&Program::raw_x64(&[0x90; 16]), &a, 0x1001),
            Some(0x1010)
        );
    }

    /// A valid alignment prefix cannot hide a truncated instruction.
    ///
    /// # Panics
    ///
    /// When a sweep skips undecodable bytes or stops at complete padding.
    #[test]
    fn a_sweep_requires_complete_padding_before_the_first_block() {
        let a = sweep_blocks(&[(0x1002, 0x1003)]);
        // ASM: nop; int3; ret
        let aligned = Program::raw_x64(&[0x90, 0xcc, 0xc3]);
        assert_eq!(sweep_limit(&aligned, &a, 0x1000), Some(0x1003));
        // ASM: nop; truncated two-byte opcode at the block boundary; ret
        let truncated = Program::raw_x64(&[0x90, 0x0f, 0xc3]);
        assert_eq!(sweep_limit(&truncated, &a, 0x1000), None);
        assert_eq!(sweep_limit(&truncated, &a, 0x1001), None);
    }

    /// Bounds a sweep from an interior instruction or from alignment padding.
    ///
    /// # Panics
    ///
    /// When a sweep stops at padding or runs through embedded data.
    #[test]
    fn sweeps_inside_a_function_cross_only_padding() {
        let a = sweep_blocks(&[(0x1000, 0x1002), (0x1004, 0x1005)]);
        // ASM: nop; ret; nop; int3; ret
        let p = Program::raw_x64(&[0x90, 0xc3, 0x90, 0xcc, 0xc3]);
        assert_eq!(sweep_limit(&p, &a, 0x1001), Some(0x1005));
        assert_eq!(sweep_limit(&p, &a, 0x1002), Some(0x1005));
        // ASM: nop; ret; ud2; ret
        let gap = Program::raw_x64(&[0x90, 0xc3, 0x0f, 0x0b, 0xc3]);
        assert_eq!(sweep_limit(&gap, &a, 0x1001), Some(0x1002));
        assert_eq!(sweep_limit(&gap, &a, 0x1002), None);
    }

    /// A target whose sites filled the per-target cap says its count is a
    /// floor, and an analysis whose walk ran out says so under the xrefs
    /// header; a short list and a finished walk say neither.
    ///
    /// # Panics
    ///
    /// When a cap or a cut walk goes unsaid, or one is said of neither.
    #[test]
    fn a_capped_xref_list_and_a_cut_walk_say_so() {
        let cap = crate::analysis::functions::XREF_SITES_PER_TARGET;
        let site = |va| RefSite {
            va,
            kind: RefKind::Call,
            from_entry: None,
        };
        let mut a = Analysis::default();
        a.xrefs.insert(
            0x1000,
            (0..cap).map(|i| site(0x2000 + from_usize(i))).collect(),
        );
        a.xrefs.insert(0x3000, vec![site(0x4000)]);
        let o = Overlay::default();
        let p = Program::raw(
            Vec::new(),
            crate::program::Arch::X86_64,
            0,
            None,
            Vec::new(),
        );
        let page = XrefView::Page {
            offset: 0,
            limit: 1,
        };
        let capped = xref_rows(&p, &a, &o, 0x1000, page).spell();
        assert!(
            capped.starts_with(&format!("# {cap}+ (capped: ")),
            "{capped}"
        );
        let short = xref_rows(&p, &a, &o, 0x3000, page).spell();
        assert!(short.starts_with("# 1 xrefs to 0x3000"), "{short}");
        assert!(!short.contains(INCOMPLETE_NOTE), "{short}");
        a.incomplete = true;
        let cut = xref_rows(&p, &a, &o, 0x3000, XrefView::Count).spell();
        assert!(
            cut.ends_with(&format!(
                "{INCOMPLETE_NOTE}
"
            )),
            "{cut}"
        );
    }

    /// Builds the import fixture of the cross-reference tests.
    ///
    /// `puts` is one ELF import at a GOT and a PLT slot; `Sleep` is
    /// exported by two libraries, the first reached through the stub at
    /// `0x1100` as well as its slot. `caller` (`0x1000`) reads the GOT slot,
    /// calls the PLT slot, calls the stub and calls the second `Sleep`.
    ///
    /// # Returns
    ///
    /// The program with the import symbols, the analysis and the overlay
    /// naming both functions.
    fn imported() -> (Program, Analysis, Overlay) {
        use crate::program::{Arch, Symbol};
        let mut p = Program::raw(Vec::new(), Arch::X86_64, 0, None, Vec::new());
        let import = |name: &str, addr: u64| Symbol {
            name: name.to_owned(),
            addr,
            kind: SymbolKind::Import,
        };
        p.symbols = vec![
            import("puts", 0x3000),
            import("puts", 0x3010),
            import("A.dll!Sleep", 0x2000),
            import("B.dll!Sleep", 0x2008),
        ];
        let mut caller = bare(0x1000, None);
        caller.shape_hash = 1;
        let mut stub = bare(0x1100, None);
        stub.shape_hash = 2;
        stub.thunk = Some(0x2000);
        let mut a = Analysis {
            functions: vec![caller, stub],
            ..Analysis::default()
        };
        let site = |va: u64, kind: RefKind, from: u64| RefSite {
            va,
            kind,
            from_entry: Some(from),
        };
        a.xrefs
            .insert(0x3000, vec![site(0x1010, RefKind::Data, 0x1000)]);
        a.xrefs
            .insert(0x3010, vec![site(0x1020, RefKind::Call, 0x1000)]);
        a.xrefs
            .insert(0x2000, vec![site(0x1100, RefKind::Jmp, 0x1100)]);
        a.xrefs
            .insert(0x1100, vec![site(0x1030, RefKind::Call, 0x1000)]);
        a.xrefs
            .insert(0x2008, vec![site(0x1040, RefKind::Call, 0x1000)]);
        a.finish_index(&p);
        let mut o = Overlay::default();
        o.names.insert(0x1000, "caller".to_owned());
        o.names.insert(0x1100, "stub".to_owned());
        (p, a, o)
    }

    /// Cross-reference rows carry each group's facts and spell the text the
    /// listing printed before it had rows, the page and the count alike.
    ///
    /// # Panics
    ///
    /// When a fact or the spelled text differs.
    #[test]
    fn xref_rows_spell_the_listing_the_text_printed() {
        let (p, a, o) = imported();
        let page = XrefView::Page {
            offset: 0,
            limit: 60,
        };
        let rows = xref_rows(&p, &a, &o, 0x2000, page);
        assert_eq!(
            (
                rows.targets.as_slice(),
                rows.sites,
                rows.groups,
                rows.capped
            ),
            ([0x2000].as_slice(), 1, 1, false)
        );
        assert_eq!(
            rows.rows,
            [XrefRow {
                entry: Some(0x1100),
                name: "stub".to_owned(),
                sites: vec![(0x1100, RefKind::Jmp)],
                folded: Vec::new(),
            }]
        );
        assert_eq!(
            rows.spell(),
            "# 1 xrefs to 0x2000 in 1 group, showing 1 of 1 from 0
# function: site kind, ...
stub: 0x1100 jmp
"
        );
        assert_eq!(xrefs_tsv(&p, &a, &o, 0x2000, 0, 60, false), rows.spell());
        let count = xref_rows(&p, &a, &o, 0x2000, XrefView::Count);
        assert!(count.rows.is_empty(), "{count:?}");
        assert_eq!(count.spell(), "# 1 xrefs to 0x2000 in 1 group\n");
        assert_eq!(xrefs_tsv(&p, &a, &o, 0x2000, 0, 60, true), count.spell());
    }

    /// Builds an import with many ways in.
    ///
    /// `puts` is at slots 0x3000 and 0x3010 and at its PLT stub 0x1300,
    /// which is also a stub through 0x3010; the stubs 0x1100 and 0x1200
    /// jump through 0x3000. `caller`
    /// (`0x1000`) reaches the stubs from one site, 0x1050, which calls
    /// 0x1100, reads 0x1200 and calls 0x1300.
    ///
    /// # Returns
    ///
    /// The program, its analysis and an empty overlay.
    fn stubbed() -> (Program, Analysis, Overlay) {
        use crate::program::{Arch, Symbol};
        let mut p = Program::raw(Vec::new(), Arch::X86_64, 0, None, Vec::new());
        p.symbols = [0x1300, 0x3000, 0x3010]
            .into_iter()
            .map(|addr| Symbol {
                name: "puts".to_owned(),
                addr,
                kind: SymbolKind::Import,
            })
            .collect();
        let stub = |entry: u64, slot: u64| {
            let mut f = bare(entry, None);
            f.thunk = Some(slot);
            f.shape_hash = entry;
            f
        };
        let mut caller = bare(0x1000, None);
        caller.shape_hash = 1;
        let mut a = Analysis {
            functions: vec![
                caller,
                stub(0x1100, 0x3000),
                stub(0x1200, 0x3000),
                stub(0x1300, 0x3010),
            ],
            ..Analysis::default()
        };
        for (target, kind) in [
            (0x1100, RefKind::Call),
            (0x1200, RefKind::Data),
            (0x1300, RefKind::Call),
        ] {
            a.xrefs.insert(
                target,
                vec![RefSite {
                    va: 0x1050,
                    kind,
                    from_entry: Some(0x1000),
                }],
            );
        }
        a.finish_index(&p);
        (p, a, Overlay::default())
    }

    /// An import's targets are the slot asked for, then every other slot
    /// and stub once, in address order, a stub that is also a slot once.
    ///
    /// # Panics
    ///
    /// When a target repeats or the order differs.
    #[test]
    fn an_import_s_targets_are_each_once_in_address_order() {
        let (p, a, o) = stubbed();
        let rows = xref_rows_of_import(&p, &a, &o, 0x3000, XrefView::Count).expect("an import");
        assert_eq!(rows.targets, [0x3000, 0x1100, 0x1200, 0x1300, 0x3010]);
    }

    /// A row folding more functions than its text names keeps every one,
    /// entry and name, while the text names the first eight.
    ///
    /// # Panics
    ///
    /// When a folded function is lost or the text names another count.
    #[test]
    fn a_row_keeps_every_folded_function() {
        let entries: Vec<u64> = (0..10).map(|i| 0x1000 + i * 0x10).collect();
        let mut a = Analysis {
            functions: entries.iter().map(|&e| bare(e, None)).collect(),
            ..Analysis::default()
        };
        let sites = entries
            .iter()
            .map(|&e| RefSite {
                va: e + 4,
                kind: RefKind::Call,
                from_entry: Some(e),
            })
            .collect();
        a.xrefs.insert(0x5000, sites);
        let p = Program::raw(
            Vec::new(),
            crate::program::Arch::X86_64,
            0,
            None,
            Vec::new(),
        );
        a.finish_index(&p);
        let page = XrefView::Page {
            offset: 0,
            limit: 60,
        };
        let rows = xref_rows(&p, &a, &Overlay::default(), 0x5000, page);
        let folded: Vec<u64> = rows.rows[0].folded.iter().map(|(e, _)| *e).collect();
        assert_eq!(folded, entries[1..]);
        assert_eq!(rows.rows[0].folded[8].1, "sub_1090");
        let text = rows.spell();
        assert!(
            text.contains(
                "(+9 functions running the same code): sub_1010, sub_1020, sub_1030, sub_1040, sub_1050, sub_1060, sub_1070, sub_1080, ...\n"
            ),
            "{text}"
        );
    }

    /// One site reaching an import through several stubs is listed once per
    /// thing it does, however the stubs interleave its kinds.
    ///
    /// # Panics
    ///
    /// When a site and kind repeat or one is lost.
    #[test]
    fn an_import_s_sites_are_each_once_per_kind() {
        let (p, a, o) = stubbed();
        let page = XrefView::Page {
            offset: 0,
            limit: 60,
        };
        let rows = xref_rows_of_import(&p, &a, &o, 0x3000, page).expect("an import");
        assert_eq!(rows.sites, 2);
        assert_eq!(
            rows.rows[0].sites,
            [(0x1050, RefKind::Call), (0x1050, RefKind::Data)]
        );
    }

    /// An import's rows gather its every slot and every stub jumping
    /// through one, each reference once, and leave out another library's
    /// symbol of the same name; an address no import has is no import.
    ///
    /// # Panics
    ///
    /// When a reference is missed, repeated or taken from the other
    /// library, or the page spells otherwise.
    #[test]
    fn an_import_s_rows_gather_its_slots_and_stubs() {
        let (p, a, o) = imported();
        let page = XrefView::Page {
            offset: 0,
            limit: 60,
        };
        let sites = |rows: &XrefRows| {
            let mut all: Vec<(u64, RefKind)> =
                rows.rows.iter().flat_map(|r| r.sites.clone()).collect();
            all.sort_by_key(|s| s.0);
            all
        };
        let puts = xref_rows_of_import(&p, &a, &o, 0x3010, page).expect("an import");
        assert_eq!(puts.targets, [0x3010, 0x3000]);
        assert_eq!(
            sites(&puts),
            [(0x1010, RefKind::Data), (0x1020, RefKind::Call)]
        );
        assert_eq!(puts.sites, 2);
        let sleep = xref_rows_of_import(&p, &a, &o, 0x2000, page).expect("an import");
        assert_eq!(sleep.targets, [0x2000, 0x1100]);
        assert_eq!(
            sites(&sleep),
            [(0x1030, RefKind::Call), (0x1100, RefKind::Jmp)]
        );
        let first = XrefView::Page {
            offset: 0,
            limit: 1,
        };
        assert_eq!(
            xref_rows_of_import(&p, &a, &o, 0x2000, first)
                .expect("an import")
                .spell(),
            "# 2 xrefs to 0x2000, 0x1100 in 2 groups, showing 1 of 2 from 0
# function: site kind, ...
caller: 0x1030 call
# 1 more groups; offset=1 for the next page
"
        );
        let other = xref_rows_of_import(&p, &a, &o, 0x2008, page).expect("an import");
        assert_eq!(sites(&other), [(0x1040, RefKind::Call)]);
        assert_eq!(xref_rows_of_import(&p, &a, &o, 0x1000, page), None);
    }

    /// Builds the bare function a filter test needs: an entry, a name when
    /// one was given, and nothing else discovered.
    pub(in crate::analysis::render) fn bare(entry: u64, name: Option<&str>) -> Function {
        Function {
            entry,
            start: entry,
            end: entry,
            instr_count: 0,
            blocks: Vec::new(),
            callees: Vec::new(),
            callers: Vec::new(),
            name: name.map(str::to_owned),
            name_inferred: false,
            name_source: NameSource::None,
            thunk: None,
            bound: None,
            funclet: None,
            signature: None,
            body_hash: 0,
            shape_hash: 0,
            returns_value: None,
            ret_width: None,
            ret_partial: None,
            ret_float: None,
            preserves_rax: false,
            hands_back_rdx: false,
            param_hints: BTreeMap::new(),
            ret_hint: None,
            stack_args: 0,
            stack_pop: 0,
        }
    }

    /// The filter test answers what the lowered spellings it replaced
    /// answered, for the overlay name, the symbol name, the `sub_`
    /// fallback and the `0x`-stripped entry hex.
    #[test]
    #[expect(
        clippy::missing_panics_doc,
        reason = "assertions are the point of a test"
    )]
    fn filter_matches_the_spelled_names() {
        let mut overlay = Overlay::default();
        overlay.names.insert(0x402000, "Overlaid".to_owned());
        for (entry, name, filter) in [
            (0x401000u64, None, ""),
            (0x401000, None, "sub_401"),
            (0x401000, None, "SUB_401"),
            (0x401000, None, "0x401"),
            (0x401000, None, "0X401"),
            (0x401000, None, "401"),
            (0x401000, None, "402"),
            (0x401000, Some("Borer_Tool"), "borer_"),
            (0x401000, Some("Borer_Tool"), "tool"),
            (0x401000, Some("Borer_Tool"), "401"),
            (0x401000, Some("Borer_Tool"), "sub_401"),
            (0x140001000, Some("Named"), "sub_1"),
            (0x140001000, None, "sub_1"),
            (0x402000, None, "overlaid"),
            (0x402000, None, "borer"),
            (0xabcdef, None, "0xab"),
            (0xabcdef, None, "0xAB"),
        ] {
            let f = bare(entry, name);
            let q = filter.to_lowercase();
            let spelled = overlay
                .names
                .get(&entry)
                .cloned()
                .or_else(|| f.name.clone())
                .unwrap_or_else(|| format!("sub_{entry:x}"));
            let spelled_test = spelled.to_lowercase().contains(&q)
                || format!("{entry:x}").contains(q.strip_prefix("0x").unwrap_or(&q));
            let hex_q = q.strip_prefix("0x").unwrap_or(&q);
            assert_eq!(
                function_matches(&f, &overlay, &q, hex_q),
                spelled_test,
                "entry {entry:x}, filter {filter:?}"
            );
        }
    }

    /// The case-folded contains answers what the lowered copy answered,
    /// ASCII and not.
    #[test]
    #[expect(
        clippy::missing_panics_doc,
        reason = "assertions are the point of a test"
    )]
    fn lower_contains_matches_to_lowercase() {
        for (hay, needle) in [
            ("Borer_Tool", "bor"),
            ("borer_tool", "tool"),
            ("ÜBER-flow", "über"),
            ("ÜBER-flow", "flow"),
            ("abc", "d"),
            ("", ""),
            ("abc", ""),
        ] {
            assert_eq!(
                lower_contains(hay, needle),
                hay.to_lowercase().contains(needle),
                "hay {hay:?}, needle {needle:?}"
            );
        }
    }

    /// Long filters match at a late offset after a repeated ASCII prefix.
    ///
    /// # Panics
    ///
    /// When a repeated prefix changes the filter result.
    #[test]
    fn long_filters_fold_repeated_prefixes() {
        let hay = "A".repeat(256) + "B";
        let prefix = "a".repeat(128);
        assert!(lower_contains(&hay, &format!("{prefix}b")));
        assert!(!lower_contains(&hay, &format!("{prefix}c")));
    }

    /// An arm64 function lists word by word, its call named.
    ///
    /// The call reads the name of the function it reaches, as an x86
    /// listing's does, and an address no discovered function covers draws
    /// the caveat that says so, as on x86.
    #[test]
    #[expect(
        clippy::missing_panics_doc,
        reason = "assertions are the point of a test"
    )]
    fn an_arm64_listing_names_its_call() {
        let bytes: Vec<u8> = [
            // ASM: bl 0x1010
            0x9400_0004u32,
            // ASM: ret
            0xd65f_03c0,
            // ASM: nop
            0xd503_201f,
            // ASM: nop
            0xd503_201f,
            // ASM: ret
            0xd65f_03c0,
        ]
        .iter()
        .flat_map(|w| w.to_le_bytes())
        .collect();
        let text = Section::mapped(".text", 0x1000, 0, 0x14, false, true);
        let p = Program::raw(
            bytes,
            crate::program::Arch::Arm64,
            0,
            Some(0x1000),
            vec![text],
        );
        let block = |start: u64, end: u64| BasicBlock {
            start,
            end,
            term: BlockTerm::Ret,
            successors: smallvec::SmallVec::new(),
        };
        let mut main = bare(0x1000, None);
        main.blocks = vec![block(0x1000, 0x1008)];
        let mut helper = bare(0x1010, Some("helper"));
        helper.blocks = vec![block(0x1010, 0x1014)];
        let mut a = Analysis {
            functions: vec![main, helper],
            ..Analysis::default()
        };
        a.finish_index(&p);
        let out = disasm_function_with(&p, &a, &Overlay::default(), 0x1000, 10, Bytes::Hidden)
            .expect("a function starts there");
        assert!(
            out.ends_with("\n0x1000  bl 0x1010  ; helper\n0x1004  ret\n"),
            "{out}"
        );
        assert_eq!(
            listing_caveat(&p, &a, 0x1008),
            "0x1008 is outside every discovered function"
        );
    }

    /// The stack-buffer hex spells what `format!("{:x}")` prints.
    #[test]
    #[expect(
        clippy::missing_panics_doc,
        reason = "assertions are the point of a test"
    )]
    fn hex_written_spells_what_format_does() {
        for v in [
            0u64,
            1,
            9,
            10,
            0x10,
            0xdead_beef,
            u64::from(u32::MAX),
            u64::MAX,
        ] {
            let mut buf = [0u8; 16];
            let n = hex_written(v, &mut buf);
            assert_eq!(&buf[..n], format!("{v:x}").as_bytes(), "value {v}");
        }
    }

    /// Builds the function table's fixture: three functions, an import
    /// thunk and an exception funclet.
    ///
    /// `sub_1000` calls the next two; the symbol `helper` is as large as
    /// `sub_1000` and a user renamed it `parse_header`; `big` is the
    /// largest.
    ///
    /// # Returns
    ///
    /// The analysis, its walk finished, and the overlay with the rename.
    fn listed() -> (Analysis, Overlay) {
        let block = |start: u64, end: u64| BasicBlock {
            start,
            end,
            term: BlockTerm::Ret,
            successors: smallvec::SmallVec::new(),
        };
        let mut caller = bare(0x1000, None);
        caller.blocks = vec![block(0x1000, 0x1010), block(0x1010, 0x1020)];
        caller.instr_count = 9;
        caller.callees = vec![0x1040, 0x1080];
        let mut helper = bare(0x1040, Some("helper"));
        helper.name_source = NameSource::Symbol;
        helper.blocks = vec![block(0x1040, 0x1060)];
        helper.instr_count = 7;
        helper.callers = vec![0x1000];
        let mut big = bare(0x1080, Some("big"));
        big.name_source = NameSource::Helper;
        big.blocks = vec![block(0x1080, 0x10c0)];
        big.instr_count = 20;
        big.callers = vec![0x1000];
        let mut thunk = bare(0x10c0, Some("KERNEL32.dll!ExitProcess"));
        thunk.name_source = NameSource::Symbol;
        thunk.blocks = vec![block(0x10c0, 0x10c6)];
        thunk.instr_count = 1;
        thunk.thunk = Some(0x2000);
        let mut funclet = bare(0x10d0, Some("sub_1000::__unwind_0"));
        funclet.funclet = Some(crate::analysis::Funclet {
            parent: 0x1000,
            role: crate::analysis::FuncletRole::Unwind(0),
        });
        let mut a = Analysis {
            functions: vec![caller, helper, big, thunk, funclet],
            ..Analysis::default()
        };
        let p = Program::raw(
            Vec::new(),
            crate::program::Arch::X86_64,
            0,
            None,
            Vec::new(),
        );
        a.finish_index(&p);
        let mut o = Overlay::default();
        o.names.insert(0x1040, "parse_header".to_owned());
        (a, o)
    }

    /// The end of a function with a gap agrees with its detail on a sorted page.
    ///
    /// # Panics
    ///
    /// When the page uses the sum of block sizes to infer the end.
    #[test]
    fn function_ends_match_detail_across_gaps() {
        let (mut a, o) = listed();
        let f = &mut a.functions[0];
        f.blocks[1].start = 0x1030;
        f.blocks[1].end = 0x1040;
        f.end = 0x1040;
        let page = function_rows(&a, &o, None, FunctionOrder::Size, 1, 1);
        let detail = function_detail(&a, &o, 0x1000, 0).expect("listed function");
        assert!(detail.contains("0x1000..0x1040 (32 bytes)"), "{detail}");
        let text = page.spell_with_ends(Some(&a));
        assert!(text.contains("\n0x1000 0x1040 32 2 "), "{text}");
        assert_eq!(
            text.replace("entry end", "entry").replace("0x1040 ", ""),
            page.spell()
        );
    }

    /// The rows are the functions the filter selected, in address order,
    /// with their total.
    ///
    /// A user's name reads `usr`, the size order puts the largest first
    /// with a tie by entry, and an offset past the end gives no rows and
    /// the whole total.
    ///
    /// # Panics
    ///
    /// When a row, the order or the total differs.
    #[test]
    fn function_rows_page_the_selected_functions_in_order() {
        let (a, o) = listed();
        let entries = |page: &FunctionRows| page.rows.iter().map(|r| r.entry).collect::<Vec<_>>();
        let by_entry = function_rows(&a, &o, None, FunctionOrder::Address, 0, 50);
        assert_eq!(entries(&by_entry), [0x1000, 0x1040, 0x1080]);
        assert_eq!(by_entry.total, 3);
        assert_eq!(
            by_entry.rows[0],
            FunctionRow {
                entry: 0x1000,
                size: 0x20,
                blocks: 2,
                instrs: 9,
                callers: 0,
                callees: 2,
                src: RowSource::Found(NameSource::None),
                name: "sub_1000".to_owned(),
            }
        );
        assert_eq!(
            (by_entry.rows[1].src, by_entry.rows[1].name.as_str()),
            (RowSource::User, "parse_header")
        );
        assert_eq!(by_entry.rows[2].src, RowSource::Found(NameSource::Helper));
        let by_size = function_rows(&a, &o, None, FunctionOrder::Size, 0, 50);
        assert_eq!(entries(&by_size), [0x1080, 0x1000, 0x1040]);
        let past = function_rows(&a, &o, None, FunctionOrder::Address, 10, 50);
        assert!(past.rows.is_empty(), "{past:?}");
        assert_eq!(past.total, 3);
    }

    /// A page of rows spells, byte for byte, the text the function table
    /// printed before it had rows.
    ///
    /// The text pinned holds the header with its order and what was left
    /// out, the warning of a walk out of budget, the column header and the
    /// rows, a user's name among them.
    ///
    /// # Panics
    ///
    /// When the text differs from the table's.
    #[test]
    fn spelled_rows_are_the_text_the_table_printed() {
        let (mut a, o) = listed();
        a.incomplete = true;
        assert_eq!(
            function_rows(&a, &o, None, FunctionOrder::Size, 1, 2).spell(),
            "# showing 2 of 3 functions, largest first; 1 import thunks left out, filter=thunk lists them; 1 exception funclets left out, filter=funclet lists them
# warning: analysis incomplete, a discovery budget ran out or an exception table was not read whole, so lists, callers and xrefs may be short
# entry size blocks instrs callers callees src name
0x1000 32 2 9 0 2 - sub_1000
0x1040 32 1 7 1 0 usr parse_header
"
        );
    }

    /// The rows carry what was left out and where each name came from as
    /// facts, and the header spells them.
    ///
    /// # Panics
    ///
    /// When a count or a source differs, or the header spells another.
    #[test]
    fn rows_type_what_was_left_out_and_each_source() {
        let (a, o) = listed();
        let all = function_rows(&a, &o, None, FunctionOrder::Address, 0, 50);
        assert_eq!(
            all.left_out,
            LeftOut {
                thunks: 1,
                funclets: 1
            }
        );
        let codes: Vec<&str> = all.rows.iter().map(|r| r.src.code()).collect();
        assert_eq!(codes, ["-", "usr", "hlp"]);
        let thunks = function_rows(&a, &o, Some("thunk"), FunctionOrder::Address, 0, 50);
        assert_eq!(thunks.left_out, LeftOut::default());
        assert_eq!(thunks.rows[0].src, RowSource::Found(NameSource::Symbol));
        assert_eq!(
            LeftOut {
                thunks: 0,
                funclets: 2
            }
            .to_string(),
            "; 2 exception funclets left out, filter=funclet lists them"
        );
    }

    /// `thunk` lists the import thunks alone, under their own noun and with
    /// nothing left out; a header in address order names no order, and
    /// neither does the count.
    ///
    /// # Panics
    ///
    /// When the text or the count differs from the table's.
    #[test]
    fn the_thunk_filter_lists_the_import_thunks_alone() {
        let (a, o) = listed();
        let thunks = function_rows(&a, &o, Some("thunk"), FunctionOrder::Address, 0, 50);
        assert_eq!(
            thunks.spell(),
            "# showing 1 of 1 import thunks
# entry size blocks instrs callers callees src name
0x10c0 6 1 1 0 0 sym KERNEL32.dll!ExitProcess
"
        );
        assert_eq!(thunks.counted(), "# 1 import thunks\n");
    }

    /// `funclet` lists the exception funclets alone, under their own noun
    /// and with nothing left out, in the text and in the count.
    ///
    /// # Panics
    ///
    /// When the text or the count differs from the table's.
    #[test]
    fn the_funclet_filter_lists_the_exception_funclets_alone() {
        let (a, o) = listed();
        let funclets = function_rows(&a, &o, Some("funclet"), FunctionOrder::Address, 0, 50);
        assert_eq!(
            funclets.spell(),
            "# showing 1 of 1 exception funclets
# entry size blocks instrs callers callees src name
0x10d0 0 0 0 0 0 - sub_1000::__unwind_0
"
        );
        assert_eq!(funclets.counted(), "# 1 exception funclets\n");
    }

    /// Ties spanning several selection windows must keep their original order.
    ///
    /// # Panics
    ///
    /// If trimming a large tie repeats, drops or shuffles a row.
    #[test]
    fn tied_function_pages_keep_each_ordinal_once() {
        let a = Analysis {
            functions: (0..65)
                .map(|ordinal| {
                    let mut f = bare(0x1000, None);
                    f.instr_count = ordinal;
                    f
                })
                .collect(),
            ..Analysis::default()
        };
        let o = Overlay::default();
        for limit in [1, 5, 16, 33] {
            let mut seen = Vec::new();
            for offset in (0..65).step_by(limit) {
                let page = function_rows(&a, &o, None, FunctionOrder::Size, offset, limit);
                assert_eq!(page.total, 65);
                assert_eq!(page.rows.len(), limit.min(65 - offset));
                seen.extend(page.rows.iter().map(|row| row.instrs));
            }
            assert!(seen.into_iter().eq(0..65));
        }
    }

    /// Late candidates can replace the whole prefix repeatedly, including ties at its edge.
    ///
    /// # Panics
    ///
    /// If a cutoff drops a better candidate or admits an extra row.
    #[test]
    fn late_larger_functions_replace_earlier_pages() {
        let mut a = Analysis::default();
        let o = Overlay::default();
        let mut expected = Vec::new();
        for i in 0..257_u64 {
            let start = 0x1000 + i * 0x100;
            let size = i / 4 + (i % 7) * 2 + 1;
            let mut f = bare(start, None);
            f.end = start + size;
            f.blocks.push(BasicBlock {
                start,
                end: f.end,
                term: BlockTerm::Ret,
                successors: smallvec::SmallVec::new(),
            });
            a.functions.push(f);
            expected.push((std::cmp::Reverse(size), start));
        }
        expected.sort_unstable();
        for (offset, limit) in [(0, 1), (0, 7), (15, 11), (125, 3), (254, 7)] {
            let page = function_rows(&a, &o, None, FunctionOrder::Size, offset, limit);
            assert_eq!(page.total, expected.len());
            let keys = page
                .rows
                .iter()
                .map(|r| (std::cmp::Reverse(r.size), r.entry));
            assert!(keys.eq(expected.iter().copied().skip(offset).take(limit)));
        }
    }

    /// A page must agree with selecting and sorting the entire table,
    /// including ties, omitted entries, and requests past the last match.
    ///
    /// # Panics
    ///
    /// When a visible row or any header count differs.
    #[test]
    fn bounded_function_pages_match_the_full_selection() {
        let (a, o) = listed();
        for filter in [
            None,
            Some("s"),
            Some("thunk"),
            Some("funclet"),
            Some("absent"),
        ] {
            for order in [FunctionOrder::Address, FunctionOrder::Size] {
                let mut selected = select_functions(&a, &o, filter);
                if order == FunctionOrder::Size {
                    selected
                        .functions
                        .sort_by_key(|f| (std::cmp::Reverse(f.size()), f.entry));
                }
                for (offset, limit) in [(0, 0), (0, 1), (1, 1), (2, usize::MAX), (usize::MAX, 1)] {
                    let page = function_rows(&a, &o, filter, order, offset, limit);
                    assert_eq!(page.total, selected.functions.len());
                    assert_eq!(page.noun, selected.noun);
                    assert_eq!(page.left_out, selected.left_out);
                    let expected = selected
                        .functions
                        .iter()
                        .skip(offset)
                        .take(limit)
                        .map(|f| FunctionRow::of(&a, &o, f));
                    assert!(page.rows.into_iter().eq(expected));
                }
            }
        }
    }

    /// The count is the table's header without its page.
    ///
    /// It holds the total the filter selected, not the rows shown, with the
    /// order and the import thunks and exception funclets left out.
    ///
    /// # Panics
    ///
    /// When the count differs from the header's.
    #[test]
    fn the_count_is_the_header_without_its_page() {
        let (a, o) = listed();
        assert_eq!(
            function_rows(&a, &o, Some("s"), FunctionOrder::Size, 0, 1).counted(),
            "# 2 functions, largest first; 1 import thunks left out, filter=thunk lists them; 1 exception funclets left out, filter=funclet lists them
"
        );
    }

    /// The `count_only` answer carries [`INCOMPLETE_NOTE`] when the function
    /// walk ran out of instruction budget.
    ///
    /// # Panics
    ///
    /// When the incomplete count drops the warning line.
    #[test]
    fn an_incomplete_count_carries_the_budget_warning() {
        let (mut a, o) = listed();
        a.incomplete = true;
        assert_eq!(
            function_rows(&a, &o, None, FunctionOrder::Address, 0, 50).counted(),
            format!(
                "# 3 functions; 1 import thunks left out, filter=thunk lists them; 1 exception funclets left out, filter=funclet lists them\n{INCOMPLETE_NOTE}\n"
            )
        );
    }
}
