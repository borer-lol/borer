//! The symbol table as rows: imports under their modules, exports and
//! forwards, with whether anything references an import's slot.

use super::*;
use crate::analysis::decorated::DEMANGLED_MIN;
use crate::analysis::{Analyzed, striped_with};
use crate::program::Symbol;
use crate::search::demangled_or_raw;

/// Longest forwarding text a forwarded export's row reads.
const FORWARD_MAX: usize = 256;

/// Symbols a worker matches at a time, one bit of a word each.
const BLOCK: usize = 64;

/// Most blocks matched before their symbols are listed.
///
/// That is some 65 ms of demangling between two starts of the workers, and
/// 8 KiB of answers however large the table.
const WINDOW: usize = 1024;

/// One row of the symbol table: the facts its line spells.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SymbolRow {
    /// What the symbol is.
    pub kind: SymbolKind,
    /// Its address, an import's slot; `None` for an import the file gives
    /// no slot.
    pub addr: Option<u64>,
    /// The name without its module, demangled ([`demangled_or_raw`]).
    pub name: String,
    /// The module a PE import's `module!name` names; `None` for a symbol
    /// without one.
    pub module: Option<String>,
    /// Whether anything references the slot of an import.
    pub slot: SlotUse,
    /// The export a forwarded export forwards to (`NTDLL.RtlFoo`), read at
    /// its address; `None` for every other symbol, or one whose text is
    /// empty.
    pub forward: Option<String>,
}

/// Whether anything references an import's slot.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SlotUse {
    /// Not an import with a slot, so there is nothing to reference.
    NoSlot,
    /// Something references the slot, directly or through a thunk something
    /// calls.
    Referenced,
    /// Nothing does: a redirected or leftover slot, the shape a patched
    /// binary leaves behind.
    Unreferenced,
    /// Not known: no analysis is held to find what references the slot.
    Unchecked,
}

/// One page of the symbol table, with what its header counts.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SymbolRows {
    /// The one kind asked for, which the rows leave unsaid; `None` for
    /// every kind.
    pub kind: Option<SymbolKind>,
    /// Matches skipped before the page.
    pub offset: usize,
    /// Symbols the kind and filter matched, on every page.
    pub total: usize,
    /// The page's rows, in symbol-table order.
    pub rows: Vec<SymbolRow>,
    /// Why no slot was checked for references, `None` where the analysis
    /// was held ([`Analyzed::missing`]).
    pub unchecked: Option<String>,
}

impl SymbolRows {
    /// Returns the page as the `symbols` tool and the CLI print it.
    ///
    /// A PE import is `module!name`, and a page of three hundred imports
    /// from a dozen modules spelled the module on every row: a `# module: X`
    /// line opens each run of imports from one module and the rows carry
    /// the bare name; a `# module: -` line closes the run when rows without
    /// a module follow, so an export is not read as one more import of the
    /// module above it. The `kind` column is left out when one kind was
    /// asked for, since every row would say it.
    ///
    /// # Returns
    ///
    /// A `# showing N of M symbols` line (and the next page's offset when
    /// more follow) and a column header, then one `kind addr name` row per
    /// symbol (`addr name` under one kind), each run of one module's
    /// imports under its `# module:` line; an unreferenced import's row
    /// ends `  unreferenced`, a forward's ` -> MODULE.name`. A page with an
    /// import no analysis checked says why in one line under the first.
    #[must_use]
    pub fn spell(&self) -> String {
        let (shown, total) = (self.rows.len(), self.total);
        let mut out = format!("# showing {shown} of {total} symbols");
        let next = self.offset.saturating_add(shown);
        if next < total {
            let _ = write!(out, "; offset={next} for the next page");
        }
        out.push('\n');
        if let Some(why) = &self.unchecked
            && self.rows.iter().any(|r| r.slot == SlotUse::Unchecked)
        {
            let _ = writeln!(out, "# no import is marked unreferenced: {why}");
        }
        out.push_str(if self.kind.is_some() {
            "# addr name\n"
        } else {
            "# kind addr name\n"
        });
        let mut module: Option<&str> = None;
        for r in &self.rows {
            let owner = r.module.as_deref();
            if owner != module {
                let _ = writeln!(out, "# module: {}", owner.unwrap_or("-"));
            }
            module = owner;
            if self.kind.is_none() {
                let _ = write!(out, "{} ", r.kind.name());
            }
            let _ = write!(out, "{:#x} {}", r.addr.unwrap_or_default(), r.name);
            if let Some(to) = &r.forward {
                let _ = write!(out, " -> {to}");
            }
            match r.slot {
                SlotUse::Unreferenced => out.push_str("  unreferenced"),
                SlotUse::NoSlot | SlotUse::Referenced | SlotUse::Unchecked => {}
            }
            out.push('\n');
        }
        out
    }

    /// Returns the `count_only` answer: `# M symbols`.
    #[must_use]
    pub fn counted(&self) -> String {
        format!("# {} symbols\n", self.total)
    }
}

/// Whether a symbol is listed, as far as its name says without demangling.
enum Scanned<'s> {
    /// Another kind, or a name no spelling of which holds the filter's text.
    Missed,
    /// Listed.
    Listed,
    /// Listed when this name, demangled, holds this text.
    Decorated(&'s str, &'s str),
}

/// Tells whether a symbol is listed under a kind and a filter.
///
/// # Arguments
///
/// * `s` - The symbol.
/// * `kind` - One kind of symbol, or every kind.
/// * `filter` - The lowercased text its name must hold ([`symbol_rows`]).
fn scanned<'s>(s: &'s Symbol, kind: Option<SymbolKind>, filter: Option<&'s str>) -> Scanned<'s> {
    if kind.is_some_and(|k| s.kind != k) {
        return Scanned::Missed;
    }
    let Some(q) = filter.filter(|q| !lower_contains(&s.name, q)) else {
        return Scanned::Listed;
    };
    let bare = bare_name(&s.name);
    if !bare.starts_with(['?', '_']) && !bare.contains('!') {
        return Scanned::Missed;
    }
    Scanned::Decorated(bare, q)
}

/// Returns which symbols of a block are listed, the first at the lowest
/// bit; none once the request is cancelled.
///
/// # Arguments
///
/// * `block` - The symbols.
/// * `kind` - One kind of symbol, or every kind.
/// * `filter` - The lowercased text a name must hold.
fn listed_in(block: &[Symbol; BLOCK], kind: Option<SymbolKind>, filter: Option<&str>) -> u64 {
    let mut listed = 0;
    for (at, s) in block.iter().enumerate() {
        if crate::cancel::Cancel::raised() {
            return 0;
        }
        let holds = match scanned(s, kind, filter) {
            Scanned::Missed => false,
            Scanned::Listed => true,
            Scanned::Decorated(bare, q) => lower_contains(&demangled_or_raw(bare), q),
        };
        listed |= u64::from(holds) << at;
    }
    listed
}

/// Walks the symbol table for one page of what a kind and a filter list.
///
/// The names are matched on the calling thread until [`DEMANGLED_MIN`] were
/// demangled, the rest in blocks across the cores, so a table of plain names
/// starts no thread. Of a name matched there one bit is kept: a file of a few
/// hundred kilobytes can spell eight thousand names of a megabyte each.
///
/// # Arguments
///
/// * `symbols` - The table.
/// * `kind` - One kind of symbol, or every kind.
/// * `filter` - The lowercased text a name must hold.
/// * `(offset, limit)` - Matches to skip first, and most symbols returned.
/// * `render` - Builds a visible row, reusing any name demangled by the filter.
///
/// # Returns
///
/// How many symbols matched and the rows inside the requested page.
fn page_of(
    symbols: &[Symbol],
    kind: Option<SymbolKind>,
    filter: Option<&str>,
    (offset, limit): (usize, usize),
    mut render: impl FnMut(&Symbol, Option<String>) -> SymbolRow,
) -> (usize, Vec<SymbolRow>) {
    if kind.is_none() && filter.is_none_or(str::is_empty) {
        if crate::cancel::Cancel::raised() {
            return (0, Vec::new());
        }
        let rows = symbols.get(offset..).unwrap_or_default();
        let mut page = Vec::with_capacity(rows.len().min(limit));
        for s in rows.iter().take(limit) {
            if crate::cancel::Cancel::raised() {
                return (offset + page.len(), page);
            }
            page.push(render(s, None));
        }
        return (symbols.len(), page);
    }
    let (mut total, mut page) = (0, Vec::new());
    let mut list = |s: &Symbol, name: Option<String>| {
        if total >= offset && page.len() < limit {
            page.push(render(s, name));
        }
        total += 1;
    };
    let (mut rest, mut demangled) = (symbols, 0);
    'scan: while let Some((s, after)) = rest.split_first() {
        if crate::cancel::Cancel::raised() {
            break;
        }
        let blocks = if demangled < DEMANGLED_MIN {
            &[][..]
        } else {
            rest.as_chunks::<BLOCK>().0
        };
        if blocks.is_empty() {
            match scanned(s, kind, filter) {
                Scanned::Missed => {}
                Scanned::Listed => list(s, None),
                Scanned::Decorated(bare, q) => {
                    demangled += 1;
                    let name = demangled_or_raw(bare);
                    if lower_contains(&name, q) {
                        list(s, Some(name));
                    }
                }
            }
            rest = after;
        } else {
            let window = blocks.get(..WINDOW).unwrap_or(blocks);
            let answers = striped_with(
                window,
                DEMANGLED_MIN / BLOCK,
                || (),
                |(), block| listed_in(block, kind, filter),
            );
            if crate::cancel::Cancel::raised() {
                break;
            }
            for (block, listed) in window.iter().zip(answers) {
                for (at, s) in block.iter().enumerate() {
                    if (listed >> at) & 1 == 1 {
                        if crate::cancel::Cancel::raised() {
                            break 'scan;
                        }
                        list(s, None);
                    }
                }
            }
            rest = rest.get(window.len() * BLOCK..).unwrap_or_default();
        }
    }
    (total, page)
}

/// Indexes slots referenced through a thunk only when direct references
/// cannot answer the question for a visible import.
///
/// # Arguments
///
/// * `a` - The analysis owning both the thunks and their references.
///
/// # Returns
///
/// Referenced slots in address order, shared by subsequent pages.
fn called_slots(a: &Analysis) -> Arc<Vec<u64>> {
    a.derived.get_or_build("called_slots", (), || {
        let mut slots: Vec<_> = a
            .functions
            .iter()
            .take_while(|_| !crate::cancel::Cancel::raised())
            .filter_map(|f| {
                let slot = f.thunk?;
                (!a.xrefs_to(f.entry).is_empty()).then_some(slot)
            })
            .collect();
        crate::analysis::dedup_sorted(&mut slots);
        slots
    })
}

/// Returns one page of the symbol table as rows.
///
/// An import nothing references is a redirected or leftover slot, the
/// shape a patched binary leaves behind, so its row says so. A forwarded
/// export's address holds the name of the export it forwards to, not
/// code, so its row carries that name.
///
/// A raised [`crate::cancel::Cancel`] in force stops the scan at the next
/// symbol: the page and the total then count only the symbols before it,
/// for a caller that drops the answer.
///
/// # Arguments
///
/// * `p` - The loaded image, for its symbol table.
/// * `a` - What is known of the code: the analysis held says which
///   import slots are referenced, directly or through a thunk something
///   calls; without one every slot is [`SlotUse::Unchecked`].
/// * `kind` - One kind of symbol, or every kind.
/// * `filter` - Case-insensitive substring of the full name, module
///   included, or of the demangled name a row shows.
/// * `offset` - Matches to skip first (paging).
/// * `limit` - Maximum rows.
///
/// # Returns
///
/// The page's rows with the total the kind and filter matched.
#[must_use]
pub fn symbol_rows(
    p: &Program,
    a: &Analyzed<'_>,
    kind: Option<SymbolKind>,
    filter: Option<&str>,
    offset: usize,
    limit: usize,
) -> SymbolRows {
    let q = filter.map(str::to_lowercase);
    let held = a.held();
    let mut indirect = None;
    let (total, rows) = page_of(
        &p.symbols,
        kind,
        q.as_deref(),
        (offset, limit),
        |s, name| {
            let bare = bare_name(&s.name);
            let module = symbol_module(&s.name);
            let slot = match held {
                _ if s.kind != SymbolKind::Import || s.addr == 0 => SlotUse::NoSlot,
                None => SlotUse::Unchecked,
                Some(a)
                    if !a.xrefs_to(s.addr).is_empty()
                        || indirect
                            .get_or_insert_with(|| called_slots(a))
                            .binary_search(&s.addr)
                            .is_ok() =>
                {
                    SlotUse::Referenced
                }
                Some(_) => SlotUse::Unreferenced,
            };
            let forward = (s.kind == SymbolKind::Forwarder)
                .then(|| p.read_va_upto(s.addr, FORWARD_MAX))
                .flatten()
                .map(|b| b.split(|&c| c == 0).next().unwrap_or_default())
                .filter(|b| !b.is_empty())
                .map(|b| crate::text::one_line(&String::from_utf8_lossy(b)));
            SymbolRow {
                kind: s.kind,
                addr: symbol_addr(s),
                name: name.unwrap_or_else(|| demangled_or_raw(bare)),
                module: module.map(str::to_owned),
                slot,
                forward,
            }
        },
    );
    SymbolRows {
        kind,
        offset,
        total,
        rows,
        unchecked: a.missing().map(str::to_owned),
    }
}

/// Returns the module a symbol's name says it comes from: the `dll` of a
/// `dll!name` import.
///
/// # Arguments
///
/// * `name` - The symbol's whole name.
///
/// # Returns
///
/// The module, `None` for a name without one ([`bare_name`]).
#[must_use]
pub fn symbol_module(name: &str) -> Option<&str> {
    name.strip_suffix(bare_name(name))
        .and_then(|m| m.strip_suffix('!'))
}

/// Returns where a symbol is: `None` for an import the file gives no slot.
///
/// # Arguments
///
/// * `s` - The symbol.
#[must_use]
pub fn symbol_addr(s: &Symbol) -> Option<u64> {
    (s.kind != SymbolKind::Import || s.addr != 0).then_some(s.addr)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::analysis::NOT_YET;
    use crate::analysis::render::listing::tests::bare;
    use crate::analysis::resolve_name;

    /// A large table is filtered as a walk that demangles one symbol after
    /// another filters it.
    ///
    /// A symbol resolves by its whole name, its bare one and the demangled
    /// one, in any case, and by no part of them.
    ///
    /// # Panics
    ///
    /// When a page misses a symbol, takes another's name or miscounts, or a
    /// name resolves to another address.
    #[test]
    fn a_filter_over_a_large_table_lists_what_a_plain_walk_does() {
        const COUNT: usize = 16_484;
        let kinds = [SymbolKind::Data, SymbolKind::Export, SymbolKind::Import];
        let mut p = Program::raw_x64(&[0xc3]); // ASM: ret
        p.symbols = (0..COUNT)
            .map(|k| Symbol {
                name: match k % 4 {
                    0 => format!("_ZN3app7c{k:06}3getEi"),
                    1 => format!("Get_{k}"),
                    2 => format!("lib.dll!_ZN2in7d{k:06}3setEv"),
                    _ => format!("plain::{k}"),
                },
                addr: 0x1000 + from_usize(k),
                kind: kinds[k % 3],
            })
            .collect();
        let a = Analysis::default();
        for filter in ["get", "::GET(", "in::d01", "lib.dll", "nowhere"] {
            for kind in [None, Some(SymbolKind::Import)] {
                let lowered = filter.to_lowercase();
                let want: Vec<(Option<u64>, String)> = p
                    .symbols
                    .iter()
                    .filter(|s| kind.is_none_or(|k| s.kind == k))
                    .map(|s| (s, demangled_or_raw(bare_name(&s.name))))
                    .filter(|(s, shown)| {
                        s.name.to_lowercase().contains(&lowered)
                            || shown.to_lowercase().contains(&lowered)
                    })
                    .map(|(s, shown)| (symbol_addr(s), shown))
                    .collect();
                let page = symbol_rows(&p, &Analyzed::Held(&a), kind, Some(filter), 2_500, 40);
                let got: Vec<(Option<u64>, String)> =
                    page.rows.into_iter().map(|r| (r.addr, r.name)).collect();
                let shown: Vec<_> = want.iter().skip(2_500).take(40).cloned().collect();
                assert_eq!((page.total, got), (want.len(), shown), "{filter} {kind:?}");
            }
        }
        let named = |text: &str| resolve_name(&p, &a, &Overlay::default(), text);
        for s in &p.symbols[8_192..8_196] {
            let shown = demangled_or_raw(&s.name);
            for text in [s.name.as_str(), bare_name(&s.name), shown.as_str()] {
                assert_eq!(named(text), Ok(Some(s.addr)), "{text}");
                assert_eq!(named(&text.to_uppercase()), Ok(Some(s.addr)), "{text}");
                assert_eq!(named(&text[1..]), Ok(None), "{text}");
            }
        }
    }

    /// A page across the place where one window of blocks ends and the next
    /// starts lists the symbols on both sides, behind every match before it.
    ///
    /// Symbol 65,536 is inside the first window, which starts behind the
    /// names matched on the calling thread.
    ///
    /// # Panics
    ///
    /// When a page misses, repeats or moves a symbol, or the total does.
    #[test]
    fn a_page_across_two_windows_misses_no_symbol() {
        const COUNT: usize = 140_000;
        let second = DEMANGLED_MIN + WINDOW * BLOCK;
        let third = second + WINDOW * BLOCK;
        assert!(third < COUNT);
        let gets = |k: &usize| !k.is_multiple_of(3);
        let mut p = Program::raw_x64(&[0xc3]); // ASM: ret
        p.symbols = (0..COUNT)
            .map(|k| Symbol {
                name: format!("_ZN3app7c{k:06}3{}Ei", if gets(&k) { "get" } else { "set" }),
                addr: 0x1000 + from_usize(k),
                kind: SymbolKind::Data,
            })
            .collect();
        let a = Analysis::default();
        for edge in [WINDOW * BLOCK, second, third] {
            let before = (0..edge).filter(gets).count();
            let page = symbol_rows(
                &p,
                &Analyzed::Held(&a),
                None,
                Some("::get("),
                before - 20,
                40,
            );
            let got: Vec<(Option<u64>, String)> =
                page.rows.into_iter().map(|r| (r.addr, r.name)).collect();
            let want: Vec<(Option<u64>, String)> = (edge - 30..edge + 30)
                .filter(gets)
                .map(|k| {
                    (
                        Some(0x1000 + from_usize(k)),
                        format!("app::c{k:06}::get(int)"),
                    )
                })
                .collect();
            assert_eq!((page.total, got), (93_333, want), "{edge}");
        }
    }

    /// The symbol table closes a module's run of imports before the rows that
    /// have no module.
    ///
    /// It also names what a forwarded export forwards to, and filters on the demangled
    /// name a row shows as well as the raw one.
    #[test]
    #[expect(
        clippy::missing_panics_doc,
        reason = "assertions are the point of a test"
    )]
    fn symbols_close_modules_name_forwards_and_filter_demangled() {
        use crate::program::{Arch, Section, Symbol};
        let mut bytes = vec![0u8; 0x100];
        bytes[0x40..0x4d].copy_from_slice(b"NTDLL.RtlFoo\0");
        let mut p = Program::raw(
            bytes,
            Arch::X86_64,
            0x1000,
            None,
            vec![Section::mapped(".rdata", 0x1000, 0, 0x100, false, false)],
        );
        let symbol = |name: &str, addr: u64, kind: SymbolKind| Symbol {
            name: name.to_owned(),
            addr,
            kind,
        };
        p.symbols = vec![
            symbol("KERNEL32.dll!GetTickCount", 0, SymbolKind::Import),
            symbol("AcquireLock", 0x1040, SymbolKind::Forwarder),
            symbol("_ZN3foo3barEv", 0x1080, SymbolKind::Export),
        ];
        let a = Analysis::default();
        let all = symbol_rows(&p, &Analyzed::Held(&a), None, None, 0, 50).spell();
        assert!(
            all.contains(
                "# module: KERNEL32.dll\nimport 0x0 GetTickCount\n# module: -\nforward 0x1040 AcquireLock -> NTDLL.RtlFoo\n"
            ),
            "{all}"
        );
        let rows = symbol_rows(&p, &Analyzed::Held(&a), None, Some("foo::bar"), 0, 50);
        let (shown, total, found) = (rows.rows.len(), rows.total, rows.spell());
        assert_eq!((shown, total), (1, 1), "{found}");
        assert!(found.contains("export 0x1080 foo::bar()"), "{found}");
        let forwards = symbol_rows(
            &p,
            &Analyzed::Held(&a),
            Some(SymbolKind::Forwarder),
            None,
            0,
            50,
        )
        .total;
        assert_eq!(forwards, 1);
        let summary = p.summary();
        assert!(summary.contains("exports: 2 (1 forwarded)"), "{summary}");
    }

    /// A raised cancel in force stops the scan: the page and the total
    /// count nothing, while the same page outside it counts the symbol.
    ///
    /// # Panics
    ///
    /// When the cancelled page counts a symbol.
    #[test]
    fn a_raised_cancel_stops_the_symbol_scan() {
        use crate::program::{Arch, Symbol};
        let mut p = Program::raw(Vec::new(), Arch::X86_64, 0, None, Vec::new());
        p.symbols = vec![Symbol {
            name: "start".to_owned(),
            addr: 0x1000,
            kind: SymbolKind::Export,
        }];
        let a = Analysis::default();
        assert_eq!(
            symbol_rows(&p, &Analyzed::Held(&a), None, None, 0, 50).total,
            1
        );
        let cancel = crate::cancel::Cancel::new();
        cancel.raise();
        let stopped = cancel.within(|| symbol_rows(&p, &Analyzed::Held(&a), None, None, 0, 50));
        assert_eq!((stopped.total, stopped.rows.len()), (0, 0));
    }

    /// An import the file gives no slot has no address and no slot to
    /// reference, and its line still reads `0x0`; an export has its address
    /// and no slot either, and a local placed at 0 keeps that address.
    ///
    /// # Panics
    ///
    /// When the address, the slot or the line differs.
    #[test]
    fn a_symbol_without_a_slot_has_no_address() {
        use crate::program::{Arch, Symbol};
        let mut p = Program::raw(Vec::new(), Arch::X86_64, 0, None, Vec::new());
        p.symbols = vec![
            Symbol {
                name: "KERNEL32.dll!Sleep".to_owned(),
                addr: 0,
                kind: SymbolKind::Import,
            },
            Symbol {
                name: "start".to_owned(),
                addr: 0x1000,
                kind: SymbolKind::Export,
            },
            Symbol {
                name: "image".to_owned(),
                addr: 0,
                kind: SymbolKind::Local,
            },
        ];
        let rows = symbol_rows(&p, &Analyzed::Held(&Analysis::default()), None, None, 0, 50);
        let facts: Vec<(Option<u64>, SlotUse)> =
            rows.rows.iter().map(|r| (r.addr, r.slot)).collect();
        assert_eq!(
            facts,
            [
                (None, SlotUse::NoSlot),
                (Some(0x1000), SlotUse::NoSlot),
                (Some(0), SlotUse::NoSlot)
            ]
        );
        assert!(rows.spell().contains("import 0x0 Sleep\n"), "{rows:?}");
    }

    /// Builds the symbol table's fixture: three imports of one module, a
    /// forward and a mangled export, over an `.rdata` holding the forward's
    /// text.
    fn tabled() -> Program {
        use crate::program::{Arch, Section, Symbol};
        let mut bytes = vec![0u8; 0x100];
        bytes[0x40..0x4d].copy_from_slice(b"NTDLL.RtlFoo\0");
        let rdata = Section::mapped(".rdata", 0x1000, 0, 0x100, false, false);
        let mut p = Program::raw(bytes, Arch::X86_64, 0x1000, None, vec![rdata]);
        p.symbols = [
            ("KERNEL32.dll!GetTickCount", 0x2000, SymbolKind::Import),
            ("KERNEL32.dll!Sleep", 0x2008, SymbolKind::Import),
            ("KERNEL32.dll!ExitProcess", 0x2010, SymbolKind::Import),
            ("AcquireLock", 0x1040, SymbolKind::Forwarder),
            ("_ZN3foo3barEv", 0x1080, SymbolKind::Export),
        ]
        .into_iter()
        .map(|(name, addr, kind)| Symbol {
            name: name.to_owned(),
            addr,
            kind,
        })
        .collect();
        p
    }

    /// Cancellation while rendering a direct page stops at the next visible row.
    ///
    /// # Panics
    ///
    /// If the direct slice ignores a cancellation or counts the whole table.
    #[test]
    fn a_direct_symbol_page_polls_while_rendering() {
        let p = tabled();
        let cancel = crate::cancel::Cancel::new();
        let (total, rows) = cancel.within(|| {
            page_of(&p.symbols, None, None, (1, 3), |s, name| {
                cancel.raise();
                SymbolRow {
                    kind: s.kind,
                    addr: symbol_addr(s),
                    name: name.unwrap_or_else(|| s.name.clone()),
                    module: None,
                    slot: SlotUse::NoSlot,
                    forward: None,
                }
            })
        });
        assert_eq!(total, 2);
        assert_eq!(rows.len(), 1);
    }

    /// Once the filter switches to blocks, a cancel still stops at the next match.
    ///
    /// # Panics
    ///
    /// If any more matches are counted or rendered after cancellation.
    #[test]
    fn a_filtered_symbol_page_stops_inside_a_matched_block() {
        let p = tabled();
        let symbols = vec![p.symbols[4].clone(); DEMANGLED_MIN + BLOCK];
        let sample = symbol_rows(&p, &Analyzed::NotYet(NOT_YET), None, None, 4, 1);
        let cancel = crate::cancel::Cancel::new();
        let (total, rows) = cancel.within(|| {
            page_of(
                &symbols,
                None,
                Some("foo::bar"),
                (DEMANGLED_MIN, 3),
                |_, _| {
                    cancel.raise();
                    sample.rows[0].clone()
                },
            )
        });
        assert_eq!((total, rows.len()), (DEMANGLED_MIN + 1, 1));
    }

    /// Duplicate names have distinct slots, while repeated references share one index entry.
    ///
    /// # Panics
    ///
    /// If pages repeat or skip an import, or the index is duplicated or rebuilt.
    #[test]
    fn repeated_imports_share_one_index_across_pages() {
        let mut p = tabled();
        p.symbols[2].name = "KERNEL32.dll!Sleep".to_owned();
        let mut a = Analysis::default();
        for (entry, slot) in [(0x1100, 0x2008), (0x1110, 0x2000), (0x1120, 0x2008)] {
            let mut thunk = bare(entry, None);
            thunk.thunk = Some(slot);
            a.functions.push(thunk);
            a.xrefs.insert(
                entry,
                vec![RefSite {
                    va: entry + 0x100,
                    kind: RefKind::Call,
                    from_entry: None,
                }],
            );
        }
        let page = |offset, limit| {
            symbol_rows(&p, &Analyzed::Held(&a), None, Some("sleep"), offset, limit)
        };
        assert_eq!(page(0, 0).total, 2);
        assert_eq!(a.derived.held("called_slots"), 0);
        let first = page(0, 1);
        assert_eq!(a.derived.held("called_slots"), 1);
        let cached = called_slots(&a);
        assert_eq!(cached.as_slice(), &[0x2000, 0x2008]);
        let builds = a.derived.builds();
        let second = page(1, 1);
        assert_eq!((first.total, second.total), (2, 2));
        let slots = first
            .rows
            .iter()
            .chain(&second.rows)
            .map(|row| (row.addr, row.slot));
        assert!(slots.eq([
            (Some(0x2008), SlotUse::Referenced),
            (Some(0x2010), SlotUse::Unreferenced),
        ]));
        assert!(page(2, 1).rows.is_empty());
        assert_eq!(page(0, 1), first);
        assert!(Arc::ptr_eq(&cached, &called_slots(&a)));
        assert_eq!(a.derived.builds(), builds);
    }

    /// Direct references, exports and counts do not need a thunk lookup.
    ///
    /// # Panics
    ///
    /// If unrelated pages build the index or a later import rebuilds it.
    #[test]
    fn only_indirect_import_pages_need_the_thunk_index() {
        let p = tabled();
        let mut a = Analysis::default();
        a.xrefs.insert(
            0x2000,
            vec![RefSite {
                va: 0x1050,
                kind: RefKind::Data,
                from_entry: None,
            }],
        );
        let page = |offset, limit| symbol_rows(&p, &Analyzed::Held(&a), None, None, offset, limit);
        assert_eq!(page(0, 0).counted(), "# 5 symbols\n");
        assert_eq!(page(0, 1).rows[0].slot, SlotUse::Referenced);
        assert_eq!(page(4, 1).rows[0].slot, SlotUse::NoSlot);
        assert!(page(usize::MAX, 1).rows.is_empty());
        assert_eq!(a.derived.held("called_slots"), 0);
        assert_eq!(page(1, 1).rows[0].slot, SlotUse::Unreferenced);
        assert_eq!(a.derived.held("called_slots"), 1);
        let builds = a.derived.builds();
        assert_eq!(page(2, 1).rows[0].slot, SlotUse::Unreferenced);
        assert_eq!(a.derived.builds(), builds);
    }

    /// Only the page is kept, but the count includes every match.
    ///
    /// # Panics
    ///
    /// When a filter, offset or limit changes the count or page order.
    #[test]
    fn filtered_symbol_pages_keep_the_whole_count() {
        let mut p = tabled();
        p.symbols[1].name = "KERNEL32.dll!SŁeep".to_owned();
        let a = Analyzed::NotYet(NOT_YET);
        let page = symbol_rows(&p, &a, None, Some("kErNel"), 1, 1);
        assert_eq!(page.total, 3);
        assert_eq!(page.rows.len(), 1);
        assert_eq!(page.rows[0].name, "SŁeep");
        assert_eq!(symbol_rows(&p, &a, None, Some("sł"), 0, 0).total, 1);
        let end = symbol_rows(&p, &a, None, Some("KERNEL"), usize::MAX, 1);
        assert_eq!(end.total, 3);
        assert!(end.rows.is_empty());
    }

    /// Pages read with no analysis say why no import is marked
    /// unreferenced, only where they show an import, and a page of an
    /// architecture never analyzed marks none even with an empty analysis.
    ///
    /// # Panics
    ///
    /// When a page differs.
    #[test]
    fn pages_without_an_analysis_say_why_nothing_is_unreferenced() {
        use crate::program::Arch;
        let p = tabled();
        assert_eq!(
            symbol_rows(&p, &Analyzed::NotYet(NOT_YET), None, None, 1, 3).spell(),
            "# showing 3 of 5 symbols; offset=4 for the next page
# no import is marked unreferenced: not yet analyzed; a tool that reads code analyzes the binary first
# kind addr name
# module: KERNEL32.dll
import 0x2008 Sleep
import 0x2010 ExitProcess
# module: -
forward 0x1040 AcquireLock -> NTDLL.RtlFoo
"
        );
        assert_eq!(
            symbol_rows(&p, &Analyzed::NotYet(NOT_YET), None, None, 3, 2).spell(),
            "# showing 2 of 5 symbols
# kind addr name
forward 0x1040 AcquireLock -> NTDLL.RtlFoo
export 0x1080 foo::bar()
"
        );
        let mut none = Program::raw(vec![0; 0x100], Arch::Unknown, 0x1000, None, Vec::new());
        none.symbols.clone_from(&p.symbols);
        let empty = Analysis::default();
        let never = Analyzed::of(&none, Some(&empty), NOT_YET);
        assert_eq!(
            symbol_rows(&none, &never, Some(SymbolKind::Import), None, 2, 1).spell(),
            "# showing 1 of 3 symbols\n# no import is marked unreferenced: raw file, arch 'unknown': borer decodes only x86, x86-64, arm64, 32-bit arm and risc-v code, so no code analysis applies; triage, entropy and strings read any file; if this is raw code or a memory dump, load it again with arch=x86|x64|arm64 (CLI: --arch)\n# addr name\n# module: KERNEL32.dll\n0x2010 ExitProcess\n"
        );
    }

    /// Symbol rows carry each line's facts and spell the text the symbol
    /// table printed before it had rows.
    ///
    /// The fixture has module runs, a slot referenced through a thunk, an
    /// unreferenced import, a forward, a page with a next page under one
    /// kind, and a page past the end.
    ///
    /// # Panics
    ///
    /// When a fact, the total or the spelled text differs.
    #[test]
    fn symbol_rows_spell_the_table_the_text_printed() {
        let p = tabled();
        let site = |va: u64, kind: RefKind| RefSite {
            va,
            kind,
            from_entry: None,
        };
        let mut thunk = bare(0x1100, None);
        thunk.thunk = Some(0x2008);
        let mut a = Analysis {
            functions: vec![thunk],
            ..Analysis::default()
        };
        a.xrefs.insert(0x2000, vec![site(0x1050, RefKind::Data)]);
        a.xrefs.insert(0x1100, vec![site(0x1060, RefKind::Call)]);
        let all = symbol_rows(&p, &Analyzed::Held(&a), None, None, 0, 50);
        assert_eq!(all.total, 5);
        let slots: Vec<SlotUse> = all.rows.iter().map(|r| r.slot).collect();
        assert_eq!(
            slots,
            [
                SlotUse::Referenced,
                SlotUse::Referenced,
                SlotUse::Unreferenced,
                SlotUse::NoSlot,
                SlotUse::NoSlot
            ]
        );
        assert_eq!(all.rows[0].module.as_deref(), Some("KERNEL32.dll"));
        assert_eq!(all.rows[3].module, None);
        assert_eq!(all.rows[3].forward.as_deref(), Some("NTDLL.RtlFoo"));
        assert_eq!(all.rows[4].name, "foo::bar()");
        assert_eq!(
            all.spell(),
            "# showing 5 of 5 symbols
# kind addr name
# module: KERNEL32.dll
import 0x2000 GetTickCount
import 0x2008 Sleep
import 0x2010 ExitProcess  unreferenced
# module: -
forward 0x1040 AcquireLock -> NTDLL.RtlFoo
export 0x1080 foo::bar()
"
        );
        assert_eq!(all.counted(), "# 5 symbols\n");
        assert_eq!(
            symbol_rows(
                &p,
                &Analyzed::Held(&a),
                Some(SymbolKind::Import),
                None,
                0,
                2
            )
            .spell(),
            "# showing 2 of 3 symbols; offset=2 for the next page
# addr name
# module: KERNEL32.dll
0x2000 GetTickCount
0x2008 Sleep
"
        );
        let past = symbol_rows(&p, &Analyzed::Held(&a), None, Some("kernel32"), 9, 50);
        assert_eq!((past.rows.len(), past.total), (0, 3));
        assert_eq!(past.spell(), "# showing 0 of 3 symbols\n# kind addr name\n");
    }
}
