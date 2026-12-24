//! Tests for the row panels, including shared sample programs and panel helpers.

use std::fmt::Debug;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

use borer_engine::analysis::render::symbol_rows;
use borer_engine::analysis::{Analysis, EnumSource, Overlay};
use borer_engine::analysis::{Analyzed, NOT_YET};
use borer_engine::program::{Arch, Program, Symbol, SymbolKind};
use borer_engine::strings::walk::{StringEncoding, WALK_MIN, string_rows};
use gpui::{Entity, SharedString, TestAppContext, VisualTestContext};
use ui::IconName;
use workspace::Workspace;
use workspace::dock::DockPosition;

use super::{
    Empty, PAGE_ROWS, Page, RowKind, RowsPanel, Sort, add, clicked, current, cycled, focus,
};
use crate::actions::{CycleSort, ToggleXrefs, Xrefs as XrefsAction};
use crate::app_assets::Glyph;
use crate::app_view::tests::{binary_in, init, loaded_of, open};
use crate::binary::Binary;
use crate::code_view::tests::sample_program;
use crate::panels::PanelSpec;
use crate::places::Place;
use crate::table::{Align, Column, Columns, Fit, Ink, count_text};
use crate::tables::{Exports, Imports, Strings};
use crate::worker::{LoadedBinary, Referent};
use crate::xrefs::Xrefs;

/// Scrolls to the last column so its right edge is visible even in a narrow dock.
pub(crate) fn show_last_column<K: RowKind>(
    panel: &Entity<RowsPanel<K>>,
    cx: &mut VisualTestContext,
) {
    panel.update(cx, |panel, cx| {
        let scroll = &panel.table_state.read(cx).horizontal_scroll_handle;
        scroll.set_offset(gpui::point(-scroll.max_offset().x, scroll.offset().y));
        cx.notify();
    });
}

/// Returns the sample program, a caller, its callee and a string, with an import, two
/// exports and a forwarder in its symbol table, as a loaded binary.
pub(crate) fn sample() -> Arc<LoadedBinary> {
    let (mut program, analysis, overlay) = sample_program();
    let symbol = |name: &str, addr, kind| Symbol {
        name: name.to_owned(),
        addr,
        kind,
    };
    program.symbols = vec![
        symbol("KERNEL32.dll!Sleep", 0x1180, SymbolKind::Import),
        symbol("caller", 0x1000, SymbolKind::Export),
        symbol("callee", 0x1030, SymbolKind::Export),
        symbol("forwarded", 0x1100, SymbolKind::Forwarder),
    ];
    loaded_of(program, analysis, overlay)
}

/// Shows `loaded` as `workspace`'s binary, opens the panel of kind `K` and returns it
/// once its rows arrived.
pub(crate) fn panel_of<K: RowKind>(
    workspace: &Entity<Workspace>,
    loaded: &Arc<LoadedBinary>,
    cx: &mut VisualTestContext,
) -> Entity<RowsPanel<K>> {
    let binary = binary_in(workspace, cx);
    binary.update(cx, |binary, cx| binary.finish_load(Ok(loaded.clone()), cx));
    let panel = workspace.update_in(cx, |workspace, window, cx| {
        workspace.focus_panel::<RowsPanel<K>>(window, cx)
    });
    cx.run_until_parked();
    panel.unwrap()
}

/// Types `text` into the panel's filter and waits for the answer.
pub(crate) fn set_filter<K: RowKind>(
    panel: &Entity<RowsPanel<K>>,
    text: &str,
    cx: &mut VisualTestContext,
) {
    let editor = panel.read_with(cx, |panel, _| panel.filter.clone());
    editor.update_in(cx, |editor, window, cx| editor.set_text(text, window, cx));
    cx.run_until_parked();
}

/// Asserts the panel shows `rows` of `total` under `header`.
fn assert_shows<K: RowKind<Shown = Page<R>, Row = R>, R: PartialEq + Debug>(
    panel: &Entity<RowsPanel<K>>,
    (rows, total): (&[R], usize),
    header: &str,
    cx: &mut VisualTestContext,
) {
    panel.read_with(cx, |panel, _| {
        let shown = panel.rows().unwrap();
        assert_eq!(shown.rows, rows);
        assert_eq!(shown.total, total);
        assert_eq!(&*shown.header, header);
    });
}

/// Each table lists the engine's rows for the same filter, unfiltered and filtered,
/// under the engine's own count; the exports table lists the forwarders after the
/// exports, and a filter nothing matches is said in the table's own noun.
#[gpui::test]
fn each_table_lists_the_engine_rows_and_counts(cx: &mut TestAppContext) {
    let app_state = init(cx);
    let (app, cx) = open(&app_state, cx);
    let workspace = app.workspace;
    let loaded = sample();
    let (p, a) = (&loaded.program, &loaded.analysis);
    let known = Analyzed::of(p, Some(a), NOT_YET);
    let strings = panel_of::<Strings>(&workspace, &loaded, cx);
    for filter in [None, Some("hello"), Some("zz")] {
        set_filter(&strings, filter.unwrap_or_default(), cx);
        let want = string_rows(p, a, StringEncoding::Both, WALK_MIN, filter, 0, PAGE_ROWS);
        assert_eq!(want.rows.is_empty(), filter == Some("zz"));
        let header = count_text(want.rows.len(), want.total, "strings");
        assert_shows(&strings, (&want.rows, want.total), &header, cx);
    }
    let said = strings.read_with(cx, |panel, cx| panel.empty(cx));
    assert_eq!(
        said,
        Some(Empty::Nothing("No string matches \"zz\"".into()))
    );
    let imports = panel_of::<Imports>(&workspace, &loaded, cx);
    for filter in [None, Some("sleep")] {
        set_filter(&imports, filter.unwrap_or_default(), cx);
        let want = symbol_rows(p, &known, Some(SymbolKind::Import), filter, 0, PAGE_ROWS);
        let header = count_text(want.rows.len(), want.total, "imports");
        assert_shows(&imports, (&want.rows, want.total), &header, cx);
    }
    let exports = panel_of::<Exports>(&workspace, &loaded, cx);
    let [exported, forwarded] = [SymbolKind::Export, SymbolKind::Forwarder]
        .map(|kind| symbol_rows(p, &known, Some(kind), None, 0, PAGE_ROWS));
    assert_eq!((exported.total, forwarded.total), (2, 1));
    let rows: Vec<_> = exported
        .rows
        .iter()
        .chain(&forwarded.rows)
        .cloned()
        .collect();
    assert_shows(&exports, (&rows, 3), "2 exports, 1 forwarder", cx);
}

/// Sorting by a column orders the rows by its fact and never changes which rows show;
/// a click on the same column turns the order around, a third restores the engine's,
/// and the palette's cycle visits each sortable column both ways, then the engine's
/// order.
#[gpui::test]
fn a_sort_orders_the_same_rows(cx: &mut TestAppContext) {
    let app_state = init(cx);
    let (app, cx) = open(&app_state, cx);
    let workspace = app.workspace;
    let panel = panel_of::<Exports>(&workspace, &sample(), cx);
    let names = |cx: &mut VisualTestContext| {
        panel.read_with(cx, |panel, _| {
            let rows = &panel.rows().unwrap().rows;
            rows.iter().map(|r| r.name.clone()).collect::<Vec<_>>()
        })
    };
    assert_eq!(names(cx), ["caller", "callee", "forwarded"]);
    let by_name = clicked(None, 1);
    assert_eq!(
        by_name,
        Some(Sort {
            column: 1,
            descending: false
        })
    );
    let mut seen = Vec::new();
    for sort in [
        by_name,
        clicked(by_name, 1),
        clicked(clicked(by_name, 1), 1),
    ] {
        panel.update(cx, |panel, cx| panel.set_sort(sort, cx));
        cx.run_until_parked();
        seen.push(names(cx));
    }
    let want = [
        ["callee", "caller", "forwarded"],
        ["forwarded", "caller", "callee"],
        ["caller", "callee", "forwarded"],
    ];
    assert_eq!(seen, want);
    let columns = Exports::columns(Columns::Brief);
    let mut cycle = vec![cycled(None, columns)];
    while let Some(&Some(last)) = cycle.last() {
        cycle.push(cycled(Some(last), columns));
    }
    assert_eq!(cycle.len(), 2 * columns.len() + 1);
}

/// Returns a binary holding `n` strings no section maps, of 5 to 9 letters.
fn many_strings(n: usize) -> Arc<LoadedBinary> {
    let mut bytes = Vec::new();
    for k in 0..n {
        let letter = b'a' + u8::try_from(k % 26).unwrap();
        bytes.extend(std::iter::repeat_n(letter, 5 + k % 5));
        bytes.push(0);
    }
    let program = Program::raw(bytes, Arch::X86_64, 0, None, Vec::new());
    let analysis = Analysis::compute(&program);
    let overlay = Overlay {
        enum_source: EnumSource::Binary,
        ..Overlay::default()
    };
    loaded_of(program, analysis, overlay)
}

/// Unsorted, the table holds one page of rows past which the engine has more; sorted,
/// it holds every row the filter keeps, longest first, so sorting reaches past the
/// first page.
#[gpui::test]
fn a_sort_reaches_past_the_first_page(cx: &mut TestAppContext) {
    let app_state = init(cx);
    let (app, cx) = open(&app_state, cx);
    let workspace = app.workspace;
    let n = PAGE_ROWS + PAGE_ROWS / 2;
    let panel = panel_of::<Strings>(&workspace, &many_strings(n), cx);
    let counts = |cx: &mut VisualTestContext| {
        panel.read_with(cx, |panel, _| {
            let shown = panel.rows().unwrap();
            (shown.rows.len(), shown.total)
        })
    };
    assert_eq!(counts(cx), (PAGE_ROWS, n));
    let by_len = Some(Sort {
        column: 1,
        descending: true,
    });
    panel.update(cx, |panel, cx| panel.set_sort(by_len, cx));
    cx.run_until_parked();
    assert_eq!(counts(cx), (n, n));
    panel.read_with(cx, |panel, _| {
        let lens: Vec<usize> = panel.rows().unwrap().rows.iter().map(|r| r.len).collect();
        assert!(lens.is_sorted_by(|a, b| a >= b));
        assert_eq!(lens.first(), Some(&9));
    });
}

/// Scrolling into the next page keeps the viewport where it was and the highlight on
/// the same offscreen row.
#[gpui::test]
fn loading_more_rows_preserves_the_scroll_position(cx: &mut TestAppContext) {
    use super::Rows as _;
    let app_state = init(cx);
    let (app, cx) = open(&app_state, cx);
    let panel = panel_of::<Strings>(&app.workspace, &many_strings(MANY), cx);
    let offset = |cx: &mut VisualTestContext| {
        panel.read_with(cx, |p, cx| p.table_state.read(cx).scroll_offset().y)
    };
    panel.update(cx, |panel, cx| {
        panel.select(2, cx);
        panel.scroll_to(PAGE_ROWS - 100, cx);
    });
    cx.update(|window, cx| window.draw(cx).clear(cx));
    let before = offset(cx);
    assert!(before < gpui::Pixels::ZERO);
    cx.run_until_parked();
    cx.update(|window, cx| window.draw(cx).clear(cx));
    panel.read_with(cx, |panel, _| {
        assert_eq!(panel.rows().unwrap().rows.len(), MANY);
        assert_eq!(panel.selected(), Some(2));
    });
    assert_eq!(offset(cx), before);
}

/// Arrow keys pressed while a request is in flight stay pressed when its rows land:
/// the highlight is kept on the place it is on when they land, not when they were
/// asked for.
#[gpui::test]
fn moves_made_while_rows_are_asked_for_are_kept(cx: &mut TestAppContext) {
    use super::Rows as _;
    let app_state = init(cx);
    let (app, cx) = open(&app_state, cx);
    let panel = panel_of::<Exports>(&app.workspace, &sample(), cx);
    panel.update(cx, |panel, cx| {
        panel.request(super::Then::Kept, cx);
        for _ in 0..2 {
            panel.select(panel.selected().map_or(0, |row| row + 1), cx);
        }
    });
    cx.run_until_parked();
    assert_eq!(panel.read_with(cx, |panel, _| panel.selected), 2);
}

/// A kind no module but this test declares.
#[derive(Debug)]
enum Probe {}

/// The probe kind's panel row.
const PROBE: PanelSpec = PanelSpec {
    key: "Probe",
    title: "Probe",
    icon: Glyph::Zed(IconName::Hash),
    toggle: &ToggleXrefs,
    dock: DockPosition::Left,
    docks: &[DockPosition::Left],
    size_px: 200.0,
    hooks: crate::rail::panel::<RowsPanel<Probe>>(),
    add: add::<Probe>,
    remove: crate::panels::remove::<RowsPanel<Probe>>,
    focus: focus::<Probe>,
    current: current::<Probe>,
};

/// The probe kind's one column: an address, sorted by value.
const PROBE_COLUMNS: &[Column<u64>] = &[Column {
    header: "va",
    cell: |va| format!("{va:#x}").into(),
    align: Align::Start,
    ink: Ink::Muted,
    fit: Fit::Fill,
    sort: Some(|a, b| a.cmp(b)),
}];

impl RowKind for Probe {
    type Row = u64;
    type Shown = Page<u64>;
    type Target = ();
    const PANEL: &'static PanelSpec = &PROBE;
    const PLACEHOLDER: &'static str = "";
    const TABLE: &'static str = "probe table";
    const FILTERING: &'static str = "Probing";

    fn columns(_columns: Columns) -> &'static [Column<u64>] {
        PROBE_COLUMNS
    }

    fn fetch(_loaded: &LoadedBinary, (): &(), _filter: &str, _limit: usize) -> Page<u64> {
        Page {
            header: "probe".into(),
            total: 2,
            rows: vec![0x1030, 0x1000],
        }
    }

    fn nothing(shown: &Page<u64>, _query: &SharedString) -> Empty {
        Empty::Nothing(shown.header.clone())
    }

    fn place(_row: &u64) -> Option<Place> {
        None
    }

    fn referent(row: &u64) -> Option<Referent> {
        Some(Referent::Address(*row))
    }

    fn subject(row: &u64) -> Option<borer_engine::view::Ref> {
        (*row != 0x1030).then_some(borer_engine::view::Ref::Address(*row))
    }
}

/// A table whose full columns count how many rows they measure.
#[derive(Debug)]
enum Measured {}

impl RowKind for Measured {
    type Row = Arc<AtomicUsize>;
    type Shown = Page<Self::Row>;
    type Target = Self::Row;
    const PANEL: &'static PanelSpec = &PROBE;
    const PLACEHOLDER: &'static str = "";
    const TABLE: &'static str = "measured table";
    const FILTERING: &'static str = "Measuring";

    fn columns(columns: Columns) -> &'static [Column<Self::Row>] {
        /// A capped column followed by the fill column shown in both sets.
        const COLUMNS: &[Column<Arc<AtomicUsize>>] = &[
            Column {
                header: "description",
                cell: |_| "a long description".into(),
                align: Align::Start,
                ink: Ink::Muted,
                fit: Fit::UpTo(
                    |reads| {
                        reads.fetch_add(1, Ordering::Relaxed);
                        1
                    },
                    0.4,
                ),
                sort: Some(|_, _| std::cmp::Ordering::Equal),
            },
            Column {
                header: "name",
                cell: |_| "row".into(),
                align: Align::Start,
                ink: Ink::Muted,
                fit: Fit::Fill,
                sort: None,
            },
        ];
        match columns {
            Columns::Brief => &COLUMNS[1..],
            Columns::Full => COLUMNS,
        }
    }

    fn fetch(
        _loaded: &LoadedBinary,
        reads: &Self::Target,
        _filter: &str,
        _limit: usize,
    ) -> Self::Shown {
        Page::counted(vec![reads.clone(), reads.clone()], 2, "rows")
    }

    fn nothing(shown: &Self::Shown, query: &SharedString) -> Empty {
        shown.nothing("row", query)
    }

    fn place(_row: &Self::Row) -> Option<Place> {
        None
    }
}

/// Resizing recalculates the cap without scanning the rows again. Changing the columns
/// or replacing the rows after a sort measures the new cells.
#[gpui::test]
fn resizing_reuses_cell_measurements_until_rows_or_columns_change(cx: &mut TestAppContext) {
    use gpui::AppContext as _;
    let app_state = init(cx);
    let (app, cx) = open(&app_state, cx);
    let workspace = app.workspace.downgrade();
    let dock = DockPosition::Left;
    let panel = cx.update(|window, cx| {
        cx.new(|cx| RowsPanel::<Measured>::new(workspace, app.binary, dock, window, cx))
    });
    let reads = Arc::new(AtomicUsize::new(0));
    let rows = Arc::new(Page::counted(vec![reads.clone()], 1, "rows"));
    let loaded = sample();
    panel.update_in(cx, |panel, window, cx| {
        panel.show(loaded.clone(), rows.clone(), window, cx);
        assert_eq!(reads.load(Ordering::Relaxed), 0);
        panel.toggle_columns(cx);
        panel.set_table_width(gpui::px(80.0), cx);
        assert_eq!(panel.capped.as_ref(), &[true, false]);
        panel.set_table_width(gpui::px(5000.0), cx);
        assert_eq!(panel.capped.as_ref(), &[false, false]);
        assert_eq!(reads.load(Ordering::Relaxed), 1);
        panel.set_sort(
            Some(Sort {
                column: 0,
                descending: false,
            }),
            cx,
        );
    });
    cx.run_until_parked();
    panel.update_in(cx, |panel, window, cx| {
        assert_eq!(panel.target().load(Ordering::Relaxed), 2);
        panel.follow(window, cx);
        assert!(panel.rows().is_none());
        panel.show(loaded, rows, window, cx);
        assert_eq!(reads.load(Ordering::Relaxed), 2);
    });
}

/// Opens a window with a [`Probe`] panel added on the left dock.
///
/// # Returns
///
/// The workspace, the binary it shows, and the window's context.
fn probed(cx: &mut TestAppContext) -> (Entity<Workspace>, Entity<Binary>, &mut VisualTestContext) {
    let app_state = init(cx);
    let (app, cx) = open(&app_state, cx);
    let workspace = app.workspace.clone();
    let binary = app.binary;
    workspace.update_in(cx, |workspace, window, cx| {
        add::<Probe>(workspace, &binary, DockPosition::Left, window, cx);
    });
    (workspace, binary, cx)
}

/// Comment on a row that stands for no address says so on the status line and opens no
/// editor, in the table or anywhere else.
#[gpui::test]
fn comment_on_a_row_with_no_address_says_why(cx: &mut TestAppContext) {
    let (workspace, binary, cx) = probed(cx);
    let probe = panel_of::<Probe>(&workspace, &sample(), cx);
    probe.update_in(cx, |panel, window, cx| window.focus(&panel.rows_focus, cx));
    cx.dispatch_action(crate::annotate::Comment);
    cx.run_until_parked();
    let status = binary.read_with(cx, |binary, _| binary.status().to_owned());
    assert_eq!(status, "Comment: the highlighted row stands for no address");
    assert!(!probe.read_with(cx, |panel, _| panel.strip_open()));
}

/// A kind registered only by being added answers Xrefs on its highlighted row and
/// sorts on Cycle Sort through the panel's own handlers; no workspace chain names it.
#[gpui::test]
fn a_kind_added_in_a_test_answers_xrefs_with_no_chain(cx: &mut TestAppContext) {
    let (workspace, _, cx) = probed(cx);
    let loaded = sample();
    let xrefs = panel_of::<Xrefs>(&workspace, &loaded, cx);
    let probe = panel_of::<Probe>(&workspace, &loaded, cx);
    let rows = |cx: &mut VisualTestContext| {
        probe.read_with(cx, |panel, _| panel.rows().unwrap().rows.clone())
    };
    assert_eq!(rows(cx), [0x1030, 0x1000]);
    cx.dispatch_action(CycleSort);
    cx.run_until_parked();
    assert_eq!(rows(cx), [0x1000, 0x1030]);
    cx.dispatch_action(XrefsAction);
    cx.run_until_parked();
    let target = xrefs.read_with(cx, |panel, _| *panel.target());
    assert_eq!(target, Some(Referent::Address(0x1000)));
}

/// A kind whose load builds [`MANY`] rows, past one page, and whose engine answers as
/// many as it is asked for.
#[derive(Debug)]
enum Many {}

/// Rows the many kind's load builds.
const MANY: usize = PAGE_ROWS + PAGE_ROWS / 2;

/// The many kind's panel row.
const MANY_SPEC: PanelSpec = PanelSpec {
    key: "Many",
    title: "Many",
    hooks: crate::rail::panel::<RowsPanel<Many>>(),
    add: add::<Many>,
    remove: crate::panels::remove::<RowsPanel<Many>>,
    focus: focus::<Many>,
    current: current::<Many>,
    ..PROBE
};

impl RowKind for Many {
    type Row = u64;
    type Shown = Page<u64>;
    type Target = ();
    const PANEL: &'static PanelSpec = &MANY_SPEC;
    const PLACEHOLDER: &'static str = "";
    const TABLE: &'static str = "many table";
    const FILTERING: &'static str = "Counting";

    fn columns(_columns: Columns) -> &'static [Column<u64>] {
        PROBE_COLUMNS
    }

    fn first(loaded: &LoadedBinary) -> Option<Arc<Page<u64>>> {
        Some(Arc::new(Self::fetch(loaded, &(), "", MANY)))
    }

    fn fetch(_loaded: &LoadedBinary, (): &(), _filter: &str, limit: usize) -> Page<u64> {
        let rows: Vec<u64> = (0..).take(limit.min(MANY)).collect();
        Page {
            header: "many".into(),
            total: MANY,
            rows,
        }
    }

    fn nothing(shown: &Page<u64>, _query: &SharedString) -> Empty {
        Empty::Nothing(shown.header.clone())
    }

    fn place(row: &u64) -> Option<Place> {
        Some(Place::decompile(*row))
    }
}

/// After an edit an open panel still holds every row its load built, past one page; a
/// closed one asks the engine nothing until it opens.
#[gpui::test]
fn an_edit_keeps_the_rows_shown_and_spares_a_closed_panel(cx: &mut TestAppContext) {
    use crate::binary::Revision as _;
    let app_state = init(cx);
    let (app, cx) = open(&app_state, cx);
    let (workspace, binary) = (app.workspace.clone(), app.binary);
    workspace.update_in(cx, |workspace, window, cx| {
        add::<Many>(workspace, &binary, DockPosition::Left, window, cx);
    });
    let panel = panel_of::<Many>(&workspace, &sample(), cx);
    let held = |cx: &mut VisualTestContext| {
        panel.read_with(cx, |panel, _| panel.rows().map(|rows| rows.rows.len()))
    };
    assert_eq!(held(cx), Some(MANY));
    let edit = |name: &str, cx: &mut VisualTestContext| {
        let rename = borer_engine::analysis::edit::Edit::Name {
            at: 0x1000,
            name: name.to_owned(),
        };
        binary.update(cx, |binary, cx| binary.plan_and_commit(&[rename], cx));
        cx.run_until_parked();
        binary.read_with(cx, |binary, _| binary.loaded().map(|l| l.fingerprint))
    };
    let now = edit("first", cx);
    assert_eq!(panel.read_with(cx, |panel, _| panel.revision()), now);
    assert_eq!(held(cx), Some(MANY));
    let set_active = |active, cx: &mut VisualTestContext| {
        use workspace::dock::Panel as _;
        panel.update_in(cx, |panel, window, cx| panel.set_active(active, window, cx));
        cx.run_until_parked();
    };
    set_active(false, cx);
    let later = edit("second", cx);
    assert_ne!(later, now);
    assert_eq!(panel.read_with(cx, |panel, _| panel.revision()), now);
    set_active(true, cx);
    assert_eq!(panel.read_with(cx, |panel, _| panel.revision()), later);
    assert_eq!(held(cx), Some(MANY));
}
