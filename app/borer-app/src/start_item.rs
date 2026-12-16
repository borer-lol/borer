//! The start tab: the tab a pane holds when it has no decompile tab.
//!
//! A file dropped on any pane so reaches a tab's drop handler and never Zed's own open path.
//! The launcher shows file actions beside recent binaries when the pane is wide enough,
//! and stacks them in a narrow pane. While a binary loads it says which.

use std::any::Any;

use gpui::{
    Action, AnyElement, App, AppContext as _, Context, Entity, EventEmitter, FocusHandle,
    Focusable, FontWeight, InteractiveElement as _, IntoElement, KeyDownEvent, ParentElement as _,
    Pixels, Render, SharedString, StatefulInteractiveElement as _, Styled as _, Subscription,
    Window, canvas, div, px, svg,
};
use theme::ActiveTheme as _;
use ui::{
    Color, Icon, IconName, IconSize, KeyBinding, Label, LabelCommon as _, LabelSize, ListItem,
    ListItemSpacing, Toggleable as _, h_flex, rems_from_px, v_flex,
};
use workspace::{Item, Pane};

use crate::actions::{KEY_PX, Open};
use crate::app_assets::MARK_PATH;
use crate::app_view::open_dropped;
use crate::binary::{Binary, reading_label};
use crate::recent::{RecentBinary, SHOWN_MAX};
use crate::rows_panel::{Rows, row_keys};
use crate::shell::WORKSPACE_LEFT_PX;
use crate::status::{Work, gauge, spinner};

/// Side in logical pixels of the borer mark beside the wordmark.
const MARK_PX: f32 = 46.0;

/// Least width for two columns of file actions and recent files, in logical pixels.
const COLUMN_PX: f32 = 608.0;

/// Maximum width of the launcher in a wide pane, in logical pixels.
const LAUNCHER_PX: f32 = 760.0;

/// Width of the start actions when shown alone, in logical pixels.
const ACTIONS_PX: f32 = 364.0;

/// Least space in logical pixels left and right of the start column.
const SIDE_PX: f32 = 16.0;

/// Size in logical pixels of the chrome's text: the title bar and the menu bar.
pub(crate) const TEXT_PX: f32 = 14.0;

/// The actions the start column offers first, each with its icon and label, in order.
const STARTS: [(IconName, &str, &dyn Action); 3] = [
    (IconName::FolderOpen, "Open file", &Open),
    (
        IconName::ListCollapse,
        "Open Command Palette",
        &zed_actions::command_palette::Toggle,
    ),
    (
        IconName::Settings,
        "Open Settings File",
        &zed_actions::OpenSettingsFile,
    ),
];

/// A tab that says how to open a binary and opens a binary dropped on it.
pub struct StartItem {
    /// The window's binary, which a drop, an action row or a recent row opens.
    binary: Entity<Binary>,
    /// Focus handle of the tab.
    focus_handle: FocusHandle,
    /// Index of the highlighted row: the [`STARTS`] rows, then the recent ones.
    selected: usize,
    /// How far the tab sits from the window's left and right edges, as laid out last frame:
    /// the rail and any docks, which a resize of the window does not move.
    pane: Edges,
    /// The status bar's work item, whose progress words the tab shows while a load runs.
    work: Option<Entity<Work>>,
    /// Repaints the tab when the binary starts or ends a load and when the work item's
    /// progress words change.
    _observe: Vec<Subscription>,
}

impl std::fmt::Debug for StartItem {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("StartItem")
            .field("selected", &self.selected)
            .finish_non_exhaustive()
    }
}

/// Keeps `pane` holding a tab: a start tab while it has none, gone once another tab opens.
///
/// The pane shows no tab bar while it holds only start tabs, and no button that opens a
/// file, a terminal or a search.
///
/// Zed's pane hands a dropped file to its active tab and, with no tab, to Zed's own open
/// path, which adds the folder to the project and runs its settings.
///
/// # Arguments
///
/// * `pane` - The pane to keep filled.
/// * `binary` - The window's binary.
/// * `work` - The status bar's work item, `None` when the bar has none.
/// * `window` - Window the pane is in.
/// * `cx` - Application context.
pub fn keep_filled(
    pane: &Entity<Pane>,
    binary: &Entity<Binary>,
    work: Option<Entity<Work>>,
    window: &mut Window,
    cx: &mut App,
) {
    pane.update(cx, |pane, cx| {
        pane.set_render_tab_bar_buttons(cx, |_, _, _| (None, None));
    });
    fill(pane, binary, work.as_ref(), window, cx);
    let binary = binary.clone();
    window
        .subscribe(
            pane,
            cx,
            move |pane, event: &workspace::pane::Event, window, cx| match event {
                workspace::pane::Event::RemovedItem { .. } => {
                    fill(&pane, &binary, work.as_ref(), window, cx);
                    pane.update(cx, show_tab_bar_for_code);
                }
                workspace::pane::Event::AddItem { item }
                    if item.downcast::<StartItem>().is_none() =>
                {
                    let starts: Vec<_> = pane.read(cx).items_of_type::<StartItem>().collect();
                    pane.update(cx, |pane, cx| {
                        for start in starts {
                            pane.remove_item(start.entity_id(), false, false, window, cx);
                        }
                        show_tab_bar_for_code(pane, cx);
                    });
                }
                _ => {}
            },
        )
        .detach();
}

/// Shows `pane`'s tab bar only while it holds a tab other than a start tab.
///
/// The pane asks its hook while it renders, when it cannot be read, so the hook is a
/// constant set again on every change of its tabs.
///
/// # Arguments
///
/// * `pane` - The pane.
/// * `cx` - Pane context.
fn show_tab_bar_for_code(pane: &mut Pane, cx: &mut Context<'_, Pane>) {
    let show = pane
        .items()
        .any(|item| item.downcast::<StartItem>().is_none());
    pane.set_should_display_tab_bar(move |_, _| show);
    cx.notify();
}

/// Adds a start tab to `pane` when it holds no tab.
///
/// # Arguments
///
/// * `pane` - The pane.
/// * `binary` - The window's binary.
/// * `work` - The status bar's work item, `None` when the bar has none.
/// * `window` - Window the pane is in.
/// * `cx` - Application context.
fn fill(
    pane: &Entity<Pane>,
    binary: &Entity<Binary>,
    work: Option<&Entity<Work>>,
    window: &mut Window,
    cx: &mut App,
) {
    if pane.read(cx).items_len() > 0 {
        return;
    }
    let recent = binary.read(cx).recent().len();
    let item = cx.new(|cx| StartItem {
        binary: binary.clone(),
        focus_handle: cx.focus_handle(),
        selected: first_selected(recent),
        pane: Edges::BESIDE_RAIL,
        work: work.cloned(),
        _observe: std::iter::once(cx.observe(binary, |_, _, cx| cx.notify()))
            .chain(work.map(|work| cx.observe(work, |_, _, cx| cx.notify())))
            .collect(),
    });
    pane.update(cx, |pane, cx| {
        pane.add_item(Box::new(item), false, false, None, window, cx);
        show_tab_bar_for_code(pane, cx);
    });
}

impl StartItem {
    /// Returns the recent rows the column shows, at most [`SHOWN_MAX`].
    ///
    /// # Arguments
    ///
    /// * `cx` - Application context reading the binary.
    fn shown<'a>(&self, cx: &'a App) -> &'a [RecentBinary] {
        let recent = self.binary.read(cx).recent();
        &recent[..recent.len().min(SHOWN_MAX)]
    }

    /// Opens recent row `row`, when there is one and no engine load still runs.
    ///
    /// # Arguments
    ///
    /// * `row` - Zero-based row.
    /// * `cx` - Tab context.
    fn open_row(&mut self, row: usize, cx: &mut Context<'_, Self>) {
        if self.binary.read(cx).busy().is_some() {
            return;
        }
        let Some(path) = self.shown(cx).get(row).map(|recent| recent.path.clone()) else {
            return;
        };
        self.selected = STARTS.len() + row;
        self.binary
            .update(cx, |binary, cx| binary.open_path(path, cx));
    }

    /// Runs the highlighted row: its action for a [`STARTS`] row, else opens its binary.
    ///
    /// # Arguments
    ///
    /// * `window` - Window the tab is in.
    /// * `cx` - Tab context.
    fn activate(&mut self, window: &mut Window, cx: &mut Context<'_, Self>) {
        match STARTS.get(self.selected) {
            Some((_, _, action)) => window.dispatch_action(action.boxed_clone(), cx),
            None => self.open_row(self.selected.saturating_sub(STARTS.len()), cx),
        }
    }

    /// Opens the recent row whose digit `event` typed, `1` for the first.
    ///
    /// # Arguments
    ///
    /// * `event` - A key press on the tab.
    /// * `cx` - Tab context.
    fn open_by_digit(&mut self, event: &KeyDownEvent, cx: &mut Context<'_, Self>) {
        let stroke = &event.keystroke;
        if stroke.modifiers.modified() {
            return;
        }
        let Ok(digit) = stroke.key.parse::<usize>() else {
            return;
        };
        if (1..=SHOWN_MAX).contains(&digit) {
            self.open_row(digit - 1, cx);
        }
    }

    /// Returns the file opener, drop hint and workspace actions.
    fn render_starts(&self, cx: &mut Context<'_, Self>) -> AnyElement {
        let colors = cx.theme().colors();
        let mark = h_flex()
            .gap_3()
            .child(
                svg()
                    .path(MARK_PATH)
                    .size(px(MARK_PX))
                    .text_color(colors.text),
            )
            .child(
                Label::new("borer")
                    .size(LabelSize::Custom(rems_from_px(36.0_f32)))
                    .weight(FontWeight::MEDIUM),
            )
            .child(small(borer_front::release::VERSION, Color::Muted));
        let actions = STARTS
            .iter()
            .enumerate()
            .map(|(ix, (icon, label, action))| {
                let primary = ix == 0;
                let selected = ix == self.selected;
                let ink = if primary {
                    Color::Custom(colors.background)
                } else {
                    Color::Default
                };
                let secondary = if primary { ink } else { Color::Muted };
                let key = KeyBinding::for_action_in(*action, &self.focus_handle, cx)
                    .color(secondary)
                    .size(rems_from_px(KEY_PX));
                let (bg, hover) = match (primary, selected) {
                    (true, _) => (colors.text, colors.text_muted),
                    (false, true) => (colors.element_selected, colors.element_selected),
                    (false, false) => (colors.ghost_element_background, colors.element_hover),
                };
                h_flex()
                    .id(("start", ix))
                    .w_full()
                    .h_10()
                    .px_3()
                    .gap_2()
                    .rounded_lg()
                    .border_1()
                    .border_color(if selected {
                        colors.text_accent
                    } else {
                        colors.border_transparent
                    })
                    .bg(bg)
                    .cursor_pointer()
                    .hover(move |el| el.bg(hover))
                    .child(Icon::new(*icon).size(IconSize::Small).color(secondary))
                    .child(Label::new(*label).color(ink).weight(FontWeight::MEDIUM))
                    .child(div().flex_1())
                    .child(key)
                    .on_click(cx.listener(move |this, _, window, cx| {
                        this.selected = ix;
                        this.activate(window, cx);
                    }))
            });
        v_flex()
            .w_full()
            .max_w(px(ACTIONS_PX))
            .p_5()
            .gap_1()
            .child(div().px_2().child(mark))
            .child(
                div()
                    .px_2()
                    .pt_1()
                    .pb_5()
                    .child(Label::new("Drop a file anywhere in this window.").color(Color::Muted)),
            )
            .children(actions)
            .into_any_element()
    }

    /// Places actions alongside recent files when the pane can fit both.
    fn launcher(&self, available: Pixels, cx: &mut Context<'_, Self>) -> AnyElement {
        let files = self.render_recent(cx);
        let side_by_side = files.is_some() && available >= px(COLUMN_PX);
        let width = if side_by_side {
            LAUNCHER_PX
        } else {
            ACTIONS_PX
        };
        let actions = self.render_starts(cx);
        let colors = cx.theme().colors();
        let frame = div()
            .flex()
            .w(px(width))
            .max_w_full()
            .rounded_xl()
            .border_1()
            .border_color(colors.border)
            .bg(colors.panel_background);
        let frame = if side_by_side {
            frame.flex_row().items_center()
        } else {
            frame.flex_col()
        };
        frame
            .child(actions)
            .children(files.map(|files| {
                let side = div().min_w_0().border_color(colors.border);
                let side = if side_by_side {
                    side.w_full().border_l_1()
                } else {
                    side.border_t_1()
                };
                side.child(files)
            }))
            .into_any_element()
    }

    /// Returns the binaries opened before, one row each with its digit, `None` with none.
    ///
    /// # Arguments
    ///
    /// * `cx` - Tab context.
    fn render_recent(&self, cx: &mut Context<'_, Self>) -> Option<AnyElement> {
        let shown = self.shown(cx).to_vec();
        if shown.is_empty() {
            return None;
        }
        let rows = shown.into_iter().enumerate().map(|(ix, recent)| {
            let name = v_flex()
                .min_w_0()
                .child(
                    Label::new(recent.name())
                        .weight(FontWeight::MEDIUM)
                        .truncate(),
                )
                .child(
                    Label::new(recent.folder())
                        .size(LabelSize::Small)
                        .color(Color::Muted)
                        .truncate_start(),
                );
            let digit = div()
                .px_1p5()
                .rounded_md()
                .bg(cx.theme().colors().editor_background)
                .child(small((ix + 1).to_string(), Color::Muted));
            let tip = format!("{} - {}", recent.kind, recent.path.display());
            ListItem::new(("recent", ix))
                .inset(true)
                .rounded()
                .height(px(48.0))
                .spacing(ListItemSpacing::Sparse)
                .start_slot(
                    Icon::new(IconName::File)
                        .color(Color::Muted)
                        .size(IconSize::Small),
                )
                .child(name)
                .end_slot(digit)
                .toggle_state(STARTS.len() + ix == self.selected)
                .tooltip(ui::Tooltip::text(tip))
                .on_click(cx.listener(move |this, _, _, cx| this.open_row(ix, cx)))
        });
        Some(
            v_flex()
                .w_full()
                .p_4()
                .gap_1()
                .child(
                    div()
                        .pl_2()
                        .pb_1()
                        .child(Label::new("Recent files").weight(FontWeight::SEMIBOLD)),
                )
                .children(rows)
                .into_any_element(),
        )
    }
}

/// Returns a label in the chrome's text size ([`TEXT_PX`]) and `color`.
///
/// # Arguments
///
/// * `text` - What it says.
/// * `color` - Its color.
pub(crate) fn small(text: impl Into<SharedString>, color: Color) -> Label {
    Label::new(text)
        .size(LabelSize::Custom(rems_from_px(TEXT_PX)))
        .color(color)
}

impl Rows for StartItem {
    fn selected(&self) -> Option<usize> {
        Some(self.selected)
    }

    fn select(&mut self, row: usize, cx: &mut Context<'_, Self>) {
        let last = STARTS
            .len()
            .saturating_add(self.shown(cx).len())
            .saturating_sub(1);
        self.selected = row.min(last);
        cx.notify();
    }
}

impl EventEmitter<()> for StartItem {}

impl Focusable for StartItem {
    fn focus_handle(&self, _cx: &App) -> FocusHandle {
        self.focus_handle.clone()
    }
}

impl Item for StartItem {
    type Event = ();

    fn tab_content_text(&self, _detail: usize, _cx: &App) -> SharedString {
        SharedString::from("Start")
    }

    fn include_in_nav_history() -> bool {
        false
    }

    fn handle_drop(
        &self,
        _active_pane: &Pane,
        dropped: &dyn Any,
        window: &mut Window,
        cx: &mut App,
    ) -> bool {
        open_dropped(&self.binary, dropped, window, cx)
    }
}

impl Render for StartItem {
    fn render(&mut self, window: &mut Window, cx: &mut Context<'_, Self>) -> impl IntoElement {
        let width = window.viewport_size().width;
        let Edges { left, right } = self.pane;
        let pane = width - left - right;
        let (left, right) = centring(width, left, pane);
        let available = pane - left - right - px(SIDE_PX * 2.0);
        let mut root = div()
            .id("start")
            .debug_selector(|| "start-item".to_owned())
            .track_focus(&self.focus_handle);
        let column = v_flex().w_full().items_center().gap_4();
        let binary = self.binary.read(cx);
        let column = if let Some(busy) = binary.busy() {
            let words = self.work.as_ref().map(|work| work.read(cx).load_words(cx));
            let (phase, percent) = words.unwrap_or_default();
            let reading = v_flex()
                .items_center()
                .gap_2()
                .child(Label::new(reading_label(busy)).color(Color::Muted))
                .child(
                    h_flex()
                        .gap_2()
                        .child(spinner())
                        .children(phase.map(|phase| {
                            Label::new(phase)
                                .size(LabelSize::Small)
                                .color(Color::Placeholder)
                        }))
                        .children(percent.map(|percent| gauge(Some(percent), cx))),
                );
            column.child(reading)
        } else {
            root = row_keys(root.key_context("StartItem"), cx)
                .on_action(cx.listener(|this, _: &menu::Confirm, window, cx| {
                    this.activate(window, cx);
                }))
                .on_key_down(cx.listener(|this, event: &KeyDownEvent, _, cx| {
                    this.open_by_digit(event, cx);
                }));
            let error = binary.load_error().map(|e| {
                Label::new(e.to_owned())
                    .size(LabelSize::Small)
                    .color(Color::Error)
            });
            column.children(error).child(self.launcher(available, cx))
        };
        let item = cx.entity().downgrade();
        let watch = watch_edges(move |edges, cx| {
            item.upgrade().is_some_and(|item| {
                item.update(cx, |item, _| {
                    std::mem::replace(&mut item.pane, edges) != edges
                })
            })
        });
        root.relative()
            .size_full()
            .bg(cx.theme().colors().editor_background)
            .child(watch)
            .child(
                div()
                    .id("start-scroll")
                    .size_full()
                    .overflow_y_scroll()
                    .child(
                        v_flex()
                            .min_h_full()
                            .w_full()
                            .items_center()
                            .justify_center()
                            .py_8()
                            .pl(px(SIDE_PX) + left)
                            .pr(px(SIDE_PX) + right)
                            .child(column),
                    ),
            )
    }
}

/// How far an element sits from the window's left and right edges, in logical pixels: a
/// start tab, or the title bar's children beside the window controls.
#[derive(Debug, Clone, Copy, PartialEq, Default)]
pub(crate) struct Edges {
    /// From the window's left edge to the element's.
    pub(crate) left: Pixels,
    /// From the element's right edge to the window's.
    pub(crate) right: Pixels,
}

/// Returns an empty layer over its parent that hands `keep` the parent's [`Edges`] as it
/// lays out, and draws the window again when `keep` says they moved.
///
/// # Arguments
///
/// * `keep` - Stores the edges, and returns whether they differ from those stored.
pub(crate) fn watch_edges(keep: impl Fn(Edges, &mut App) -> bool + 'static) -> impl IntoElement {
    canvas(
        move |bounds, window, cx| {
            let width = window.viewport_size().width;
            let edges = Edges {
                left: bounds.origin.x,
                right: width - bounds.right(),
            };
            if keep(edges, cx) {
                window.defer(cx, |window, _| window.refresh());
            }
        },
        |_, (), _, _| {},
    )
    .absolute()
    .size_full()
}

impl Edges {
    /// Where a start tab sits before it is laid out: right of the rail with no dock open, as
    /// in a window with no binary loaded, whose first frame is then centred already. A start
    /// tab beside an open dock, after a loaded binary's last tab closes, or in a split's
    /// right pane draws its first frame off by the dock or the pane left of it, and the
    /// frame its measure asks for centres it.
    const BESIDE_RAIL: Self = Self {
        left: px(WORKSPACE_LEFT_PX),
        right: px(0.0),
    };
}

/// Returns the highlighted row a new start tab begins on: the first binary opened before,
/// so Enter opens it, else Open File.
///
/// # Arguments
///
/// * `recent` - How many binaries were opened before.
const fn first_selected(recent: usize) -> usize {
    if recent > 0 { STARTS.len() } else { 0 }
}

/// Returns the padding to add left and right of the start column to centre it on the window.
///
/// The column then sits under the title-bar title rather than at the middle of the pane
/// beside the rail and docks; with no room for that, no padding, and it centres on the pane.
///
/// # Arguments
///
/// * `window` - Width of the window.
/// * `left` - Left edge of the pane, in the window.
/// * `pane` - Width of the pane.
fn centring(window: Pixels, left: Pixels, pane: Pixels) -> (Pixels, Pixels) {
    let shift = window / 2.0 - left - pane / 2.0;
    let pad = shift.abs() * 2.0;
    if pane - pad < px(COLUMN_PX + 2.0 * SIDE_PX) {
        return (px(0.0), px(0.0));
    }
    if shift < px(0.0) {
        (px(0.0), pad)
    } else {
        (pad, px(0.0))
    }
}
#[cfg(test)]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test; gpui::test hides each body in an undocumented fn"
)]
mod tests {
    use command_palette::CommandPalette;
    use gpui::{TestAppContext, px};

    use super::{COLUMN_PX, Edges, SIDE_PX, STARTS, StartItem, centring, first_selected};
    use crate::app_view::tests::{init, open};
    use crate::rows_panel::Rows as _;

    /// A new start tab highlights the first binary opened before, so Enter opens it, and
    /// Open File when none was.
    #[test]
    fn the_highlight_starts_on_the_first_recent_binary() {
        assert_eq!(first_selected(0), 0);
        assert_eq!(first_selected(1), STARTS.len());
        assert_eq!(first_selected(5), STARTS.len());
    }

    /// A new window's start tab is centred from its first frame: the edges it lays out at
    /// are the ones it assumed, so it asks for no second frame.
    ///
    /// # Panics
    ///
    /// Panics if the first frame measures other edges than the tab assumed.
    #[gpui::test]
    fn the_first_frame_is_centred_already(cx: &mut TestAppContext) {
        let app_state = init(cx);
        let (app, cx) = open(&app_state, cx);
        let start = app
            .workspace
            .read_with(cx, |workspace, cx| {
                workspace.active_item_as::<StartItem>(cx)
            })
            .unwrap();
        assert_eq!(
            start.read_with(cx, |start, _| start.pane),
            Edges::BESIDE_RAIL
        );
        cx.update(|window, cx| window.draw(cx).clear(cx));
        assert_eq!(
            start.read_with(cx, |start, _| start.pane),
            Edges::BESIDE_RAIL
        );
    }

    /// Enter and Down leave the hidden launcher alone until its rows return.
    #[gpui::test]
    fn loading_hides_the_launcher_keys_with_its_rows(cx: &mut TestAppContext) {
        let app_state = init(cx);
        let (app, cx) = open(&app_state, cx);
        cx.run_until_parked();
        let missing = std::env::temp_dir().join("borer-app-missing-start-file.exe");
        assert!(
            app.binary
                .update(cx, |binary, cx| binary.open_path(missing, cx))
        );
        cx.update(|window, cx| window.draw(cx).clear(cx));
        cx.simulate_keystrokes("enter down");
        assert!(!cx.did_prompt_for_paths());
        assert!(
            app.binary
                .read_with(cx, |binary, _| binary.busy().is_none())
        );
        cx.update(|window, cx| window.draw(cx).clear(cx));
        cx.simulate_keystrokes("enter");
        assert!(cx.did_prompt_for_paths());
    }

    /// Enter on an action row runs its action: the palette row opens the command palette.
    #[gpui::test]
    fn enter_on_an_action_row_runs_it(cx: &mut TestAppContext) {
        let app_state = init(cx);
        let (app, cx) = open(&app_state, cx);
        cx.run_until_parked();
        let start = app
            .workspace
            .read_with(cx, |workspace, cx| {
                workspace.active_item_as::<StartItem>(cx)
            })
            .unwrap();
        let palette = STARTS
            .iter()
            .position(|(_, label, _)| *label == "Open Command Palette")
            .unwrap();
        cx.update(|window, cx| {
            start.update(cx, |start, cx| {
                start.select(palette, cx);
                window.focus(&start.focus_handle, cx);
            });
        });
        cx.dispatch_action(menu::Confirm);
        cx.run_until_parked();
        let opened = app.workspace.read_with(cx, |workspace, cx| {
            workspace.active_modal::<CommandPalette>(cx).is_some()
        });
        assert!(opened);
    }

    /// The column centres on the window, beside a rail on the left or a dock on the right,
    /// and on the pane when it would not fit there.
    #[test]
    fn the_column_centres_on_the_window_when_it_fits() {
        assert_eq!(
            centring(px(1440.0), px(40.0), px(1400.0)),
            (px(0.0), px(40.0))
        );
        assert_eq!(
            centring(px(1440.0), px(0.0), px(1040.0)),
            (px(400.0), px(0.0))
        );
        assert_eq!(
            centring(px(1440.0), px(0.0), px(1440.0)),
            (px(0.0), px(0.0))
        );
        let tight = px(COLUMN_PX + 2.0 * SIDE_PX + 30.0);
        assert_eq!(centring(px(1440.0), px(1000.0), tight), (px(0.0), px(0.0)));
    }
}
