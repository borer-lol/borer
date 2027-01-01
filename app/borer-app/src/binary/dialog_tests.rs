//! Delayed project dialogs and saves when the window moves on.

use std::sync::Arc;

use gpui::{Entity, TestAppContext, VisualTestContext};

use borer_engine::analysis::edit::Edit;

use super::tests::{binary, open, open_project, rename, renamed_and_saved, state, text_of, window};
use super::{Binary, NO_BINARY};
use crate::app_view::tests::sample;
use crate::history::Way;
use crate::worker::tests::{HELPER, scratch, tiny_pe};

/// Changes the helper's name after a prompt was shown.
///
/// # Arguments
///
/// * `binary` - The document with a pending prompt.
/// * `name` - The new name.
/// * `cx` - The window context.
///
/// # Panics
///
/// Panics if the edit fails or does not leave unsaved changes.
fn edit_after_prompt(binary: &Entity<Binary>, name: &str, cx: &mut VisualTestContext) {
    let edit = Edit::Name {
        at: HELPER,
        name: name.to_owned(),
    };
    binary.update(cx, |b, cx| b.plan_and_commit(&[edit], cx));
    cx.run_until_parked();
    assert!(binary.read_with(cx, |b, _| b.is_unsaved()));
}

/// Opening a project over edits no project file holds asks first: Cancel keeps the
/// edits, Open replaces them with the project's.
///
/// # Panics
///
/// Panics if the project opens unasked, on Cancel, or not on Open.
#[gpui::test]
fn a_project_over_unsaved_edits_asks_first(cx: &mut TestAppContext) {
    let dir = scratch("unsaved");
    let (binary, cx) = binary(cx);
    let (_, project, edited) = renamed_and_saved(&binary, &dir, cx);
    let again = Edit::Name {
        at: HELPER,
        name: "renamed_again".to_owned(),
    };
    binary.update(cx, |binary, cx| binary.plan_and_commit(&[again], cx));
    cx.run_until_parked();
    let (unsaved, ..) = state(&binary, cx);
    assert_ne!(unsaved, edited);
    for (answer, want) in [("Cancel", unsaved), ("Open", edited)] {
        open_project(&binary, &project, cx);
        assert!(cx.has_pending_prompt(), "{answer}");
        cx.simulate_prompt_answer(answer);
        cx.run_until_parked();
        assert_eq!(state(&binary, cx).0, want, "{answer}");
    }
    std::fs::remove_dir_all(&dir).unwrap();
}

/// Opening another binary over edits no project file holds asks first: Cancel keeps the
/// edits and the binary, Save writes them to the project file and then opens, Discard
/// opens over them.
///
/// # Panics
///
/// Panics if the open goes unasked, Cancel drops the edits, or Save or Discard does not
/// open.
#[gpui::test]
fn opening_over_unsaved_edits_asks_save_discard_or_cancel(cx: &mut TestAppContext) {
    let dir = scratch("settle");
    let (binary, cx) = binary(cx);
    let window = window(cx);
    binary.update(cx, |binary, _| binary.set_window(window));
    let (exe, project, _) = renamed_and_saved(&binary, &dir, cx);
    let other = dir.join("other.exe");
    std::fs::write(&other, tiny_pe()).unwrap();
    let shown = |cx: &mut VisualTestContext| {
        binary.read_with(cx, |binary, _| binary.loaded().map(|l| l.path.clone()))
    };
    for answer in ["Cancel", "Save", "Discard"] {
        if shown(cx).as_deref() != Some(exe.as_path()) {
            open(&binary, &exe, cx);
        }
        let again = Edit::Name {
            at: HELPER,
            name: format!("before_{answer}"),
        };
        binary.update(cx, |binary, cx| binary.plan_and_commit(&[again], cx));
        cx.run_until_parked();
        let (edited, ..) = state(&binary, cx);
        open(&binary, &other, cx);
        assert!(cx.has_pending_prompt(), "{answer}");
        assert_eq!(shown(cx).as_deref(), Some(exe.as_path()), "{answer}");
        cx.simulate_prompt_answer(answer);
        cx.run_until_parked();
        let (want, kept) = match answer {
            "Cancel" => (exe.clone(), Some(edited)),
            _ => (other.clone(), None),
        };
        assert_eq!(shown(cx), Some(want), "{answer}");
        if let Some(edited) = kept {
            assert_eq!(state(&binary, cx).0, edited);
        }
        let saved = text_of(&project);
        assert_eq!(
            saved.contains("before_Save"),
            answer != "Cancel",
            "{answer}"
        );
    }
    std::fs::remove_dir_all(&dir).unwrap();
}

/// A path selected after reopening the same file belongs to the old document, even
/// when both documents started with the same project.
#[gpui::test]
fn save_as_cannot_write_a_reopened_binary(cx: &mut TestAppContext) {
    let dir = scratch("stale-save-as");
    let (binary, cx) = binary(cx);
    let (exe, project, _) = renamed_and_saved(&binary, &dir, cx);
    let before = text_of(&project);
    binary.update(cx, |b, cx| b.save_project(true, cx));
    assert!(cx.did_prompt_for_new_path());
    open(&binary, &exe, cx);
    open_project(&binary, &project, cx);
    edit_after_prompt(&binary, "new_document", cx);
    cx.simulate_new_path_selection(|_| Some(project.clone()));
    cx.run_until_parked();
    assert!(binary.read_with(cx, |b, _| b.is_unsaved()));
    assert_eq!(text_of(&project), before);
    std::fs::remove_dir_all(&dir).unwrap();
}

/// A pending Save As includes later edits but does not follow a project switch on
/// the same binary.
#[gpui::test]
fn save_as_follows_edits_but_not_project_opens(cx: &mut TestAppContext) {
    let dir = scratch("same-binary-save-as");
    let (binary, cx) = binary(cx);
    let (_, project, _) = renamed_and_saved(&binary, &dir, cx);
    let copy = dir.join("copy.json");
    binary.update(cx, |b, cx| {
        b.save_project(true, cx);
        b.step(Way::Undo, cx);
    });
    cx.run_until_parked();
    cx.simulate_new_path_selection(|_| Some(copy.clone()));
    cx.run_until_parked();
    let before = text_of(&copy);
    assert!(!before.contains("renamed_helper"));
    assert!(!binary.read_with(cx, |b, _| b.is_unsaved()));
    binary.update(cx, |b, cx| b.save_project(true, cx));
    open_project(&binary, &project, cx);
    cx.simulate_new_path_selection(|_| Some(copy.clone()));
    cx.run_until_parked();
    assert_eq!(text_of(&copy), before);
    assert_eq!(
        binary.read_with(cx, |b, _| b.project.clone()),
        Some(project)
    );
    std::fs::remove_dir_all(&dir).unwrap();
}

/// A late answer about unsaved edits cannot save or discard a new instance of
/// the same binary, even with the same edits.
#[gpui::test]
fn unsaved_answers_are_for_one_open_only(cx: &mut TestAppContext) {
    let dir = scratch("stale-settle");
    let (binary, cx) = binary(cx);
    let (exe, _, edited) = renamed_and_saved(&binary, &dir, cx);
    let window = window(cx);
    binary.update(cx, |b, _| b.set_window(window));
    open(&binary, &exe, cx);
    rename(&binary, cx);
    for answer in ["Save", "Discard"] {
        open(&binary, &exe, cx);
        assert!(cx.has_pending_prompt());
        binary.update(cx, Binary::close);
        open(&binary, &exe, cx);
        rename(&binary, cx);
        cx.simulate_prompt_answer(answer);
        cx.run_until_parked();
        assert!(!cx.did_prompt_for_new_path());
        assert_eq!(state(&binary, cx).0, edited, "{answer}");
        assert!(binary.read_with(cx, |b, _| b.is_unsaved()));
    }
    std::fs::remove_dir_all(&dir).unwrap();
}

/// Confirming a discard or replacement cannot throw away edits made after the prompt.
#[gpui::test]
fn discard_questions_do_not_cover_later_edits(cx: &mut TestAppContext) {
    let dir = scratch("new-edits");
    let (binary, cx) = binary(cx);
    let (exe, project, _) = renamed_and_saved(&binary, &dir, cx);
    let window = window(cx);
    binary.update(cx, |b, _| b.set_window(window));
    for answer in ["Discard", "Open"] {
        binary.update(cx, |b, cx| b.step(Way::Undo, cx));
        cx.run_until_parked();
        if answer == "Discard" {
            open(&binary, &exe, cx);
        } else {
            open_project(&binary, &project, cx);
        }
        assert!(cx.has_pending_prompt());
        edit_after_prompt(&binary, &format!("after_{answer}"), cx);
        let before = state(&binary, cx).0;
        cx.simulate_prompt_answer(answer);
        cx.run_until_parked();
        assert_eq!(state(&binary, cx).0, before, "{answer}");
    }
    std::fs::remove_dir_all(&dir).unwrap();
}

/// An authorized write may finish after close without continuing the old request.
#[gpui::test]
fn closing_during_a_save_drops_its_continuation(cx: &mut TestAppContext) {
    let dir = scratch("closed-save");
    let (binary, cx) = binary(cx);
    let (_, project, _) = renamed_and_saved(&binary, &dir, cx);
    let copy = dir.join("closed.json");
    binary.update(cx, |b, cx| {
        b.write_project(
            copy.clone(),
            |b, cx| b.set_status("continued".to_owned(), cx),
            cx,
        );
        b.close(cx);
    });
    cx.run_until_parked();
    assert_eq!(text_of(&copy), text_of(&project));
    assert!(binary.read_with(cx, |b, _| b.status() == NO_BINARY));
    std::fs::remove_dir_all(&dir).unwrap();
}

/// A pending Open cannot replace a fresh open of the same file. A new picker still works.
#[gpui::test]
fn a_binary_picker_belongs_to_one_open(cx: &mut TestAppContext) {
    let dir = scratch("pending-binary");
    let path = dir.join("binary.exe");
    std::fs::write(&path, tiny_pe()).unwrap();
    let (binary, cx) = binary(cx);
    open(&binary, &path, cx);
    binary.update(cx, Binary::prompt_open);
    open(&binary, &path, cx);
    let current = binary.read_with(cx, |b, _| b.loaded().unwrap().clone());
    let keeps_current = |cx: &mut VisualTestContext| {
        cx.simulate_path_prompt_response(|_| Some(vec![path.clone()]));
        cx.run_until_parked();
        binary.read_with(cx, |b, _| Arc::ptr_eq(b.loaded().unwrap(), &current))
    };
    assert!(keeps_current(cx));
    binary.update(cx, Binary::prompt_open);
    assert!(!keeps_current(cx));
    std::fs::remove_dir_all(&dir).unwrap();
}

/// A project picked, read or dropped before the binary reopens cannot replace the
/// fresh document's edits.
#[gpui::test]
fn pending_project_opens_stay_with_the_original_document(cx: &mut TestAppContext) {
    let dir = scratch("pending-project");
    let (binary, cx) = binary(cx);
    let (exe, project, edited) = renamed_and_saved(&binary, &dir, cx);
    let window = window(cx);
    open(&binary, &exe, cx);
    let fresh = binary.read_with(cx, |b, _| b.loaded().unwrap().clone());
    assert_ne!(fresh.fingerprint, edited);
    for read in [Binary::open_project, Binary::open_dropped] {
        open(&binary, &exe, cx);
        binary.update(cx, |b, cx| {
            read(b, project.clone(), window, cx);
            b.show_loaded(fresh.clone(), cx);
        });
        cx.run_until_parked();
        assert_eq!(state(&binary, cx).0, fresh.fingerprint);
        assert!(binary.read_with(cx, |b, _| b.project.is_none()));
    }
    binary.update(cx, |b, cx| b.prompt_open_project(window, cx));
    open(&binary, &exe, cx);
    cx.simulate_path_prompt_response(|_| Some(vec![project]));
    cx.run_until_parked();
    assert_eq!(state(&binary, cx).0, fresh.fingerprint);
    std::fs::remove_dir_all(&dir).unwrap();
}

/// If a dropped file turns out to be a binary, the delayed fallback must not replace
/// a document opened in the meantime. A fresh drop still opens the file.
#[gpui::test]
fn a_delayed_drop_cannot_replace_a_new_document(cx: &mut TestAppContext) {
    let dir = scratch("pending-drop");
    let path = dir.join("dropped.exe");
    std::fs::write(&path, tiny_pe()).unwrap();
    let (binary, cx) = binary(cx);
    let window = window(cx);
    let next = sample();
    binary.update(cx, |b, cx| {
        b.open_dropped(path.clone(), window, cx);
        b.show_loaded(next.clone(), cx);
    });
    cx.run_until_parked();
    assert!(binary.read_with(cx, |b, _| Arc::ptr_eq(b.loaded().unwrap(), &next)));
    binary.update(cx, |b, cx| b.open_dropped(path.clone(), window, cx));
    cx.run_until_parked();
    assert!(binary.read_with(cx, |b, _| b.loaded().unwrap().path == path));
    std::fs::remove_dir_all(&dir).unwrap();
}

/// A refusal from the old document cannot offer to force a project onto its replacement.
#[gpui::test]
fn stale_project_refusals_do_not_ask_to_force(cx: &mut TestAppContext) {
    let dir = scratch("stale-refusal");
    let (binary, cx) = binary(cx);
    let (_, project, _) = renamed_and_saved(&binary, &dir, cx);
    let window = window(cx);
    let original = binary.read_with(cx, |b, _| b.loaded().unwrap().clone());
    let other = sample();
    assert_ne!(original.identity, other.identity);
    let file = Arc::new(serde_json::from_str(&text_of(&project)).unwrap());
    let status = binary.update(cx, |b, cx| {
        b.show_loaded(other, cx);
        b.admit(project, file, false, window, cx);
        b.show_loaded(original, cx);
        b.status().to_owned()
    });
    cx.run_until_parked();
    assert!(!cx.has_pending_prompt());
    assert_eq!(state(&binary, cx).2, status);
    std::fs::remove_dir_all(&dir).unwrap();
}

/// A file dialog error reaches the requesting document but not a later open of it.
#[gpui::test]
fn a_delayed_dialog_error_stays_with_its_document(cx: &mut TestAppContext) {
    let (binary, cx) = binary(cx);
    binary.update(cx, |b, cx| b.show_loaded(sample(), cx));
    for reopen in [true, false] {
        let (send, answer) = futures::channel::oneshot::channel();
        binary.update(cx, |b, cx| {
            b.on_dialog(answer, |_, _: std::path::PathBuf, _| {}, cx);
            if reopen {
                b.show_loaded(sample(), cx);
            }
        });
        let before = state(&binary, cx).2;
        send.send(Err(anyhow::anyhow!("unavailable"))).unwrap();
        cx.run_until_parked();
        let after = state(&binary, cx).2;
        if reopen {
            assert_eq!(after, before);
        } else {
            assert_eq!(after, "file dialog failed: unavailable");
        }
    }
}

/// A failed write reports the error only in the document that requested it.
#[gpui::test]
fn failed_saves_do_not_change_a_replacement_document_status(cx: &mut TestAppContext) {
    let dir = scratch("stale-write");
    let (binary, cx) = binary(cx);
    renamed_and_saved(&binary, &dir, cx);
    let status = binary.update(cx, |b, cx| {
        b.save_to(dir.clone(), cx);
        b.show_loaded(sample(), cx);
        b.status().to_owned()
    });
    cx.run_until_parked();
    assert_eq!(state(&binary, cx).2, status);
    binary.update(cx, |b, cx| b.save_to(dir.clone(), cx));
    cx.run_until_parked();
    assert!(state(&binary, cx).2.starts_with("project not saved"));
    std::fs::remove_dir_all(&dir).unwrap();
}
