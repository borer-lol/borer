//! Delayed project dialogs and saves when the window moves on.

use gpui::{Entity, TestAppContext, VisualTestContext};

use super::{
    Binary, Edit, HELPER, binary, open, open_project, rename, renamed_and_saved, scratch, state,
    text_of, window,
};
use crate::binary::NO_BINARY;
use crate::history::Way;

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
