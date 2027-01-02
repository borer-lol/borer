//! Jumps folded on the tree before it is printed.
//!
//! The structurer writes every block after its label and joins its
//! structures with explicit jumps, so its text holds a `goto` wherever two
//! paths meet. [`fold_jumps`] rewrites the tree until no rule applies. A jump
//! to where control goes anyway is dropped. A jump out of a loop or a
//! `switch` is `break`, and one to a loop's next round `continue`. A
//! conditional jump over a run is an `if` around the run ("No More Gotos",
//! NDSS 2015). The statements between a structure and the label its arms
//! jump to move into the arms that fall into them, copied when several do:
//! the tail a compiler merged, written apart again ("SAILR", USENIX
//! Security 2024). A block one jump reaches moves to that jump, and a short
//! tail that returns is copied to every jump that reaches it. A run a later
//! jump goes back to is a loop. A jump to a jump goes to its label.
//!
//! Every rule keeps the paths of the tree: each statement runs on exactly
//! the paths it ran on before, so the moves and copies change the text, not
//! what it does. A call the binary never returns from ends its path, as the
//! structure check reads it ([`crate::analysis::functions::call_ends_path`]),
//! but only the call that ends its block, which is the one a label or the
//! end of its list follows, and never a stack protector's failure call,
//! which the text leaves out once the protector's check is folded. A line
//! the tree could not read is taken to make every jump it spells.

use std::collections::{BTreeMap, BTreeSet};

use super::wrap::{count, each, jumps, lists, weighs};
use super::{
    Arm, ArmBody, Body, CaseLabel, Else, Expr, ExprKind, Label, LitKind, Stmt, StmtKind, UnOp,
};
use early::flattens;
use hoist::lifts;
pub(in crate::analysis::decompile) use hoist::{
    raw_taken, raw_writes, register_names, visit as visit_expr,
};
use moves::relocate;
use rejoin::{rejoins, same};

mod early;
mod hoist;
mod moves;
mod rejoin;

/// Most rounds of the rules one body gets.
const ROUNDS: usize = 256;

/// Most statements a tail copied to every jump that reaches it may hold.
const TAIL_MAX: usize = 8;

/// Copies of tails one body may get per jump it holds before the fold.
///
/// A copied tail may jump on, at most to six places in [`TAIL_MAX`]
/// statements, so a chain of tails multiplies its copies per level. Two
/// levels take at most seven copies for each jump, which always fits.
const COPIES_PER_JUMP: usize = 16;

/// Copies of tails any body may get, however few jumps it holds.
const COPIES_MIN: usize = 256;

/// Most statements a run copied into several arms may hold.
const SINK_MAX: usize = 4;

/// Most statements a run moved whole into one arm may hold.
const RUN_MAX: usize = 400;

/// Folds the jumps of a body.
///
/// The rules that change one statement list run first, innermost list
/// first. The rules that move code run when those find nothing, one change
/// a round, so each sees the tree the last one left, the cheapest first:
/// moving a block or a run whole, then copying a short tail or a run into
/// several arms, then lifting a jump an arm ends with past the run it
/// skips, then returning from a loop where it breaks to a `return`,
/// then moving a statement both arms of an `if` end with after it, then
/// writing a loop, then flipping a loop's last test. The rounds stop when
/// the request is cancelled ([`crate::cancel::Cancel::raised`]), leaving
/// the jumps folded so far. A tail whose copies would pass the body's bound
/// ([`COPIES_PER_JUMP`]) stays where it is, reached by its jumps. Where that
/// leaves more jumps than there were before a tail that jumps on was first
/// copied, the fold goes on from there and copies none ([`Onward`]).
///
/// A rule that changes the tree says so, and the round ends there, so a
/// rule that runs sees the tree the round began with: the two relocating
/// rules share one survey of it ([`moves::Survey`]), the copying sink runs
/// only when the moving one left a run for it ([`Sink::Whole`]), and the
/// names taken by address are read only when [`hoist::lifts`] runs
/// ([`hoist::taken`]).
///
/// # Arguments
///
/// * `body` - The structured body, rewritten in place.
/// * `ends` - The start addresses of the blocks that end in a call the
///   binary never returns from.
/// * `tails` - Whether a tail ending in `return <expr>` is copied to every
///   jump that reaches it or written once where that leaves no more jumps.
pub(in crate::analysis::decompile) fn fold_jumps(
    body: &mut Body,
    ends: &BTreeSet<u64>,
    tails: Tails,
) {
    let valued = match tails {
        Tails::Copied => Valued::Ignored,
        Tails::Once => Valued::Watched,
    };
    let mut copies = Copies::of(goto_count(&body.stmts));
    let Some(mut fork) = fold_rounds(body, ends, Tails::Copied, ROUNDS, &mut copies, valued) else {
        return;
    };
    let mut once = Body {
        stmts: fork.stmts,
        prov: std::mem::take(&mut body.prov),
    };
    let copies = &mut fork.copies;
    fold_rounds(
        &mut once,
        ends,
        Tails::Once,
        fork.rounds,
        copies,
        Valued::Ignored,
    );
    fold_rounds(
        &mut once,
        ends,
        Tails::Copied,
        ROUNDS,
        copies,
        Valued::Ignored,
    );
    if goto_count(&once.stmts) <= goto_count(&body.stmts) {
        *body = once;
    } else {
        body.prov = once.prov;
    }
}

/// The copies of tails a fold may still make.
#[derive(Debug, Clone)]
struct Copies {
    /// How many are left.
    left: usize,
    /// What becomes of the tails that jump on.
    onward: Onward,
}

/// What a fold does with a tail that jumps on from two places or more.
///
/// Each copy brings those jumps along. A later copy may fill them, and where
/// none does the body ends with more jumps than it had.
#[derive(Debug, Clone)]
enum Onward {
    /// It is copied, and none was yet.
    Watched,
    /// It is copied. The statements as they were before the first copy, and
    /// the copies left then ([`Copies::left`]).
    Copied(Vec<Stmt>, usize),
    /// It stays where it is.
    Stays,
}

impl Copies {
    /// Returns the copies a body may get.
    ///
    /// # Arguments
    ///
    /// * `jumps` - The jumps it holds, not folded yet.
    const fn of(jumps: usize) -> Self {
        Self {
            left: jumps
                .saturating_mul(COPIES_PER_JUMP)
                .saturating_add(COPIES_MIN),
            onward: Onward::Watched,
        }
    }

    /// Puts the statements and the copies left back to before the first copy
    /// of a tail that jumps on, when they hold more jumps now, and copies no
    /// more of them.
    ///
    /// # Arguments
    ///
    /// * `list` - The body's statements.
    ///
    /// # Returns
    ///
    /// Whether they were put back.
    fn undo(&mut self, list: &mut Vec<Stmt>) -> bool {
        match std::mem::replace(&mut self.onward, Onward::Stays) {
            Onward::Copied(before, left) if goto_count(&before) < goto_count(list) => {
                *list = before;
                self.left = left;
                true
            }
            kept @ (Onward::Watched | Onward::Copied(..) | Onward::Stays) => {
                self.onward = kept;
                false
            }
        }
    }
}

/// The tree where a fold first copied a tail ending in `return <expr>`.
///
/// A fold that writes such tails once runs the same rounds up to there, so
/// it goes on from this tree instead of folding the body from its start.
#[derive(Debug)]
struct Fork {
    /// The statements before the copy.
    stmts: Vec<Stmt>,
    /// The rounds left, the one that copied included.
    rounds: usize,
    /// The copies of tails left before that one.
    copies: Copies,
}

/// What becomes of the tree a tail ending in `return <expr>` is first
/// copied in.
#[derive(Debug)]
enum Valued {
    /// Nothing asks for it.
    Ignored,
    /// It is kept when such a tail is copied.
    Watched,
    /// The statements as they were before the first copy, and the copies
    /// left then.
    Copied(Vec<Stmt>, Copies),
}

/// Runs the rules of [`fold_jumps`] until none applies or the rounds are
/// spent.
///
/// When no label is referenced, only the local rules, dropping
/// labels, hoisting common statements and flipping loop tests can apply.
///
/// # Arguments
///
/// * `body` - The structured body, rewritten in place.
/// * `ends` - The blocks that end in a call that never returns.
/// * `tails` - Whether a tail ending in `return <expr>` is copied.
/// * `rounds` - The most rounds to run.
/// * `copies` - The copies of tails left, lowered by those made.
/// * `valued` - Whether the tree before the first such copy is wanted.
///
/// # Returns
///
/// That tree, or `None` when it is not wanted or no such tail was copied.
fn fold_rounds(
    body: &mut Body,
    ends: &BTreeSet<u64>,
    tails: Tails,
    rounds: usize,
    copies: &mut Copies,
    mut valued: Valued,
) -> Option<Fork> {
    let mut copied_at = None;
    for left in (1..=rounds).rev() {
        if crate::cancel::Cancel::raised() {
            break;
        }
        let mut refs = BTreeMap::new();
        let mut handlers = BTreeSet::new();
        let mut has_labels = false;
        let mut has_else = false;
        let mut has_continue = false;
        for s in &body.stmts {
            each(s, &mut |x| {
                jumps(x, &mut refs);
                has_labels |= matches!(x.kind, StmtKind::Label(_));
                has_continue |= matches!(x.kind, StmtKind::Continue);
                has_else |= matches!(
                    x.kind,
                    StmtKind::If {
                        other: Some(Else::Block(_)),
                        ..
                    }
                );
                if let StmtKind::Comment(text) = &x.kind
                    && let Some(comment) = text.strip_prefix(' ')
                {
                    handlers.extend(
                        crate::analysis::decompile::tidy::handler_addresses(comment)
                            .filter_map(|hex| u64::from_str_radix(hex, 16).ok()),
                    );
                }
            });
        }
        for va in handlers {
            *refs.entry(Label(va)).or_default() += 1;
        }
        let facts = Facts {
            refs,
            ends,
            sets: &body.prov,
        };
        let stmts = &mut body.stmts;
        let named = !facts.refs.is_empty();
        let mut changed = walk(stmts, &mut |list, cx| local(list, cx, &facts))
            || has_labels && each_list(stmts, &mut |list| drop_labels(list, &facts.refs));
        if !changed && named {
            let mut surveyed = None;
            let mut copies_wait = false;
            changed = thread(stmts)
                || relocate(stmts, &facts, None, &mut valued, &mut surveyed, copies)
                || walk(stmts, &mut |list, cx| {
                    sinks(list, cx, &facts, &mut Sink::Whole(&mut copies_wait))
                })
                || relocate(
                    stmts,
                    &facts,
                    Some(tails),
                    &mut valued,
                    &mut surveyed,
                    copies,
                )
                || copies_wait
                    && walk(stmts, &mut |list, cx| {
                        sinks(list, cx, &facts, &mut Sink::Copied)
                    })
                || {
                    let taken = hoist::taken(stmts);
                    walk(stmts, &mut |list, cx| lifts(list, cx, &facts, &taken))
                }
                || each_list(stmts, &mut |list| leaves(list));
        }
        let changed = changed
            || has_else && each_list(stmts, &mut hoists)
            || named && has_labels && each_list(stmts, &mut |list| loops(list, &facts))
            || has_continue && walk(stmts, &mut |list, cx| flips(list, cx));
        if copied_at.is_none() && matches!(valued, Valued::Copied(..)) {
            copied_at = Some(left);
        }
        if !changed && !copies.undo(&mut body.stmts) {
            break;
        }
    }
    copies.undo(&mut body.stmts);
    match (valued, copied_at) {
        (Valued::Copied(stmts, copies), Some(rounds)) => Some(Fork {
            stmts,
            rounds,
            copies,
        }),
        (Valued::Copied(..) | Valued::Ignored | Valued::Watched, _) => None,
    }
}

/// What the fold does with a short tail that ends in `return <expr>`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::analysis::decompile) enum Tails {
    /// Copies it to every jump that reaches it, as any short tail that
    /// returns.
    Copied,
    /// Leaves it written once, reached by the jumps.
    Once,
}

/// Returns how many `goto` statements a list holds, guarded ones included.
///
/// # Arguments
///
/// * `list` - The statements.
fn goto_count(list: &[Stmt]) -> usize {
    count(list, &|s| matches!(s.kind, StmtKind::Goto(_)))
}

/// What the rules read besides the statements.
struct Facts<'f> {
    /// How many jumps name each label, those of raw lines included, and
    /// one more for each handler an unwrapped guarded region's comment
    /// names, which only the runtime enters
    /// ([`crate::analysis::decompile::tidy::handler_labels`]).
    refs: BTreeMap<Label, usize>,
    /// The start addresses of the blocks that end in a call the binary
    /// never returns from.
    ends: &'f BTreeSet<u64>,
    /// The addresses each provenance id stands for.
    sets: &'f [Vec<u64>],
}

/// What surrounds a statement list.
#[derive(Debug, Clone, Default)]
struct Cx {
    /// Where falling off the list's end goes before anything runs; no
    /// label when the end goes to the next `case` or the function's caller.
    after: Lead,
    /// The loops, switches and guarded regions around the list, innermost
    /// last.
    frames: Vec<Frame>,
}

/// Where control goes from a point before anything runs.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
struct Lead {
    /// The labels it passes.
    labels: Vec<Label>,
    /// The label of the jump it then makes at once, when the next
    /// statement is a `goto`.
    jump: Option<Label>,
    /// Whether it then starts the innermost loop's next round, as falling
    /// off the end of a loop's body does.
    round: bool,
}

impl Lead {
    /// Tells whether going on from the point ends at a label, through its
    /// labels or its one jump.
    ///
    /// # Arguments
    ///
    /// * `l` - The label.
    fn reaches(&self, l: Label) -> bool {
        self.labels.contains(&l) || self.jump == Some(l)
    }
}

/// A loop, `switch` or guarded region around a statement list.
#[derive(Debug, Clone)]
struct Frame {
    /// Its place in a walk of the tree, which tells two frames apart.
    id: usize,
    /// What it is.
    kind: Kind,
    /// Where leaving it goes before anything runs.
    exit: Lead,
    /// For a loop, the labels a `continue` reaches running nothing: its
    /// body's last ones, and those before a `while`.
    next: Vec<Label>,
}

/// The kinds of [`Frame`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Kind {
    /// A loop: `break` and `continue` are its.
    Loop,
    /// A `switch`: `break` is its.
    Switch,
    /// A `try` or `__try`: code may not move across its edge, where the
    /// handlers and termination handlers run.
    Try,
}

/// Calls `f` on every statement list of the tree, innermost first, with
/// what surrounds each.
///
/// # Arguments
///
/// * `list` - The statements.
/// * `f` - The rule run on each list, telling whether it changed it.
///
/// # Returns
///
/// Whether any call changed its list.
fn walk(list: &mut Vec<Stmt>, f: &mut dyn FnMut(&mut Vec<Stmt>, &Cx) -> bool) -> bool {
    visit(list, &Cx::default(), &mut 0, f)
}

/// Calls `f` on every statement list of the tree in [`walk`]'s order,
/// innermost first, for the rules that do not read what surrounds a list.
///
/// # Arguments
///
/// * `list` - The statements.
/// * `f` - The rule run on each list, telling whether it changed it.
///
/// # Returns
///
/// Whether any call changed its list.
fn each_list(list: &mut Vec<Stmt>, f: &mut dyn FnMut(&mut Vec<Stmt>) -> bool) -> bool {
    let mut changed = false;
    for s in list.iter_mut() {
        for body in lists(s) {
            changed |= each_list(body, f);
        }
    }
    changed | f(list)
}

/// [`walk`] from one list, with what surrounds it and the frames numbered
/// so far.
///
/// # Arguments
///
/// * `list` - The statements.
/// * `cx` - What surrounds them.
/// * `ids` - The frames numbered so far.
/// * `f` - The rule run on each list.
///
/// # Returns
///
/// Whether any call changed its list.
fn visit(
    list: &mut Vec<Stmt>,
    cx: &Cx,
    ids: &mut usize,
    f: &mut dyn FnMut(&mut Vec<Stmt>, &Cx) -> bool,
) -> bool {
    let mut changed = false;
    for k in 0..list.len() {
        let after = || lead(list, k + 1, &cx.after);
        *ids += 1;
        let inside = |kind: Kind, exit: Lead, next: Vec<Label>, after: Lead| {
            let mut frames = cx.frames.clone();
            frames.push(Frame {
                id: *ids,
                kind,
                exit,
                next,
            });
            Cx { after, frames }
        };
        let inner = match &list[k].kind {
            StmtKind::If { .. } | StmtKind::Block(_) => Cx {
                after: after(),
                frames: cx.frames.clone(),
            },
            StmtKind::While { body, .. } => {
                let mut next = trailing(body);
                next.extend(labels_before(list, k));
                let end = round(&next);
                inside(Kind::Loop, after(), next, end)
            }
            StmtKind::DoWhile { body, .. } | StmtKind::For { body, .. } => {
                let next = trailing(body);
                let end = round(&next);
                inside(Kind::Loop, after(), next, end)
            }
            StmtKind::Switch { .. } => inside(Kind::Switch, after(), Vec::new(), Lead::default()),
            StmtKind::Try { .. } => inside(Kind::Try, Lead::default(), Vec::new(), after()),
            StmtKind::Expr(_)
            | StmtKind::Return(_)
            | StmtKind::Goto(_)
            | StmtKind::Label(_)
            | StmtKind::Break
            | StmtKind::Continue
            | StmtKind::Guard { .. }
            | StmtKind::Comment(_)
            | StmtKind::Asm(_)
            | StmtKind::Blank
            | StmtKind::Raw(_) => continue,
        };
        for body in lists(&mut list[k]) {
            changed |= visit(body, &inner, ids, f);
        }
    }
    changed | f(list, cx)
}

/// Where falling off the end of a loop's body goes: its next round, through
/// the labels a `continue` reaches.
///
/// # Arguments
///
/// * `next` - Those labels.
///
/// # Returns
///
/// The lead of the body's end.
fn round(next: &[Label]) -> Lead {
    Lead {
        labels: next.to_vec(),
        jump: None,
        round: true,
    }
}

/// Tells whether a statement runs nothing: a blank line or a comment.
///
/// # Arguments
///
/// * `s` - The statement.
fn idle(s: &Stmt) -> bool {
    matches!(s.kind, StmtKind::Blank | StmtKind::Comment(_))
}

/// Returns the last statement of a list that runs something.
///
/// # Arguments
///
/// * `list` - The statements.
///
/// # Returns
///
/// The statement, or `None` when nothing in the list runs: it is empty or
/// holds only blank lines and comments.
fn closing(list: &[Stmt]) -> Option<&Stmt> {
    list.iter().rfind(|x| !idle(x))
}

/// Returns the indices of the last two statements that run something.
///
/// # Arguments
///
/// * `list` - The statements.
///
/// # Returns
///
/// The indices in source order, or `None` if fewer than two remain.
fn last_two(list: &[Stmt]) -> Option<(usize, usize)> {
    let mut code = (0..list.len()).rev().filter(|&k| !idle(&list[k]));
    let last = code.next()?;
    Some((code.next()?, last))
}

/// Returns where control goes from position `k` of a list before running
/// anything.
///
/// # Arguments
///
/// * `list` - The statements.
/// * `k` - The position, the list's length for its end.
/// * `after` - Where the list's end goes.
fn lead(list: &[Stmt], k: usize, after: &Lead) -> Lead {
    let mut out = Lead::default();
    for s in list.get(k..).unwrap_or(&[]) {
        if let StmtKind::Label(l) = s.kind {
            out.labels.push(l);
        } else if let StmtKind::Goto(l) = s.kind {
            out.jump = Some(l);
            return out;
        } else if !idle(s) {
            return out;
        }
    }
    out.labels.extend_from_slice(&after.labels);
    out.jump = after.jump;
    out.round = after.round;
    out
}

/// Returns the labels right before position `k` of a list, with nothing
/// that runs between them and it.
///
/// # Arguments
///
/// * `list` - The statements.
/// * `k` - The position.
fn labels_before(list: &[Stmt], k: usize) -> Vec<Label> {
    list.get(..k)
        .unwrap_or(&[])
        .iter()
        .rev()
        .filter(|s| !idle(s))
        .map_while(|s| {
            if let StmtKind::Label(l) = s.kind {
                Some(l)
            } else {
                None
            }
        })
        .collect()
}

/// Returns the labels at the end of a list, with nothing that runs after
/// them.
///
/// # Arguments
///
/// * `list` - The statements.
fn trailing(list: &[Stmt]) -> Vec<Label> {
    labels_before(list, list.len())
}

/// Tells whether a run holds a label, nested ones included, which a jump
/// may enter by and a copy would repeat.
///
/// # Arguments
///
/// * `run` - The statements.
fn labelled(run: &[Stmt]) -> bool {
    weighs(run, 1, &|s| {
        usize::from(matches!(s.kind, StmtKind::Label(_)))
    })
}

/// Counts the statements of a run that print, nested ones included.
///
/// # Arguments
///
/// * `run` - The statements.
fn size(run: &[Stmt]) -> usize {
    count(run, &|s| !idle(s))
}

/// Tells whether a run holds more than `n` statements that print, nested
/// ones included: `size(run) > n`, counted no further than that.
///
/// # Arguments
///
/// * `run` - The statements.
/// * `n` - The size the run must pass.
fn larger(run: &[Stmt], n: usize) -> bool {
    weighs(run, n.saturating_add(1), &|s| usize::from(!idle(s)))
}

/// Calls `f` on every jump of a run at the run's own level: not inside a
/// loop the run opens, nor, with `switches`, inside a `switch` it opens.
///
/// # Arguments
///
/// * `list` - The statements.
/// * `switches` - Whether a `switch` the run opens ends the level, as it
///   does for `break`.
/// * `f` - The visitor, given each statement that is a jump, a guarded
///   one, or a raw line that may hold one.
fn level(list: &[Stmt], switches: bool, f: &mut dyn FnMut(&Stmt)) {
    for s in list {
        match &s.kind {
            StmtKind::If { then, other, .. } => {
                level(then, switches, f);
                match other {
                    None => {}
                    Some(Else::Block(b)) => level(b, switches, f),
                    Some(Else::If(next)) => level(std::slice::from_ref(next), switches, f),
                }
            }
            StmtKind::Block(b) => level(b, switches, f),
            StmtKind::Try { body, handlers, .. } => {
                level(body, switches, f);
                for h in handlers {
                    level(&h.body, switches, f);
                }
            }
            StmtKind::Switch { arms, .. } if !switches => {
                for a in arms {
                    match &a.body {
                        ArmBody::Inline(x) => level(std::slice::from_ref(x), switches, f),
                        ArmBody::Block(b) => level(b, switches, f),
                    }
                }
            }
            StmtKind::Guard { .. }
            | StmtKind::Goto(_)
            | StmtKind::Break
            | StmtKind::Continue
            | StmtKind::Return(_)
            | StmtKind::Raw(_) => f(s),
            StmtKind::Expr(_)
            | StmtKind::Label(_)
            | StmtKind::While { .. }
            | StmtKind::DoWhile { .. }
            | StmtKind::For { .. }
            | StmtKind::Switch { .. }
            | StmtKind::Comment(_)
            | StmtKind::Asm(_)
            | StmtKind::Blank => {}
        }
    }
}

/// Tells whether a run breaks or continues at its own level, so the words
/// would leave or repeat another loop wherever the run moves.
///
/// # Arguments
///
/// * `list` - The statements.
fn loose(list: &[Stmt]) -> bool {
    let mut found = breaks(list);
    level(list, false, &mut |s| found |= says(s, &StmtKind::Continue));
    found
}

/// Tells whether a statement is a `break` or a `continue`, alone or
/// guarded, or a raw line whose text may hold that word.
///
/// # Arguments
///
/// * `s` - The statement.
/// * `kind` - [`StmtKind::Break`] or [`StmtKind::Continue`].
fn says(s: &Stmt, kind: &StmtKind) -> bool {
    if let StmtKind::Raw(text) = &s.kind {
        return text.contains(if *kind == StmtKind::Break {
            "break"
        } else {
            "continue"
        });
    }
    word(s) == Some(kind)
}

/// Returns the jump a statement makes, alone or under a guard.
///
/// # Arguments
///
/// * `s` - The statement.
///
/// # Returns
///
/// The `goto`, `break`, `continue` or `return`, or `None` for any other
/// statement.
fn word(s: &Stmt) -> Option<&StmtKind> {
    let k = match &s.kind {
        StmtKind::Guard { then, .. } => &then.kind,
        other => other,
    };
    matches!(
        k,
        StmtKind::Goto(_) | StmtKind::Break | StmtKind::Continue | StmtKind::Return(_)
    )
    .then_some(k)
}

/// Returns the label a statement jumps to, alone or under a guard.
///
/// # Arguments
///
/// * `s` - The statement.
fn target(s: &Stmt) -> Option<Label> {
    match word(s) {
        Some(StmtKind::Goto(l)) => Some(*l),
        Some(_) | None => None,
    }
}

#[cfg(test)]
thread_local! {
    /// How many times [`stops`] ran on this thread: a test's evidence that
    /// a walk reads each statement a bounded number of times.
    static STOPS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Tells whether control never runs past statement `k` of a list.
///
/// It jumps, returns, loops forever, calls what never comes back, or is a
/// `switch` with a `default` that no arm breaks out of or falls out of.
///
/// # Arguments
///
/// * `list` - The statements.
/// * `k` - The statement's position.
/// * `f` - The facts: which blocks end in a call that never returns.
fn stops(list: &[Stmt], k: usize, f: &Facts<'_>) -> bool {
    #[cfg(test)]
    STOPS.with(|n| n.set(n.get() + 1));
    let Some(s) = list.get(k) else {
        return false;
    };
    match &s.kind {
        StmtKind::Goto(_) | StmtKind::Return(_) | StmtKind::Break | StmtKind::Continue => true,
        StmtKind::If {
            then,
            other: Some(other),
            ..
        } => {
            ends(then, f)
                && match other {
                    Else::Block(b) => ends(b, f),
                    Else::If(next) => stops(std::slice::from_ref(next), 0, f),
                }
        }
        StmtKind::Block(b) => ends(b, f),
        StmtKind::While { body, .. } => forever(s) && !breaks(body),
        StmtKind::Switch { arms, .. } => {
            switch_stops(arms, || arms.last().is_some_and(|a| ends(arm_body(a), f)))
        }
        StmtKind::Expr(e) => {
            let block = usize::try_from(s.prov.0)
                .ok()
                .and_then(|p| f.sets.get(p))
                .and_then(|set| set.first());
            let last = list
                .get(k + 1..)
                .unwrap_or(&[])
                .iter()
                .find(|x| !idle(x))
                .is_none_or(|x| matches!(x.kind, StmtKind::Label(_)));
            last && block.is_some_and(|b| f.ends.contains(b)) && calls_out(e)
        }
        StmtKind::If { other: None, .. }
        | StmtKind::Label(_)
        | StmtKind::Guard { .. }
        | StmtKind::DoWhile { .. }
        | StmtKind::For { .. }
        | StmtKind::Try { .. }
        | StmtKind::Comment(_)
        | StmtKind::Asm(_)
        | StmtKind::Blank
        | StmtKind::Raw(_) => false,
    }
}

/// Tells whether control never runs past a `switch`: it has a `default`,
/// no arm breaks out of it, and its last arm ends.
///
/// # Arguments
///
/// * `arms` - The `switch`'s arms.
/// * `last` - Tells whether control never falls off the end of the last
///   arm, asked only when the rest holds.
fn switch_stops(arms: &[Arm], last: impl FnOnce() -> bool) -> bool {
    arms.iter().any(|a| a.labels.contains(&CaseLabel::Default))
        && !arms.iter().any(|a| breaks(arm_body(a)))
        && last()
}

/// Counts the places control falls out of a `switch` ([`fallouts`]).
///
/// # Arguments
///
/// * `arms` - The `switch`'s arms.
/// * `last` - Whether control never falls off the end of the last arm.
fn switch_fallouts(arms: &[Arm], last: bool) -> usize {
    let default = arms.iter().any(|a| a.labels.contains(&CaseLabel::Default));
    match arms
        .iter()
        .map(|a| own_breaks(arm_body(a)))
        .sum::<Option<usize>>()
    {
        Some(n) if default => n + usize::from(!last),
        Some(_) | None => 0,
    }
}

/// Tells whether a run breaks at its own level, a raw line whose text may
/// break included.
///
/// # Arguments
///
/// * `list` - The statements.
fn breaks(list: &[Stmt]) -> bool {
    own_breaks(list) != Some(0)
}

/// Counts the `break`s of a run at its own level, guarded ones included.
///
/// # Arguments
///
/// * `list` - The statements.
///
/// # Returns
///
/// The count, or `None` when a line the tree could not read may break too,
/// which no count can hold.
fn own_breaks(list: &[Stmt]) -> Option<usize> {
    let (mut n, mut hidden) = (0, false);
    level(list, true, &mut |x| {
        n += usize::from(word(x) == Some(&StmtKind::Break));
        hidden |= matches!(x.kind, StmtKind::Raw(_)) && says(x, &StmtKind::Break);
    });
    (!hidden).then_some(n)
}

/// Tells whether an expression statement is a call, its result assigned or
/// not, other than a stack protector's failure call.
///
/// # Arguments
///
/// * `e` - The statement's expression.
fn calls_out(e: &Expr) -> bool {
    let value = if let ExprKind::Assign(_, _, v) = &e.kind {
        v
    } else {
        e
    };
    if !matches!(value.kind, ExprKind::Call(..)) {
        return false;
    }
    let mut line = String::new();
    super::print::expr(e, &mut line);
    line.push(';');
    crate::analysis::decompile::canary::fail_callee(&line).is_none()
}

/// Tells whether control never falls off the end of a list.
///
/// # Arguments
///
/// * `list` - The statements.
/// * `f` - The facts.
fn ends(list: &[Stmt], f: &Facts<'_>) -> bool {
    list.iter()
        .rposition(|s| !idle(s))
        .is_some_and(|k| stops(list, k, f))
}

/// Tells whether a statement is a loop only a jump leaves, `while (1)`.
///
/// # Arguments
///
/// * `s` - The statement.
fn forever(s: &Stmt) -> bool {
    matches!(&s.kind, StmtKind::While { cond, .. }
        if matches!(&cond.kind, ExprKind::Lit(l) if l.kind == LitKind::Int && l.text == "1"))
}

/// Returns the condition that holds when `cond` does not.
///
/// # Arguments
///
/// * `cond` - The condition.
fn negate(cond: &Expr) -> Expr {
    let mut text = String::new();
    super::print::expr(cond, &mut text);
    super::build::expression(
        &crate::analysis::decompile::rewrite::invert_condition(&text),
        cond.prov,
    )
}

/// Tells whether evaluating an expression does anything beyond its value:
/// a call, text that may be one, an assignment, or an increment or
/// decrement, so dropping it would drop that effect.
///
/// # Arguments
///
/// * `e` - The expression.
fn has_effect(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Call(..)
        | ExprKind::Raw(_)
        | ExprKind::Assign(..)
        | ExprKind::Postfix(..)
        | ExprKind::Unary(UnOp::PreInc | UnOp::PreDec, _) => true,
        ExprKind::Lit(_) | ExprKind::Name(_) => false,
        ExprKind::Unary(_, a)
        | ExprKind::Cast(_, a)
        | ExprKind::Paren(a)
        | ExprKind::Member { base: a, .. } => has_effect(a),
        ExprKind::Binary(_, a, b) | ExprKind::Index(a, b) => has_effect(a) || has_effect(b),
        ExprKind::Cond(a, b, c) => has_effect(a) || has_effect(b) || has_effect(c),
    }
}

/// Runs the rules that change one statement list in place.
///
/// They write a lone jump under an `if` as a guard, jumps out of loops and
/// switches as `break` and `continue`, and drop jumps to where control goes
/// anyway, code after a transfer and a value assigned only to be returned;
/// when none of those changes anything, a jump over a run becomes an `if`,
/// then a long arm that leaves becomes an early exit.
///
/// # Arguments
///
/// * `list` - The statements, rewritten in place.
/// * `cx` - What surrounds them.
/// * `f` - The facts.
///
/// # Returns
///
/// Whether the list changed.
fn local(list: &mut Vec<Stmt>, cx: &Cx, f: &Facts<'_>) -> bool {
    let mut changed = guards(list) | ladders(list) | rejoins(list) | exits(list, cx);
    changed |= falls(list, cx);
    changed |= dead(list, f) | returns(list) | bare_elses(list);
    changed || skips(list, cx, f) || flattens(list, f)
}

/// Drops each `else` arm that runs nothing, an `else if`'s included.
///
/// Falling out of an empty arm goes on after the `if` as the missing arm
/// does, so the arm only adds lines. A jump the arm held, dropped once
/// where it went was where control goes anyway, leaves one.
///
/// # Arguments
///
/// * `list` - The statements, rewritten in place.
///
/// # Returns
///
/// Whether an arm went.
fn bare_elses(list: &mut [Stmt]) -> bool {
    let mut changed = false;
    for s in list {
        let mut cur = s;
        while let StmtKind::If { other, .. } = &mut cur.kind {
            match other {
                Some(Else::Block(b)) if b.iter().all(idle) => {
                    *other = None;
                    changed = true;
                    break;
                }
                Some(Else::If(next)) => cur = next,
                Some(Else::Block(_)) | None => break,
            }
        }
    }
    changed
}

/// Writes the `break`s of a loop that a lone `return` follows as that
/// `return`, when a loop nested in it still jumps to its next round.
///
/// Leaving the loop runs the `return` and nothing else, so each `break` at
/// the loop's own level returns in place. The nested loop's way out is then
/// the outer loop's only way on, and its jump becomes its own `break`.
///
/// # Arguments
///
/// * `list` - The statements, rewritten in place.
///
/// # Returns
///
/// Whether any `break` became a `return`.
fn leaves(list: &mut [Stmt]) -> bool {
    let mut changed = false;
    for k in 0..list.len() {
        let next = list[k + 1..]
            .iter()
            .find(|s| !idle(s) && !matches!(s.kind, StmtKind::Label(_)));
        let Some(ret) = next
            .filter(|s| matches!(s.kind, StmtKind::Return(_)))
            .cloned()
        else {
            continue;
        };
        let mut round = Vec::new();
        if let StmtKind::While { body, .. } = &list[k].kind {
            round = labels_before(list, k);
            round.extend(trailing(body));
        } else if let StmtKind::DoWhile { body, .. } | StmtKind::For { body, .. } = &list[k].kind {
            round = trailing(body);
        }
        let stuck = count(
            std::slice::from_ref(&list[k]),
            &|x| matches!(x.kind, StmtKind::Goto(l) if round.contains(&l)),
        );
        if stuck == 0 {
            continue;
        }
        if let StmtKind::While { body, .. }
        | StmtKind::DoWhile { body, .. }
        | StmtKind::For { body, .. } = &mut list[k].kind
            && breaks_cleanly(body)
        {
            before_breaks(body, std::slice::from_ref(&ret));
            changed = true;
        }
    }
    changed
}

/// Moves a statement both arms of an `if`/`else` end with to after it.
///
/// `if (a) { x; s; } else { y; s; }` runs `s` last on either path, so it is
/// `if (a) { x; } else { y; }` then `s`; two arms ending in the same
/// `if (c) goto L;` leave one test the other rules can fold. The statement
/// is a simple one (an expression, a jump or a guarded jump), and each arm
/// keeps a statement.
///
/// # Arguments
///
/// * `list` - The statements, rewritten in place.
///
/// # Returns
///
/// Whether any statement moved.
fn hoists(list: &mut Vec<Stmt>) -> bool {
    let mut changed = false;
    let mut k = 0;
    while k < list.len() {
        if let StmtKind::If {
            then,
            other: Some(Else::Block(other)),
            ..
        } = &mut list[k].kind
            && let (Some((_, a)), Some((_, b))) = (last_two(then), last_two(other))
            && (word(&then[a]).is_some() || matches!(then[a].kind, StmtKind::Expr(_)))
            && same(
                std::slice::from_ref(&then[a]),
                std::slice::from_ref(&other[b]),
            )
        {
            other.remove(b);
            let moved = then.remove(a);
            list.insert(k + 1, moved);
            changed = true;
        }
        k += 1;
    }
    changed
}

/// Writes `v = e; return v;` as `return e;`, as the text's own pass does
/// ([`crate::analysis::decompile::liveness::merge_return_assignments`]), so
/// a tail is measured as it will read.
///
/// # Arguments
///
/// * `list` - The statements, rewritten in place.
///
/// # Returns
///
/// Whether any pair merged.
fn returns(list: &mut Vec<Stmt>) -> bool {
    let mut changed = false;
    let mut k = 0;
    while k + 1 < list.len() {
        let mut merged = None;
        if let (StmtKind::Expr(e), StmtKind::Return(Some(r))) = (&list[k].kind, &list[k + 1].kind)
            && let (ExprKind::Assign(None, place, value), ExprKind::Name(back)) = (&e.kind, &r.kind)
            && place.kind == ExprKind::Name(back.clone())
            && crate::analysis::decompile::line::is_plain_var(back.as_str())
        {
            merged = Some((**value).clone());
        }
        if let Some(value) = merged {
            list[k + 1].kind = StmtKind::Return(Some(value));
            list.remove(k);
            changed = true;
        }
        k += 1;
    }
    changed
}

/// Writes an `if` whose body is one `if` as the `else if` ladder it is.
///
/// When its `else` is anything but one `if`, the test turns: `if (c) { if
/// (d) A else B } else { E }` is `if (!c) { E } else if (d) A else B`.
///
/// A compiler at `-O0` tests each value of an `if`/`else if` chain and
/// jumps on to the next test when it fails, which the structurer writes
/// with the rest of the chain inside the `if` and the value's own code in
/// the `else`: a chain of 200 values nests 200 deep. The lists are walked
/// innermost first, so one walk lays the whole chain flat.
///
/// # Arguments
///
/// * `list` - The statements, rewritten in place.
///
/// # Returns
///
/// Whether any `if` was turned.
fn ladders(list: &mut [Stmt]) -> bool {
    let mut changed = false;
    for s in list.iter_mut() {
        let StmtKind::If {
            cond,
            then,
            other: Some(Else::Block(e)),
        } = &mut s.kind
        else {
            continue;
        };
        let lone_if = |b: &[Stmt]| matches!(b, [x] if matches!(x.kind, StmtKind::If { .. }));
        if !lone_if(then) || lone_if(e) || !e.iter().any(|x| !idle(x)) {
            continue;
        }
        let inner = then.pop().map(Box::new);
        *then = std::mem::take(e);
        *cond = negate(cond);
        if let (StmtKind::If { other, .. }, Some(inner)) = (&mut s.kind, inner) {
            *other = Some(Else::If(inner));
            changed = true;
        }
    }
    changed
}

/// Writes an `if` whose whole body is one `goto` as a guard,
/// `if (c) goto L;`, the form the other rules read; a computed `goto` the
/// tree keeps as a raw line is one too.
///
/// # Arguments
///
/// * `list` - The statements, rewritten in place.
///
/// # Returns
///
/// Whether any `if` became a guard.
fn guards(list: &mut [Stmt]) -> bool {
    let mut changed = false;
    for s in list.iter_mut() {
        let StmtKind::If {
            cond,
            then,
            other: None,
        } = &s.kind
        else {
            continue;
        };
        let [only] = then.as_slice() else {
            continue;
        };
        let jump = match &only.kind {
            StmtKind::Raw(t) => t.starts_with("goto ") && t.ends_with(';'),
            other => matches!(other, StmtKind::Goto(_)),
        };
        if jump {
            s.kind = StmtKind::Guard {
                cond: cond.clone(),
                then: Box::new(only.clone()),
            };
            changed = true;
        }
    }
    changed
}

/// Writes the jumps that leave the innermost loop or `switch` as `break`
/// and those to a loop's next round as `continue`.
///
/// A `switch` arm that is one jump is looked at here too, from the list
/// holding the `switch`, unless a `return` follows the `switch`: an arm
/// that jumps there reads better as the `return` it reaches, which the
/// copying rule writes in its place ([`relocate`]).
///
/// # Arguments
///
/// * `list` - The statements, rewritten in place.
/// * `cx` - What surrounds them.
///
/// # Returns
///
/// Whether any jump changed.
fn exits(list: &mut [Stmt], cx: &Cx) -> bool {
    let mut changed = false;
    for k in 0..list.len() {
        if matches!(list[k].kind, StmtKind::Switch { .. }) {
            let returns_after = list[k + 1..]
                .iter()
                .find(|x| !idle(x) && !matches!(x.kind, StmtKind::Label(_)))
                .is_some_and(|x| matches!(x.kind, StmtKind::Return(_)));
            if returns_after {
                continue;
            }
            let mut frames = cx.frames.clone();
            frames.push(Frame {
                id: 0,
                kind: Kind::Switch,
                exit: lead(list, k + 1, &cx.after),
                next: Vec::new(),
            });
            if let StmtKind::Switch { arms, .. } = &mut list[k].kind {
                for a in arms {
                    if let ArmBody::Inline(x) = &mut a.body {
                        changed |= leave(x, &frames);
                    }
                }
            }
        } else if let StmtKind::Guard { then, .. } = &mut list[k].kind {
            changed |= leave(then, &cx.frames);
        } else {
            changed |= leave(&mut list[k], &cx.frames);
        }
    }
    changed
}

/// Writes one `goto` as `break` when it leaves the innermost loop or
/// `switch`, or as `continue` when it starts the innermost loop's next
/// round.
///
/// # Arguments
///
/// * `s` - The statement, rewritten in place.
/// * `frames` - The frames around it, innermost last.
///
/// # Returns
///
/// Whether it changed.
fn leave(s: &mut Stmt, frames: &[Frame]) -> bool {
    let StmtKind::Goto(l) = s.kind else {
        return false;
    };
    let breakable = frames
        .iter()
        .rev()
        .find(|fr| matches!(fr.kind, Kind::Loop | Kind::Switch));
    let looped = frames.iter().rev().find(|fr| fr.kind == Kind::Loop);
    if breakable.is_some_and(|fr| fr.exit.reaches(l)) {
        s.kind = StmtKind::Break;
    } else if looped.is_some_and(|fr| fr.next.contains(&l)) {
        s.kind = StmtKind::Continue;
    } else {
        return false;
    }
    true
}

/// Drops each jump to where control goes from it anyway.
///
/// The jump is alone or guarded by a condition with no effect: a
/// `goto` to the label it reaches running nothing, or a `continue` where
/// the loop's next round starts. Whether a jump goes depends only on the
/// statements after it, which dropping it leaves as they were, so the kept
/// statements move down over the dropped ones in one pass.
///
/// # Arguments
///
/// * `list` - The statements, rewritten in place.
/// * `cx` - What surrounds them.
///
/// # Returns
///
/// Whether any jump went.
fn falls(list: &mut Vec<Stmt>, cx: &Cx) -> bool {
    let mut kept = 0;
    for k in 0..list.len() {
        let quiet = || {
            if let StmtKind::Guard { cond, .. } = &list[k].kind {
                !has_effect(cond)
            } else {
                true
            }
        };
        let fall = match word(&list[k]) {
            Some(StmtKind::Goto(l)) => lead(list, k + 1, &cx.after).reaches(*l),
            Some(StmtKind::Continue) => lead(list, k + 1, &cx.after).round,
            Some(_) | None => false,
        };
        if !(fall && quiet()) {
            list.swap(kept, k);
            kept += 1;
        }
    }
    let changed = kept < list.len();
    list.truncate(kept);
    changed
}

/// Drops the code after a statement control never runs past, up to the
/// next statement that holds a label, where a jump may enter.
///
/// # Arguments
///
/// * `list` - The statements, rewritten in place.
/// * `f` - The facts.
///
/// # Returns
///
/// Whether anything went.
fn dead(list: &mut Vec<Stmt>, f: &Facts<'_>) -> bool {
    let mut changed = false;
    for k in 0..list.len() {
        if k + 1 >= list.len() || !stops(list, k, f) {
            continue;
        }
        let end = list[k + 1..]
            .iter()
            .position(|s| labelled(std::slice::from_ref(s)))
            .map_or(list.len(), |n| k + 1 + n);
        if list[k + 1..end].iter().any(|s| !idle(s)) {
            list.drain(k + 1..end);
            changed = true;
        }
    }
    changed
}

/// Finds where the run from position `from` meets label `l`: the first
/// label or `goto` from which control reaches `l` running nothing, else the
/// list's end when its end does.
///
/// Control reaches `l` running nothing from a label or `goto` exactly when
/// only labels and idle lines lie between it and the first meeting of `l`
/// ([`meetings`]), or between it and the list's end when the end reaches
/// `l`; so the first such place is found from that meeting, walking back
/// over the labels before it, instead of reading every place from `from`
/// on ([`lead`] at each).
///
/// # Arguments
///
/// * `list` - The statements.
/// * `met` - Where each label is met in `list` ([`meetings`]).
/// * `from` - The run's first position.
/// * `l` - The label.
/// * `after` - Where the list's end goes.
///
/// # Returns
///
/// The position the run ends before, or `None` when the run never meets
/// the label.
fn run_to(
    list: &[Stmt],
    met: &[(Label, usize)],
    from: usize,
    l: Label,
    after: &Lead,
) -> Option<usize> {
    let passes = |s: &Stmt| matches!(s.kind, StmtKind::Label(_)) || idle(s);
    let first = met
        .get(met.partition_point(|&m| m < (l, from)))
        .filter(|(m, _)| *m == l)
        .map(|&(_, q)| q);
    let Some(q) = first else {
        if !after.reaches(l) {
            return None;
        }
        let tail = list.iter().rposition(|s| !passes(s)).map_or(0, |p| p + 1);
        return Some(
            (tail.max(from)..list.len())
                .find(|&p| matches!(list[p].kind, StmtKind::Label(_)))
                .unwrap_or(list.len()),
        );
    };
    let mut start = q;
    for p in (from..q).rev() {
        if !passes(&list[p]) {
            break;
        }
        if matches!(list[p].kind, StmtKind::Label(_)) {
            start = p;
        }
    }
    Some(start)
}

/// Tells whether every jump to a label inside a run comes from inside it,
/// so nothing enters the run past its start.
///
/// # Arguments
///
/// * `run` - The statements.
/// * `f` - The facts: every label's jumps.
fn sealed(run: &[Stmt], f: &Facts<'_>) -> bool {
    if !labelled(run) {
        return true;
    }
    let mut inner = BTreeMap::new();
    for s in run {
        each(s, &mut |x| jumps(x, &mut inner));
    }
    let mut ok = true;
    for s in run {
        each(s, &mut |x| {
            if let StmtKind::Label(l) = x.kind {
                ok &= inner.get(&l) == f.refs.get(&l);
            }
        });
    }
    ok
}

/// Returns the places in a list where control meets a label running
/// nothing: its own statement and the `goto`s to it, the only statements
/// of the list [`lead`] reads one from.
///
/// # Arguments
///
/// * `list` - The statements.
///
/// # Returns
///
/// Each label with a place of it, ascending by label and then place.
fn meetings(list: &[Stmt]) -> Vec<(Label, usize)> {
    let mut met: Vec<(Label, usize)> = list
        .iter()
        .enumerate()
        .filter_map(|(k, s)| {
            if let StmtKind::Label(l) | StmtKind::Goto(l) = s.kind {
                Some((l, k))
            } else {
                None
            }
        })
        .collect();
    met.sort_unstable();
    met
}

/// Writes a conditional jump over a run, `if (c) goto L; run; L:`, as an
/// `if` around the run under the opposite condition.
///
/// The run ends where control reaches the label running nothing: at the
/// label, at another jump to it (which stays), or at the list's end when
/// that falls to it. Nothing may enter the run past its start ([`sealed`]).
///
/// PERF: where each label is met is read once per call ([`meetings`]),
/// and each guard's run found from it ([`run_to`]): read from the guard
/// on, the runs of the guards that jump far or out of their list were half
/// of a big function's jump folding.
///
/// # Arguments
///
/// * `list` - The statements, rewritten in place.
/// * `cx` - What surrounds them.
/// * `f` - The facts.
///
/// # Returns
///
/// Whether a run was folded.
fn skips(list: &mut Vec<Stmt>, cx: &Cx, f: &Facts<'_>) -> bool {
    let mut met = None;
    for k in 0..list.len() {
        let (StmtKind::Guard { cond, .. }, Some(l)) = (&list[k].kind, target(&list[k])) else {
            continue;
        };
        let met = met.get_or_insert_with(|| meetings(list));
        let Some(end) = run_to(list, met, k + 1, l, &cx.after) else {
            continue;
        };
        let run = &list[k + 1..end];
        if !run.iter().any(|s| !idle(s)) || larger(run, RUN_MAX) || !sealed(run, f) {
            continue;
        }
        let cond = negate(cond);
        let then = list.drain(k + 1..end).collect();
        list[k].kind = StmtKind::If {
            cond,
            then,
            other: None,
        };
        return true;
    }
    false
}

/// How a `switch` or `while (1)` takes a run moved after it into its arms
/// ([`takes`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Hold {
    /// Control never falls out of it, so a run moved after it is no arm's.
    Stops,
    /// It takes any run that neither breaks nor continues, which would
    /// then break or continue it.
    Plain,
}

#[cfg(test)]
thread_local! {
    /// How many times [`takes`] ran on this thread: a test's evidence that
    /// a walk reads each structure a bounded number of times.
    static TAKES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Tells how a `switch` or `while (1)` takes a run moved after it into the
/// arms control falls out of it by: the refusals [`ways`] applies.
///
/// # Arguments
///
/// * `s` - The `switch` or `while (1)`.
/// * `last` - Whether control never falls off the end of the `switch`'s
///   last arm ([`ends`]); unread for a loop.
///
/// # Returns
///
/// How it takes one, [`Hold::Stops`] when control never falls out of it,
/// or `None` when it takes none: control falls out of it with no place to
/// hold a copy ([`fallouts`] is `0`), or by a `break` inside a guarded
/// region, in front of which the run would run under the region's handler.
fn takes(s: &Stmt, last: bool) -> Option<Hold> {
    #[cfg(test)]
    TAKES.with(|n| n.set(n.get() + 1));
    if let StmtKind::Switch { arms, .. } = &s.kind {
        if switch_stops(arms, || last) {
            return Some(Hold::Stops);
        }
        let caught = arms.iter().any(|a| breaks_in_try(arm_body(a)));
        return (switch_fallouts(arms, last) > 0 && !caught).then_some(Hold::Plain);
    }
    let StmtKind::While { body, .. } = &s.kind else {
        return None;
    };
    if !breaks(body) {
        return Some(Hold::Stops);
    }
    breaks_cleanly(body).then_some(Hold::Plain)
}

/// How the jumps that leave a structure reach a label ([`ways`]), the
/// firmer first.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Reach {
    /// Some jump reaches it past no `switch` or `while (1)` that takes a
    /// run only when it neither breaks nor continues.
    Firm,
    /// Every jump reaches it past one ([`Hold::Plain`]).
    Plain,
}

impl Reach {
    /// Tells whether moving a run after the structure into its arms leaves
    /// some jump to the label where control goes anyway.
    ///
    /// # Arguments
    ///
    /// * `run` - The statements between the structure and the label.
    fn allows(self, run: &[Stmt]) -> bool {
        match self {
            Self::Firm => true,
            Self::Plain => !loose(run),
        }
    }
}

/// The labels [`gather`] has read so far, by how the jumps reach them.
#[derive(Debug, Default)]
struct Gather {
    /// Those read as [`Reach::Firm`], until a structure holding the jump
    /// says otherwise.
    firm: Vec<Label>,
    /// Those read as [`Reach::Plain`].
    plain: Vec<Label>,
}

impl Gather {
    /// Records the label a jump goes to, if any, as firm.
    ///
    /// # Arguments
    ///
    /// * `l` - The label.
    fn add(&mut self, l: Option<Label>) {
        self.firm.extend(l);
    }

    /// Reads the jumps of a `switch` or `while (1)` and keeps them as the
    /// structure takes a run.
    ///
    /// A [`Hold::Stops`] keeps them as they are, a [`Hold::Plain`] makes
    /// each plain, and `None` drops them. A label turns plain at most once,
    /// so a chain of structures costs its length.
    ///
    /// # Arguments
    ///
    /// * `inner` - Records the structure's jumps and tells how it takes a
    ///   run ([`takes`]).
    ///
    /// # Returns
    ///
    /// Whether control never falls out of the structure.
    fn hold(&mut self, inner: impl FnOnce(&mut Self) -> Option<Hold>) -> bool {
        let (firm, plain) = (self.firm.len(), self.plain.len());
        let held = inner(self);
        match held {
            Some(Hold::Stops) => {}
            Some(Hold::Plain) => self.plain.extend(self.firm.drain(firm..)),
            None => {
                self.firm.truncate(firm);
                self.plain.truncate(plain);
            }
        }
        held == Some(Hold::Stops)
    }
}

/// Returns the labels the jumps that leave a structure go to, where control
/// would otherwise fall out of it, each with how the jumps reach it.
///
/// Those jumps end an arm of an `if`, a `switch` or a block, or sit at the
/// level of a `while (1)`. A `switch` or `while (1)` that takes no run
/// ([`takes`]) leaves none: a run moved after it would leave its jumps as
/// they were, and moving one statement both arms then end with back out
/// ([`hoists`]) would undo the copy, a round each, until the rounds run
/// out. The jumps of a `while (1)` that closes an arm of a nested
/// structure count too, though a copy lands after that loop and not in
/// front of its jumps, so they may stay: `switch (a1) { case 1: { f();
/// break; } default: { while (1) { if (a2 != 0) goto L_10; if (a3 != 0)
/// break; } } } g(); L_10: t();` copies `g()` and keeps the `goto`.
///
/// # Arguments
///
/// * `s` - The structure.
/// * `f` - The facts.
fn ways(s: &Stmt, f: &Facts<'_>) -> BTreeMap<Label, Reach> {
    let mut read = Gather::default();
    gather(s, f, &mut read);
    let mut out: BTreeMap<Label, Reach> = BTreeMap::new();
    for (labels, reach) in [(read.firm, Reach::Firm), (read.plain, Reach::Plain)] {
        for l in labels {
            out.entry(l)
                .and_modify(|r| *r = (*r).min(reach))
                .or_insert(reach);
        }
    }
    out
}

/// Records the jumps that leave a statement where control would otherwise
/// fall out of it ([`ways`]) and tells whether control never runs past it.
///
/// PERF: each structure is read after those it holds, and whether a held
/// one stops comes up from it, so no chain is read twice: read from the
/// top, every `switch` of a chain nested in last arms read the rest of the
/// chain again.
///
/// # Arguments
///
/// * `s` - The structure, or the statement that closes one of its arms.
/// * `f` - The facts.
/// * `out` - Receives the labels.
///
/// # Returns
///
/// Whether control never runs past `s` when it closes a list ([`stops`]).
fn gather(s: &Stmt, f: &Facts<'_>, out: &mut Gather) -> bool {
    match &s.kind {
        StmtKind::If { then, other, .. } => {
            let then = closing(then).is_some_and(|x| gather(x, f, out));
            let other = match other {
                None => false,
                Some(Else::Block(b)) => closing(b).is_some_and(|x| gather(x, f, out)),
                Some(Else::If(next)) => gather(next, f, out),
            };
            then && other
        }
        StmtKind::Block(b) => closing(b).is_some_and(|x| gather(x, f, out)),
        StmtKind::Switch { arms, .. } => out.hold(|out| {
            let mut last = false;
            for a in arms {
                last = closing(arm_body(a)).is_some_and(|x| gather(x, f, out));
            }
            takes(s, last)
        }),
        StmtKind::While { body, .. } if forever(s) => out.hold(|out| {
            level(body, true, &mut |x| out.add(target(x)));
            takes(s, false)
        }),
        StmtKind::Goto(_)
        | StmtKind::Guard { .. }
        | StmtKind::Expr(_)
        | StmtKind::Return(_)
        | StmtKind::Label(_)
        | StmtKind::Break
        | StmtKind::Continue
        | StmtKind::While { .. }
        | StmtKind::DoWhile { .. }
        | StmtKind::For { .. }
        | StmtKind::Try { .. }
        | StmtKind::Comment(_)
        | StmtKind::Asm(_)
        | StmtKind::Blank
        | StmtKind::Raw(_) => {
            out.add(target(s));
            stops(std::slice::from_ref(s), 0, f)
        }
    }
}

/// Counts the places control falls out of a structure.
///
/// Those are each arm whose end it reaches and a missing `else`, each
/// `break` of a `while (1)`, or each `break` of a `switch` with a `default`
/// and its last arm's end.
///
/// # Arguments
///
/// * `s` - An `if`, a block or a `while (1)`.
/// * `f` - The facts.
///
/// # Returns
///
/// The count, `0` for a loop or `switch` a raw line may break out of, where
/// a copy in front of each `break` would miss that one, and for a `switch`
/// with no `default`, whose values no `case` takes fall out with no arm to
/// hold a copy.
fn fallouts(s: &Stmt, f: &Facts<'_>) -> usize {
    if forever(s)
        && let StmtKind::While { body, .. } = &s.kind
    {
        return own_breaks(body).unwrap_or(0);
    }
    if let StmtKind::Switch { arms, .. } = &s.kind {
        return switch_fallouts(arms, arms.last().is_some_and(|a| ends(arm_body(a), f)));
    }
    let open = |list: &[Stmt]| usize::from(!ends(list, f));
    match &s.kind {
        StmtKind::If { then, other, .. } => {
            open(then)
                + match other {
                    None => 1,
                    Some(Else::Block(b)) => open(b),
                    Some(Else::If(next)) => fallouts(next, f),
                }
        }
        StmtKind::Block(b) => open(b),
        StmtKind::Expr(_)
        | StmtKind::Return(_)
        | StmtKind::Goto(_)
        | StmtKind::Label(_)
        | StmtKind::Break
        | StmtKind::Continue
        | StmtKind::Guard { .. }
        | StmtKind::While { .. }
        | StmtKind::DoWhile { .. }
        | StmtKind::For { .. }
        | StmtKind::Switch { .. }
        | StmtKind::Try { .. }
        | StmtKind::Comment(_)
        | StmtKind::Asm(_)
        | StmtKind::Blank
        | StmtKind::Raw(_) => 0,
    }
}

/// Appends a run to every arm of a structure control falls out of.
///
/// An `if` that has no `else` gets one holding the run; in a `while (1)` or
/// a `switch` the run goes in front of every `break`, and after a
/// `switch`'s last arm that falls off its end.
///
/// # Arguments
///
/// * `s` - An `if`, a block or a `while (1)`, rewritten in place.
/// * `run` - The statements.
/// * `f` - The facts.
fn append(s: &mut Stmt, run: &[Stmt], f: &Facts<'_>) {
    let open = |list: &mut Vec<Stmt>| {
        if !ends(list, f) {
            list.extend_from_slice(run);
        }
    };
    match &mut s.kind {
        StmtKind::If { then, other, .. } => {
            open(then);
            match other {
                None => *other = Some(Else::Block(run.to_vec())),
                Some(Else::Block(b)) => open(b),
                Some(Else::If(next)) => append(next, run, f),
            }
        }
        StmtKind::Block(b) => open(b),
        StmtKind::While { body, .. } => before_breaks(body, run),
        StmtKind::Switch { arms, .. } => {
            for a in arms.iter_mut() {
                if breaks(arm_body(a)) {
                    let mut body = match std::mem::replace(&mut a.body, ArmBody::Block(Vec::new()))
                    {
                        ArmBody::Inline(x) => vec![*x],
                        ArmBody::Block(b) => b,
                    };
                    before_breaks(&mut body, run);
                    a.body = ArmBody::Block(body);
                }
            }
            if let Some(a) = arms.last_mut()
                && !ends(arm_body(a), f)
            {
                if let ArmBody::Inline(x) = &a.body {
                    a.body = ArmBody::Block(vec![(**x).clone()]);
                }
                if let ArmBody::Block(b) = &mut a.body {
                    b.extend_from_slice(run);
                }
            }
        }
        StmtKind::Expr(_)
        | StmtKind::Return(_)
        | StmtKind::Goto(_)
        | StmtKind::Label(_)
        | StmtKind::Break
        | StmtKind::Continue
        | StmtKind::Guard { .. }
        | StmtKind::DoWhile { .. }
        | StmtKind::For { .. }
        | StmtKind::Try { .. }
        | StmtKind::Comment(_)
        | StmtKind::Asm(_)
        | StmtKind::Blank
        | StmtKind::Raw(_) => {}
    }
}

/// Tells whether a run breaks out from inside a guarded region at its own
/// level: code put in front of such a `break` would run inside the
/// `__try`, before its `__finally` and under its handler.
///
/// # Arguments
///
/// * `list` - The statements.
fn breaks_in_try(list: &[Stmt]) -> bool {
    list.iter().any(|s| match &s.kind {
        StmtKind::Try { body, handlers, .. } => {
            breaks(body) || handlers.iter().any(|h| breaks(&h.body))
        }
        StmtKind::If { then, other, .. } => {
            breaks_in_try(then)
                || match other {
                    None => false,
                    Some(Else::Block(b)) => breaks_in_try(b),
                    Some(Else::If(next)) => breaks_in_try(std::slice::from_ref(next)),
                }
        }
        StmtKind::Block(b) => breaks_in_try(b),
        StmtKind::Expr(_)
        | StmtKind::Return(_)
        | StmtKind::Goto(_)
        | StmtKind::Label(_)
        | StmtKind::Break
        | StmtKind::Continue
        | StmtKind::Guard { .. }
        | StmtKind::While { .. }
        | StmtKind::DoWhile { .. }
        | StmtKind::For { .. }
        | StmtKind::Switch { .. }
        | StmtKind::Comment(_)
        | StmtKind::Asm(_)
        | StmtKind::Blank
        | StmtKind::Raw(_) => false,
    })
}

/// Tells whether a loop body breaks at its own level and no `break` sits
/// inside a guarded region, so a run put in front of each `break` runs
/// once on every way out of the loop.
///
/// # Arguments
///
/// * `body` - The loop's statements.
fn breaks_cleanly(body: &[Stmt]) -> bool {
    own_breaks(body).is_some_and(|n| n > 0) && !breaks_in_try(body)
}

/// Returns the statements a `switch` arm runs.
///
/// # Arguments
///
/// * `a` - The arm.
fn arm_body(a: &Arm) -> &[Stmt] {
    match &a.body {
        ArmBody::Inline(x) => std::slice::from_ref(x.as_ref()),
        ArmBody::Block(b) => b,
    }
}

/// Puts a run in front of every `break` of a list at its own level, a
/// guarded one becoming an `if` around the run and the `break`.
///
/// # Arguments
///
/// * `list` - The statements, rewritten in place.
/// * `run` - The statements.
fn before_breaks(list: &mut Vec<Stmt>, run: &[Stmt]) {
    let mut k = 0;
    while k < list.len() {
        let s = &mut list[k];
        if s.kind == StmtKind::Break {
            list.splice(k..k, run.iter().cloned());
            k += run.len() + 1;
            continue;
        }
        if let StmtKind::Guard { cond, then } = &s.kind
            && then.kind == StmtKind::Break
        {
            let mut arm = run.to_vec();
            arm.push((**then).clone());
            s.kind = StmtKind::If {
                cond: cond.clone(),
                then: arm,
                other: None,
            };
        } else if matches!(
            s.kind,
            StmtKind::If { .. } | StmtKind::Block(_) | StmtKind::Try { .. }
        ) {
            for inner in lists(s) {
                before_breaks(inner, run);
            }
        }
        k += 1;
    }
}

/// Moves the run between a structure and a label the structure's arms jump
/// to into the arms that fall out of the structure.
///
/// `if (a) { x; goto L; } y; L:` runs `y` only when `a` fails, so it is
/// `if (a) { x; goto L; } else { y; } L:`, and the jump, now at the end of
/// its arm, is dropped as one to where control goes anyway. Where several
/// arms fall out, each takes a copy: the compiler merged the tails the
/// source wrote apart. A run copied that way holds at most [`SINK_MAX`]
/// statements; one moved whole holds at most [`RUN_MAX`]. The run holds no label, and only arms that end in a
/// jump to the label make the move worth it. After a `while (1)` the run
/// moves in front of each `break`, and the loop's jumps to the label become
/// `break`s in turn; such a run may not break or continue itself. After a
/// `switch` with a `default` it moves in front of each `break` the same
/// way: a compiler's compare tree written as a `switch` whose `default`
/// skips the tail its cases share.
///
/// # Arguments
///
/// * `list` - The statements, rewritten in place.
/// * `cx` - What surrounds them.
/// * `f` - The facts.
/// * `mode` - Whether a run may be copied into several arms.
///
/// # Returns
///
/// Whether a run moved.
fn sinks(list: &mut Vec<Stmt>, cx: &Cx, f: &Facts<'_>, mode: &mut Sink<'_>) -> bool {
    let mut met = None;
    for k in 0..list.len() {
        let looped = forever(&list[k]);
        let switched = matches!(list[k].kind, StmtKind::Switch { .. });
        if !looped && !switched && !matches!(list[k].kind, StmtKind::If { .. } | StmtKind::Block(_))
        {
            continue;
        }
        let copies = fallouts(&list[k], f);
        if copies == 0 {
            continue;
        }
        for (l, reach) in ways(&list[k], f) {
            let met = met.get_or_insert_with(|| meetings(list));
            let Some(end) = run_to(list, met, k + 1, l, &cx.after) else {
                continue;
            };
            let run = &list[k + 1..end];
            if larger(run, RUN_MAX) {
                continue;
            }
            let n = size(run);
            if n == 0 || !reach.allows(run) || labelled(run) {
                continue;
            }
            if copies > 1 {
                match mode {
                    Sink::Whole(waits) => {
                        **waits |= n <= SINK_MAX;
                        continue;
                    }
                    Sink::Copied if n > SINK_MAX => continue,
                    Sink::Copied => {}
                }
            }
            let run: Vec<Stmt> = list.drain(k + 1..end).collect();
            append(&mut list[k], &run, f);
            return true;
        }
    }
    false
}

/// Whether [`sinks`] copies a run into several arms.
#[derive(Debug)]
enum Sink<'w> {
    /// Moves a run only into the one arm that takes it. The flag is set
    /// when a run stays only because several arms would take it, so
    /// [`Sink::Copied`] on the same tree may move one.
    Whole(&'w mut bool),
    /// Copies a run of at most [`SINK_MAX`] statements into every arm that
    /// takes it.
    Copied,
}

/// Drops the labels of a list that no jump names.
///
/// # Arguments
///
/// * `list` - The statements, rewritten in place.
/// * `refs` - The jumps to each label.
///
/// # Returns
///
/// Whether any label went.
fn drop_labels(list: &mut Vec<Stmt>, refs: &BTreeMap<Label, usize>) -> bool {
    let before = list.len();
    list.retain(|s| !matches!(s.kind, StmtKind::Label(l) if !refs.contains_key(&l)));
    list.len() != before
}

/// Sends every jump to a label whose code is only another jump straight to
/// that jump's label, through a chain; a cycle is left alone.
///
/// # Arguments
///
/// * `list` - The statements, rewritten in place.
///
/// # Returns
///
/// Whether any jump changed its label.
fn thread(list: &mut Vec<Stmt>) -> bool {
    let mut next = BTreeMap::new();
    walk(list, &mut |inner, cx| {
        for k in 0..inner.len() {
            if let StmtKind::Label(l) = inner[k].kind
                && let Some(m) = lead(inner, k + 1, &cx.after).jump
                && m != l
            {
                next.insert(l, m);
            }
        }
        false
    });
    if next.is_empty() {
        return false;
    }
    let resolve = |start: Label| {
        let mut at = *next.get(&start)?;
        for _ in 0..next.len() {
            match next.get(&at) {
                Some(&m) if m == start => return None,
                Some(&m) => at = m,
                None => return Some(at),
            }
        }
        None
    };
    each_list(list, &mut |inner| {
        let mut any = false;
        for s in inner.iter_mut() {
            if let StmtKind::Switch { arms, .. } = &mut s.kind {
                for a in arms {
                    if let ArmBody::Inline(x) = &mut a.body {
                        any |= redirect(x, &resolve);
                    }
                }
            } else if let StmtKind::Guard { then, .. } = &mut s.kind {
                any |= redirect(then, &resolve);
            } else {
                any |= redirect(s, &resolve);
            }
        }
        any
    })
}

/// Sends one `goto` to the label a chain of jumps ends at.
///
/// # Arguments
///
/// * `s` - The statement, rewritten in place.
/// * `resolve` - The label a chain from each label ends at, `None` when it
///   starts no chain or a cycle.
///
/// # Returns
///
/// Whether it changed.
fn redirect(s: &mut Stmt, resolve: &dyn Fn(Label) -> Option<Label>) -> bool {
    let StmtKind::Goto(l) = &mut s.kind else {
        return false;
    };
    resolve(*l).map(|m| *l = m).is_some()
}

/// Writes a run that later jumps go back to as a loop.
///
/// `L: run; if (c) goto L;` is `do { run } while (c);`, and a run whose
/// jumps back to its label sit anywhere in it at its own level is
/// `while (1) { run }` with each of them `continue` and a `break` where the
/// run falls out. Every jump to the label comes from the run, no jump
/// enters the run past its label, and the run neither breaks nor continues
/// at its own level, since those words would then be the new loop's.
///
/// # Arguments
///
/// * `list` - The statements, rewritten in place.
/// * `f` - The facts.
///
/// # Returns
///
/// Whether a loop was written.
fn loops(list: &mut Vec<Stmt>, f: &Facts<'_>) -> bool {
    for a in 0..list.len() {
        let StmtKind::Label(l) = list[a].kind else {
            continue;
        };
        let named = |s: &Stmt| count(std::slice::from_ref(s), &|x| x.kind == StmtKind::Goto(l));
        let Some(b) = (a + 1..list.len()).rev().find(|&p| named(&list[p]) > 0) else {
            continue;
        };
        let run = &list[a + 1..=b];
        let mut own = 0;
        level(run, false, &mut |x| {
            own += usize::from(target(x) == Some(l));
        });
        let inside: usize = run.iter().map(named).sum();
        if Some(&inside) != f.refs.get(&l) || own == 0 || loose(run) || !sealed(run, f) {
            continue;
        }
        let prov = list[a].prov;
        let mut body: Vec<Stmt> = list.drain(a + 1..=b).collect();
        let last = body.iter().rposition(|x| !idle(x)).unwrap_or(0);
        let kind = match body.get(last).map(|s| &s.kind) {
            Some(StmtKind::Guard { cond, then }) if own == 1 && then.kind == StmtKind::Goto(l) => {
                let cond = cond.clone();
                body.truncate(last);
                StmtKind::DoWhile { body, cond }
            }
            Some(_) | None => {
                let back = body.get(last).is_some_and(|s| s.kind == StmtKind::Goto(l));
                continues(&mut body, l);
                if back {
                    body.truncate(last);
                } else if !ends(&body, f) {
                    body.push(Stmt {
                        kind: StmtKind::Break,
                        prov,
                    });
                }
                StmtKind::While {
                    cond: super::build::expression("1", prov),
                    body,
                }
            }
        };
        list.insert(a + 1, Stmt { kind, prov });
        return true;
    }
    false
}

/// Writes every jump to a label at a run's own loop level as `continue`.
///
/// # Arguments
///
/// * `list` - The statements, rewritten in place.
/// * `l` - The label.
fn continues(list: &mut [Stmt], l: Label) {
    for s in list.iter_mut() {
        if s.kind == StmtKind::Goto(l) {
            s.kind = StmtKind::Continue;
        } else if let StmtKind::Guard { then, .. } = &mut s.kind {
            continues(std::slice::from_mut(then.as_mut()), l);
        } else if let StmtKind::Switch { arms, .. } = &mut s.kind {
            for a in arms {
                match &mut a.body {
                    ArmBody::Inline(x) => continues(std::slice::from_mut(x.as_mut()), l),
                    ArmBody::Block(b) => continues(b, l),
                }
            }
        } else if matches!(
            s.kind,
            StmtKind::If { .. } | StmtKind::Block(_) | StmtKind::Try { .. }
        ) {
            for inner in lists(s) {
                continues(inner, l);
            }
        }
    }
}

/// Writes a loop body's last two jumps, `if (c) continue; B;`, as
/// `if (!c) B;`: the `continue` goes where the body's end goes anyway.
///
/// # Arguments
///
/// * `list` - The statements, rewritten in place.
/// * `cx` - What surrounds them.
///
/// # Returns
///
/// Whether the jumps were rewritten.
fn flips(list: &mut Vec<Stmt>, cx: &Cx) -> bool {
    let Some((a, b)) = last_two(list) else {
        return false;
    };
    let StmtKind::Guard { cond, then } = &list[a].kind else {
        return false;
    };
    if !cx.after.round || then.kind != StmtKind::Continue || word(&list[b]).is_none() {
        return false;
    }
    if matches!(list[b].kind, StmtKind::Guard { .. }) {
        return false;
    }
    let cond = negate(cond);
    let then = Box::new(list.remove(b));
    list[a].kind = StmtKind::Guard { cond, then };
    true
}

#[cfg(test)]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
mod tests;
