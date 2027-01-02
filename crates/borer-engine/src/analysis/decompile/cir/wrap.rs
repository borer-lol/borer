//! Wrapping guarded regions: the statements a `try` or `__try` protects
//! become one [`StmtKind::Try`], and the code its handlers run moves into
//! the handlers.
//!
//! The structurer lays the body out as if no exception could happen: the
//! protected blocks among the others, and the code only the runtime enters
//! (a landing pad, an `__except` body, a catch's continuation) after
//! them. Every statement carries the block it came from ([`Prov`](super::Prov)), so a
//! region is wrapped only where its boundaries are exact: the protected
//! statements form one run of one statement list, nothing else in the body
//! comes from a protected block, no jump enters the run past its first
//! label, and each handler's code is one run its entry label begins. A
//! region that fails any of these is left as laid out, with a comment
//! naming what handles it, rather than a `try` drawn around the wrong
//! statements.

use std::collections::{BTreeMap, BTreeSet};

use smallvec::SmallVec;

use super::{ArmBody, Body, Else, Handler, Head, Label, Stmt, StmtKind};

/// A guarded region, in the blocks the structurer emitted.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(in crate::analysis::decompile) struct Region {
    /// Whether it is structured exception handling, written `__try`.
    pub(in crate::analysis::decompile) seh: bool,
    /// The start addresses of the blocks it protects.
    pub(in crate::analysis::decompile) protected: BTreeSet<u64>,
    /// Its handlers, in the order the runtime tries them.
    pub(in crate::analysis::decompile) handlers: Vec<RegionHandler>,
    /// Blocks only the runtime's own dispatch runs (an Itanium landing
    /// pad's selector tests and its resume), which the `try` stands for.
    pub(in crate::analysis::decompile) dropped: BTreeSet<u64>,
    /// The protected address ranges, for the comment a region that does not
    /// wrap gets.
    pub(in crate::analysis::decompile) ranges: Vec<(u64, u64)>,
}

/// One handler of a [`Region`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub(in crate::analysis::decompile) struct RegionHandler {
    /// What it handles.
    pub(in crate::analysis::decompile) head: Head,
    /// A comment its body opens with: the funclet the runtime calls.
    pub(in crate::analysis::decompile) note: Option<String>,
    /// The block of the function the runtime enters for it, when its code
    /// is the function's own.
    pub(in crate::analysis::decompile) entry: Option<u64>,
    /// The start addresses of the blocks only that entry reaches.
    pub(in crate::analysis::decompile) owned: BTreeSet<u64>,
}

/// Wraps every region whose boundaries are exact, innermost first.
///
/// # Arguments
///
/// * `body` - The structured body.
/// * `regions` - The regions, in any order.
///
/// # Returns
///
/// The body, and how many regions were left unwrapped (each with a
/// comment naming its handlers).
pub(in crate::analysis::decompile) fn wrap(mut body: Body, regions: &[Region]) -> (Body, usize) {
    let mut order: Vec<&Region> = regions.iter().collect();
    order.sort_by_key(|r| r.protected.len());
    let mut neutral: BTreeSet<u64> = BTreeSet::new();
    let mut failed = 0;
    for r in order {
        let mut cuts = Vec::new();
        if apply(&mut body.stmts, &body.prov, r, &neutral, &mut cuts) {
            neutral.extend(r.protected.iter().copied());
            neutral.extend(r.dropped.iter().copied());
            for h in &r.handlers {
                neutral.extend(h.owned.iter().copied());
            }
        } else {
            for cut in cuts.into_iter().rev() {
                cut.restore(&mut body.stmts);
            }
            failed += 1;
            note_unwrapped(&mut body, r);
        }
    }
    (body, failed)
}

/// Runs removed from one statement list while trying a region.
struct Cut {
    /// Each enclosing statement and the index of the list in it.
    path: Vec<(usize, usize)>,
    /// A handler's start or the ordered positions of dispatch statements.
    at: SmallVec<[usize; 1]>,
    /// The statements at those positions.
    run: Vec<Stmt>,
}

impl Cut {
    /// Restores a cut after undoing all later cuts, so every enclosing
    /// statement is back at its original index.
    ///
    /// # Arguments
    ///
    /// * `list` - The root of the body.
    fn restore(self, mut list: &mut Vec<Stmt>) {
        for (i, j) in self.path {
            list = lists(&mut list[i]).swap_remove(j);
        }
        let Some(&start) = self.at.first() else {
            return;
        };
        if self.at.len() == 1 || self.at.last() == Some(&(start + self.run.len() - 1)) {
            list.splice(start..start, self.run);
            return;
        }
        let capacity = list.len() + self.run.len();
        let mut kept = std::mem::replace(list, Vec::with_capacity(capacity)).into_iter();
        for (i, stmt) in self.at.into_iter().zip(self.run) {
            list.extend(kept.by_ref().take(i - list.len()));
            list.push(stmt);
        }
        list.extend(kept);
    }
}

/// Wraps one region in place.
///
/// # Arguments
///
/// * `stmts` - The statements.
/// * `sets` - The original body's provenance table.
/// * `r` - The region.
/// * `neutral` - Blocks of regions already wrapped, whose statements may
///   sit inside this one's run.
/// * `cuts` - Handler and dispatch code to restore on failure.
///
/// # Returns
///
/// Whether the region wrapped. Only the cuts change the body before all
/// checks pass.
fn apply(
    stmts: &mut Vec<Stmt>,
    sets: &[Vec<u64>],
    r: &Region,
    neutral: &BTreeSet<u64>,
    cuts: &mut Vec<Cut>,
) -> bool {
    let any_block = |s: &Stmt, matches: &mut dyn FnMut(&u64) -> bool| {
        each_until(s, &mut |x| {
            usize::try_from(x.prov.0)
                .ok()
                .and_then(|p| sets.get(p))
                .is_some_and(|set| set.iter().any(&mut *matches))
        })
    };
    let within = |s: &Stmt, allowed: &BTreeSet<u64>| {
        !any_block(s, &mut |b| !allowed.contains(b) && !neutral.contains(b))
    };
    let mut runs = BTreeMap::new();
    for (k, h) in r.handlers.iter().enumerate() {
        let Some(entry) = h.entry else {
            continue;
        };
        if let Some((_, last)) = runs.get_mut(&entry) {
            *last = k;
            continue;
        }
        let total = count(stmts, &|s| own(s, sets, &h.owned));
        let index = cuts.len();
        if !detach(
            stmts,
            Some(Label(entry)),
            &|s| within(s, &h.owned),
            &mut Vec::new(),
            cuts,
        ) || count(&cuts[index].run, &|s| own(s, sets, &h.owned)) != total
        {
            return false;
        }
        runs.insert(entry, (index, k));
    }
    let dispatch = cuts.len();
    if !r.dropped.is_empty() {
        detach(
            stmts,
            None,
            &|s| {
                let mut seen = false;
                !any_block(s, &mut |b| {
                    seen = true;
                    !r.dropped.contains(b)
                }) && seen
            },
            &mut Vec::new(),
            cuts,
        );
        if count(stmts, &|s| own(s, sets, &r.dropped)) != 0 {
            return false;
        }
    }
    let protected = |s: &Stmt| own(s, sets, &r.protected);
    let mut all = Bounds::default();
    all.read(stmts, &protected);
    if all.protected == 0 {
        return false;
    }
    let touches = |s: &Stmt| any_block(s, &mut |b| r.protected.contains(b));
    let fits = |s: &Stmt| within(s, &r.protected);
    let Some((list, range)) = guarded_run(stmts, &touches, &fits) else {
        return false;
    };
    let mut inner = Bounds::default();
    inner.read(&list[range.clone()], &protected);
    let next = list.get(range.end);
    for &(i, _) in runs.values() {
        let run = &cuts[i].run;
        all.read(&run[..fall_through(run, next)], &protected);
    }
    if !inner.exact(&all, &cuts[dispatch..]) {
        return false;
    }
    let handlers = handlers(r, &runs, cuts, next);
    let start = range.start;
    let len = fall_through(&list[range.clone()], next);
    let guarded: Vec<_> = list.drain(range).take(len).collect();
    let prov = guarded.first().map_or(super::Prov::ENTRY, |s| s.prov);
    list.insert(
        start,
        Stmt {
            kind: StmtKind::Try {
                seh: r.seh,
                body: guarded,
                handlers,
            },
            prov,
        },
    );
    true
}

/// Moves the handler runs into their clauses, copying a run only when
/// several clauses share it.
///
/// # Arguments
///
/// * `r` - The region.
/// * `runs` - Each entry with its cut index and last clause index.
/// * `cuts` - The detached code.
/// * `next` - The statement following the `try`, if any.
fn handlers(
    r: &Region,
    runs: &BTreeMap<u64, (usize, usize)>,
    cuts: &mut [Cut],
    next: Option<&Stmt>,
) -> Vec<Handler> {
    r.handlers
        .iter()
        .enumerate()
        .map(|(k, h)| {
            let mut body = match h.entry.and_then(|e| runs.get(&e)) {
                Some(&(i, last)) if last == k => std::mem::take(&mut cuts[i].run),
                Some(&(i, _)) => cuts[i].run.clone(),
                None => Vec::new(),
            };
            body.truncate(fall_through(&body, next));
            if let Some(n) = &h.note {
                body.insert(
                    0,
                    Stmt {
                        kind: StmtKind::Comment(format!(" {n}")),
                        prov: super::Prov::ENTRY,
                    },
                );
            }
            Handler {
                head: h.head.clone(),
                body,
            }
        })
        .collect()
}

/// Facts used to check a proposed guarded run before moving it.
#[derive(Default)]
struct Bounds {
    /// Statements that belong to a protected block.
    protected: usize,
    /// Labels defined by the statements.
    labels: BTreeSet<Label>,
    /// Jumps to each label.
    jumps: BTreeMap<Label, usize>,
}

impl Bounds {
    /// Adds the facts of a statement list.
    ///
    /// # Arguments
    ///
    /// * `list` - The statements.
    /// * `protected` - Whether a statement is protected.
    fn read(&mut self, list: &[Stmt], protected: &dyn Fn(&Stmt) -> bool) {
        for s in list {
            each(s, &mut |x| {
                self.protected += usize::from(protected(x));
                jumps(x, &mut self.jumps);
                if let StmtKind::Label(l) = x.kind {
                    self.labels.insert(l);
                }
            });
        }
    }

    /// Checks that the run holds all protected code, no jump enters it
    /// and no label went missing. Its final jump to the following label
    /// can still be counted: it contributes equally to both sides, and
    /// its target is defined.
    ///
    /// # Arguments
    ///
    /// * `all` - The function after removing dispatch code and attaching the handlers.
    /// * `dispatch` - The only removed code. A new dangling jump must
    ///   target one of its labels, since wrapping adds no jumps.
    fn exact(&self, all: &Self, dispatch: &[Cut]) -> bool {
        let missing = |s: &Stmt| {
            if let StmtKind::Label(l) = s.kind {
                all.jumps.contains_key(&l) && !all.labels.contains(&l)
            } else {
                false
            }
        };
        self.protected == all.protected
            && self
                .labels
                .iter()
                .all(|l| all.jumps.get(l) == self.jumps.get(l))
            && dispatch.iter().all(|cut| count(&cut.run, &missing) == 0)
    }
}

/// Tells whether a statement itself (not what it holds) comes from one of
/// `blocks`; a label, a blank line or a `try` drawn around others is no
/// code of its own.
///
/// # Arguments
///
/// * `s` - The statement.
/// * `sets` - The addresses of each provenance id.
/// * `blocks` - Block start addresses.
///
/// # Returns
///
/// Whether it does.
fn own(s: &Stmt, sets: &[Vec<u64>], blocks: &BTreeSet<u64>) -> bool {
    !matches!(
        s.kind,
        StmtKind::Blank | StmtKind::Label(_) | StmtKind::Try { .. }
    ) && usize::try_from(s.prov.0)
        .ok()
        .and_then(|p| sets.get(p))
        .is_some_and(|set| set.iter().any(|b| blocks.contains(b)))
}

/// Counts the statements, nested ones included, a predicate holds for.
///
/// # Arguments
///
/// * `list` - The statements.
/// * `pred` - The predicate.
///
/// # Returns
///
/// How many statements it holds for.
pub(super) fn count(list: &[Stmt], pred: &dyn Fn(&Stmt) -> bool) -> usize {
    let mut n = 0;
    for s in list {
        each(s, &mut |x| n += usize::from(pred(x)));
    }
    n
}

/// Tells whether the statements, nested ones included, weigh at least
/// `n`: what [`count`] would sum, read only until the sum reaches `n`.
///
/// # Arguments
///
/// * `list` - The statements.
/// * `n` - The weight asked for.
/// * `weight` - Each statement's weight.
pub(super) fn weighs(list: &[Stmt], n: usize, weight: &dyn Fn(&Stmt) -> usize) -> bool {
    let mut left = n;
    left == 0
        || list.iter().any(|s| {
            each_until(s, &mut |x| {
                left = left.saturating_sub(weight(x));
                left == 0
            })
        })
}

/// Visits a statement and every statement it holds, outermost first.
///
/// # Arguments
///
/// * `s` - The statement.
/// * `f` - The visitor.
pub(super) fn each(s: &Stmt, f: &mut dyn FnMut(&Stmt)) {
    each_until(s, &mut |x| {
        f(x);
        false
    });
}

/// Visits a statement and every statement it holds, outermost first, until
/// the visitor says to stop.
///
/// # Arguments
///
/// * `s` - The statement.
/// * `f` - The visitor, `true` to stop.
///
/// # Returns
///
/// Whether the visitor stopped the walk.
fn each_until(s: &Stmt, f: &mut dyn FnMut(&Stmt) -> bool) -> bool {
    if f(s) {
        return true;
    }
    match &s.kind {
        StmtKind::If { then, other, .. } => {
            then.iter().any(|x| each_until(x, f))
                || match other {
                    None => false,
                    Some(Else::Block(b)) => b.iter().any(|x| each_until(x, f)),
                    Some(Else::If(next)) => each_until(next, f),
                }
        }
        StmtKind::Guard { then, .. } => each_until(then, f),
        StmtKind::While { body, .. }
        | StmtKind::DoWhile { body, .. }
        | StmtKind::For { body, .. }
        | StmtKind::Block(body) => body.iter().any(|x| each_until(x, f)),
        StmtKind::Switch { arms, .. } => arms.iter().any(|a| match &a.body {
            ArmBody::Inline(x) => each_until(x, f),
            ArmBody::Block(b) => b.iter().any(|x| each_until(x, f)),
        }),
        StmtKind::Try { body, handlers, .. } => {
            body.iter().any(|x| each_until(x, f))
                || handlers
                    .iter()
                    .any(|h| h.body.iter().any(|x| each_until(x, f)))
        }
        StmtKind::Expr(_)
        | StmtKind::Return(_)
        | StmtKind::Goto(_)
        | StmtKind::Label(_)
        | StmtKind::Break
        | StmtKind::Continue
        | StmtKind::Comment(_)
        | StmtKind::Asm(_)
        | StmtKind::Blank
        | StmtKind::Raw(_) => false,
    }
}

/// Returns the statement lists a statement holds directly, an `else if`'s
/// included. The two arms of an `if` fit inline on every walk of the tree.
///
/// # Arguments
///
/// * `s` - The statement.
///
/// # Returns
///
/// The lists, in the order the statement prints them.
pub(super) fn lists(s: &mut Stmt) -> SmallVec<[&mut Vec<Stmt>; 2]> {
    let mut out = SmallVec::new();
    push_lists(s, &mut out);
    out
}

/// Appends child lists in print order, sharing one buffer down an `else if` chain.
///
/// # Arguments
///
/// * `s` - The statement.
/// * `out` - The lists collected so far.
fn push_lists<'a>(s: &'a mut Stmt, out: &mut SmallVec<[&'a mut Vec<Stmt>; 2]>) {
    match &mut s.kind {
        StmtKind::If { then, other, .. } => {
            out.push(then);
            match other {
                None => {}
                Some(Else::Block(b)) => out.push(b),
                Some(Else::If(next)) => push_lists(next, out),
            }
        }
        StmtKind::Guard { then, .. } => push_lists(then, out),
        StmtKind::While { body, .. }
        | StmtKind::DoWhile { body, .. }
        | StmtKind::For { body, .. }
        | StmtKind::Block(body) => out.push(body),
        StmtKind::Switch { arms, .. } => {
            for a in arms {
                match &mut a.body {
                    ArmBody::Inline(x) => push_lists(x, out),
                    ArmBody::Block(b) => out.push(b),
                }
            }
        }
        StmtKind::Try { body, handlers, .. } => {
            out.push(body);
            out.extend(handlers.iter_mut().map(|h| &mut h.body));
        }
        StmtKind::Expr(_)
        | StmtKind::Return(_)
        | StmtKind::Goto(_)
        | StmtKind::Label(_)
        | StmtKind::Break
        | StmtKind::Continue
        | StmtKind::Comment(_)
        | StmtKind::Asm(_)
        | StmtKind::Blank
        | StmtKind::Raw(_) => {}
    }
}

/// Counts the jumps a statement itself makes, by label.
///
/// # Arguments
///
/// * `s` - The statement.
/// * `out` - Receives one count per jump.
pub(super) fn jumps(s: &Stmt, out: &mut BTreeMap<Label, usize>) {
    match &s.kind {
        StmtKind::Goto(l) => *out.entry(*l).or_default() += 1,
        StmtKind::Raw(text) => {
            let mut named = BTreeSet::new();
            crate::analysis::decompile::structure::note_jumps(text, &mut named);
            for va in named {
                *out.entry(Label(va)).or_default() += 1;
            }
        }
        StmtKind::Expr(_)
        | StmtKind::Return(_)
        | StmtKind::Label(_)
        | StmtKind::Break
        | StmtKind::Continue
        | StmtKind::If { .. }
        | StmtKind::Guard { .. }
        | StmtKind::While { .. }
        | StmtKind::DoWhile { .. }
        | StmtKind::For { .. }
        | StmtKind::Switch { .. }
        | StmtKind::Block(_)
        | StmtKind::Try { .. }
        | StmtKind::Comment(_)
        | StmtKind::Asm(_)
        | StmtKind::Blank => {}
    }
}

/// Moves either a handler's run or all runtime dispatch code into `cuts`.
///
/// # Arguments
///
/// * `list` - The statements, nested lists included.
/// * `entry` - For a handler, the label starting its run. For dispatch
///   code, `None` removes every matching statement.
/// * `fits` - Whether a statement belongs to the code being removed.
/// * `path` - The enclosing statements and their list indices.
/// * `cuts` - Receives removed statements in removal order.
///
/// # Returns
///
/// Whether a requested handler entry was found, stopping the search.
fn detach(
    list: &mut Vec<Stmt>,
    entry: Option<Label>,
    fits: &dyn Fn(&Stmt) -> bool,
    path: &mut Vec<(usize, usize)>,
    cuts: &mut Vec<Cut>,
) -> bool {
    if let Some(label) = entry {
        if let Some(start) = list
            .iter()
            .position(|s| matches!(s.kind, StmtKind::Label(l) if l == label))
        {
            let end = start + list[start..].iter().take_while(|s| fits(s)).count();
            cuts.push(Cut {
                path: path.clone(),
                at: SmallVec::from_buf([start]),
                run: list.drain(start..end).collect(),
            });
            return true;
        }
    } else {
        let mut at = SmallVec::new();
        let mut i = 0;
        let run = list
            .extract_if(.., |s| {
                let remove = fits(s);
                if remove {
                    at.push(i);
                }
                i += 1;
                remove
            })
            .collect();
        if !at.is_empty() {
            cuts.push(Cut {
                path: path.clone(),
                at,
                run,
            });
        }
    }
    for (i, stmt) in list.iter_mut().enumerate() {
        for (j, child) in lists(stmt).into_iter().enumerate() {
            path.push((i, j));
            let found = detach(child, entry, fits, path, cuts);
            path.pop();
            if found {
                return true;
            }
        }
    }
    false
}

/// Finds the outermost run of statements a region protects.
///
/// One statement that touches it but also holds outside code is looked into
/// instead. Labels opening the run stay before the `try`, where an outside
/// jump may still land.
///
/// # Arguments
///
/// * `list` - The statements.
/// * `touches` - Whether a statement holds code of the region.
/// * `fits` - Whether a statement holds code of the region only.
///
/// # Returns
///
/// The enclosing list and range, or `None` when the touching statements
/// do not form one run of fitting ones.
fn guarded_run<'a>(
    list: &'a mut Vec<Stmt>,
    touches: &dyn Fn(&Stmt) -> bool,
    fits: &dyn Fn(&Stmt) -> bool,
) -> Option<(&'a mut Vec<Stmt>, std::ops::Range<usize>)> {
    let mut hit = (0..list.len()).filter(|&k| touches(&list[k]));
    let first = hit.next()?;
    let last = hit.next_back().unwrap_or(first);
    if first == last && !fits(&list[first]) {
        let child = lists(&mut list[first])
            .into_iter()
            .find(|inner| inner.iter().any(touches))?;
        return guarded_run(child, touches, fits);
    }
    if !list[first..=last].iter().all(fits) {
        return None;
    }
    let mut start = first;
    while start <= last && matches!(list[start].kind, StmtKind::Label(_)) {
        start += 1;
    }
    (start <= last).then_some((list, start..last + 1))
}

/// Returns the length after dropping a jump to the label following the `try`.
///
/// # Arguments
///
/// * `body` - The guarded run or a handler.
/// * `next` - The statement after the `try`, if any.
fn fall_through(body: &[Stmt], next: Option<&Stmt>) -> usize {
    if let Some(StmtKind::Label(label)) = next.map(|s| &s.kind)
        && body
            .last()
            .is_some_and(|s| matches!(s.kind, StmtKind::Goto(l) if l == *label))
    {
        body.len() - 1
    } else {
        body.len()
    }
}

/// Writes a comment naming a region's handlers before the first statement
/// it protects and the labels opening it, or at the top when none is in the
/// text.
///
/// # Arguments
///
/// * `body` - The body.
/// * `r` - The region left unwrapped.
fn note_unwrapped(body: &mut Body, r: &Region) {
    let ranges: Vec<String> = r
        .ranges
        .iter()
        .map(|(s, e)| format!("{s:#x}..{e:#x}"))
        .collect();
    let heads: Vec<String> = r
        .handlers
        .iter()
        .map(|h| {
            let head = match &h.head {
                Head::Catch(decl) => format!("catch ({decl})"),
                Head::Except(filter) => {
                    let mut text = String::new();
                    super::print::expr(filter, &mut text);
                    format!("__except ({text})")
                }
                Head::Finally => "__finally".to_owned(),
            };
            let at = h.entry.map(|e| format!(" at {e:#x}"));
            let runs = h.note.as_ref().map(|n| format!(", {n}"));
            format!(
                "{head}{}{}",
                at.unwrap_or_default(),
                runs.unwrap_or_default()
            )
        })
        .collect();
    let text = format!(
        " {} {} not structured, its bounds are not exact: {}",
        if r.seh { "__try" } else { "try" },
        ranges.join(", "),
        heads.join("; ")
    );
    let sets = &body.prov;
    let mut at = body
        .stmts
        .iter()
        .position(|s| {
            let mut hit = false;
            each(s, &mut |x| hit |= own(x, sets, &r.protected));
            hit
        })
        .unwrap_or(0);
    while at > 0 && matches!(body.stmts[at - 1].kind, StmtKind::Label(_)) {
        at -= 1;
    }
    body.stmts.insert(
        at,
        Stmt {
            kind: StmtKind::Comment(text),
            prov: super::Prov::ENTRY,
        },
    );
}
