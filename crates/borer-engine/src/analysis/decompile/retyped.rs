//! The lines three typing passes retype, each checked against the line before
//! it: both are run as C on the same values.
//!
//! The passes are [`Pass::LaneLocals`], [`Pass::TypeLocals`] and
//! [`Pass::TypeParameters`]. Not checked are what [`Pass::SignedWords`]
//! retypes, a `for` line, a line with a remark inside, and a body the pass
//! gave another length: the last three are counted. A value cut by its target
//! is followed through names only, not through a field or the result.
//!
//! While a test records ([`recorded`]), each line that reads a name whose type
//! changed is kept with the types before and after ([`note`]), rewritten or
//! not. [`check`] judges a line, and [`table`] holds the lines of random
//! functions to a recorded table and prints those of real files.

mod check;
mod table;
mod tests;

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::Rc;

use super::Pass;
use super::ctext::{CTy, named_type};
use super::fields::read_layouts;
use super::interp::header;
use super::line::tokens;
use super::signature::printed;
use crate::program::{BinaryFormat, Program};

/// The key [`Types`] holds the result type under, which names no variable.
const RESULT: &str = "return";

/// The type of each name a header declares, each `base->field` its layout
/// lines size, and the function's result.
type Types = BTreeMap<String, CTy>;

/// One line a pass retyped.
#[derive(Debug, Clone)]
struct Retyped {
    /// The machine word in bits.
    word: u8,
    /// The image's format, which picks the library's declarations.
    format: BinaryFormat,
    /// The pass.
    pass: Pass,
    /// The types before it.
    was: Rc<Types>,
    /// The types after it.
    now: Rc<Types>,
    /// The types after the last line recorded.
    last: Rc<Types>,
    /// The line before it.
    old: String,
    /// The line after it, `None` for a whole body that got another length.
    new: Option<String>,
}

/// What a test records of the typing passes.
#[derive(Debug)]
struct Recorder {
    /// What the next line recorded starts as: the machine, the pass running
    /// and the types so far.
    next: Retyped,
    /// The body lines so far.
    body: Vec<String>,
    /// The lines retyped.
    lines: Vec<Retyped>,
}

thread_local! {
    /// The recording a test made on this thread, `None` outside one.
    static RECORDER: RefCell<Option<Recorder>> = const { RefCell::new(None) };
}

/// Records the lines `f` retypes on this thread.
///
/// # Arguments
///
/// * `program` - The image the text is of.
/// * `f` - What runs the passes.
fn recorded(program: &Program, f: impl FnOnce()) -> Vec<Retyped> {
    let next = Retyped {
        word: program.arch.word_bits(),
        format: program.format,
        pass: Pass::LaneLocals,
        was: Rc::default(),
        now: Rc::default(),
        last: Rc::default(),
        old: String::new(),
        new: None,
    };
    let (body, lines) = (Vec::new(), Vec::new());
    RECORDER.set(Some(Recorder { next, body, lines }));
    f();
    let mut lines = RECORDER.take().map_or_default(|r| r.lines);
    if let Some(last) = lines.last().map(|l| Rc::clone(&l.now)) {
        for line in &mut lines {
            line.last = Rc::clone(&last);
        }
    }
    lines
}

/// Notes the pass that runs next and the text it is given.
///
/// [`Pass::TypeLocals`] rewrites lines and types after its last strip, so
/// what it left is noted here, when the next pass starts.
///
/// # Arguments
///
/// * `pass` - The pass.
/// * `text` - The text.
pub(super) fn enter(pass: Pass, text: &str) {
    let running = RECORDER.with_borrow(|r| r.as_ref().map(|r| r.next.pass));
    if running == Some(Pass::TypeLocals) {
        let lines: Vec<String> = text.lines().map(str::to_owned).collect();
        note(&[], &lines);
    }
    RECORDER.with_borrow_mut(|r| {
        if let Some(r) = r {
            r.next.pass = pass;
            r.next.was = Rc::new(types(text, r.next.word));
            let (_, at) = header::lines(text);
            r.body = text.lines().skip(at).map(str::to_owned).collect();
        }
    });
}

/// Records each body line that changed since the last note and each that
/// names a variable whose type did.
///
/// Lines are paired by their place in the body. In a body of another length
/// nothing says which line became which, so it is recorded once, whole.
///
/// # Arguments
///
/// * `typed` - The types the pass gives names its header may not declare
///   with them yet.
/// * `lines` - The function, header lines included.
pub(super) fn note(typed: &[(String, &'static str)], lines: &[String]) {
    RECORDER.with_borrow_mut(|r| {
        let Some(r) = r else {
            return;
        };
        let text = lines.join("\n");
        let (word, was) = (r.next.word, Rc::clone(&r.next.was));
        let mut now = types(&text, word);
        let typed = typed.iter();
        now.extend(typed.filter_map(|(n, ty)| Some((n.clone(), named_type(ty, word)?))));
        let (_, at) = header::lines(&text);
        let now = Rc::new(now);
        let new: Vec<String> = lines.iter().skip(at).cloned().collect();
        let old = std::mem::replace(&mut r.body, new.clone());
        let changed = |w: &str| (was.get(w).zip(now.get(w))).is_some_and(|(a, b)| a != b);
        r.next.now = Rc::clone(&now);
        if old.len() == new.len() {
            for (old, new) in old.into_iter().zip(new) {
                let same = old == new && !tokens(&old).any(changed);
                if !same && !old.trim_start().starts_with("//") {
                    let (new, next) = (Some(new), r.next.clone());
                    r.lines.push(Retyped { old, new, ..next });
                }
            }
        } else {
            let old = format!("{} lines became {}", old.len(), new.len());
            r.lines.push(Retyped {
                old,
                ..r.next.clone()
            });
        }
        r.next.was = now;
    });
}

/// Splits a line of the text before the pass as the pass splits it, so the
/// lines after it still pair up.
///
/// # Arguments
///
/// * `left` - The number of lines from it to the end.
/// * `lines` - What it becomes.
pub(super) fn split(left: usize, lines: &[String]) {
    RECORDER.with_borrow_mut(|r| {
        if let Some(r) = r
            && let Some(at) = r.body.len().checked_sub(left)
        {
            r.body.splice(at..=at, lines.iter().cloned());
        }
    });
}

/// Reads the types a text's header gives.
///
/// # Arguments
///
/// * `text` - A decompiled function.
/// * `word` - The machine word in bits.
///
/// # Panics
///
/// When a declaration does not read.
fn types(text: &str, word: u8) -> Types {
    let (all, body) = header::lines(text);
    let head = all.get(..body).unwrap_or_default();
    let mut out = Types::new();
    let read = header::header(head, word).expect("the header reads");
    for (name, ty, _) in &read.declared {
        let array = read.arrays.contains(name);
        out.insert(name.clone(), if array { ty.to() } else { *ty });
    }
    for (base, fields) in read_layouts(head) {
        for (off, width) in fields {
            let below = if off < 0 { "neg" } else { "" };
            let field = format!("{base}->field_{below}{:#x}", off.unsigned_abs());
            out.insert(field, width.ty);
        }
    }
    if let Ok(signature) = printed(text, word) {
        out.extend(signature.params);
        out.extend(signature.ret.map(|ty| (RESULT.to_owned(), ty)));
    }
    out
}
