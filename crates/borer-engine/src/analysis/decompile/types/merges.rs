//! Scalar singles merged into the low lane of a register, and the `float` such a
//! register is ([`float_lanes`]).

use super::*;

/// What joins the kept half of a scalar single's merge to its new low
/// lane ([`single_merge`]); a text without it holds no merge.
const MERGE_KEEP: &str = " & 0xffffffff00000000) | (";

/// The kept half and the new low lane of a scalar single's merge,
/// `(a & 0xffffffff00000000) | (e & 0xffffffff)`.
///
/// # Arguments
///
/// * `rhs` - An expression, without its `;`.
fn single_merge(rhs: &str) -> Option<(&str, &str)> {
    let rest = rhs.strip_prefix('(')?;
    let (kept, rest) = rest.split_once(MERGE_KEEP)?;
    let lane = rest.strip_suffix(" & 0xffffffff)")?;
    if !(balanced(kept) && balanced(lane)) {
        return None;
    }
    let inner = lane
        .strip_prefix('(')
        .and_then(|l| l.strip_suffix(')'))
        .filter(|l| balanced(l));
    Some((kept, inner.unwrap_or(lane)))
}

/// Declares a register a scalar single only ever replaces the low lane
/// of as a `float`, and writes each of those replacements as plain
/// assignments.
///
/// `addss` and its kin keep bits 63:32 of their register, which the
/// lifter spells `v = (v & 0xffffffff00000000) | (e & 0xffffffff)`. When
/// every write of `v` is such a merge or a zero, and every read of `v` is
/// another merge's lane or kept half or a `return` of a `float`
/// function, nothing reads the kept bits: `v` is the single `e`, and
/// `float v; v = e;` says the same in C. A `return` of a merge in a
/// function returning `float` returns its lane. Any other read (a cast, an
/// integer operation, a copy) keeps the variable as it was.
///
/// # Arguments
///
/// * `text` - A decompiled function, header lines included.
///
/// # Returns
///
/// The text with those registers declared `float`.
pub(in crate::analysis::decompile) fn float_lanes(text: &str) -> String {
    if !text.contains(MERGE_KEEP) {
        return text.to_owned();
    }
    let mut lines: Vec<String> = text.lines().map(str::to_owned).collect();
    let returns_float = lines.iter().any(|l| l.starts_with("// signature: float "));
    let mut changed = false;
    if returns_float {
        for line in &mut lines {
            let indent = line.len() - line.trim_start().len();
            let lane = line
                .trim()
                .strip_prefix("return ")
                .and_then(|r| r.strip_suffix(';'))
                .and_then(single_merge)
                .map(|(_, lane)| lane.to_owned());
            if let Some(lane) = lane {
                *line = format!("{}return {lane};", " ".repeat(indent));
                changed = true;
            }
        }
    }
    let names = uint64_names(&lines);
    let uses = WordLines::of_words(&lines, &names);
    let mut typed: Vec<(String, &'static str)> = Vec::new();
    for name in names {
        let mut merges = 0usize;
        let fits = uses.on(&name).iter().all(|&k| {
            let line = &lines[k];
            if line.starts_with("//") || uses.declares(k) {
                return true;
            }
            let t = line.trim();
            let body = t.strip_suffix(';').unwrap_or(t);
            if let Some((lhs, rhs)) = body.split_once(" = ")
                && is_ident(lhs)
                && let Some((kept, lane)) = single_merge(rhs)
            {
                merges += usize::from(lhs == name);
                return !float_cast_of(kept, &name) && !float_cast_of(lane, &name);
            }
            if const_chain(t).is_some_and(|chain| chain.contains(&name.as_str())) {
                return body.ends_with(" = 0");
            }
            returns_float && body == format!("return {name}")
        });
        if fits && merges > 0 {
            typed.push((name, "float"));
        }
    }
    drop(uses);
    if typed.is_empty() && !changed {
        return text.to_owned();
    }
    let floats: BTreeSet<&str> = typed.iter().map(|(n, _)| n.as_str()).collect();
    for line in &mut lines {
        let indent = line.len() - line.trim_start().len();
        let t = line.trim();
        let Some((lhs, rhs)) = t.strip_suffix(';').and_then(|b| b.split_once(" = ")) else {
            continue;
        };
        if !floats.contains(lhs) {
            continue;
        }
        if let Some((_, lane)) = single_merge(rhs) {
            *line = format!("{}{lhs} = {lane};", " ".repeat(indent));
        }
    }
    redeclare(&mut lines, &typed);
    lines.join("\n") + "\n"
}

/// Tells whether `name` appears in `expr` right after an integer cast,
/// which reads its bits rather than its value.
///
/// # Arguments
///
/// * `expr` - An expression.
/// * `name` - The variable.
fn float_cast_of(expr: &str, name: &str) -> bool {
    word_positions(expr, name).into_iter().any(|at| {
        let head = expr.get(..at).unwrap_or("");
        head.ends_with("_t)") || head.ends_with("_t)(") || head.ends_with('&')
    })
}
