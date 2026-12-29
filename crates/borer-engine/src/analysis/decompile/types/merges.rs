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
/// every write of `v` is such a merge, a loaded `float` or a zero, and every
/// read of `v` is another merge's lane or kept half, the `float` its low bits
/// are or a `return` of a `float` function, nothing reads the kept bits: `v` is
/// the single `e`, and `float v; v = e;` says the same in C. A `return` of a
/// merge in a function returning `float` returns its lane. Any other read (a
/// cast, an integer operation, a copy) keeps the variable an integer, which holds
/// the bits of the float ([`merge_as_bits`]).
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
    let mut integers: BTreeSet<String> = BTreeSet::new();
    for name in names {
        let mut merges = 0usize;
        let low = low_single(&name);
        let fits = uses.on(&name).iter().map(|&k| {
            let line = &lines[k];
            if line.starts_with("//") || uses.declares(k) {
                return true;
            }
            let line = line.replace(&low, "0");
            let t = line.trim();
            let body = t.strip_suffix(';').unwrap_or(t);
            if let Some((lhs, rhs)) = body.split_once(" = ").filter(|(lhs, _)| is_ident(lhs)) {
                if let Some((kept, lane)) = single_merge(rhs) {
                    merges += usize::from(lhs == name);
                    return !float_cast_of(kept, &name) && !float_cast_of(lane, &name);
                }
                if lhs == name
                    && let Some(at) = whole_load(rhs, "float")
                {
                    return !mentions_ident(at, &name);
                }
            }
            if !mentions_ident(t, &name) {
                return true;
            }
            if const_chain(t).is_some_and(|chain| chain.contains(&name.as_str())) {
                return body.ends_with(" = 0");
            }
            returns_float && body == format!("return {name}")
        });
        let misfits = fits.filter(|fits| !fits).count();
        if merges > 0 && misfits == 0 {
            typed.push((name, "float"));
        } else if merges > 0 {
            integers.insert(name);
        }
    }
    drop(uses);
    if typed.is_empty() && integers.is_empty() && !changed {
        return text.to_owned();
    }
    let floats: BTreeSet<&str> = typed.iter().map(|(n, _)| n.as_str()).collect();
    for line in lines.iter_mut().filter(|l| !l.starts_with("//")) {
        merge_as_bits(line, &integers);
        if !floats.is_empty() {
            singles_by_name(line, &floats);
        }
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

/// The `float` the low 32 bits of an integer variable are, as the lifter spells
/// it.
///
/// # Arguments
///
/// * `name` - The variable.
fn low_single(name: &str) -> String {
    format!("{LOW_SINGLE_HEAD}{name}{LOW_SINGLE_TAIL}")
}

/// What stands before the variable in [`low_single`].
const LOW_SINGLE_HEAD: &str = "((union { uint32_t from; float to; }){ .from = ";

/// What stands after the variable in [`low_single`].
const LOW_SINGLE_TAIL: &str = " & 0xffffffff }).to";

/// Writes each `float` read out of a variable's low bits ([`low_single`]) as the
/// variable, where that is a `float` itself.
///
/// # Arguments
///
/// * `line` - A line of the body.
/// * `floats` - The variables declared `float`.
fn singles_by_name(line: &mut String, floats: &BTreeSet<&str>) {
    let mut out = String::new();
    let mut rest = line.as_str();
    while let Some((before, after)) = rest.split_once(LOW_SINGLE_HEAD) {
        out.push_str(before);
        rest = after;
        match after.split_once(LOW_SINGLE_TAIL) {
            Some((name, tail)) if floats.contains(name) => {
                out.push_str(name);
                rest = tail;
            }
            _ => out.push_str(LOW_SINGLE_HEAD),
        }
    }
    if !out.is_empty() {
        out.push_str(rest);
        *line = out;
    }
}

/// Returns the address an expression loads one value of a type from, `None` for
/// any other expression.
///
/// # Arguments
///
/// * `expr` - The expression, `*(float*)a1` or `*(float*)(a1 + 4)`.
/// * `ty` - The type loaded.
fn whole_load<'e>(expr: &'e str, ty: &str) -> Option<&'e str> {
    let at = expr
        .strip_prefix("*(")?
        .strip_prefix(ty)?
        .strip_prefix("*)")?;
    let grouped = at.starts_with('(') && balanced_end(at) == Some(at.len());
    (is_ident(at) || grouped).then_some(at)
}

/// Writes a float into a variable that stays an integer as its bits, and reads it
/// back out of it in a merge's lane as the float they are.
///
/// C converts the number on both, so `v = *(float*)p` would cut 1.5 to 1 and
/// `v + v` would add two integers. Only a lane of float arithmetic is read so:
/// one with a bitwise operator or a bit cast of its own has integer operands. A
/// variable right after a cast is left as it is, since the cast takes its number.
///
/// # Arguments
///
/// * `line` - A line of the body.
/// * `integers` - The variables, each with a merge written to it.
fn merge_as_bits(line: &mut String, integers: &BTreeSet<String>) {
    let indent = line.len() - line.trim_start().len();
    let body = line.trim().strip_suffix(';');
    let Some((lhs, rhs)) = body.and_then(|b| b.split_once(" = ")) else {
        return;
    };
    let loaded = [("float", "uint32_t"), ("double", "uint64_t")]
        .into_iter()
        .find_map(|(ty, bits)| Some((whole_load(rhs, ty)?, bits)));
    if let Some((at, bits)) = loaded {
        if integers.contains(lhs) {
            *line = format!("{}{lhs} = *({bits}*){at};", " ".repeat(indent));
        }
        return;
    }
    let bitwise = |lane: &str| {
        let operators = [" & ", " | ", " ^ ", " << ", " >> ", "~", ".from = "];
        operators.iter().any(|op| lane.contains(op))
    };
    let Some((kept, lane)) = single_merge(rhs).filter(|(_, l)| !is_ident(l) && !bitwise(l)) else {
        return;
    };
    let mut read = String::with_capacity(lane.len());
    let mut at = 0;
    for part in lane.split_inclusive(|c: char| !is_ident_char(c)) {
        let name = part.trim_end_matches(|c: char| !is_ident_char(c));
        let cast = lane.get(..at).is_some_and(|head| head.ends_with(')'));
        if integers.contains(name) && !cast && !reads_bits(lane, at) {
            read.push_str("*(float*)&");
        }
        read.push_str(part);
        at += part.len();
    }
    if read != lane {
        *line = format!(
            "{}{lhs} = ({kept}{MERGE_KEEP}({read}) & 0xffffffff);",
            " ".repeat(indent)
        );
    }
}

/// Tells whether `name` appears in `expr` where its bits are read rather than its
/// value ([`reads_bits`]).
///
/// # Arguments
///
/// * `expr` - An expression.
/// * `name` - The variable.
fn float_cast_of(expr: &str, name: &str) -> bool {
    word_positions(expr, name)
        .into_iter()
        .any(|at| reads_bits(expr, at))
}

/// Tells whether the variable at `at` stands right after an integer cast or an
/// `&`, which reads its bits.
///
/// # Arguments
///
/// * `expr` - An expression.
/// * `at` - Where the variable starts.
fn reads_bits(expr: &str, at: usize) -> bool {
    let head = expr.get(..at).unwrap_or("");
    head.ends_with("_t)") || head.ends_with("_t)(") || head.ends_with('&')
}
