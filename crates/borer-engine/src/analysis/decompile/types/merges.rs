//! Scalar singles merged into the low lane of a register, and the `float` such a
//! register is ([`float_lanes`]).

use super::*;
use crate::analysis::decompile::expr_render::render_fconst;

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

/// What a line does with a `uint64_t` variable, as far as its type goes.
enum Part<'t> {
    /// Nothing a `float` would change.
    Harmless,
    /// Nothing, where this other variable is a `float` too: the merge written
    /// to it keeps the upper half, or the lane merged in is that variable.
    With(&'t str),
    /// Something reads more of it than its low single, or gives it more.
    Whole,
}

/// Declares a register that only ever holds a scalar single as a `float`, and
/// reads and writes it by its name.
///
/// The lifter spells each access of a register the text declares an integer by
/// its bits (`Exec::float_read`, `Exec::written_float`): a load at the integer
/// type, a computed single through a union, and for `addss` and its kin, which
/// keep bits 63:32 of their register, `v = (v & 0xffffffff00000000) | (e &
/// 0xffffffff)`. When every write of `v` is one of these and every read takes
/// its low single or a merge's lane, nothing sees the bits above, and `float v;
/// v = e;` says the same in C. A kept half counts as no read only where the
/// variable the merge writes is such a `float` too. Any other line leaves the
/// text as the lifter wrote it.
///
/// # Arguments
///
/// * `text` - A decompiled function, header lines included.
///
/// # Returns
///
/// The text with those registers declared `float`.
pub(in crate::analysis::decompile) fn float_lanes(text: &str) -> String {
    if !text.contains(MERGE_KEEP) && !text.contains(LOW_SINGLE_HEAD) {
        return text.to_owned();
    }
    let mut lines: Vec<String> = text.lines().map(str::to_owned).collect();
    let returns_float = lines.iter().any(|l| l.starts_with("// signature: float "));
    let returned = returns_float && returned_lanes(&mut lines);
    let typed = single_names(&lines, returns_float);
    if typed.is_empty() {
        return if returned {
            lines.join("\n") + "\n"
        } else {
            text.to_owned()
        };
    }
    let floats: BTreeSet<&str> = typed.iter().map(|(n, _)| n.as_str()).collect();
    for line in lines.iter_mut().filter(|l| !l.starts_with("//")) {
        singles_by_name(line, &floats);
        if let Some(plain) = plain_single(line, &floats) {
            *line = plain;
        }
    }
    redeclare(&mut lines, &typed);
    lines.join("\n") + "\n"
}

/// Writes each merge a `float` function returns as its lane, and tells whether
/// there was one.
///
/// # Arguments
///
/// * `lines` - The function.
fn returned_lanes(lines: &mut [String]) -> bool {
    let mut changed = false;
    for line in lines {
        let lane = line
            .trim()
            .strip_prefix("return ")
            .and_then(|r| r.strip_suffix(';'))
            .and_then(single_merge)
            .map(|(_, lane)| format!("{}return {lane};", pad_of(line)));
        if let Some(lane) = lane {
            *line = lane;
            changed = true;
        }
    }
    changed
}

/// Returns the `uint64_t` variables that only ever hold a single, each with the
/// type to declare it.
///
/// # Arguments
///
/// * `lines` - The function.
/// * `returns_float` - Whether it returns a `float`.
fn single_names(lines: &[String], returns_float: bool) -> Vec<(String, &'static str)> {
    let names = uint64_names(lines);
    let uses = WordLines::of_words(lines, &names);
    let integers: BTreeSet<&str> = names.iter().map(String::as_str).collect();
    let mut fits: BTreeSet<&str> = BTreeSet::new();
    let mut needed_by: BTreeMap<String, Vec<&str>> = BTreeMap::new();
    for name in &names {
        let low = low_single(name);
        let (mut single, mut whole) = (false, false);
        for &k in uses.on(name) {
            let line = &lines[k];
            if line.starts_with("//") || uses.declares(k) {
                continue;
            }
            single |= line.contains(&low) || merged_into(line) == Some(name.as_str());
            match part(line, (name, &low), &integers, returns_float) {
                Part::Harmless => {}
                Part::With(by) => needed_by.entry(by.to_owned()).or_default().push(name),
                Part::Whole => {
                    whole = true;
                    break;
                }
            }
        }
        if single && !whole {
            fits.insert(name);
        }
    }
    let mut left: Vec<&str> = needed_by
        .keys()
        .map(String::as_str)
        .filter(|by| !fits.contains(by))
        .collect();
    while let Some(by) = left.pop() {
        for &name in needed_by.get(by).into_iter().flatten() {
            if fits.remove(name) {
                left.push(name);
            }
        }
    }
    let single = names.iter().filter(|name| fits.contains(name.as_str()));
    single.map(|name| (name.clone(), "float")).collect()
}

/// Returns the variable a line writes a merge to ([`single_merge`]).
///
/// # Arguments
///
/// * `line` - A line of the body.
fn merged_into(line: &str) -> Option<&str> {
    let (lhs, rhs) = line.trim().strip_suffix(';')?.split_once(" = ")?;
    (is_ident(lhs) && single_merge(rhs).is_some()).then_some(lhs)
}

/// Tells what a line does with a variable ([`Part`]).
///
/// # Arguments
///
/// * `line` - A line of the body that names it.
/// * `(name, low)` - The variable, and how the lifter spells its low single
///   ([`low_single`]).
/// * `integers` - The variables declared `uint64_t`.
/// * `returns_float` - Whether the function returns a `float`.
fn part<'t>(
    line: &'t str,
    (name, low): (&str, &str),
    integers: &BTreeSet<&str>,
    returns_float: bool,
) -> Part<'t> {
    let names = |text: &str| mentions_ident(&text.replace(low, "0"), name);
    if !names(line) {
        return Part::Harmless;
    }
    let harmless = |fits: bool| if fits { Part::Harmless } else { Part::Whole };
    let t = line.trim();
    let Some(body) = t.strip_suffix(';') else {
        return Part::Whole;
    };
    if let Some(chain) = const_chain(t).filter(|chain| chain.contains(&name)) {
        return harmless(chain.len() == 1 || body.ends_with(" = 0"));
    }
    let Some((lhs, rhs)) = body.split_once(" = ") else {
        return harmless(returns_float && body == format!("return {name}"));
    };
    if let Some(at) = whole_load(lhs, "uint32_t") {
        return harmless(rhs == name && !names(at));
    }
    if !is_ident(lhs) {
        return Part::Whole;
    }
    if let Some((kept, lane)) = single_merge(rhs) {
        let bits = names(lane) && lane != name && bitwise(&without_low_singles(lane));
        return if bits || reads_bits_of(kept, name) || reads_bits_of(lane, name) {
            Part::Whole
        } else if lhs != name {
            if names(kept) {
                Part::With(lhs)
            } else {
                Part::Harmless
            }
        } else if lane != name && integers.contains(lane) {
            Part::With(lane)
        } else {
            harmless(!bitwise(&outermost(lane)))
        };
    }
    harmless(lhs == name && single_written(rhs).is_some_and(|single| !names(&single)))
}

/// Returns the single whose bits a line writes to an integer variable, as the
/// `float` it is, `None` where it writes anything else.
///
/// # Arguments
///
/// * `rhs` - What it writes: a load, a constant, a float variable's bits or the
///   bits of a computed single.
fn single_written(rhs: &str) -> Option<String> {
    if let Some(name) = rhs.strip_prefix("*(uint32_t*)&") {
        return is_ident(name).then(|| name.to_owned());
    }
    if let Some(at) = whole_load(rhs, "uint32_t") {
        return Some(format!("*(float*){at}"));
    }
    if let Some(value) = rhs.strip_prefix(SINGLE_BITS_HEAD) {
        let value = value.strip_suffix(SINGLE_BITS_TAIL)?;
        return balanced(value).then(|| value.to_owned());
    }
    match parse_const(rhs).filter(|bits| *bits <= u64::from(u32::MAX))? {
        0 => Some("0".to_owned()),
        bits => Some(render_fconst(bits, Ty::F32)),
    }
}

/// Returns a line that writes a `float` variable, or stores one, without the
/// detour over its bits, `None` where it does neither.
///
/// # Arguments
///
/// * `line` - A line of the body.
/// * `floats` - The variables declared `float`.
fn plain_single(line: &str, floats: &BTreeSet<&str>) -> Option<String> {
    let (lhs, rhs) = line.trim().strip_suffix(';')?.split_once(" = ")?;
    let (lhs, rhs) = if floats.contains(lhs) {
        let single = match single_merge(rhs) {
            Some((_, lane)) => single_written(lane).unwrap_or_else(|| lane.to_owned()),
            None => single_written(rhs)?,
        };
        (lhs.to_owned(), single)
    } else {
        let at = whole_load(lhs, "uint32_t").filter(|_| floats.contains(rhs))?;
        (format!("*(float*){at}"), rhs.to_owned())
    };
    Some(format!("{}{lhs} = {rhs};", pad_of(line)))
}

/// Returns the text of an expression outside its parentheses, whose operator is
/// the one that makes its value.
///
/// # Arguments
///
/// * `expr` - The expression.
fn outermost(expr: &str) -> String {
    let mut depth = 0usize;
    expr.chars()
        .filter(|c| {
            depth = match c {
                '(' => depth + 1,
                ')' => depth.saturating_sub(1),
                _ => depth,
            };
            depth == 0
        })
        .collect()
}

/// Tells whether an expression has a bitwise operator or a bit cast.
///
/// # Arguments
///
/// * `expr` - The expression.
fn bitwise(expr: &str) -> bool {
    let operators = [" & ", " | ", " ^ ", " << ", " >> ", "~", ".from = "];
    operators.iter().any(|op| expr.contains(op))
}

/// What stands before a computed single whose bits are written.
const SINGLE_BITS_HEAD: &str = "((union { float from; uint32_t to; }){ .from = ";

/// What stands after it.
const SINGLE_BITS_TAIL: &str = " }).to";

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
    if line.contains(LOW_SINGLE_HEAD) {
        *line = with_low_singles(line, |name| floats.contains(name).then_some(name));
    }
}

/// Returns an expression with a zero for each low single it reads.
///
/// # Arguments
///
/// * `expr` - The expression.
fn without_low_singles(expr: &str) -> String {
    with_low_singles(expr, |name| is_ident(name).then_some("0"))
}

/// Replaces the low singles a text reads ([`low_single`]).
///
/// # Arguments
///
/// * `text` - The text.
/// * `spell` - What stands for the one of a variable, `None` to keep it.
fn with_low_singles<'t>(text: &'t str, spell: impl Fn(&'t str) -> Option<&'t str>) -> String {
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some((before, after)) = rest.split_once(LOW_SINGLE_HEAD) {
        out.push_str(before);
        rest = after;
        let named = after.split_once(LOW_SINGLE_TAIL);
        match named.and_then(|(name, tail)| Some((spell(name)?, tail))) {
            Some((spelled, tail)) => {
                out.push_str(spelled);
                rest = tail;
            }
            None => out.push_str(LOW_SINGLE_HEAD),
        }
    }
    out.push_str(rest);
    out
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

/// Tells whether `name` appears in `expr` where its bits are read rather than its
/// value ([`reads_bits`]).
///
/// # Arguments
///
/// * `expr` - An expression.
/// * `name` - The variable.
fn reads_bits_of(expr: &str, name: &str) -> bool {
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
