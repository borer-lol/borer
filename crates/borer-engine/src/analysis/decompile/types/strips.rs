//! The casts and masks a variable's declared type makes redundant, found in a
//! line and taken out of it.

use std::borrow::Cow;
use std::cell::LazyCell;
use std::ops::Range;

use super::super::kept::{Fate, Wide};
use super::super::lexer::Line;
use super::*;

/// A variable whose narrow type makes casts and a mask of it redundant
/// ([`narrow_type`]), or a word whose casts to it are.
#[derive(Debug, Clone, Copy)]
pub(in crate::analysis::decompile) struct Narrow<'t> {
    /// Its name.
    pub(in crate::analysis::decompile) name: &'t str,
    /// Its type.
    pub(in crate::analysis::decompile) ty: &'t str,
    /// The wider type the text took it for so far, if it is new to its narrow
    /// one: then every read of it is judged.
    pub(in crate::analysis::decompile) was: Option<Wide>,
}

/// Removes variables' redundant casts and masks from a line, and the
/// parentheses left around a bare name.
///
/// # Arguments
///
/// * `line` - The line.
/// * `variables` - The variables.
/// * `declared` - The function's types.
pub(in crate::analysis::decompile) fn strip_width(
    line: &str,
    variables: &[Narrow<'_>],
    declared: &Declared<'_>,
) -> String {
    let mut stripped = strip_casts(line, variables, declared);
    for Narrow { name, .. } in variables {
        if stripped.contains(&format!("({name})")) {
            stripped = Cow::Owned(unwrap_parens(&stripped, name));
        }
    }
    stripped.into_owned()
}

/// Removes variables' redundant casts and masks from a line.
///
/// A narrow type computes in `int` or `unsigned int` where the masked or
/// extended value computed in the machine's 64 bits: `(a2 & 0xffffffff) <<
/// 0xa` keeps the bits shifted past 32, `a2 << 0xa` of a `uint32_t` loses
/// them. Where the line takes such a bit ([`fates`]) the variable is cast to
/// the machine's word instead, and in a line that does not read too. A cast of
/// a masked sum the variable is in goes before one of the variable where the
/// line is shorter for it.
///
/// # Arguments
///
/// * `line` - The line.
/// * `variables` - The variables.
/// * `declared` - The function's types.
pub(super) fn strip_casts<'l>(
    line: &'l str,
    variables: &[Narrow<'_>],
    declared: &Declared<'_>,
) -> Cow<'l, str> {
    let in_code = in_code(line);
    let mut found: Vec<Strip<'_>> = (variables.iter())
        .flat_map(|v| strips(line, &in_code, *v, declared.word))
        .collect();
    found.sort_by_key(|strip| strip.span.start);
    let mut end = 0;
    found.retain(|strip| {
        let free = strip.span.start >= end;
        if free {
            end = strip.span.end;
        }
        free
    });
    let fates = decided(line, &found, declared);
    let names = written(line, &found, &fates);
    let cast: Vec<usize> = (found.iter().zip(&fates))
        .filter(|(strip, fate)| strip.group.is_none() && fate.is_some_and(|f| f.cast.is_some()))
        .map(|(strip, _)| strip.span.start)
        .collect();
    if cast.is_empty() {
        return names;
    }
    let mut groups = masked_groups(line, declared);
    groups.retain(|group| {
        let Group { start, mask, .. } = group;
        let apart =
            |strip: &Strip<'_>| strip.span.end <= mask.start || mask.end <= strip.span.start;
        group.operand == Operand::Group
            && cast.iter().any(|at| (*start..mask.start).contains(at))
            && found.iter().all(apart)
    });
    if groups.is_empty() {
        return names;
    }
    found.extend(groups.into_iter().map(Strip::of_group));
    found.sort_by_key(|strip| strip.span.start);
    let grouped = written(line, &found, &decided(line, &found, declared));
    if grouped.len() < names.len() {
        grouped
    } else {
        names
    }
}

/// Casts the reads of a variable to the machine's word where the narrow type it
/// may have would drop bits the line takes ([`fates`]).
///
/// The mask of one stays, so the line has one value whether the type has 32
/// bits or 64: `(n & 0xffffffff) << 8` is `((uint64_t)n & 0xffffffff) << 8`.
///
/// # Arguments
///
/// * `line` - The line.
/// * `name` - The variable.
/// * `ty` - The narrow type.
/// * `declared` - The function's types.
pub(super) fn widen_reads(
    line: &str,
    name: &str,
    ty: &'static str,
    declared: &Declared<'_>,
) -> String {
    let lexed = Line::of(line);
    let was = Wide::word(declared.word);
    let read = |at: usize| {
        let span = at..at + name.len();
        let field =
            (line.get(..at)).is_some_and(|head| head.ends_with("->") || head.ends_with('.'));
        !field && lexed.token_at(at).is_some() && !written_at(line, &span)
    };
    let widened = |at: usize| {
        let ty = named_type(ty, 64)?;
        let span = at..at + name.len();
        let operand = Operand::Name { name, ty, was };
        Some(Strip {
            span: span.clone(),
            text: name,
            cut: Some(Cut { span, operand }),
            group: None,
        })
    };
    let reads = word_positions(line, name)
        .into_iter()
        .filter(|&at| read(at));
    let found: Vec<Strip<'_>> = reads.filter_map(widened).collect();
    written(line, &found, &decided(line, &found, declared)).into_owned()
}

/// Returns what tells whether a name of a line is outside its literals and
/// comments, given the name's bytes.
///
/// # Arguments
///
/// * `line` - The line.
fn in_code(line: &str) -> impl Fn(&Range<usize>) -> bool {
    let opened = line.find(['"', '\'', '/']);
    let lexed = LazyCell::new(move || Line::of(line));
    move |span| {
        opened.is_none_or(|opened| ends_before(line, span, opened))
            || lexed.token_at(span.start).is_some()
    }
}

/// Finds the reads and writes of a variable in a line: a field of its name is
/// none, and neither is a word of a literal or a comment, or an address the line
/// reads through ([`reads_through`]).
///
/// # Arguments
///
/// * `line` - The line.
/// * `in_code` - Tells whether a name of it is outside literals and comments.
/// * `name` - The variable's name.
fn places(
    line: &str,
    in_code: &impl Fn(&Range<usize>) -> bool,
    name: &str,
) -> impl Iterator<Item = Range<usize>> {
    let spans = word_positions(line, name).into_iter();
    spans
        .map(move |at| at..at + name.len())
        .filter(move |span| {
            let head = line.get(..span.start).unwrap_or("");
            let through = line.get(span.end..).is_some_and(reads_through);
            !(through || head.ends_with("->") || head.ends_with('.')) && in_code(span)
        })
}

/// Returns the locals and globals a statement gives a signed integer type,
/// with that type: the lifter's own types are unsigned.
///
/// A register's name or a variable's counts only as wide as the machine word:
/// a narrower one took its type from the reads of the text.
///
/// # Arguments
///
/// * `lines` - The function, header lines included.
/// * `model` - What the file's type names mean.
pub(super) fn stated_signed(lines: &[String], model: DataModel<'_>) -> BTreeMap<String, CTy> {
    let header = lines.iter().take_while(|l| !l.trim().is_empty());
    let named = header.filter_map(|l| infer::declaration(l));
    let named: Vec<&str> = named
        .filter(|(ty, _)| !ty.starts_with("uint") && !matches!(*ty, "float" | "double"))
        .flat_map(|(_, names)| names)
        .collect();
    if named.is_empty() {
        return BTreeMap::new();
    }
    let declared = Declared::read(lines, model);
    let stated = named.into_iter().filter_map(|name| {
        let signed = declared.signed(name)?;
        let lifted = is_register_name(name) || vars::is_var_name(name);
        let whole = signed.bits(model.word) == Some(model.word);
        (!lifted || whole).then(|| (name.to_owned(), signed))
    });
    stated.collect()
}

/// Casts the bare reads of signed names to the unsigned type of their width
/// in a function's body, where a line shows the sign ([`read_unsigned`]).
///
/// The line of a `switch` does not tell alone: its labels do ([`switches_low`]).
///
/// # Arguments
///
/// * `lines` - The function, header lines included, its body rewritten.
/// * `signed` - The names, with their types ([`stated_signed`]).
/// * `declared` - The function's types.
pub(super) fn read_all_unsigned(
    lines: &mut [String],
    signed: &BTreeMap<String, CTy>,
    declared: &Declared<'_>,
) {
    if signed.is_empty() {
        return;
    }
    let body = lines.iter().take_while(|l| !l.trim().is_empty()).count();
    for at in body..lines.len() {
        let rest = lines.get(at..).unwrap_or_default();
        let Some(line) = rest.first().filter(|l| !l.starts_with("//")) else {
            continue;
        };
        let named = tokens(line).filter_map(|word| signed.get_key_value(word));
        let named: BTreeMap<&str, CTy> = named
            .filter(|&(name, &ty)| !switches_low(rest, name, ty, declared.word))
            .map(|(name, ty)| (name.as_str(), *ty))
            .collect();
        let Cow::Owned(read) = read_unsigned(line, &named, declared) else {
            continue;
        };
        if let Some(line) = lines.get_mut(at) {
            *line = read;
        }
    }
}

/// Tells whether the first line is a `switch` on a signed name alone with
/// every label below the name's sign bit: a value below zero then matches none
/// of them, read with its sign or without.
///
/// The labels of a `switch` inside it count too, and one that is no constant
/// may be any value.
///
/// # Arguments
///
/// * `lines` - The text from the line on.
/// * `name` - The name.
/// * `ty` - Its type.
/// * `word` - The machine word in bits.
fn switches_low(lines: &[String], name: &str, ty: CTy, word: u8) -> bool {
    let Some((head, rest)) = lines.split_first() else {
        return false;
    };
    let inside = |l: &&String| !closes_scope(l.trim_start()) || indent_of(l) > indent_of(head);
    let cases = rest.iter().take_while(inside).map(|l| l.trim_start());
    let mut labels = cases
        .filter(|l| is_case(l))
        .flat_map(|l| l.split("case ").skip(1));
    let low = |label: &str| {
        let value = label
            .split_once(':')
            .and_then(|(value, _)| parse_const(value));
        let sign = ty
            .bits(word)
            .and_then(|bits| value?.checked_shr(u32::from(bits) - 1));
        sign == Some(0)
    };
    switch_opener(head.trim_start()) == Some(name) && labels.all(low)
}

/// Casts the bare reads of signed names to the unsigned type of their width
/// where the line shows the sign ([`fates`]).
///
/// The text reads a name as the machine does, unsigned unless a cast says
/// otherwise, whatever type a statement gave it: `count >> 3` of an `int` is
/// `(uint32_t)count >> 3`, and `count + 1` in 32 bits stays. A `count >>= 3` is
/// written out for the cast ([`steps_written_out`]).
///
/// # Arguments
///
/// * `line` - A line of the body.
/// * `signed` - The names, with their types.
/// * `declared` - The function's types.
pub(super) fn read_unsigned<'l>(
    line: &'l str,
    signed: &BTreeMap<&str, CTy>,
    declared: &Declared<'_>,
) -> Cow<'l, str> {
    let text = steps_written_out(line, signed, declared);
    let mut reads = bare_names(&text, signed, declared.word);
    reads.retain(|read| !written_at(&text, &read.span));
    if reads.is_empty() {
        return text;
    }
    if let Cow::Owned(read) = written(&text, &reads, &decided(&text, &reads, declared)) {
        return Cow::Owned(read);
    }
    text
}

/// Finds the names of a line outside its literals and comments, read or
/// written, as places that would take a cast to the unsigned type of their
/// width.
///
/// # Arguments
///
/// * `line` - The line.
/// * `signed` - The names, with their types.
/// * `word` - The machine word in bits.
///
/// # Returns
///
/// The places in the line's order.
fn bare_names<'n>(line: &str, signed: &BTreeMap<&'n str, CTy>, word: u8) -> Vec<Strip<'n>> {
    let in_code = in_code(line);
    let mut names: Vec<Strip<'n>> = Vec::new();
    for (&name, &ty) in signed {
        if let Some(was) = ty.bits(word).map(Wide::unsigned) {
            let operand = Operand::Name { name, ty, was };
            let spans = places(line, &in_code, name);
            names.extend(spans.map(|span| Strip::of_name(name, operand, span)));
        }
    }
    names.sort_by_key(|name| name.span.start);
    names
}

/// Writes each `>>=`, `/=` and `%=` of a signed name out as an `=` where the
/// sign shows: the read `count = count >> 3` has takes the cast that the target
/// of `count >>= 3` cannot.
///
/// What any other operator leaves in the name does not depend on its sign.
///
/// # Arguments
///
/// * `line` - The line.
/// * `signed` - The names, with their types.
/// * `declared` - The function's types.
fn steps_written_out<'l>(
    line: &'l str,
    signed: &BTreeMap<&str, CTy>,
    declared: &Declared<'_>,
) -> Cow<'l, str> {
    let mut text = Cow::Borrowed(line);
    if ![">>=", "/=", "%="].iter().any(|step| line.contains(*step)) {
        return text;
    }
    let names = bare_names(line, signed, declared.word);
    for Strip {
        span,
        text: name,
        cut,
        ..
    } in names.into_iter().rev()
    {
        let (Some(cut), Some((assignment, read))) = (cut, as_assignment(&text, &span)) else {
            continue;
        };
        let read = Strip::of_name(name, cut.operand, read);
        let fates = decided(&assignment, &[read], declared);
        if fates.iter().flatten().any(|fate| fate.cast.is_some()) {
            text = Cow::Owned(assignment);
        }
    }
    text
}

/// Returns a line with the `>>=`, the `/=` or the `%=` of a name written as an
/// `=` of the name shifted or divided, and the bytes of that read.
///
/// # Arguments
///
/// * `line` - The line.
/// * `target` - The name's bytes.
///
/// # Returns
///
/// `None` where no such operator follows the name.
fn as_assignment(line: &str, target: &Range<usize>) -> Option<(String, Range<usize>)> {
    const ASSIGNS: &str = " = ";
    let lexed = Line::of(line);
    let step = lexed.token_at(target.start)? + 1;
    let operator = match lexed.punct(step) {
        ">>=" => ">>",
        "/=" => "/",
        "%=" => "%",
        _ => return None,
    };
    let mut k = step + 1;
    let end = loop {
        let token = lexed.toks.get(k)?;
        match lexed.punct(k) {
            ")" | "," | ";" => break token.at,
            "(" | "[" => k = lexed.closing(k)? + 1,
            _ => k += 1,
        }
    };
    let value = grouped(line.get(lexed.toks.get(step)?.end..end)?.trim());
    let (head, tail) = (line.get(..target.end)?, line.get(end..)?);
    let name = line.get(target.clone())?;
    let read = target.end + ASSIGNS.len();
    let assignment = format!("{head}{ASSIGNS}{name} {operator} {value}{tail}");
    Some((assignment, read..read + name.len()))
}

/// Tells whether a name is a token of its line because it ends before
/// anything that may open a literal or a comment.
///
/// A prefix of a literal (`L"a"`) ends right where it opens, and a number may
/// take a name behind its `.` or the sign of its exponent, so neither counts.
///
/// # Arguments
///
/// * `line` - The line.
/// * `name` - The name's bytes.
/// * `opened` - The first quote or `/`.
fn ends_before(line: &str, name: &Range<usize>, opened: usize) -> bool {
    let head = line.get(..name.start).unwrap_or("");
    name.end < opened && !head.ends_with(['.', '+', '-'])
}

/// Drops each 32-bit mask of a value C computes as an `unsigned int`, and the
/// parentheses that only held it together: a pair around it, an index's, or an
/// assigned or returned value's.
///
/// Where the line takes bits C drops ([`fates`]) the value is cast:
/// `((v + 1) & 0xffffffff) * 2` is `(uint64_t)(v + 1) * 2`.
///
/// # Arguments
///
/// * `line` - One line of the text, rewritten in place.
/// * `declared` - The function's types.
pub(super) fn drop_unsigned_masks(line: &mut String, declared: &Declared<'_>) {
    let groups = masked_groups(line, declared).into_iter();
    let groups: Vec<Strip<'_>> = groups.map(Strip::of_group).collect();
    if let Cow::Owned(dropped) = written(line, &groups, &decided(line, &groups, declared)) {
        *line = dropped;
    }
}

/// Decides what becomes of each place of a line ([`fates`]).
///
/// # Arguments
///
/// * `line` - The line.
/// * `strips` - The places, in the line's order.
/// * `declared` - The function's types.
///
/// # Returns
///
/// One answer for each, `None` where the value stays as it is.
fn decided(line: &str, strips: &[Strip<'_>], declared: &Declared<'_>) -> Vec<Option<Fate>> {
    let cuts: Vec<Cut<'_>> = strips.iter().filter_map(|s| s.cut.clone()).collect();
    let mut fates = fates(line, &cuts, declared).into_iter();
    let fate = |strip: &Strip<'_>| strip.cut.as_ref().and_then(|_| fates.next());
    strips.iter().map(fate).collect()
}

/// Returns a line with each of its places rewritten, the line itself where
/// every place is the text that replaces it.
///
/// # Arguments
///
/// * `line` - The line.
/// * `strips` - The places, in the line's order.
/// * `fates` - What becomes of each ([`decided`]).
fn written<'l>(line: &'l str, strips: &[Strip<'_>], fates: &[Option<Fate>]) -> Cow<'l, str> {
    let mut edits: Vec<Edit<'_>> = Vec::new();
    for (strip, fate) in strips.iter().zip(fates) {
        if let (Some(group), Some(fate)) = (&strip.group, fate) {
            group.rewrite(line, *fate, &mut edits);
        } else {
            let Range { start, end } = strip.span;
            let cast = fate.and_then(|fate| fate.cast);
            edits.extend(cast.map(|cast| (start, start, cast)));
            if line.get(start..end) != Some(strip.text) {
                edits.push((start, end, strip.text));
            }
        }
    }
    if edits.is_empty() {
        return Cow::Borrowed(line);
    }
    edits.sort_unstable();
    edits.dedup();
    let mut out = String::with_capacity(line.len());
    let mut from = 0;
    for (start, end, text) in edits {
        out.push_str(line.get(from..start).unwrap_or(""));
        out.push_str(text);
        from = end;
    }
    out.push_str(line.get(from..).unwrap_or(""));
    Cow::Owned(out)
}

/// What follows a parenthesized value cut to 32 bits.
pub(super) const MASKED_GROUP: &str = ") & 0xffffffff";

/// What a value C may compute in `unsigned int` holds where no name in it is
/// declared so.
///
/// A cast, a global and a helper spell the width (`uint32_t`, `g32_140002000`,
/// `mulhi32`), and a field has the type its layout line gives.
const MAY_BE_UINT: [&str; 2] = ["32", "->"];

/// A change of a line: the bytes from the first place to the second, and the
/// text they become.
type Edit<'t> = (usize, usize, &'t str);

/// A value of a line under a 32-bit mask.
#[derive(Debug, Clone)]
struct Group {
    /// Where it starts, a `~` or a `-` in front of it included.
    start: usize,
    /// Where its own parentheses open and close, if it has any.
    parens: Option<(usize, usize)>,
    /// The bytes of the mask.
    mask: Range<usize>,
    /// What the mask is of, [`Operand::Group`] or [`Operand::Settled`].
    operand: Operand<'static>,
}

impl Group {
    /// Casts the value or drops its mask, as decided, with the parentheses that
    /// only held the two together.
    ///
    /// # Arguments
    ///
    /// * `line` - The line.
    /// * `fate` - What becomes of the mask.
    /// * `edits` - Receives the changes.
    fn rewrite(&self, line: &str, fate: Fate, edits: &mut Vec<Edit<'_>>) {
        edits.extend(fate.cast.map(|cast| (self.start, self.start, cast)));
        if fate.stays {
            return;
        }
        edits.push((self.mask.start, self.mask.end, ""));
        let cast = fate.cast.is_some();
        let bare = (self.parens).filter(|&(open, _)| !cast && open == self.start);
        let (mut o, mut c) = (self.start, self.mask.end);
        while o > 0 {
            let head = line.get(..o - 1).unwrap_or("");
            match (line.get(o - 1..o), line.get(c..c + 1), bare) {
                (Some("("), Some(")"), _) if bare.is_some() || cast && !needs_parens(head) => {
                    edits.extend([(o - 1, o, ""), (c, c + 1, "")]);
                    o -= 1;
                    c += 1;
                }
                (Some(before), Some(after), Some((open, close)))
                    if before == "[" && after == "]"
                        || before == " "
                            && (ends_in_assignment(head) || head.ends_with("return"))
                            && matches!(after, ";" | ")" | ",") =>
                {
                    edits.extend([(open, open + 1, ""), (close, close + 1, "")]);
                    break;
                }
                _ => break,
            }
        }
    }
}

/// Finds the values of a line that a 32-bit mask cuts and that C may compute in
/// `unsigned int`.
///
/// They name something narrow or hold a 32-bit value ([`MAY_BE_UINT`]), as
/// `*(uint32_t*)a1 * *(uint32_t*)a2` does.
///
/// Parentheses that are a call's, or whose value a cast or a load takes first
/// (`*(int16_t*)(v + 4) & 0xffffffff`), are not what the mask cuts
/// ([`starts_operand`]). A line past [`LINE_MAX`] has none.
///
/// # Arguments
///
/// * `line` - The line.
/// * `declared` - The function's types.
fn masked_groups(line: &str, declared: &Declared<'_>) -> Vec<Group> {
    let mut groups = Vec::new();
    if line.len() > LINE_MAX {
        return groups;
    }
    for (at, _) in line.match_indices(MASKED_GROUP) {
        let end = at + MASKED_GROUP.len();
        let longer = line.as_bytes().get(end).is_some_and(u8::is_ascii_hexdigit);
        let Some(open) = opening_paren(line, at).filter(|_| !longer) else {
            continue;
        };
        let head = line.get(..open).unwrap_or("");
        let head = head.trim_end_matches(['~', '-']);
        if !starts_operand(head) {
            continue;
        }
        let value = line.get(open..at).unwrap_or("");
        let operand = if tokens(value).any(|name| declared.narrow(name)) {
            Operand::Group
        } else if MAY_BE_UINT.iter().any(|held| value.contains(held))
            || tokens(value).any(|name| declared.holds_uint(name))
        {
            Operand::Settled
        } else {
            continue;
        };
        groups.push(Group {
            start: head.len(),
            parens: Some((open, at)),
            mask: at + 1..end,
            operand,
        });
    }
    groups
}

/// A place of a line that loses a variable's cast or mask.
#[derive(Debug)]
struct Strip<'t> {
    /// The bytes replaced.
    span: Range<usize>,
    /// What replaces them: the name, or nothing for a mask alone.
    text: &'t str,
    /// What the line must be read for, `None` where the value stays as it is.
    cut: Option<Cut<'t>>,
    /// The value the mask cuts, where the place is the mask of a group.
    group: Option<Group>,
}

impl<'t> Strip<'t> {
    /// Returns the place of a bare name.
    ///
    /// # Arguments
    ///
    /// * `name` - The name.
    /// * `operand` - What the line must be read for.
    /// * `span` - The name's bytes.
    fn of_name(name: &'t str, operand: Operand<'t>, span: Range<usize>) -> Self {
        Self {
            span: span.clone(),
            text: name,
            cut: Some(Cut { span, operand }),
            group: None,
        }
    }

    /// Returns the place of a group's mask.
    ///
    /// # Arguments
    ///
    /// * `group` - The group.
    fn of_group(group: Group) -> Self {
        Self {
            span: group.mask.clone(),
            text: "",
            cut: Some(Cut {
                span: group.mask.clone(),
                operand: group.operand,
            }),
            group: Some(group),
        }
    }
}

/// Extends the place of a value over the casts in front of it, and over the
/// parentheses between them.
///
/// # Arguments
///
/// * `line` - The line.
/// * `span` - The value's bytes.
/// * `casts` - The casts taken.
///
/// # Returns
///
/// The bytes, and the outermost cast taken, if any.
fn cast_around<'t>(
    line: &str,
    mut span: Range<usize>,
    casts: &[&'t str],
) -> (Range<usize>, Option<&'t str>) {
    let mut outermost = None;
    loop {
        let head = line.get(..span.start).unwrap_or("");
        let closed = line.get(span.end..).is_some_and(|t| t.starts_with(')'));
        let ends = |head: &str| casts.iter().copied().find(|cast| head.ends_with(cast));
        let wrapped = head.strip_suffix('(').filter(|_| closed).and_then(ends);
        let Some(cast) = wrapped.or_else(|| ends(head)) else {
            return (span, outermost);
        };
        let paren = usize::from(wrapped.is_some());
        span = span.start - cast.len() - paren..span.end + paren;
        outermost = Some(cast);
    }
}

/// Finds one variable's redundant casts and masks in a line, a stack of them
/// too, and its bare reads where the text took it for a word.
///
/// A mask's own grouping parentheses go with it unless the text before
/// needs them ([`needs_parens`]). `(float)(a1 & 0xffffffff)` becomes
/// `(float)a1`. `foo(a1 & 0xffffffff)`, `(*var1)(a1 & 0xffffffff)` and
/// `switch (a1 & 0xffff)` keep their parentheses.
/// Any other parentheses stay for [`unwrap_parens`]. A mask of something
/// the line makes of the name stays ([`masks_the_name`]), and so does one its
/// type does not make redundant: `a1 & 0xffffffff` of an `int32_t`. The mask of
/// `~a1` is judged beside the name.
/// A name inside a literal or a comment is no read, and neither is a field of
/// that name. A cast in front of a name the line reads through
/// ([`reads_through`]) takes what is read there, so it stays.
///
/// Equality with a constant other than zero keeps its width cast: that
/// cast is the partial register the compare read, and a zero test is the
/// comparison the declared width already is.
///
/// # Arguments
///
/// * `line` - The line.
/// * `in_code` - Tells whether a name of it is outside literals and comments.
/// * `variable` - The variable.
/// * `word` - The machine word in bits.
fn strips<'t>(
    line: &str,
    in_code: &impl Fn(&Range<usize>) -> bool,
    variable: Narrow<'t>,
    word: u8,
) -> Vec<Strip<'t>> {
    const EXTENDED: &str = "(int64_t)(";
    const PROMOTED: &str = "(int32_t)";
    let Narrow { name, ty, was } = variable;
    let (casts, mask) = narrow_type(ty).unwrap_or((&["(uint64_t)"][..], None));
    let narrow = scalar_width(ty).and_then(|ty| named_type(ty, 64));
    let mut strips = Vec::new();
    let mut from = 0;
    for place in places(line, in_code, name) {
        if place.start < from {
            continue;
        }
        let (named, cast) = cast_around(line, place, casts);
        let own = mask_width(line.get(named.end..).unwrap_or(""));
        let dropped = own.filter(|&bits| mask == Some(bits) && masks_the_name(line, &named, bits));
        let masked = named.start..named.end + dropped.map_or(0, |bits| mask_text(bits).len());
        let wider = |ty: CTy| match was {
            _ if ty.signed() => Wide::Int64,
            Some(was) => was,
            None => Wide::word(if own == Some(32) { 64 } else { word }),
        };
        let read_at =
            |ty: CTy, was: Wide| (was.ty() != ty).then_some(Operand::Name { name, ty, was });
        let head = line.get(..named.start).unwrap_or("");
        if dropped.is_some() && head.ends_with(['~', '-']) {
            from = masked.end;
            let value = narrow.and_then(|ty| read_at(ty, wider(ty)));
            let group = Group {
                start: named.start - 1,
                parens: None,
                mask: named.end..masked.end,
                operand: Operand::Group,
            };
            strips.push(Strip {
                span: named.clone(),
                text: name,
                cut: value.map(|operand| Cut {
                    span: named,
                    operand,
                }),
                group: None,
            });
            strips.push(Strip::of_group(group));
            continue;
        }
        let (taken, around) = if dropped.is_some() {
            cast_around(line, masked, casts)
        } else {
            (masked, None)
        };
        let cast = around.or(cast);
        let after = line.get(taken.end..).unwrap_or("");
        let before = (line.get(..taken.start).and_then(|h| h.strip_suffix('(')))
            .filter(|h| dropped.is_some() && after.starts_with(')') && !needs_parens(h));
        let span = match before {
            Some(_) => taken.start - 1..taken.end + 1,
            None => taken.clone(),
        };
        let compared = (after.strip_prefix(" == ")).or_else(|| after.strip_prefix(" != "));
        let keep_eq = dropped.is_none()
            && cast.is_some()
            && compared.is_some_and(|rest| {
                let token: String = rest
                    .chars()
                    .take_while(|c| c.is_ascii_alphanumeric())
                    .collect();
                !token.is_empty() && token != "0" && token != "0x0"
            });
        from = span.end;
        if keep_eq {
            continue;
        }
        let operand = |ty: CTy| match cast {
            None if dropped.is_none() && own != Some(32) => was
                .filter(|_| !written_at(line, &taken))
                .and_then(|was| read_at(ty, was)),
            Some(PROMOTED) if ty.bits(64) < Some(32) => read_at(ty, Wide::Int),
            Some(cast) if !cast.starts_with(EXTENDED) => None,
            Some(_) | None => read_at(ty, wider(ty)),
        };
        let cut = narrow.and_then(operand).map(|operand| Cut {
            span: taken,
            operand,
        });
        strips.push(Strip {
            span,
            text: name,
            cut,
            group: None,
        });
    }
    strips
}

/// Tells whether a line assigns the name at `span`, steps it or takes its
/// address.
///
/// An `&` takes the address where an operand starts ([`ends_in_cast`]), and is
/// an operator behind one: `*p & a1`, `*p++ & a1`.
///
/// # Arguments
///
/// * `line` - The line.
/// * `span` - The name's bytes.
pub(in crate::analysis::decompile) fn written_at(line: &str, span: &Range<usize>) -> bool {
    const STEPS: [&str; 12] = [
        "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<=", ">>=", "++", "--",
    ];
    let head = line.get(..span.start).unwrap_or("").trim_end();
    let tail = line.get(span.end..).unwrap_or("").trim_start();
    let assigns = tail.starts_with('=') && !tail.starts_with("==");
    let address = head.strip_suffix('&').is_some_and(|before| {
        let before = before.trim_end();
        let operator = ["&", "++", "--"].iter().any(|end| before.ends_with(end));
        before.ends_with('>') || !operator && ends_in_cast(before)
    });
    assigns
        || address
        || STEPS.iter().any(|s| tail.starts_with(s))
        || head.ends_with("++")
        || head.ends_with("--")
}

#[cfg(test)]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
mod tests {
    use super::{Line, ends_before, word_positions};
    use crate::analysis::decompile::line::drawn_lines;

    /// A name told to end before any literal or comment is a token of its
    /// line, on drawn lines.
    #[test]
    fn a_name_before_a_literal_is_a_token() {
        const FRAGMENTS: [&str; 16] = [
            "L", "L", "a1", "u8", "\"", "\"", "'", "/", "//", "/*", "1.", "0e+", "0x1e-", " + ",
            "f(", " ",
        ];
        let mut told = 0;
        for line in drawn_lines(&FRAGMENTS, 0x3c6e_f372_fe94_f82b, 20_000) {
            let Some(opened) = line.find(['"', '\'', '/']) else {
                continue;
            };
            let lexed = Line::of(&line);
            for name in ["L", "a1", "u8"] {
                for at in word_positions(&line, name) {
                    if ends_before(&line, &(at..at + name.len()), opened) {
                        told += 1;
                        assert!(lexed.token_at(at).is_some(), "{line}");
                    }
                }
            }
        }
        assert!(told > 100, "{told}");
    }
}
