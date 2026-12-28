//! Stack slots that share bytes as one variable of the text ([`share`]).

use super::super::super::cir;
use super::super::super::lexer::Line;
use super::super::super::lift::region::bytes_of;
use super::super::super::origin::Traced;
use super::super::super::places::{Part, Parts, leading_name, named_type};
use super::super::super::vars::webs::mixed_slots;
use super::*;
use crate::analysis::Function;

/// The bytes of the frame a slot takes, and its name.
#[derive(Debug, Clone)]
struct Span {
    /// Where it starts, from the entry stack pointer.
    off: i64,
    /// Past its last byte: its longest store's or its widest access's where
    /// that is past its type's.
    end: i64,
    /// The type it is declared with.
    ty: Ty,
    /// The name the text gives it.
    name: String,
}

impl Span {
    /// Returns the type of all its bytes, the one it is declared with unless
    /// the text accesses more.
    fn whole(&self) -> Ty {
        let bytes = u8::try_from(self.end - self.off).unwrap_or(u8::MAX);
        if i64::from(bytes) > bytes_of(self.ty.bits()) {
            Ty::from_bits(bytes.saturating_mul(8))
        } else {
            self.ty
        }
    }

    /// Returns the slot as a place in the variable that holds it.
    ///
    /// # Arguments
    ///
    /// * `first` - The slot that names the variable and starts it.
    /// * `at` - Its address there.
    fn at(&self, first: &Span, at: String) -> Place {
        Place {
            off: self.off,
            owner: first.name.clone(),
            into: self.off.abs_diff(first.off),
            ty: self.ty,
            at,
        }
    }
}

/// Where the text finds a slot that is no variable of its own.
#[derive(Debug)]
struct Place {
    /// Where the slot starts, from the entry stack pointer.
    off: i64,
    /// The variable that holds it.
    owner: String,
    /// The bytes of that variable before it.
    into: u64,
    /// The slot's type.
    ty: Ty,
    /// Its address, `((uint8_t*)&local_8 + 4)` or `&local_8[4]`, which steps
    /// by bytes.
    at: String,
}

/// The slots of a function that other variables of the text hold.
#[derive(Debug, Default)]
pub(in crate::analysis::decompile) struct Objects {
    /// Each slot that is no variable of its own, by name.
    places: BTreeMap<String, Place>,
    /// The variables that hold them.
    pub(in crate::analysis::decompile) owners: BTreeSet<String>,
    /// Those declared as bytes, with how many.
    arrays: BTreeMap<String, i64>,
}

impl Objects {
    /// Makes one variable of slots that share bytes: the first where it
    /// holds the others and the text reads and writes it whole at least as
    /// often as in parts, else an array of their bytes.
    ///
    /// # Arguments
    ///
    /// * `group` - The slots, by offset.
    /// * `lines` - How many lines read or write each slot.
    /// * `fills` - The regions constant fills and copies run over
    ///   ([`regions`]), the lowest address first and none sharing a byte. An
    ///   array one reaches stays apart, since [`filled_regions`] declares the
    ///   whole fill.
    fn hold(&mut self, group: &[Span], lines: &BTreeMap<&str, usize>, fills: &[(i64, i64)]) {
        let Some((first, parts)) = group.split_first() else {
            return;
        };
        let end = group.iter().fold(first.end, |end, s| end.max(s.end));
        let on = |s: &Span| lines.get(s.name.as_str()).copied().unwrap_or(0);
        let owner = &first.name;
        let declared = first.off.saturating_add(bytes_of(first.ty.bits()));
        if declared == end && on(first) >= parts.iter().map(on).sum::<usize>() {
            self.owners.insert(owner.clone());
            self.places.extend(parts.iter().map(|s| {
                let at = format!("((uint8_t*)&{owner} + {})", s.off - first.off);
                (s.name.clone(), s.at(first, at))
            }));
            return;
        }
        let len = end - first.off;
        let filled = local_depth(owner).is_some_and(|depth| {
            let past = fills.partition_point(|&(_, end)| end >= depth);
            fills.get(past).is_some_and(|&(from, _)| from > depth - len)
        });
        if filled {
            return;
        }
        self.owners.insert(owner.clone());
        self.arrays.insert(owner.clone(), len);
        self.places.extend(group.iter().map(|s| {
            let at = format!("&{owner}[{}]", offset_text(s.off.abs_diff(first.off)));
            (s.name.clone(), s.at(first, at))
        }));
    }

    /// Spells each use of a slot in one line as its place.
    ///
    /// An address keeps the slot's type, except under a cast and where the
    /// text counts bytes from it. The one a sum or a difference adds or takes
    /// away is a number, which C adds to any other and takes from one.
    ///
    /// # Arguments
    ///
    /// * `line` - One line of the body.
    fn respell(&self, line: &str) -> String {
        let found = uses(line, &self.places);
        let Some((first, ..)) = found.last() else {
            return line.to_owned();
        };
        let assigned = *first == line.len() - line.trim_start().len();
        let compound = compound_assign(line);
        if assigned && compound != line {
            return self.respell(&compound);
        }
        let mut out = line.to_owned();
        for (at, name, place) in found {
            let end = at + name.len();
            let (head, tail) = (&line[..at], &line[end..]);
            let pointer = format!("{}*", place.ty.name());
            if !takes_address(head) {
                let value = typed_value(&pointer, &place.at, tail.trim_start());
                out.replace_range(at..end, &value);
                continue;
            }
            let before = &line[..at - 1];
            let address = if summed(before, "") {
                format!("{ADDRESS_CAST}{}", place.at)
            } else if before.ends_with(')') || summed("", tail) {
                place.at.clone()
            } else {
                typed_address(&pointer, &place.at)
            };
            out.replace_range(at - 1..end, &address);
        }
        out
    }

    /// Returns the header note on the lowest local whose address escapes.
    ///
    /// # Arguments
    ///
    /// * `name` - The local.
    pub(in crate::analysis::decompile) fn escape_note(&self, name: &str) -> String {
        let at = self
            .places
            .get(name)
            .map_or_else(|| format!("&{name}"), |place| place.at.clone());
        format!("// note: {at} escapes; locals from there up are reloaded after calls\n")
    }

    /// Returns a header line for each slot whose name or type was stated and
    /// that no declaration names: what it is a part of, read as its type.
    ///
    /// # Arguments
    ///
    /// * `names` - The names stated, by slot offset.
    /// * `types` - The types stated, by slot offset.
    pub(in crate::analysis::decompile) fn stated(
        &self,
        names: &BTreeMap<i64, String>,
        types: &BTreeMap<i64, String>,
    ) -> Vec<String> {
        self.places
            .iter()
            .filter_map(|(name, Place { off, ty, at, .. })| {
                let stated = types.get(off);
                let gone = !self.owners.contains(name) && names.contains_key(off);
                (stated.is_some() || gone).then(|| {
                    let pointer = format!("{}*", stated.map_or(ty.name(), String::as_str));
                    format!("// {name} is {}", typed_value(&pointer, at, ""))
                })
            })
            .collect()
    }

    /// Returns the slots by where they are, for the readers of the text.
    ///
    /// # Arguments
    ///
    /// * `held` - Returns the type a slot at an offset is known to hold,
    ///   where that is not the one it is accessed as.
    pub(in crate::analysis::decompile) fn parts<'t>(
        &self,
        held: impl Fn(i64) -> Option<&'t String>,
    ) -> Parts {
        let mut parts = Parts::default();
        for (name, place) in &self.places {
            let accessed = place.ty.name();
            let part = Part {
                name: name.clone(),
                accessed,
                declared: held(place.off).map_or(accessed, String::as_str).to_owned(),
            };
            parts.insert(&place.owner, place.into, part);
        }
        parts
    }

    /// Declares the variables that are arrays of bytes as that, after the
    /// others.
    ///
    /// # Arguments
    ///
    /// * `locals` - The declarations, each array among them by its name.
    pub(in crate::analysis::decompile) fn declare(
        &self,
        mut locals: Vec<cir::Decl>,
    ) -> Vec<cir::Decl> {
        for decl in &mut locals {
            decl.names
                .retain(|name| !self.arrays.contains_key(name.as_str()));
        }
        locals.retain(|decl| !decl.names.is_empty());
        locals.extend(self.arrays.iter().map(|(name, len)| cir::Decl {
            ty: cir::CTy::parse("uint8_t"),
            names: vec![cir::Name::of(&format!("{name}[{len}]"))],
            note: None,
        }));
        locals
    }
}

/// Makes one variable of the stack slots that share bytes where the text
/// reads one after a store to another ([`mixed_slots`]).
///
/// Two variables of C share no bytes, so apart a store through one never
/// reaches the other. This runs before every pass that moves, joins or drops
/// a line by the names on it: one name then stands for all the bytes, and
/// slots left apart are apart in what the text means too. Slots whose uses
/// do not mix, with each other or with a third's, stay variables of their
/// own, as the compiler only reused the space.
///
/// Slots beside one the text indexes by a computed offset, or beside one a
/// store too long for any type starts at, stay apart, and the header says
/// they overlap.
///
/// # Arguments
///
/// * `body` - The body as the emitter writes it.
/// * `ctx` - The decompilation, for its slots and their names.
/// * `f` - The function, for the blocks its handlers start at.
///
/// # Returns
///
/// The body with those slots spelled as places, a line for each of its own,
/// and what became of them.
pub(in crate::analysis::decompile) fn share(
    body: Traced,
    ctx: &Ctx<'_>,
    f: &Function,
) -> (Traced, Objects) {
    match spans(&body, ctx).and_then(|spans| joined(&body, &spans, ctx, f)) {
        Some((text, objects)) => (body.to(text), objects),
        None => (body, Objects::default()),
    }
}

/// Returns the stack slots a body names, by offset, each to the end of its
/// widest access.
///
/// Nearly every function has none that share a byte, so what it costs to
/// tell comes first: the declared slots against each other, then the ones
/// whose address the body takes, then the words of the body.
///
/// # Arguments
///
/// * `body` - The body.
/// * `ctx` - The decompilation, for its slots and their names.
///
/// # Returns
///
/// The slots, or `None` when no two may share a byte.
fn spans(body: &str, ctx: &Ctx<'_>) -> Option<Vec<Span>> {
    let names = ctx.names();
    let stated = !names.vars.locals.is_empty();
    let addressed = addressed(body, |name| stated || is_scratch_slot(name));
    let end = |off: i64, ty: Ty| off.saturating_add(ctx.frame.length(off, ty));
    let declared = declared::declared_slots(&ctx.declared);
    if addressed.is_empty() && declared.is_sorted_by(|&(off, ty), &(next, _)| end(off, ty) <= next)
    {
        return None;
    }
    let known = declared::known_slots(&ctx.declared, &names);
    let words = addressed.keys().copied();
    let mut spans: Vec<Span> = declared::with_unnamed(known, words, &ctx.declared, &names)
        .into_iter()
        .filter(|(off, ..)| names.stack_param(*off).is_none())
        .map(|(off, ty, name)| {
            let widest = addressed.get(name.as_str()).copied().unwrap_or(0);
            let end = end(off, ty).max(off.saturating_add(widest));
            Span { off, end, ty, name }
        })
        .collect();
    if groups(&spans).is_empty() {
        return None;
    }
    let used = words_among(body, spans.iter().map(|s| s.name.as_str()), |_| false);
    spans.retain(|s| used.contains(s.name.as_str()));
    Some(spans)
}

/// Returns the names a body takes the address of, each with the bytes the
/// widest access through it reads or writes, 0 where none does.
///
/// # Arguments
///
/// * `body` - The body.
/// * `asked` - Tells which names count.
fn addressed(body: &str, asked: impl Fn(&str) -> bool) -> BTreeMap<&str, i64> {
    let mut out: BTreeMap<&str, i64> = BTreeMap::new();
    for (at, _) in body.match_indices('&') {
        let Some((name, _)) = leading_name(&body[at + 1..]).filter(|(name, _)| asked(name)) else {
            continue;
        };
        let bytes = typed_access(&body[..at]).map_or(0, |(_, ty)| bytes_of(ty.bits()));
        let widest = out.entry(name).or_default();
        *widest = bytes.max(*widest);
    }
    out
}

/// Joins the slots whose uses mix ([`share`]).
///
/// # Arguments
///
/// * `body` - The body.
/// * `spans` - The slots it names, by offset.
/// * `ctx` - The decompilation, for its frame.
/// * `f` - The function, for the blocks its handlers start at.
///
/// # Returns
///
/// The body with those slots spelled as places and what became of them, or
/// `None` when it stays as it is.
fn joined(body: &str, spans: &[Span], ctx: &Ctx<'_>, f: &Function) -> Option<(String, Objects)> {
    let mut sharing = groups(spans);
    if sharing.is_empty() {
        return None;
    }
    let lines: Vec<String> = body.lines().map(str::to_owned).collect();
    let indexed = indexed_through(&lines);
    sharing.retain(|group| {
        group.iter().all(|s| {
            ctx.frame.length(s.off, s.ty) == bytes_of(s.ty.bits())
                && !indexed.contains(s.name.as_str())
        })
    });
    if sharing.is_empty() {
        return None;
    }
    let slots = || sharing.iter().flat_map(|group| group.iter());
    let types: BTreeMap<String, Ty> = slots().map(|s| (s.name.clone(), s.whole())).collect();
    let partial: BTreeMap<String, Ty> = slots()
        .filter(|s| s.whole() != s.ty)
        .map(|s| (s.name.clone(), s.ty))
        .collect();
    let roots: Vec<u64> = ctx
        .eh_roots
        .iter()
        .filter_map(|root| Some(f.blocks.get(root.block)?.start))
        .collect();
    let mut text = format!(
        "uint64_t {};\n\n",
        types
            .keys()
            .map(String::as_str)
            .collect::<Vec<_>>()
            .join(", ")
    );
    let mut on: BTreeMap<&str, usize> = BTreeMap::new();
    for line in &lines {
        let accessed: BTreeSet<&str> = uses(line, &types)
            .into_iter()
            .filter(|(at, ..)| !line[..*at].ends_with('&') || line[..*at].ends_with("*)&"))
            .map(|(_, name, _)| name)
            .collect();
        for name in accessed {
            *on.entry(name).or_default() += 1;
        }
        text.push_str(&whole_accesses(&typed_accesses(line, &partial), &types));
        text.push('\n');
    }
    let shares = sharers(&sharing);
    let mixed = mixed_slots(&text, &shares, &roots);
    let joined = mixing(&sharing, &shares, mixed.as_ref());
    let fills = regions(&lines);
    let mut objects = Objects::default();
    for group in groups(&joined) {
        objects.hold(group, &on, &fills);
    }
    if objects.places.is_empty() {
        return None;
    }
    let mut out = String::with_capacity(body.len());
    for line in &lines {
        out.push_str(&objects.respell(line));
        out.push('\n');
    }
    Some((out, objects))
}

/// Returns the slots whose uses mix, with their own or with those of a slot
/// they share bytes with.
///
/// # Arguments
///
/// * `sharing` - The slots that may be joined ([`groups`]).
/// * `shares` - Each slot with those it shares bytes with ([`sharers`]).
/// * `mixed` - The slots read after a store to another ([`mixed_slots`]), or
///   `None` when that is not known, which any may then be.
fn mixing(
    sharing: &[&[Span]],
    shares: &BTreeMap<&str, Vec<&str>>,
    mixed: Option<&BTreeSet<&str>>,
) -> Vec<Span> {
    let mixes = |name: &str| mixed.is_none_or(|mixed| mixed.contains(name));
    sharing
        .iter()
        .flat_map(|group| group.iter())
        .filter(|s| {
            let others = shares.get(s.name.as_str());
            mixes(&s.name) || others.is_some_and(|others| others.iter().any(|other| mixes(other)))
        })
        .cloned()
        .collect()
}

/// Returns the runs of slots of which each shares bytes with one before it.
///
/// # Arguments
///
/// * `spans` - The slots, by offset.
fn groups(spans: &[Span]) -> Vec<&[Span]> {
    let mut end = i64::MIN;
    spans
        .chunk_by(|before, next| {
            end = end.max(before.end);
            next.off < end
        })
        .filter(|group| group.len() > 1)
        .collect()
}

/// Returns each slot with the slots it shares bytes with.
///
/// # Arguments
///
/// * `groups` - The slots, by offset ([`groups`]).
fn sharers<'s>(groups: &[&'s [Span]]) -> BTreeMap<&'s str, Vec<&'s str>> {
    let mut out: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    for group in groups {
        for (k, a) in group.iter().enumerate() {
            for b in group.iter().skip(k + 1).take_while(|b| b.off < a.end) {
                out.entry(&a.name).or_default().push(&b.name);
                out.entry(&b.name).or_default().push(&a.name);
            }
        }
    }
    out
}

/// Finds the uses of some slots in a line's code, the last first.
///
/// # Arguments
///
/// * `line` - One line of the body.
/// * `slots` - What is known of each slot, by name.
///
/// # Returns
///
/// Where each use starts, the slot's name and what is known of it. A name in
/// a string or a comment is no use, nor is one that is no variable's
/// ([`Line::may_be_variable`]).
fn uses<'s, V>(line: &str, slots: &'s BTreeMap<String, V>) -> Vec<(usize, &'s str, &'s V)> {
    let read = Line::of(line);
    (0..read.toks.len())
        .rev()
        .filter(|&k| read.may_be_variable(k))
        .filter_map(|k| {
            let (name, known) = slots.get_key_value(read.word(k))?;
            Some((read.toks.get(k)?.at, name.as_str(), known))
        })
        .collect()
}

/// Reads the typed access before the address of a variable.
///
/// # Arguments
///
/// * `head` - The text up to the `&`.
///
/// # Returns
///
/// The text before the access and the type it reads or writes, `rax = ` and
/// [`Ty::U32`] for `rax = *(uint32_t*)`.
fn typed_access(head: &str) -> Option<(&str, Ty)> {
    let (before, ty) = head.strip_suffix("*)")?.rsplit_once("*(")?;
    Some((before, named_type(ty)?))
}

/// Spells a line's plain uses of some slots as accesses of their type, since
/// the slot is more bytes than those.
///
/// # Arguments
///
/// * `line` - One line of the body.
/// * `partial` - Each such slot's type, by name.
fn typed_accesses(line: &str, partial: &BTreeMap<String, Ty>) -> String {
    let mut out = line.to_owned();
    for (at, name, ty) in uses(line, partial) {
        if !takes_address(&line[..at]) {
            out.insert_str(at, &format!("*({}*)&", ty.name()));
        }
    }
    out
}

/// Spells a line's accesses of another width than their slot's as accesses
/// of the slot, so none reads as an address taken.
///
/// A store to fewer bytes than the slot has keeps the others, which `|=`
/// says.
///
/// # Arguments
///
/// * `line` - One line of the body.
/// * `types` - Each slot's type, by name.
fn whole_accesses(line: &str, types: &BTreeMap<String, Ty>) -> String {
    let mut out = line.to_owned();
    for (at, name, ty) in uses(line, types) {
        let Some((before, read)) = line[..at].strip_suffix('&').and_then(typed_access) else {
            continue;
        };
        let end = at + name.len();
        if read.bits() >= ty.bits() || !line[end..].starts_with(" = ") {
            out.replace_range(before.len()..end, name);
        } else if before.trim().is_empty() {
            out.replace_range(before.len()..=end, &format!("{name} |"));
        }
    }
    out
}

#[cfg(test)]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
mod tests {
    use std::collections::{BTreeMap, BTreeSet};

    use super::{
        Objects, Span, Ty, addressed, groups, is_scratch_slot, mixing, sharers, typed_accesses,
        whole_accesses,
    };

    /// Returns what becomes of an 8-byte `local_8` and a part of it.
    ///
    /// # Arguments
    ///
    /// * `part` - The part's name, offset in `local_8` and type.
    /// * `whole` - How many lines access `local_8` for two that access the
    ///   part.
    /// * `fills` - The regions fills run over.
    fn held(part: (&str, i64, Ty), whole: usize, fills: &[(i64, i64)]) -> Objects {
        let (name, off, ty) = part;
        let span = |name: &str, off: i64, ty: Ty| Span {
            off,
            end: off + i64::from(ty.bits() / 8),
            ty,
            name: name.to_owned(),
        };
        let group = [span("local_8", -16, Ty::U64), span(name, off - 16, ty)];
        let mut objects = Objects::default();
        let lines = BTreeMap::from([("local_8", whole), (name, 2)]);
        objects.hold(&group, &lines, fills);
        objects
    }

    /// A part of a slot is its bytes in the variable, an address of its own
    /// type but where bytes are counted, and a user's name for it is no
    /// field's and no part of a qualified name.
    #[test]
    fn a_part_is_a_place_in_the_variable_that_holds_it() {
        let objects = held(("count", 4, Ty::U32), 2, &[]);
        for (line, want) in [
            (
                "  count = count + a3;",
                "  *(uint32_t*)((uint8_t*)&local_8 + 4) += a3;",
            ),
            ("f(&count);", "f((uint32_t*)((uint8_t*)&local_8 + 4));"),
            (
                "*(uint16_t*)&count = 1;",
                "*(uint16_t*)((uint8_t*)&local_8 + 4) = 1;",
            ),
            ("rax = &count + 8;", "rax = ((uint8_t*)&local_8 + 4) + 8;"),
            (
                "rax = rcx + &count;",
                "rax = rcx + (uintptr_t)((uint8_t*)&local_8 + 4);",
            ),
            (
                "rax = rcx - &count;",
                "rax = rcx - (uintptr_t)((uint8_t*)&local_8 + 4);",
            ),
            ("a1->count = local_8;", "a1->count = local_8;"),
            ("std::string::count(a1);", "std::string::count(a1);"),
            ("count::of(a1);", "count::of(a1);"),
            ("f(\"count\"); // count", "f(\"count\"); // count"),
        ] {
            assert_eq!(objects.respell(line), want);
        }
    }

    /// A slot used in parts more than whole is an array of its bytes, a byte
    /// of it an element, and slots none of which holds the others are one
    /// array to the last byte.
    #[test]
    fn slots_used_in_parts_are_an_array() {
        let objects = held(("local_7", 1, Ty::U8), 1, &[]);
        assert_eq!(objects.arrays, BTreeMap::from([("local_8".to_owned(), 8)]));
        assert_eq!(
            objects.respell("local_7 = local_8;"),
            "local_8[1] = *(uint64_t*)&local_8[0];"
        );
        let objects = held(("local_4", 4, Ty::U64), 9, &[]);
        assert_eq!(objects.arrays, BTreeMap::from([("local_8".to_owned(), 12)]));
        assert_eq!(
            objects.respell("return local_4;"),
            "return *(uint64_t*)&local_8[4];"
        );
    }

    /// Every slot that may be joined is once nobody knows which mix, and only
    /// those that share bytes with one that mixes otherwise.
    #[test]
    fn slots_past_the_limit_are_all_joined() {
        let span = |name: &str, off: i64, end: i64| Span {
            off,
            end,
            ty: Ty::U64,
            name: name.to_owned(),
        };
        let spans = [
            span("local_28", -40, -32),
            span("local_24", -36, -28),
            span("local_10", -16, -8),
            span("local_c", -12, -4),
        ];
        let sharing = groups(&spans);
        let shares = sharers(&sharing);
        let names = |mixed: Option<&BTreeSet<&str>>| -> Vec<String> {
            let joined = mixing(&sharing, &shares, mixed).into_iter();
            joined.map(|s| s.name).collect()
        };
        assert_eq!(names(None), ["local_28", "local_24", "local_10", "local_c"]);
        assert_eq!(
            names(Some(&BTreeSet::from(["local_c"]))),
            ["local_10", "local_c"]
        );
        assert!(names(Some(&BTreeSet::new())).is_empty());
    }

    /// An array stays apart where a fill runs over a byte of it, and not where
    /// fills only stand before or after it.
    #[test]
    fn an_array_a_fill_reaches_stays_apart() {
        let part = ("local_4", 4, Ty::U64);
        for (fills, joined) in [
            ([(0x40, 0x30), (6, 2)], false),
            ([(0x40, 7), (-4, -8)], false),
            ([(0x40, 0x30), (0x30, 8)], true),
            ([(0x40, 8), (-4, -8)], true),
        ] {
            let objects = held(part, 9, &fills);
            assert_eq!(!objects.places.is_empty(), joined, "{fills:?}");
        }
    }

    /// A slot the text reads wider than its type ends where the read does,
    /// and a store of its type is then a store to part of it.
    #[test]
    fn a_wider_access_is_more_of_the_slot() {
        let body = "local_8 = a1;\nrax = *(uint64_t*)&local_8 & local_4;\nf(&local_18, rax);\n";
        let widest = BTreeMap::from([("local_18", 0), ("local_8", 8)]);
        assert_eq!(addressed(body, is_scratch_slot), widest);
        let partial = BTreeMap::from([("local_8".to_owned(), Ty::U32)]);
        let typed = typed_accesses("local_8 = a1;", &partial);
        assert_eq!(typed, "*(uint32_t*)&local_8 = a1;");
        let types = BTreeMap::from([("local_8".to_owned(), Ty::U64)]);
        assert_eq!(whole_accesses(&typed, &types), "local_8 |= a1;");
    }

    /// An access of another width is one of the slot, a narrower store one
    /// that keeps the rest, and an address stays one.
    #[test]
    fn an_access_of_another_width_takes_no_address() {
        let types = BTreeMap::from([("local_8".to_owned(), Ty::U64)]);
        for (line, want) in [
            ("rax = *(uint32_t*)&local_8;", "rax = local_8;"),
            ("  *(uint32_t*)&local_8 = 1;", "  local_8 |= 1;"),
            ("*(uint128_t*)&local_8 = 0;", "local_8 = 0;"),
            ("f(&local_8);", "f(&local_8);"),
        ] {
            assert_eq!(whole_accesses(line, &types), want);
        }
    }
}
