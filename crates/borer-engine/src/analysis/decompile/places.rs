//! Bytes inside a variable, as the text spells them once stack slots that
//! share bytes are one variable ([`share`](super::types::share)), read back.

use std::borrow::Cow;
use std::collections::BTreeMap;

use super::expr::Ty;
use super::line::{is_ident_char, parse_const};
use super::types::in_literal;

/// The cast and the parenthesis a sum of a variable's address and a count of
/// bytes opens with.
const BYTE_SUM: &str = "((uint8_t*)";

/// How far inside a variable a place starts.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Within {
    /// This many bytes in.
    Bytes(u64),
    /// At this element of the array the variable is.
    Element(u64),
}

/// A place inside a variable.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct Place<'t> {
    /// The variable.
    pub(super) name: &'t str,
    /// Where in it the place starts.
    pub(super) within: Within,
}

/// Reads the name a text starts with.
///
/// # Arguments
///
/// * `text` - The text.
///
/// # Returns
///
/// The name and the text after it, or `None` when no identifier leads.
pub(super) fn leading_name(text: &str) -> Option<(&str, &str)> {
    let end = text.find(|c| !is_ident_char(c)).unwrap_or(text.len());
    let (name, rest) = text.split_at_checked(end)?;
    (!name.is_empty() && !name.starts_with(|c: char| c.is_ascii_digit())).then_some((name, rest))
}

/// Reads the constant a text starts with.
///
/// # Arguments
///
/// * `text` - The text.
///
/// # Returns
///
/// The constant and the text after it, or `None` when none leads.
fn leading_constant(text: &str) -> Option<(u64, &str)> {
    let end = text.find(|c| !is_ident_char(c)).unwrap_or(text.len());
    let (digits, rest) = text.split_at_checked(end)?;
    Some((parse_const(digits)?, rest))
}

/// Reads the variable, or the constant element of one, a text starts with:
/// `local_8` or `local_8[4]`.
///
/// # Arguments
///
/// * `text` - The text.
///
/// # Returns
///
/// The place and the text after it, or `None` when none leads or its index
/// is no constant.
pub(super) fn leading_element(text: &str) -> Option<(Place<'_>, &str)> {
    let (name, rest) = leading_name(text)?;
    let Some(index) = rest.strip_prefix('[') else {
        let within = Within::Bytes(0);
        return Some((Place { name, within }, rest));
    };
    let (at, rest) = leading_constant(index)?;
    let within = Within::Element(at);
    Some((Place { name, within }, rest.strip_prefix(']')?))
}

/// Reads the address of a place inside a variable a text starts with:
/// `&local_8`, `&local_8[4]` or `((uint8_t*)&local_8 + 4)`.
///
/// # Arguments
///
/// * `text` - The text.
///
/// # Returns
///
/// The place and the text after its address, or `None` when none leads.
pub(super) fn leading_address(text: &str) -> Option<(Place<'_>, &str)> {
    let Some(sum) = text.strip_prefix(BYTE_SUM) else {
        return leading_element(text.strip_prefix('&')?);
    };
    let (name, rest) = leading_name(sum.strip_prefix('&')?)?;
    let (at, rest) = leading_constant(rest.strip_prefix(" + ")?)?;
    let within = Within::Bytes(at);
    Some((Place { name, within }, rest.strip_prefix(')')?))
}

/// Reads an access to part of a variable through its address.
///
/// That is `*(uint32_t*)&local_40`, a constant element's,
/// `*(uint32_t*)&local_8[4]`, or that of bytes in it,
/// `*(uint32_t*)((uint8_t*)&local_8 + 4)`.
///
/// # Arguments
///
/// * `text` - The expression.
///
/// # Returns
///
/// The type accessed, the address and the variable, or `None` when the
/// expression is anything else.
pub(super) fn part_access(text: &str) -> Option<(&str, &str, &str)> {
    let (ty, address) = text.strip_prefix("*(")?.split_once("*)")?;
    let (place, rest) = leading_address(address)?;
    rest.is_empty().then_some((ty, address, place.name))
}

/// Returns the type a C type name ([`Ty::name`]) names.
///
/// # Arguments
///
/// * `name` - The name.
pub(super) fn named_type(name: &str) -> Option<Ty> {
    [
        Ty::U8,
        Ty::U16,
        Ty::U32,
        Ty::F32,
        Ty::U64,
        Ty::F64,
        Ty::U128,
    ]
    .into_iter()
    .find(|ty| ty.name() == name)
}

/// Reads a store through the address of a variable that covers the bytes
/// asked for: `*(uint32_t*)&local_28 = rax;` does for 32 bits of `local_28`
/// and not for 64.
///
/// # Arguments
///
/// * `line` - One line of the text.
/// * `name` - The variable.
/// * `bits` - How many of its first bits must be stored.
///
/// # Returns
///
/// The value stored, or `None` when the line is no such store.
pub(crate) fn covering_store<'l>(line: &'l str, name: &str, bits: u64) -> Option<&'l str> {
    let (target, value) = line.trim().split_once(" = ")?;
    let (ty, address, _) = part_access(target)?;
    let covers = u64::from(named_type(ty)?.bits()) >= bits;
    (covers && address.strip_prefix('&') == Some(name)).then(|| value.trim_end_matches(';'))
}

/// A stack slot another variable of the text holds.
#[derive(Debug, Clone)]
pub(crate) struct Part {
    /// The name it has as a variable of its own.
    pub(super) name: String,
    /// The type the text reads and writes the whole of it as.
    pub(super) accessed: &'static str,
    /// The type it is declared with as a variable of its own.
    pub(super) declared: String,
}

/// The stack slots other variables of a text hold, by the variable and the
/// bytes of it before the slot.
#[derive(Debug, Default, Clone)]
pub(crate) struct Parts(BTreeMap<String, BTreeMap<u64, Part>>);

impl Parts {
    /// Adds a slot.
    ///
    /// # Arguments
    ///
    /// * `owner` - The variable that holds it.
    /// * `into` - The bytes of that variable before it.
    /// * `part` - The slot.
    pub(super) fn insert(&mut self, owner: &str, into: u64, part: Part) {
        let slots = self.0.entry(owner.to_owned()).or_default();
        slots.insert(into, part);
    }

    /// Returns the slot at a place.
    ///
    /// # Arguments
    ///
    /// * `place` - The place; an element is a byte, as every array that
    ///   holds slots is one of bytes.
    fn at(&self, place: Place<'_>) -> Option<&Part> {
        let (Within::Bytes(into) | Within::Element(into)) = place.within;
        self.0.get(place.name)?.get(&into)
    }

    /// Returns the bytes the slots take, which the memo keeping them counts.
    pub(crate) fn bytes(&self) -> usize {
        let slots = self.0.values().flat_map(BTreeMap::values);
        slots
            .map(|part| size_of::<Part>() + part.name.capacity() + part.declared.capacity())
            .sum()
    }
}

/// Reads the declaration of an array of bytes, `uint8_t local_18[13];`.
///
/// # Arguments
///
/// * `line` - One line of the text.
///
/// # Returns
///
/// The name and the extent ([`extent_bytes`]), or `None` for any other line.
pub(super) fn byte_array(line: &str) -> Option<(&str, &str)> {
    let names = ["uint8_t ", "char "]
        .iter()
        .find_map(|ty| line.strip_prefix(ty))?;
    let (name, rest) = leading_name(names)?;
    let extent = rest.trim_end().strip_suffix(';')?;
    extent_bytes(extent).map(|_| (name, extent))
}

/// Returns the bytes an array of them declared with an extent holds.
///
/// # Arguments
///
/// * `extent` - The extent, `[13]`.
pub(super) fn extent_bytes(extent: &str) -> Option<i64> {
    let len = extent.strip_prefix('[')?.strip_suffix(']')?;
    i64::try_from(parse_const(len)?).ok()
}

/// Names each stack slot another variable holds as the variable it is on its
/// own, and declares it: the readers of what goes through a buffer follow its
/// fields by their names and types.
///
/// With `local_24` four bytes into `local_28`,
/// `*(uint32_t*)((uint8_t*)&local_28 + 4)` becomes `local_24` when that is a
/// `uint32_t`, `*(uint16_t*)((uint8_t*)&local_28 + 4)` becomes
/// `*(uint16_t*)&local_24`, and the address of those bytes, whatever its type,
/// `&local_24`.
///
/// # Arguments
///
/// * `text` - A decompiled function.
/// * `parts` - The slots its variables hold.
///
/// # Returns
///
/// The text, borrowed where no variable holds a slot. The slots it names are
/// declared after its header comment, and its lines are its own.
pub(crate) fn slots_by_name<'t>(text: &'t str, parts: &Parts) -> Cow<'t, str> {
    if parts.0.is_empty() {
        return Cow::Borrowed(text);
    }
    let comment = text
        .split_inclusive('\n')
        .take_while(|l| l.starts_with("//"));
    let (header, rest) = text.split_at(comment.map(str::len).sum());
    let mut named: BTreeMap<&str, &str> = BTreeMap::new();
    let mut body = String::with_capacity(rest.len());
    for line in rest.split_inclusive('\n') {
        if line.starts_with("//") || byte_array(line).is_some() {
            body.push_str(line);
        } else {
            name_slots(line, parts, &mut named, &mut body);
        }
    }
    let mut out = header.to_owned();
    for (name, ty) in named {
        out.extend([ty, " ", name, ";\n"]);
    }
    out.push_str(&body);
    Cow::Owned(out)
}

/// Writes one line with its places named as slots ([`slots_by_name`]).
///
/// # Arguments
///
/// * `line` - The line.
/// * `parts` - The slots the text's variables hold.
/// * `named` - Takes each slot named, with the type it is declared with.
/// * `out` - Where the line goes.
fn name_slots<'p>(
    line: &str,
    parts: &'p Parts,
    named: &mut BTreeMap<&'p str, &'p str>,
    out: &mut String,
) {
    let (mut done, mut at) = (0, 0);
    while let Some(next) = line[at..].find(|c: char| c == '&' || is_ident_char(c)) {
        at += next;
        let rest = &line[at..];
        let found = if rest.starts_with('&') {
            let head = &line[done..at];
            let from = done + head.strip_suffix(BYTE_SUM).unwrap_or(head).len();
            leading_address(&line[from..]).map(|(place, tail)| {
                let (before, access) = pointer_cast(&line[done..from]);
                (before, access, place, tail)
            })
        } else {
            leading_element(rest)
                .filter(|(place, _)| matches!(place.within, Within::Element(_)))
                .map(|(place, tail)| (&line[done..at], Some(Ty::U8.name()), place, tail))
        };
        let slot = found.and_then(|(before, access, place, tail)| {
            let part = parts.at(place).filter(|_| !in_literal(&line[..at]))?;
            Some((before, access, part, tail))
        });
        let Some((before, access, part, tail)) = slot else {
            at += rest
                .find(|c: char| !is_ident_char(c))
                .unwrap_or(rest.len())
                .max(1);
            continue;
        };
        out.push_str(before);
        match access {
            Some(ty) if ty == part.accessed => {}
            Some(ty) => out.extend(["*(", ty, "*)&"]),
            None => out.push('&'),
        }
        out.push_str(&part.name);
        named.insert(&part.name, &part.declared);
        done = line.len() - tail.len();
        at = done;
    }
    out.push_str(&line[done..]);
}

/// Takes the pointer cast off the end of a text, and the `*` that reads or
/// writes through it.
///
/// # Arguments
///
/// * `head` - The text before an address.
///
/// # Returns
///
/// The text before the cast, and the type where a `*` stood there: `rax = `
/// and `uint32_t` for `rax = *(uint32_t*)`.
fn pointer_cast(head: &str) -> (&str, Option<&str>) {
    let Some((before, ty)) = head
        .strip_suffix("*)")
        .and_then(|h| h.rsplit_once('('))
        .filter(|(_, ty)| ty.chars().all(|c| is_ident_char(c) || " *:".contains(c)))
    else {
        return (head, None);
    };
    before
        .strip_suffix('*')
        .map_or((before, None), |before| (before, Some(ty)))
}

#[cfg(test)]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
mod tests {
    use std::borrow::Cow;

    use super::{Part, Parts, covering_store, part_access, slots_by_name};

    /// Returns the slots `local_28`, `local_18`, `home_0` and `packet` hold.
    fn parts() -> Parts {
        let mut parts = Parts::default();
        for (owner, into, name, accessed) in [
            ("local_28", 4, "local_24", "uint32_t"),
            ("local_28", 0x10, "local_18", "uint32_t"),
            ("local_18", 0, "local_18", "uint32_t"),
            ("local_18", 2, "local_16", "uint8_t"),
            ("local_18", 4, "local_14", "uint32_t"),
            ("local_18", 0xa, "local_e", "uint8_t"),
            ("home_0", 9, "home_9", "uint8_t"),
            ("packet", 4, "local_44", "float"),
        ] {
            let part = Part {
                name: name.to_owned(),
                accessed,
                declared: accessed.to_owned(),
            };
            parts.insert(owner, into, part);
        }
        parts
    }

    /// Bytes a slot is at are the slot, read, stored and handed on, a part of
    /// it is one, and every other text stays as it is.
    #[test]
    fn a_place_inside_a_slot_is_the_slot_there() {
        let parts = parts();
        for (line, want) in [
            (
                "*(uint32_t*)((uint8_t*)&local_28 + 4) = *(uint32_t*)(a2 + 0x10);",
                "local_24 = *(uint32_t*)(a2 + 0x10);",
            ),
            (
                "*(uint16_t*)((uint8_t*)&local_28 + 4) = 1;",
                "*(uint16_t*)&local_24 = 1;",
            ),
            (
                "f(a1, (uint32_t*)((uint8_t*)&local_28 + 0x10), 32);",
                "f(a1, &local_18, 32);",
            ),
            ("rax = *(uint8_t*)((uint8_t*)&home_0 + 9);", "rax = home_9;"),
            ("f(&local_18[2], &local_18[0]);", "f(&local_16, &local_18);"),
            (
                "local_18[0xa] = *(uint16_t*)&local_18[0];",
                "local_e = *(uint16_t*)&local_18;",
            ),
            ("(*(uint32_t*)&local_18[4])++;", "(local_14)++;"),
        ] {
            let text = format!("// f\nuint8_t local_18[16];\n\n{line}\n");
            let named = slots_by_name(&text, &parts);
            let (_, body) = named.split_once("\n\n").unwrap_or_default();
            assert_eq!(body, format!("{want}\n"));
        }
        for same in [
            "f((char*)&local_28, a1 & 3 && a2);\n",
            "*(uint32_t*)&local_28 = 1;\n",
            "rax = *(uint16_t*)((uint8_t*)&a2 + 2) + *(uint32_t*)&total;\n",
            "uint32_t local_38[4];\n\nrax = *(uint64_t*)&local_38[2];\n",
            "f(\"*(uint32_t*)&local_18[4]\");\n",
        ] {
            assert_eq!(slots_by_name(same, &parts), same);
        }
        let apart = slots_by_name("f(&local_18[2]);\n", &Parts::default());
        assert!(matches!(apart, Cow::Borrowed("f(&local_18[2]);\n")));
    }

    /// A slot is named by what it is known as, whatever its owner's name, and
    /// declared with its type after the header.
    #[test]
    fn a_slot_in_a_named_variable_is_declared() {
        assert_eq!(
            slots_by_name(
                "// f\nuint128_t packet;\n\n*(float*)((uint8_t*)&packet + 4) = a2;\n",
                &parts()
            ),
            "// f\nfloat local_44;\nuint128_t packet;\n\nlocal_44 = a2;\n"
        );
    }

    /// A store covers what it is at least as wide as, in its own variable.
    #[test]
    fn a_narrow_store_covers_no_wider_read() {
        let line = "  *(uint32_t*)&local_28 = rax;";
        assert_eq!(covering_store(line, "local_28", 32), Some("rax"));
        assert_eq!(covering_store(line, "local_28", 64), None);
        assert_eq!(covering_store(line, "local_2", 32), None);
        assert_eq!(
            covering_store("f(*(uint32_t*)&local_28);", "local_28", 32),
            None
        );
    }

    /// An access names its type, address and variable, and one at a computed
    /// place is none.
    #[test]
    fn an_access_to_part_of_a_variable_is_read() {
        assert_eq!(
            part_access("*(uint32_t*)((uint8_t*)&local_8 + 4)"),
            Some(("uint32_t", "((uint8_t*)&local_8 + 4)", "local_8"))
        );
        assert_eq!(
            part_access("*(uint32_t*)&local_8[4]"),
            Some(("uint32_t", "&local_8[4]", "local_8"))
        );
        assert_eq!(part_access("*(uint32_t*)&local_8[rax]"), None);
        assert_eq!(part_access("*(uint32_t*)((uint8_t*)&local_8 + rax)"), None);
        assert_eq!(part_access("*(uint32_t*)&local_8 + 4"), None);
    }
}
