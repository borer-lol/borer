//! Bytes inside a variable, as the text spells them once stack slots that
//! share bytes are one variable ([`share`](super::types::share)), read back.

use std::borrow::Cow;
use std::collections::BTreeSet;

use super::line::{is_ident_char, is_scratch_slot, parse_const};
use super::types::in_literal;
use crate::analysis::protos::{local_depth, local_name};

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

/// Returns the name an unnamed slot some bytes inside another has.
///
/// # Arguments
///
/// * `name` - The slot around it.
/// * `off` - The bytes from its start.
///
/// # Returns
///
/// `local_24` for four bytes into `local_28`, or `None` when `name` is no
/// such slot.
fn slot_inside(name: &str, off: u64) -> Option<String> {
    if off == 0 {
        return is_scratch_slot(name).then(|| name.to_owned());
    }
    if let Some(depth) = local_depth(name) {
        return depth.checked_sub_unsigned(off).map(local_name);
    }
    let (prefix, digits) = ["home_", "arg_"]
        .iter()
        .find_map(|prefix| Some((prefix, name.strip_prefix(prefix)?)))?;
    let at = u64::from_str_radix(digits, 16).ok()?.checked_add(off)?;
    Some(format!("{prefix}{at:x}"))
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

/// Names each place inside an unnamed stack slot as the slot it is: the
/// readers of what goes through a buffer follow its fields by their names.
///
/// With `local_28` around it `*(uint32_t*)((uint8_t*)&local_28 + 4)` becomes
/// `local_24`, and the address of those bytes, whatever its type,
/// `&local_24`. An element of an array of bytes is a slot too, one of any
/// other array is not. The lines stay the text's own.
///
/// # Arguments
///
/// * `text` - A decompiled function.
///
/// # Returns
///
/// The text, borrowed where it spells no such place.
pub(crate) fn slots_by_name(text: &str) -> Cow<'_, str> {
    let arrays: BTreeSet<&str> = text
        .lines()
        .filter_map(byte_array)
        .map(|(name, _)| name)
        .collect();
    if arrays.is_empty() && !text.contains("*)&") {
        return Cow::Borrowed(text);
    }
    let mut out = String::with_capacity(text.len());
    for line in text.split_inclusive('\n') {
        if line.starts_with("//") || byte_array(line).is_some() {
            out.push_str(line);
        } else {
            name_slots(line, &arrays, &mut out);
        }
    }
    Cow::Owned(out)
}

/// Writes one line with its places named as slots ([`slots_by_name`]).
///
/// # Arguments
///
/// * `line` - The line.
/// * `arrays` - The variables that are arrays of bytes.
/// * `out` - Where the line goes.
fn name_slots(line: &str, arrays: &BTreeSet<&str>, out: &mut String) {
    let slot = |place: Place<'_>| match place.within {
        Within::Bytes(off) => slot_inside(place.name, off),
        Within::Element(off) if arrays.contains(place.name) => slot_inside(place.name, off),
        Within::Element(_) => None,
    };
    let (mut done, mut at) = (0, 0);
    while let Some(next) = line[at..].find(|c: char| c == '&' || is_ident_char(c)) {
        at += next;
        let rest = &line[at..];
        if !rest.starts_with('&') {
            let word = rest.find(|c| !is_ident_char(c)).unwrap_or(rest.len());
            if arrays.contains(&rest[..word])
                && let Some((place, tail)) = leading_element(rest)
                && place.within != Within::Bytes(0)
                && let Some(name) = slot(place)
                && !in_literal(&line[..at])
            {
                out.push_str(&line[done..at]);
                out.push_str(&name);
                done = line.len() - tail.len();
                at = done;
            } else {
                at += word;
            }
            continue;
        }
        let head = &line[done..at];
        let from = done + head.strip_suffix(BYTE_SUM).unwrap_or(head).len();
        let named = leading_address(&line[from..]).and_then(|(place, tail)| {
            let (before, access) = pointer_cast(&line[done..from]);
            let whole = place.within == Within::Bytes(0) && !access;
            let name = slot(place).filter(|_| !whole && !in_literal(&line[..at]))?;
            Some((before, access, name, tail))
        });
        at += 1;
        if let Some((before, access, name, tail)) = named {
            out.push_str(before);
            out.push_str(if access { "" } else { "&" });
            out.push_str(&name);
            done = line.len() - tail.len();
            at = done;
        }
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
/// The text before the cast, and whether a `*` stood there: `rax = ` and
/// true for `rax = *(uint32_t*)`.
fn pointer_cast(head: &str) -> (&str, bool) {
    let Some((before, _)) = head
        .strip_suffix("*)")
        .and_then(|h| h.rsplit_once('('))
        .filter(|(_, ty)| ty.chars().all(|c| is_ident_char(c) || " *:".contains(c)))
    else {
        return (head, false);
    };
    before
        .strip_suffix('*')
        .map_or((before, false), |before| (before, true))
}

#[cfg(test)]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
mod tests {
    use std::borrow::Cow;

    use super::{part_access, slots_by_name};

    /// Bytes inside a slot are the slot there, read, stored and handed on,
    /// and every other text stays as it is.
    #[test]
    fn a_place_inside_a_slot_is_the_slot_there() {
        for (line, want) in [
            (
                "*(uint32_t*)((uint8_t*)&local_28 + 4) = *(uint32_t*)(a2 + 0x10);",
                "local_24 = *(uint32_t*)(a2 + 0x10);",
            ),
            (
                "f(a1, (uint32_t*)((uint8_t*)&local_28 + 0x10), 32);",
                "f(a1, &local_18, 32);",
            ),
            ("*(uint32_t*)&local_28 = 1;", "local_28 = 1;"),
            ("rax = *(uint8_t*)((uint8_t*)&home_0 + 9);", "rax = home_9;"),
            ("f(&local_18[2], &local_18[0]);", "f(&local_16, &local_18);"),
            (
                "local_18[0xa] = *(uint16_t*)&local_18[0];",
                "local_e = local_18;",
            ),
            ("(*(uint32_t*)&local_18[4])++;", "(local_14)++;"),
        ] {
            let text = format!("uint8_t local_18[16];\n\n{line}\n");
            let named = format!("uint8_t local_18[16];\n\n{want}\n");
            assert_eq!(slots_by_name(&text), named);
        }
        for same in [
            "f((char*)&local_28, a1 & 3 && a2);\n",
            "rax = *(uint16_t*)((uint8_t*)&a2 + 2) + *(uint32_t*)&total;\n",
            "uint32_t local_18[4];\n\nrax = *(uint64_t*)&local_18[2];\n",
            "f(\"*(uint32_t*)&local_28\");\n",
        ] {
            assert_eq!(slots_by_name(same), same);
        }
        assert!(matches!(slots_by_name("f(&local_8);\n"), Cow::Borrowed(_)));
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
