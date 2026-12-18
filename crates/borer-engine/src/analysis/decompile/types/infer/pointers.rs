//! What the loads and stores through a parameter, or a copy of it, show it
//! points at.

use super::*;

/// Largest offset from a parameter that reads as a field of what it points
/// at; a load at a larger one indexes an absolute address by the parameter.
const FIELD_OFFSET_MAX: u64 = 0x1_0000;

/// The value types a load through an address is cast to, with their widths
/// in bytes.
const LOAD_TYPES: [(&str, usize); 11] = [
    ("uint8_t", 1),
    ("uint16_t", 2),
    ("uint32_t", 4),
    ("uint64_t", 8),
    ("uint128_t", 16),
    ("int8_t", 1),
    ("int16_t", 2),
    ("int32_t", 4),
    ("int64_t", 8),
    ("float", 4),
    ("double", 8),
];

/// The pointer type the body shows a parameter to be, when it loads or
/// stores through it and never assigns it.
///
/// A load or store through the parameter, `*(T*)a2` or `*(T*)(a2 + 0x10)`,
/// an element read `((T*)a2)[i]`, or a field the layout pass named on it,
/// `a2->field_0x10`, uses its value as an address, which only a pointer
/// is. The pointee follows the register scan's rule ([`pointee_type`]):
/// one width at offset zero is a pointer to that width, anything else
/// `void *`. Reading it off the text sees what the register scan cannot: an
/// argument that arrives on the stack, as every 32-bit `cdecl` and
/// `stdcall` one does. An offset past [`FIELD_OFFSET_MAX`] makes the
/// parameter the index of an absolute address, not a pointer, and a
/// parameter the body assigns, or casts to a narrow integer, is left as
/// it is; a cast in front of `a2->field_0x10` casts the field, not `a2`.
/// A load at the parameter plus a narrow integer, `*(T*)(a2 + local_10)`
/// ([`indexed_by_int`]), indexes from it.
/// The loads through a variable the parameter is copied into ([`copies`])
/// count too: at their own offsets when the copy only holds the
/// parameter, and as a walk ([`Witness::SteppedCopy`]) when the copy is
/// indexed, or stepped ([`steps()`]) by the width it reads (any step, for
/// bytes) and read where it points or where a step lands (`c = p[1];
/// p += 1;`), so bytes read through it make a byte pointer. A wider copy
/// stepped by another amount, or one read only elsewhere, walks something
/// whose element the text does not show: `void *`.
///
/// # Arguments
///
/// * `text` - The function, header lines included.
/// * `param` - The parameter name.
///
/// # Returns
///
/// The pointer type, or `None` when nothing in the body shows one.
pub(super) fn pointed_at(text: &IndexedLines<'_>, param: &str) -> Option<&'static str> {
    if assigned_values(text.naming(param), param) > 0 {
        return None;
    }
    let mut widths: BTreeSet<usize> = BTreeSet::new();
    let mut offsets: BTreeSet<i64> = BTreeSet::new();
    let mut types: BTreeSet<&'static str> = BTreeSet::new();
    let mut walk =
        accesses(text, param, &mut widths, &mut offsets, &mut types)?.then_some(Witness::Walk);
    let mut unshown = false;
    let copied = copies(text, param);
    let has_copy = !copied.is_empty();
    for copy in copied.into_iter().chain(for_init_copies(text, param)) {
        let (mut own, mut moved) = (BTreeSet::new(), BTreeSet::new());
        let indexed = accesses(text, &copy, &mut own, &mut moved, &mut types)?;
        widths.extend(own.iter().copied());
        if moved.is_empty() {
            continue;
        }
        let steps = steps(text, &copy);
        let width = own.iter().copied().next().filter(|_| own.len() == 1);
        let by_width = width == Some(1)
            || steps.iter().all(|s| {
                s.zip(width)
                    .is_some_and(|(k, w)| u64::try_from(w).is_ok_and(|w| w == k.unsigned_abs()))
            });
        let lands = moved.contains(&0) || steps.iter().flatten().any(|k| moved.contains(k));
        if indexed || (!steps.is_empty() && by_width && lands) {
            walk = walk.or(Some(Witness::SteppedCopy));
            offsets.insert(0);
        } else if !steps.is_empty() {
            unshown = true;
        }
        offsets.extend(moved);
    }
    if offsets.is_empty() {
        return None;
    }
    if unshown {
        return Some("void *");
    }
    let ty = if has_copy
        && widths == BTreeSet::from([4])
        && types.contains("float")
        && types.iter().all(|&t| matches!(t, "float" | "uint32_t"))
    {
        "float *"
    } else if has_copy
        && widths == BTreeSet::from([8])
        && types.contains("double")
        && types.iter().all(|&t| matches!(t, "double" | "uint64_t"))
    {
        "double *"
    } else {
        pointee_type(&widths, &offsets, walk)
    };
    Some(ty)
}

/// The casts to an integer narrower than a pointer, signed or a truncation.
const NARROW_CASTS: [&str; 6] = [
    "(int8_t)",
    "(int16_t)",
    "(int32_t)",
    "(uint8_t)",
    "(uint16_t)",
    "(uint32_t)",
];

/// Collects the widths and offsets of the loads and stores through one
/// name, for [`pointed_at`].
///
/// Only the lines that name `name` as a word hold such a use, so only
/// those are read, in order. A declaration holds none: it has no `(`,
/// which every load and cast is spelled with, and names each variable
/// whole, with no `->` after it.
///
/// # Arguments
///
/// * `text` - The function, header lines included.
/// * `name` - The name, an identifier.
/// * `widths` - Access widths in bytes, added to.
/// * `offsets` - Offsets from the name, added to.
/// * `types` - Load cast types, added to.
///
/// # Returns
///
/// Whether some access indexes from the name rather than reading at a
/// constant offset ([`pointee_type`]), or `None` when a use casts the
/// name to a narrow integer ([`NARROW_CASTS`]), which no pointer is.
fn accesses(
    text: &IndexedLines<'_>,
    name: &str,
    widths: &mut BTreeSet<usize>,
    offsets: &mut BTreeSet<i64>,
    types: &mut BTreeSet<&'static str>,
) -> Option<bool> {
    let lines = text.lines();
    let mut walked = false;
    for (_, line) in
        (text.naming_at(name)).filter(|&(k, l)| !l.starts_with("//") && !text.words().declares(k))
    {
        for at in word_positions(line, name) {
            let head = line.get(..at).unwrap_or("");
            let tail = line.get(at + name.len()..).unwrap_or("");
            if tail.starts_with("->") {
                offsets.extend([0, 1]);
                continue;
            }
            if NARROW_CASTS.iter().any(|c| head.ends_with(c)) {
                return None;
            }
            if let Some((ty, width)) = load_cast(head) {
                let into_sum = ends_with_cast(head, "*(", ty, "(");
                let field = into_sum
                    .then(|| {
                        let (sign, rest) = if let Some(r) = tail.strip_prefix(" + ") {
                            (1, r)
                        } else {
                            (-1, tail.strip_prefix(" - ")?)
                        };
                        let k = parse_const(rest.get(..rest.find(')')?)?)?;
                        (k < FIELD_OFFSET_MAX).then(|| sign * i64::try_from(k).unwrap_or(i64::MAX))
                    })
                    .flatten();
                if ends_with_cast(head, "*(", ty, "") {
                    widths.insert(width);
                    types.insert(ty);
                    offsets.insert(0);
                } else if let Some(k) = field {
                    widths.insert(width);
                    types.insert(ty);
                    offsets.insert(k);
                } else if (ends_with_cast(head, "((", ty, "") && tail.starts_with(")["))
                    || (into_sum && indexed_by_int(lines, tail))
                    || (ends_with_cast(head, "((", ty, "(") && indexed_cast(tail))
                    || commuted_index(lines, head, tail, ty)
                {
                    widths.insert(width);
                    types.insert(ty);
                    offsets.extend([0, 1]);
                    walked = true;
                }
            }
        }
    }
    Some(walked)
}

/// Finds the possible load type once per base, including a load that
/// puts its index before the base. The caller still checks the exact
/// opening and closing delimiters.
///
/// # Arguments
///
/// * `head` - The text before the base.
///
/// # Returns
///
/// The recognized type and width, or `None` if the prefix has no supported cast.
fn load_cast(head: &str) -> Option<(&'static str, usize)> {
    let before = if let Some(indexed) = head.strip_suffix(" + ") {
        indexed.rsplit_once("*)(")?.0
    } else {
        head.strip_suffix('(').unwrap_or(head).strip_suffix("*)")?
    };
    let ty = before.rsplit_once('(')?.1;
    LOAD_TYPES.into_iter().find(|&(name, _)| ty == name)
}

/// Tells whether `head` ends with a cast to a pointer to `ty`, spelled
/// `{lead}{ty}*){trail}`, without building that text.
///
/// # Arguments
///
/// * `head` - The text before a name.
/// * `lead` - What opens the cast: `*(` for a load, `((` for an indexed one.
/// * `ty` - The pointee type's name.
/// * `trail` - What follows the cast: empty, or `(` before a sum.
fn ends_with_cast(head: &str, lead: &str, ty: &str, trail: &str) -> bool {
    head.strip_suffix(trail)
        .and_then(|h| h.strip_suffix("*)"))
        .and_then(|h| h.strip_suffix(ty))
        .is_some_and(|h| h.ends_with(lead))
}

/// Tells whether `tail` closes a pointer cast over a sum that is then
/// indexed: ` + expr))[i]`.
///
/// # Arguments
///
/// * `tail` - The text after the base name inside `(({ty}*)(`.
fn indexed_cast(tail: &str) -> bool {
    let Some(rest) = tail.strip_prefix(" + ") else {
        return false;
    };
    let mut depth = 1i32;
    for (i, c) in rest.char_indices() {
        match c {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    return rest.get(i..).is_some_and(|r| r.starts_with("))["));
                }
            }
            _ => {}
        }
    }
    false
}

/// Tells whether a load adds a zero-initialized loop index on the left of
/// the base pointer: `*(T*)(index + base)`.
///
/// # Arguments
///
/// * `lines` - The function, declarations included.
/// * `head` - The text before `base`.
/// * `tail` - The text after `base`.
/// * `ty` - The load's type name.
fn commuted_index(lines: &[String], head: &str, tail: &str, ty: &str) -> bool {
    if !tail.starts_with(')') {
        return false;
    }
    let Some(before) = head.strip_suffix(" + ") else {
        return false;
    };
    let prefix = format!("*({ty}*)(");
    let Some(index) = before
        .rfind(&prefix)
        .and_then(|i| before.get(i + prefix.len()..))
    else {
        return false;
    };
    let index = index.strip_prefix("(int64_t)(int32_t)").unwrap_or(index);
    is_ident(index)
        && !is_param_name(index)
        && declared_scalar(lines, index).is_some()
        && lines.iter().any(|l| {
            let t = l.trim();
            (t.ends_with(" = 0;") && t.split(" = ").any(|lhs| lhs == index))
                || t.starts_with(&format!("for ({index} = 0;"))
        })
}

/// Tells whether the text after a name adds a narrow integer to it.
///
/// ` + local_10)` with `local_10` declared an `int32_t`, or ` +
/// (int64_t)(int32_t)i)`, adds an index no pointer is, so the name is the
/// base of the address.
///
/// # Arguments
///
/// * `lines` - The function, declarations included.
/// * `tail` - The text after the name.
fn indexed_by_int(lines: &[String], tail: &str) -> bool {
    let Some(rest) = tail.strip_prefix(" + ") else {
        return false;
    };
    let index = rest.split(')').next().unwrap_or("");
    rest.starts_with("(int64_t)")
        || (is_ident(index)
            && rest.get(index.len()..).is_some_and(|r| r.starts_with(')'))
            && declared_scalar(lines, index).is_some())
}

/// The variables a parameter is copied into whole and that only step
/// from there: `local_10 = a1;` then `local_10 += 2;`, the home an
/// unoptimized build keeps a parameter in.
///
/// A copy assigned anything else as well holds more than the parameter,
/// so it is left out.
///
/// Every line that copies `param` or writes a copy names it as a word,
/// so only those lines are read, in order. The source chain already
/// writes each destination. Only another line can disqualify a copy.
///
/// # Arguments
///
/// * `text` - The function, header lines included.
/// * `param` - The parameter name.
pub(super) fn copies(text: &IndexedLines<'_>, param: &str) -> Vec<String> {
    let whole = format!(" = {param};");
    let mut out: Vec<String> = Vec::new();
    let mut seen: BTreeSet<&str> = BTreeSet::new();
    for (source, line) in text.naming_at(param).filter(|(_, l)| !l.starts_with("//")) {
        let Some(lhs) = line.trim().strip_suffix(whole.as_str()) else {
            continue;
        };
        for dest in lhs.split(" = ") {
            if !is_ident(dest) || dest == param || !seen.insert(dest) {
                continue;
            }
            let writes_dest = writes_whole(dest);
            if !text
                .naming_at(dest)
                .any(|(k, l)| k != source && !text.words().declares(k) && writes_dest(l.trim()))
            {
                out.push(dest.to_owned());
            }
        }
    }
    out
}

/// Returns a test of whether a trimmed line assigns `dest` whole, plainly
/// (`dest = x;`) or in a chain (`a = dest = x;`).
///
/// # Arguments
///
/// * `dest` - The variable.
fn writes_whole(dest: &str) -> impl Fn(&str) -> bool {
    let chained = format!(" = {dest} = ");
    move |t| t.strip_prefix(dest).is_some_and(|r| r.starts_with(" = ")) || t.contains(&chained)
}

/// The loop variables a `for` header initializes whole from `param` and
/// that are never assigned outside that `for` header.
///
/// Every header and write read names `param` or the copy as a word, so
/// only those lines are read, in order. A declaration assigns nothing, so
/// it is not read for a copy's writes. Whether a destination has another
/// write is the same at every header, so check even a rejected name once.
///
/// # Arguments
///
/// * `text` - The function, header lines included.
/// * `param` - The parameter name.
pub(super) fn for_init_copies(text: &IndexedLines<'_>, param: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    for line in text.naming(param).filter(|l| !l.starts_with("//")) {
        let init = header_parts(line.trim()).next();
        let Some((dest, _)) = init
            .and_then(|i| i.split_once(" = "))
            .filter(|(_, v)| *v == param)
        else {
            continue;
        };
        if !is_ident(dest) || dest == param || !seen.insert(dest) {
            continue;
        }
        let writes_dest = writes_whole(dest);
        if !text.naming_at(dest).any(|(k, l)| {
            let t = l.trim();
            !text.words().declares(k) && !t.starts_with("for (") && writes_dest(t)
        }) {
            out.push(dest.to_owned());
        }
    }
    out
}

/// Returns the amounts each statement steps a copy of a pointer by.
///
/// `p += 4` steps it by 4 and `p -= 4` by -4, `p++` by 1 and `--p` by -1,
/// in the body or as a `for (` header's step ([`header_parts`]); a step by
/// a value the text does not spell as a constant (`p += n`) is `None`.
///
/// # Arguments
///
/// * `text` - The function, header lines included.
/// * `copy` - The copy's name, an identifier; a statement stepping it names
///   it as a word.
///
/// # Returns
///
/// One entry per stepping statement, empty when nothing steps the copy.
fn steps(text: &IndexedLines<'_>, copy: &str) -> Vec<Option<i64>> {
    let constant = |k: &str| parse_const(k).and_then(|k| i64::try_from(k).ok());
    let mut out = Vec::new();
    for t in text
        .naming(copy)
        .filter(|l| !l.starts_with("//"))
        .map(|l| l.trim())
    {
        for st in header_parts(t).chain([t]) {
            let st = st.strip_suffix(';').unwrap_or(st);
            let after = st.strip_prefix(copy).unwrap_or("");
            if let Some(k) = after.strip_prefix(" += ") {
                out.push(constant(k));
            } else if let Some(k) = after.strip_prefix(" -= ") {
                out.push(constant(k).map(|k| -k));
            } else if after == "++" || st.strip_prefix("++") == Some(copy) {
                out.push(Some(1));
            } else if after == "--" || st.strip_prefix("--") == Some(copy) {
                out.push(Some(-1));
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::{IndexedLines, copies, ends_with_cast, for_init_copies, steps};

    /// A copy is told from a longer name it begins, a write inside a string
    /// or a chain counts against it, and steps are read only off the copy.
    #[test]
    #[expect(
        clippy::missing_panics_doc,
        reason = "assertions are the point of a test"
    )]
    fn copies_and_steps_are_told_from_names_they_begin() {
        let lines: Vec<String> = [
            "// signature: void f(void * a1)",
            "local_10 = a1;",
            "local_100 = a1;",
            "local_100 = 0;",
            "puts(\"local_10 = 3\");",
            "local_18 = a1;",
            "s = \"x = local_18 = 1\";",
            "local_20 = local_28 = a1;",
            "local_10 += 4;",
            "local_100 += 8;",
            "local_10x -= 2;",
            "for (i = a1; i < 4; i++) {",
            "for (local_200 = a1; local_200 != 0; local_200 -= 2) {",
            "local_2000 = 1;",
        ]
        .map(str::to_owned)
        .into();
        let text = IndexedLines::new(&lines);
        assert_eq!(copies(&text, "a1"), ["local_10", "local_20", "local_28"]);
        assert_eq!(for_init_copies(&text, "a1"), ["i", "local_200"]);
        assert_eq!(steps(&text, "local_10"), [Some(4)]);
        assert_eq!(steps(&text, "local_200"), [Some(-2)]);
        assert_eq!(steps(&text, "i"), [Some(1)]);
    }

    /// Direct and reversed indexed loads identify the same pointee.
    ///
    /// # Panics
    ///
    /// When a supported spelling loses its type or a longer name matches.
    #[test]
    fn a_load_yields_one_complete_cast_type() {
        for head in [
            "x = *(int32_t*)",
            "x = ((int32_t*)(",
            "x = *(int32_t*)((int64_t)(int32_t)i + ",
        ] {
            assert_eq!(super::load_cast(head), Some(("int32_t", 4)));
        }
        assert_eq!(super::load_cast("x = *(sint32_t*)"), None);
    }

    /// A cast is read off the end of the text as the spelled cast would be
    /// found there, and a longer type name with the same ending is another
    /// type.
    #[test]
    #[expect(
        clippy::missing_panics_doc,
        reason = "assertions are the point of a test"
    )]
    fn a_cast_is_read_off_the_end_as_spelled() {
        assert!(ends_with_cast("x = *(uint8_t*)(", "*(", "uint8_t", "("));
        assert!(ends_with_cast("x = *(uint8_t*)", "*(", "uint8_t", ""));
        assert!(ends_with_cast("x = ((int32_t*)(", "((", "int32_t", "("));
        assert!(!ends_with_cast("x = *(uint8_t*)(", "*(", "int8_t", "("));
        assert!(!ends_with_cast("x = *(uint8_t*)(", "((", "uint8_t", "("));
        assert!(!ends_with_cast("x = *(uint8_t*)", "*(", "uint8_t", "("));
        assert!(!ends_with_cast("*)(", "*(", "", "("));
        assert!(ends_with_cast("*(*)(", "*(", "", "("));
    }
}
