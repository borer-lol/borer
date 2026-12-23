//! Stack locals that hold a known pointer and only step from it.

use super::super::super::super::fields::note_line_writes;
use super::*;

/// Where a stack local's value comes from when every write to it is a
/// known pointer, a step of the local itself, or a copy or step of
/// another stack local.
#[derive(Debug, Clone, Default)]
pub(super) struct Stepped<'a> {
    /// The type the known pointers written to it agree on.
    found: Option<&'static str>,
    /// The other stack locals it is copied or stepped from.
    bases: BTreeSet<&'a str>,
}

impl<'a> Stepped<'a> {
    /// Reads the writes of a stack local, wherever they stand: one after a
    /// use reaches it round a loop.
    ///
    /// # Arguments
    ///
    /// * `definers` - The function, header lines included, with what
    ///   declares or defines each name.
    /// * `name` - The local's name.
    ///
    /// # Returns
    ///
    /// The writes, or `None` when its address is taken, a write is of
    /// another kind, or nothing but its own steps writes it.
    pub(super) fn of(definers: &Definers<'a>, name: &str) -> Option<Self> {
        let mut stepped = Self::default();
        let indexed = &definers.text.indexed;
        for (before, line) in indexed.naming_at(name) {
            if line.starts_with("//") || indexed.words().declares(before) {
                continue;
            }
            if takes_address(line, name) {
                return None;
            }
            let mut written = BTreeMap::new();
            note_line_writes(line, &mut written);
            let mut unread = written.get(name).copied().unwrap_or(0);
            let code = line.split("//").next().unwrap_or("").trim();
            for part in header_parts(code).chain(statement(code)) {
                if !steps_itself(part, name) {
                    let Some(write) = ChainWrite::parse(part).filter(|w| w.writes(name)) else {
                        continue;
                    };
                    if !stepped.take(definers, name, write.value, before) {
                        return None;
                    }
                }
                unread = unread.checked_sub(1)?;
            }
            if unread > 0 {
                return None;
            }
        }
        (stepped.found.is_some() || !stepped.bases.is_empty()).then_some(stepped)
    }

    /// Takes one value written to the local.
    ///
    /// # Arguments
    ///
    /// * `definers` - The function, header lines included, with what
    ///   declares or defines each name.
    /// * `name` - The local's name.
    /// * `value` - The value written.
    /// * `before` - The line index of the write.
    ///
    /// # Returns
    ///
    /// Whether the value is one [`Stepped`] describes, its type agrees
    /// with those before it, and at most [`FOLLOW_MAX`] locals feed it.
    fn take(&mut self, definers: &Definers<'a>, name: &str, value: &'a str, before: usize) -> bool {
        let value = (value.split_once(" - "))
            .filter(|(_, step)| parse_const(step).is_some())
            .map_or(value, |(base, _)| base);
        let base = stepped_base(value).map(|(base, _)| base);
        if base == Some(name) {
            return true;
        }
        if let RhsType::Known(ty) = classify_rhs(definers, value, 0, before) {
            return agrees(&mut self.found, ty);
        }
        let Some(base) = base.filter(|b| b.starts_with("local_") && is_ident(b)) else {
            return false;
        };
        self.bases.insert(base);
        self.bases.len() <= usize::from(FOLLOW_MAX)
    }
}

/// Returns the pointer type of a stack local that starts at a known
/// pointer and is otherwise only stepped, itself or through other stack
/// locals of the same kind ([`Stepped`]).
///
/// # Arguments
///
/// * `definers` - The function, header lines included, with what
///   declares or defines each name.
/// * `name` - The operand, a local's name or any other text.
///
/// # Returns
///
/// The type, or `None` when a write may give one of the locals another
/// value, they start at no pointer or at two types, or they are more than
/// [`FOLLOW_MAX`].
fn stepped_pointer(definers: &Definers<'_>, name: &str) -> Option<&'static str> {
    if !name.starts_with("local_") {
        return None;
    }
    let mut found = None;
    let mut names = vec![name];
    let mut read = 0;
    while let Some(&next) = names.get(read) {
        if read >= usize::from(FOLLOW_MAX) {
            return None;
        }
        let stepped = definers.stepped(next)?;
        if stepped.found.is_some_and(|ty| !agrees(&mut found, ty)) {
            return None;
        }
        for base in stepped.bases {
            if !names.contains(&base) {
                names.push(base);
            }
        }
        read += 1;
    }
    found
}

/// Returns the rest of a sum without what ends it: a statement's final
/// `;`, or the `; ` after a `for` header's first value, as
/// [`header_parts`] splits it.
///
/// # Arguments
///
/// * `tail` - The line after the sum's first term.
pub(super) fn sum_tail(tail: &str) -> &str {
    (tail.trim_end().strip_suffix(';'))
        .or_else(|| tail.split("; ").next())
        .unwrap_or(tail)
}

/// Returns the type of what a sum adds to its first term when that is a
/// known pointer, which makes the first term the index.
///
/// # Arguments
///
/// * `definers` - The function, header lines included, with what
///   declares or defines each name.
/// * `sum` - The sum, or the rest of one after its first term.
/// * `before` - The line index of the sum.
///
/// # Returns
///
/// The pointer's type, or `None` when what is added is a constant or not
/// known to be a pointer.
pub(super) fn added_pointer(
    definers: &Definers<'_>,
    sum: &str,
    before: usize,
) -> Option<&'static str> {
    let (_, added) = sum.split_once(" + ")?;
    if parse_const(added).is_some() {
        return None;
    }
    match classify_rhs(definers, added, 0, before) {
        RhsType::Known(ty) => Some(ty),
        RhsType::Neutral | RhsType::NonPointer => stepped_pointer(definers, added),
    }
}

/// Tells whether a statement only steps `name` from its own value: an
/// increment, or a compound sum or difference. A difference takes a
/// constant only, since one of two pointers is an integer.
///
/// # Arguments
///
/// * `statement` - The statement, without its `;`.
/// * `name` - The variable.
fn steps_itself(statement: &str, name: &str) -> bool {
    let Some(step) = statement.strip_prefix(name) else {
        return (statement.strip_prefix("++"))
            .or_else(|| statement.strip_prefix("--"))
            .is_some_and(|stepped| stepped == name);
    };
    matches!(step, "++" | "--")
        || step.strip_prefix(" += ").is_some_and(is_step)
        || (step.strip_prefix(" -= ")).is_some_and(|c| parse_const(c).is_some())
}
