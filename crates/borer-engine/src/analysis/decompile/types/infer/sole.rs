//! The one value a name is assigned before a use, read once per name.

use std::cell::{OnceCell, RefCell};

use super::*;

/// A function's lines, with what they say of each name's assignments read
/// the first time [`Text::sole_rhs`] asks of the name.
///
/// The record is private to this module and only [`writes_of`] fills it,
/// so every answer about a name comes from one reading of that name.
#[derive(Debug)]
pub(super) struct Text<'a> {
    /// The lines, with the lines each word is on.
    pub(super) indexed: IndexedLines<'a>,
    /// The words of every line carrying `// @` ([`global_words`]), once
    /// read.
    globals: OnceCell<BTreeSet<&'a str>>,
    /// Each name asked about with its assignments, once read.
    writes: RefCell<BTreeMap<String, Writes<'a>>>,
}

impl<'a> Text<'a> {
    /// Returns a function's text, nothing read yet.
    ///
    /// # Arguments
    ///
    /// * `lines` - The function, header lines included.
    pub(super) fn new(lines: &'a [String]) -> Self {
        Self::on(IndexedLines::new(lines))
    }

    /// Returns the text of some indexed lines, nothing else read yet.
    ///
    /// # Arguments
    ///
    /// * `indexed` - The function's lines.
    pub(super) fn on(indexed: IndexedLines<'a>) -> Self {
        Self {
            indexed,
            globals: OnceCell::new(),
            writes: RefCell::default(),
        }
    }

    /// Returns the one right-hand side assigned to `name` before line
    /// `before`.
    ///
    /// An assignment after the call does not reach it. A global (`// @`)
    /// can change between the assignment and the call, so it is not
    /// followed. A compound assignment or an increment before the use
    /// (`format += 3`) moves the text, so that name is not followed either.
    /// What the lines say of `name` is read once ([`writes_of`]) and asked
    /// of every use, so a name used on every line costs the text once, not
    /// once a use.
    ///
    /// # Arguments
    ///
    /// * `name` - The variable, an identifier.
    /// * `before` - The line index of the use. Only assignments on earlier
    ///   lines count.
    ///
    /// # Returns
    ///
    /// The right-hand side, or `None` when `name` is a global, is written
    /// more than once before the use, or is not assigned before it.
    pub(super) fn sole_rhs(&self, name: &str, before: usize) -> Option<&'a str> {
        if let Some(known) = self.writes.borrow().get(name) {
            return known.sole_before(before);
        }
        let read = writes_of(self, name);
        self.writes.borrow_mut().insert(name.to_owned(), read);
        read.sole_before(before)
    }

    /// Returns the words of every line carrying `// @` ([`global_words`]),
    /// reading them the first time.
    pub(super) fn globals(&self) -> &BTreeSet<&'a str> {
        self.globals.get_or_init(|| {
            (self.indexed.lines().iter())
                .flat_map(|line| global_words(line).into_iter().flatten())
                .collect()
        })
    }
}

/// The lines on which a running count over a text's lines first reaches
/// one and two.
#[derive(Debug, Clone, Copy, Default)]
struct Tally {
    /// The line on which the count first reaches one.
    one: Option<usize>,
    /// The line on which the count first reaches two.
    two: Option<usize>,
}

impl Tally {
    /// Records the count after line `k`, the lines given in ascending order.
    ///
    /// # Arguments
    ///
    /// * `count` - The count over the lines up to `k`; it never falls.
    /// * `k` - The line index.
    fn reach(&mut self, count: usize, k: usize) {
        if count >= 1 {
            self.one.get_or_insert(k);
        }
        if count >= 2 {
            self.two.get_or_insert(k);
        }
    }

    /// Tells whether the count over the lines before `before` is one.
    ///
    /// # Arguments
    ///
    /// * `before` - A line index.
    fn one_before(self, before: usize) -> bool {
        self.one.is_some_and(|k| k < before) && self.two.is_none_or(|k| k >= before)
    }
}

/// What a text's lines say of one name's assignments, wherever a use of
/// it stands: read once, then asked of every use.
#[derive(Debug, Clone, Copy, Default)]
struct Writes<'a> {
    /// The right-hand side of its first plain assignment, `name = rhs;`,
    /// or `None` when the name is a global or has none.
    rhs: Option<&'a str>,
    /// Its plain assignments.
    plain: Tally,
    /// The values assigned it, constants counted once, read only when
    /// there is a right-hand side and up to the line on which either count
    /// reaches two.
    values: Tally,
}

impl<'a> Writes<'a> {
    /// Returns the right-hand side when the lines before `before` assign
    /// the name once and one value.
    ///
    /// # Arguments
    ///
    /// * `before` - The line index of the use.
    fn sole_before(self, before: usize) -> Option<&'a str> {
        self.rhs
            .filter(|_| self.plain.one_before(before) && self.values.one_before(before))
    }
}

/// Reads what the lines say of `name`'s assignments, for [`Text::sole_rhs`].
///
/// A global is one of [`Text::globals`]: a word of a line carrying an
/// address comment (`// @`) is a word of that line, so the set holds
/// `name` exactly when one of the lines naming it locates it. Only the
/// lines that mention `name` as a word can assign it, so only those are
/// read, but the declarations, which assign nothing. A plain
/// assignment is a line `name = rhs;` outside a comment; the values are
/// those [`assigned_values`] counts, whose count over the lines before a
/// use is the count after the last of them, since reading a line never
/// lowers it.
///
/// Past the line on which the plain count reaches two no use is answered,
/// and past the one on which the value count does a later line changes
/// neither tally, so the reading stops there. A global or a name with no
/// plain assignment answers nothing, so its values are not read.
///
/// # Arguments
///
/// * `text` - The function, header lines included.
/// * `name` - The variable, an identifier.
///
/// # Returns
///
/// The assignments, each counted over the lines that name `name`.
fn writes_of<'a>(text: &Text<'a>, name: &str) -> Writes<'a> {
    let mut writes = Writes::default();
    if text.globals().contains(name) {
        return writes;
    }
    let indexed = &text.indexed;
    let statements =
        || (indexed.naming_at(name)).filter(move |&(k, _)| !indexed.words().declares(k));
    let mut plain = 0usize;
    for (k, line) in statements() {
        if plain >= 2 {
            break;
        }
        let code = line.split("//").next().unwrap_or("").trim();
        if !line.starts_with("//")
            && let Some((lhs, rhs)) = code.strip_suffix(';').and_then(|c| c.split_once(" = "))
            && lhs.trim() == name
        {
            plain += 1;
            writes.rhs.get_or_insert(rhs.trim());
            writes.plain.reach(plain, k);
        }
    }
    if writes.rhs.is_none() {
        return Writes::default();
    }
    let second_plain = writes.plain.two;
    let mut values = AssignedValues::new(name);
    for (k, line) in statements() {
        if second_plain.is_some_and(|at| k > at) || writes.values.two.is_some() {
            break;
        }
        values.add(line);
        writes.values.reach(values.count(), k);
    }
    writes
}
