//! The type names a program's debug information defines, and the width it
//! gives a `long`.

use super::budget::{TYPEDEF_HEAP, Text};
use super::{
    Entry, NameMissing, TAG_BASE, TAG_CONST, TAG_TYPEDEF, TAG_VOLATILE, TYPE_DEPTH, TYPES_MAX,
    TypeNode, spell,
};
use crate::analysis::utypes::{TypeExpr, UserType, is_ident};
use std::collections::BTreeMap;

/// The words C spells an integer type of beside `int`.
const INTEGER_WORDS: [&str; 4] = ["unsigned", "signed", "short", "long"];

/// What a type's name stands for by a program's debug information.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Meaning<'a> {
    /// This C type, by every definition of the name.
    Type(&'a str),
    /// Nothing certain: the definitions disagree, or one is a type C spells
    /// around the name (a function, an array) or does not resolve, or another
    /// one may stand in what the walk left out. No other source may answer for
    /// it, the type library neither.
    Unsettled,
    /// Nothing the walk read, which left some definitions out. The name may
    /// have one there, so another source's answer is not certain.
    Unread,
    /// Nothing, as the information does not define it.
    Unstated,
}

/// The bits the base types of a program's debug information give a `long`.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
enum Long {
    /// No base type is a `long`.
    #[default]
    Unstated,
    /// These, by every one that is.
    Bits(u8),
    /// Two widths, or one no system has.
    Unsettled,
}

/// What one definition of a type's name says.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Definition {
    /// The C type the name stands for.
    to: String,
    /// The base type its chain of typedefs ends in ([`base_end`]).
    base: Option<BaseEnd>,
}

/// What tells one base type from another.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct BaseEnd {
    /// `DW_AT_encoding` with `DW_AT_byte_size`.
    scalar: (u64, u64),
    /// Whether it is spelled `char`, which has the encoding of `signed char` or
    /// `unsigned char` by the target, and is neither.
    plain_char: bool,
}

/// The type names a program's debug information defines.
///
/// A name stands for a C type (`uLong` for `unsigned long`, `z_streamp` for
/// `z_stream *`) while every definition of it gives that type, as two scopes
/// may define `value_type` twice. Two types that end in one base type are the
/// same: `off_t` is `__off_t` in one unit and `__off64_t` in the next, and both
/// have 64 bits. The first one's spelling stands then. A typedef of an unnamed
/// structure stands for `struct` under its own name.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Typedefs {
    /// Each typedef's name with its type, `None` where it has no certain one.
    types: BTreeMap<String, Option<Definition>>,
    /// The width of a `long`.
    long: Long,
    /// Whether the walk left entries out, so that a name not here may be
    /// defined after all.
    pub(super) cut: bool,
    /// Whether the walk left out entries it did not get to, so that any name,
    /// one that is here too, may have another definition, and a `long` another
    /// width.
    pub(super) unread: bool,
    /// Whether a typedef's name is not read, so that any name may have another
    /// definition. A `long` may not, as no typedef defines one.
    unnamed: bool,
}

impl Typedefs {
    /// Takes one definition of a name.
    ///
    /// # Arguments
    ///
    /// * `name` - The typedef's name.
    /// * `to` - The C type it stands for, `None` when that is none C spells
    ///   before a name or it does not resolve.
    pub fn state(&mut self, name: &str, to: Option<String>) {
        self.define(name, to.map(|to| Definition { to, base: None }));
    }

    /// Takes one definition of a name with the base type it ends in
    /// ([`Typedefs::state`]).
    ///
    /// # Arguments
    ///
    /// * `name` - The typedef's name.
    /// * `stated` - The definition, `None` when it gives no type.
    fn define(&mut self, name: &str, stated: Option<Definition>) {
        match self.types.get_mut(name) {
            Some(known) => {
                let same = known.as_ref().zip(stated.as_ref()).is_some_and(|(a, b)| {
                    same_type(&a.to, &b.to) || a.base.is_some() && a.base == b.base
                });
                if !same {
                    *known = None;
                }
            }
            None => {
                self.types.insert(name.to_owned(), stated);
            }
        }
    }

    /// Returns the C type a name stands for by every definition of it that was
    /// read, or `None` when those give no certain one.
    ///
    /// Where the walk left out entries of any name, that is what the file says,
    /// not what is certain, which [`Typedefs::meaning`] tells.
    ///
    /// # Arguments
    ///
    /// * `name` - The typedef's name.
    #[must_use]
    pub fn get(&self, name: &str) -> Option<&str> {
        let definition = self.types.get(name)?.as_ref()?;
        Some(&definition.to)
    }

    /// Returns each name [`Typedefs::get`] has a type for and that type, in name
    /// order, also where the walk left out entries of any name.
    pub fn settled(&self) -> impl Iterator<Item = (&String, &String)> {
        (self.types.iter()).filter_map(|(name, to)| Some((name, &to.as_ref()?.to)))
    }

    /// Returns what a name stands for, told apart from one that is not defined.
    ///
    /// # Arguments
    ///
    /// * `name` - The type's name.
    pub(crate) fn meaning(&self, name: &str) -> Meaning<'_> {
        let any = self.unread || self.unnamed;
        match self.types.get(name) {
            Some(Some(definition)) if !any => Meaning::Type(&definition.to),
            Some(_) => Meaning::Unsettled,
            None if self.cut || any => Meaning::Unread,
            None => Meaning::Unstated,
        }
    }

    /// Returns the bits of a `long`, or `None` when they are not certain.
    ///
    /// # Arguments
    ///
    /// * `system` - Those the file's system gives it, which hold where the
    ///   information names no `long`. A base type the unit's map has no room for
    ///   is read all the same.
    pub(crate) fn long(&self, system: u8) -> Option<u8> {
        match self.long {
            _ if self.unread => None,
            Long::Bits(bits) => Some(bits),
            Long::Unstated => Some(system),
            Long::Unsettled => None,
        }
    }

    /// Returns each type a name stands for, to be spelled anew.
    pub(crate) fn spellings_mut(&mut self) -> impl Iterator<Item = &mut String> {
        (self.types.values_mut().flatten()).map(|definition| &mut definition.to)
    }

    /// Notes what an entry the walk passes says of the names, whether or not the
    /// unit's map takes it: the width of a `long`, and a typedef left out.
    ///
    /// A base type whose name does not read may be a `long`. A typedef whose name
    /// is no identifier defines nothing. One left out that repeats a known name is
    /// compared with it where the map has its type, and unsettles it elsewhere.
    ///
    /// # Arguments
    ///
    /// * `tag` - The entry's `DW_TAG_*`.
    /// * `entry` - Its attributes.
    /// * `nodes` - The unit's map so far, by section offset.
    /// * `here` - The entry's section offset.
    /// * `text` - The walk's budgets.
    pub(super) fn note(
        &mut self,
        tag: u64,
        entry: &Entry<'_>,
        nodes: &BTreeMap<u64, TypeNode>,
        here: u64,
        text: &mut Text,
    ) {
        let name = entry.name.as_deref();
        match tag {
            TAG_BASE if entry.name_missing.is_some() => self.state_long(None),
            TAG_BASE if name.is_some_and(|name| text.works(name.len()) && is_long(name)) => {
                self.state_long(entry.byte_size);
            }
            TAG_TYPEDEF if entry.name_missing == Some(NameMissing::Unread) => {
                self.unnamed = true;
            }
            TAG_TYPEDEF if !nodes.contains_key(&here) => {
                let Some(name) = name.filter(|name| is_ident(name)) else {
                    return;
                };
                match self.types.get(name) {
                    Some(Some(known)) => {
                        let beside = known.to.len();
                        self.define(name, definition(nodes, entry.type_ref, name, beside, text));
                    }
                    Some(None) => {}
                    None => self.leave_out(name, text),
                }
            }
            _ => {}
        }
    }

    /// Leaves out the first definition of a name, which then has no certain type.
    ///
    /// # Arguments
    ///
    /// * `name` - The typedef's name, which is not here.
    /// * `text` - The walk's budgets, which note it.
    fn leave_out(&mut self, name: &str, text: &mut Text) {
        self.cut = true;
        text.refuse(name);
    }

    /// Takes the width one base type gives a `long`.
    ///
    /// # Arguments
    ///
    /// * `bytes` - Its size, `None` when it states none.
    fn state_long(&mut self, bytes: Option<u64>) {
        let stated = match bytes {
            Some(4) => Long::Bits(32),
            Some(8) => Long::Bits(64),
            Some(_) | None => Long::Unsettled,
        };
        if self.long == Long::Unstated {
            self.long = stated;
        } else if self.long != stated {
            self.long = Long::Unsettled;
        }
    }
}

/// Resolves one compilation unit's `DW_TAG_typedef` entries into `typedefs`.
///
/// A definition that repeats a name is compared with the one kept, so it is
/// charged for that one's spelling too.
///
/// # Arguments
///
/// * `nodes` - Unit type graph keyed by DIE offset.
/// * `text` - Budgets charged for the spellings kept, repeated and compared.
/// * `typedefs` - Output receiving resolved typedefs.
pub(super) fn collect_typedefs(
    nodes: &BTreeMap<u64, TypeNode>,
    text: &mut Text,
    typedefs: &mut Typedefs,
) {
    for node in nodes.values() {
        if node.tag != TAG_TYPEDEF {
            continue;
        }
        let Some(name) = node.name.as_deref().filter(|n| is_ident(n)) else {
            continue;
        };
        let kept = match typedefs.types.get(name) {
            Some(None) => continue,
            Some(Some(known)) => Some(known.to.len()),
            None => None,
        };
        let room = text.has_copy() && !text.may_have_refused(name);
        if kept.is_none() && !(room && text.lists(typedefs.types.len(), TYPES_MAX)) {
            typedefs.leave_out(name, text);
            continue;
        }
        let stated = definition(nodes, node.inner, name, kept.unwrap_or(0), text);
        let len = name
            .len()
            .saturating_add(stated.as_ref().map_or(0, |stated| stated.to.len()));
        if kept.is_some() || text.copy(len) && text.spares(TYPEDEF_HEAP) {
            typedefs.define(name, stated);
        } else {
            typedefs.leave_out(name, text);
        }
    }
}

/// Adds an alias of a struct for each typedef that names it by its tag, so a
/// pointer to the typedef reaches the struct's fields.
///
/// # Arguments
///
/// * `typedefs` - The file's typedefs.
/// * `text` - The walk's budgets, with the file's structs and enums, which receive
///   the aliases.
pub(super) fn alias_structs(typedefs: &Typedefs, text: &mut Text) {
    for (name, to) in typedefs.settled() {
        if text.has_copy()
            && let Some(tag) = to.strip_prefix("struct ")
            && tag != name
            && matches!(text.types.get(tag), Some(UserType::Struct(_)))
            && !text.types.contains_key(name)
            && text.copy(name.len().saturating_add(tag.len()))
        {
            let alias = UserType::Alias(TypeExpr::Named(tag.to_owned()));
            text.keep_type(name.clone(), alias);
        }
    }
}

/// Returns what one typedef says of its name.
///
/// # Arguments
///
/// * `nodes` - Unit type graph keyed by DIE offset.
/// * `at` - The type the typedef refers to, or `None` for `void`.
/// * `name` - The typedef's name.
/// * `beside` - Bytes of the known type it is compared with, 0 for a new name.
/// * `text` - The walk's budgets, charged for both spellings.
///
/// # Returns
///
/// The definition, or `None` when it gives no type ([`typedef_target`]).
fn definition(
    nodes: &BTreeMap<u64, TypeNode>,
    at: Option<u64>,
    name: &str,
    beside: usize,
    text: &mut Text,
) -> Option<Definition> {
    let paid = text.works(beside);
    let to = paid.then(|| typedef_target(nodes, at, name, text));
    let to = to.flatten()?;
    let base = base_end(nodes, at);
    Some(Definition { to, base })
}

/// Spells the C type one typedef stands for.
///
/// # Arguments
///
/// * `nodes` - Unit type graph keyed by DIE offset.
/// * `at` - The type the typedef refers to, or `None` for `void`.
/// * `name` - The typedef's name, which an unnamed structure takes.
/// * `text` - The walk's budgets, charged for the spelling ([`spell`]).
///
/// # Returns
///
/// The type, or `None` when the chain does not resolve, or ends in a function,
/// an array, a reference or the name itself, or when the budget is spent.
fn typedef_target(
    nodes: &BTreeMap<u64, TypeNode>,
    at: Option<u64>,
    name: &str,
    text: &mut Text,
) -> Option<String> {
    let to = spell(nodes, at, text)?;
    let to = match to.as_str() {
        "struct" | "union" | "enum" => format!("{to} {name}"),
        _ => to,
    };
    let words = || to.split_whitespace();
    let tagged = words()
        .zip(words().skip(1))
        .all(|(kw, next)| !matches!(kw, "struct" | "union" | "enum") || is_ident(next))
        && !matches!(words().last(), Some("struct" | "union" | "enum"));
    (tagged && !to.contains(['(', '[', '&']) && to != name).then_some(to)
}

/// Returns the base type a chain of typedefs and qualifiers ends in, or `None` when it ends in anything else or states none.
///
/// # Arguments
///
/// * `nodes` - Unit type graph keyed by DIE offset.
/// * `at` - Where to start, or `None` for `void`.
fn base_end(nodes: &BTreeMap<u64, TypeNode>, mut at: Option<u64>) -> Option<BaseEnd> {
    for _ in 0..TYPE_DEPTH {
        let node = nodes.get(&at?)?;
        match node.tag {
            TAG_CONST | TAG_VOLATILE | TAG_TYPEDEF => at = node.inner,
            TAG_BASE => {
                return Some(BaseEnd {
                    scalar: node.scalar?,
                    plain_char: node.name.as_deref() == Some("char"),
                });
            }
            _ => return None,
        }
    }
    None
}

/// Tells whether a word is one of those C spells an integer type of.
///
/// # Arguments
///
/// * `word` - One word of a type.
fn is_integer_word(word: &str) -> bool {
    word == "int" || INTEGER_WORDS.contains(&word)
}

/// Tells whether a base type's name is a `long`, signed or not.
///
/// # Arguments
///
/// * `name` - The name (`long unsigned int`).
fn is_long(name: &str) -> bool {
    name.split_whitespace().all(is_integer_word)
        && name.split_whitespace().filter(|w| *w == "long").count() == 1
}

/// Tells whether two spellings are one C type.
///
/// Compilers order the words of an integer type differently (`long unsigned
/// int`, `unsigned long`), and one file may hold units of several.
///
/// # Arguments
///
/// * `a` - One type, as [`type_name`](super::type_name) spells it.
/// * `b` - The other.
fn same_type(a: &str, b: &str) -> bool {
    let words = str::split_whitespace;
    let rest = |spelled| words(spelled).filter(|word| !is_integer_word(word));
    let integer = |spelled| {
        let count = |word: &str| words(spelled).filter(|w| *w == word).count();
        let named = INTEGER_WORDS.map(count);
        (named, if named == [0; 4] { count("int") } else { 0 })
    };
    a == b || rest(a).eq(rest(b)) && integer(a) == integer(b)
}
