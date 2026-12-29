//! Edits of the overlay as values.
//!
//! The entries an edit writes are each a [`Change`] that names the entry,
//! what it held and what it holds, so their inverses, in reverse order,
//! take the edit back ([`revert`]).
//!
//! The keys are the maps a project saves; the name tables, where they come
//! from, the passes left out and the choice points moved are never saved
//! and never written by an edit, so no change names them.
//!
//! What a tool asks for is an [`Edit`]. [`plan`] checks a list of them
//! against the program, its analysis and the overlay and works out the
//! changes they make. [`commit`] writes them only to the overlay, of the
//! program, they were planned over, refusing one planned over another as
//! [`Stale`] so the caller plans it again; only to entries that still hold
//! what each change found there; and only while the overlay stays within a
//! project's caps and its types validate. Anything else it refuses, with
//! nothing written.

mod offers;
mod said;

pub use offers::{Form, Kind, Offer, VarValue, offer};

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet, btree_map};
use std::fmt;

use super::decompile::abi::lists_result;
use super::decompile::line::variable_name;
use super::decompile::{Beside, decompile_named, stated_names};
use super::protos::{self, Proto, Var, VarKey};
use super::reads::{Tag, Tracked};
use super::settable::{self, Annotation};
use super::stated::{self, Field, Mode, Statement};
use super::utypes::{self, TypeExpr, UserType};
use super::{Analysis, Overlay, ResolveError, apply, cdecl, name_of, parse_addr, project, resolve};
use crate::dwarf::{Subprogram, local_name_ok};
use crate::program::Program;
use crate::view::Said;

/// What one entry of the overlay held and holds, `None` for an absent side.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Swap<V> {
    /// What it held before, `None` when it was absent.
    old: Option<V>,
    /// What it holds after, `None` when the edit removed it.
    new: Option<V>,
}

impl<V> Swap<V> {
    /// Returns what the entry held before, `None` when it was absent.
    #[must_use]
    pub const fn before(&self) -> Option<&V> {
        self.old.as_ref()
    }

    /// Returns what the entry holds after, `None` when it was removed.
    #[must_use]
    pub const fn after(&self) -> Option<&V> {
        self.new.as_ref()
    }

    /// Returns the swap that takes this one back.
    fn flip(self) -> Self {
        Self {
            old: self.new,
            new: self.old,
        }
    }
}

/// Returns the swap that writes `new`, its old side read when it is
/// written ([`Overlay::assign`]).
///
/// # Arguments
///
/// * `new` - What the entry holds after, `None` to remove it.
pub(crate) const fn to<V>(new: Option<V>) -> Swap<V> {
    Swap { old: None, new }
}

/// One entry of the overlay an edit added, removed or replaced, keyed by
/// the map it is in, so its key and its values are always of one kind.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Change {
    /// [`Overlay::names`], by address.
    Name(u64, Swap<String>),
    /// [`Overlay::comments`], by address.
    Comment(u64, Swap<String>),
    /// [`Overlay::types`], by the type's name.
    Type(String, Swap<UserType>),
    /// [`Overlay::applied`], by address.
    Applied(u64, Swap<TypeExpr>),
    /// [`Overlay::prototypes`], by function entry.
    Proto(u64, Swap<Proto>),
    /// [`Overlay::vars`], by function entry and the variable.
    Var(u64, VarKey, Swap<Var>),
    /// [`Overlay::fields`], by class and byte offset.
    Field(String, u64, Swap<Field>),
}

impl Change {
    /// Spells the entry the change is of, for a message.
    fn entry(&self) -> String {
        match self {
            Self::Name(at, _) => format!("the name at {at:#x}"),
            Self::Comment(at, _) => format!("the comment at {at:#x}"),
            Self::Type(name, _) => format!("type {}", crate::text::one_line(name)),
            Self::Applied(at, _) => format!("the type applied at {at:#x}"),
            Self::Proto(at, _) => format!("the prototype of {at:#x}"),
            Self::Var(at, ..) => format!("a variable of {at:#x}"),
            Self::Field(class, off, _) => {
                format!("field {}+{off:#x}", crate::text::one_line(class))
            }
        }
    }

    /// Tells whether the change leaves its entry as it found it: an edit to
    /// the value the entry holds already.
    #[must_use]
    pub fn changes_nothing(&self) -> bool {
        match self {
            Self::Name(_, s) | Self::Comment(_, s) => s.before() == s.after(),
            Self::Type(_, s) => s.before() == s.after(),
            Self::Applied(_, s) => s.before() == s.after(),
            Self::Proto(_, s) => s.before() == s.after(),
            Self::Var(_, _, s) => s.before() == s.after(),
            Self::Field(_, _, s) => s.before() == s.after(),
        }
    }

    /// Returns about how many bytes the change holds: its key and both its
    /// sides, each as many as its spelling, a type as many as the
    /// fingerprint folds of it.
    #[must_use]
    pub fn bytes(&self) -> usize {
        /// Sums the bytes of both sides of a swap, each measured by `size`.
        fn sides<V>(s: &Swap<V>, size: impl Fn(&V) -> usize) -> usize {
            [s.before(), s.after()]
                .into_iter()
                .flatten()
                .map(size)
                .sum()
        }
        let word = size_of::<u64>();
        match self {
            Self::Name(_, s) | Self::Comment(_, s) => word + sides(s, String::len),
            Self::Type(name, s) => {
                let folded = |t: &UserType| {
                    let mut n = 0usize;
                    t.fold(&mut |b: &[u8]| n = n.saturating_add(b.len()));
                    n
                };
                name.len() + sides(s, folded)
            }
            Self::Applied(_, s) => word + sides(s, |t| t.spell().len()),
            Self::Proto(_, s) => word + sides(s, |p| p.spell().len()),
            Self::Var(_, _, s) => 2 * word + sides(s, |v| v.spell().len()),
            Self::Field(class, _, s) => class.len() + word + sides(s, |f| f.spell().len()),
        }
    }

    /// Returns the change that takes this one back: the same entry, from
    /// what this one leaves to what it found.
    #[must_use]
    pub fn inverse(&self) -> Self {
        match self.clone() {
            Self::Name(at, s) => Self::Name(at, s.flip()),
            Self::Comment(at, s) => Self::Comment(at, s.flip()),
            Self::Type(name, s) => Self::Type(name, s.flip()),
            Self::Applied(at, s) => Self::Applied(at, s.flip()),
            Self::Proto(at, s) => Self::Proto(at, s.flip()),
            Self::Var(at, key, s) => Self::Var(at, key, s.flip()),
            Self::Field(class, off, s) => Self::Field(class, off, s.flip()),
        }
    }
}

/// Writes `new` at `key` of `map`, or removes the entry when `new` is
/// `None`.
///
/// # Arguments
///
/// * `map` - The overlay map.
/// * `key` - The entry.
/// * `new` - What it holds after.
///
/// # Returns
///
/// What the entry held and holds.
fn swap<K: Ord, V: Clone, T: Tag>(map: &mut Tracked<K, V, T>, key: K, new: Option<V>) -> Swap<V> {
    let old = match &new {
        Some(v) => map.insert(key, v.clone()),
        None => map.remove(&key),
    };
    Swap { old, new }
}

/// Writes `new` at `inner` of `outer` in a map of maps, or removes it,
/// dropping an outer entry left empty: a function stating no variable and
/// a class stating no field leave the overlay.
///
/// # Arguments
///
/// * `map` - The overlay map of maps.
/// * `(outer, inner)` - The entry.
/// * `new` - What it holds after.
///
/// # Returns
///
/// What the entry held and holds.
fn swap_in<K: Ord, J: Ord, V: Clone, T: Tag>(
    map: &mut Tracked<K, BTreeMap<J, V>, T>,
    (outer, inner): (K, J),
    new: Option<V>,
) -> Swap<V> {
    let old = match (&new, map.entry(outer)) {
        (Some(v), held) => held.or_default().insert(inner, v.clone()),
        (None, btree_map::Entry::Occupied(mut held)) => {
            let old = held.get_mut().remove(&inner);
            if held.get().is_empty() {
                held.remove();
            }
            old
        }
        (None, btree_map::Entry::Vacant(_)) => None,
    };
    Swap { old, new }
}

/// Adds a change for each key whose entries differ between two maps, in
/// key order.
///
/// # Arguments
///
/// * `out` - The changes, extended.
/// * `(a, b)` - The map before and after.
/// * `change` - Makes the change of a key and its swap.
fn diff<K: Ord + Clone, V: PartialEq + Clone>(
    out: &mut Vec<Change>,
    (a, b): (&BTreeMap<K, V>, &BTreeMap<K, V>),
    change: impl Fn(K, Swap<V>) -> Change,
) {
    let keys: BTreeSet<&K> = a.keys().chain(b.keys()).collect();
    out.extend(keys.into_iter().filter_map(|k| {
        let (old, new) = (a.get(k), b.get(k));
        (old != new).then(|| {
            let swap = Swap {
                old: old.cloned(),
                new: new.cloned(),
            };
            change(k.clone(), swap)
        })
    }));
}

/// Diffs nested maps in key order without copying unchanged entries.
///
/// # Arguments
///
/// * `out` - Changes to extend.
/// * `before` - Previous entries.
/// * `after` - New entries.
/// * `change` - Builds a change with both keys.
fn diff_nested<K: Ord + Clone, J: Ord + Clone, V: PartialEq + Clone>(
    out: &mut Vec<Change>,
    before: &BTreeMap<K, BTreeMap<J, V>>,
    after: &BTreeMap<K, BTreeMap<J, V>>,
    change: impl Fn(K, J, Swap<V>) -> Change,
) {
    let empty = BTreeMap::new();
    for k in before.keys().chain(after.keys()).collect::<BTreeSet<_>>() {
        let pair = (
            before.get(k).unwrap_or(&empty),
            after.get(k).unwrap_or(&empty),
        );
        diff(out, pair, |j, swap| change(k.clone(), j, swap));
    }
}

impl Overlay {
    /// Returns the fingerprint of the facts an edit writes: the
    /// [`Overlay::fingerprint`] of the overlay without its name tables,
    /// where they come from, the passes left out and the choice points
    /// moved, so a plan made over a copy that reads the binary's tables
    /// commits to the overlay it was copied from.
    #[must_use]
    pub fn edits_key(&self) -> u64 {
        self.tables_left_key()
    }

    /// Tells whether the overlay holds at a change's entry what the change
    /// found there, its old side, reading it unnoted ([`Tracked::raw`]).
    ///
    /// # Arguments
    ///
    /// * `change` - The change.
    fn holds(&self, change: &Change) -> bool {
        match change {
            Change::Name(at, s) => self.names.raw().get(at) == s.before(),
            Change::Comment(at, s) => self.comments.raw().get(at) == s.before(),
            Change::Type(name, s) => self.types.raw().get(name) == s.before(),
            Change::Applied(at, s) => self.applied.raw().get(at) == s.before(),
            Change::Proto(at, s) => self.prototypes.raw().get(at) == s.before(),
            Change::Var(at, key, s) => {
                self.vars.raw().get(at).and_then(|v| v.get(key)) == s.before()
            }
            Change::Field(class, off, s) => {
                self.fields.raw().get(class).and_then(|f| f.get(off)) == s.before()
            }
        }
    }

    /// Writes a change's new side at its entry, whatever the entry holds.
    ///
    /// # Arguments
    ///
    /// * `change` - The change; its old side is not read.
    ///
    /// # Returns
    ///
    /// The change as written: the entry, what it held and what it holds.
    pub(crate) fn assign(&mut self, change: Change) -> Change {
        match change {
            Change::Name(at, s) => Change::Name(at, swap(&mut self.names, at, s.new)),
            Change::Comment(at, s) => Change::Comment(at, swap(&mut self.comments, at, s.new)),
            Change::Type(name, s) => {
                let s = swap(&mut self.types, name.clone(), s.new);
                Change::Type(name, s)
            }
            Change::Applied(at, s) => Change::Applied(at, swap(&mut self.applied, at, s.new)),
            Change::Proto(at, s) => Change::Proto(at, swap(&mut self.prototypes, at, s.new)),
            Change::Var(at, key, s) => {
                Change::Var(at, key, swap_in(&mut self.vars, (at, key), s.new))
            }
            Change::Field(class, off, s) => {
                let s = swap_in(&mut self.fields, (class.clone(), off), s.new);
                Change::Field(class, off, s)
            }
        }
    }

    /// Writes the fields stated of `class` as `fields`, one change per
    /// offset that differs; no field leaves the class out of the overlay.
    ///
    /// # Arguments
    ///
    /// * `class` - The class.
    /// * `fields` - Its fields after, by byte offset.
    ///
    /// # Returns
    ///
    /// The changes written, in offset order.
    pub(crate) fn restate(&mut self, class: &str, fields: &BTreeMap<u64, Field>) -> Vec<Change> {
        let empty = BTreeMap::new();
        let was = self.fields.raw().get(class).unwrap_or(&empty);
        let mut out = Vec::new();
        diff(&mut out, (was, fields), |off, s| {
            Change::Field(class.to_owned(), off, s)
        });
        out.into_iter().map(|c| self.assign(c)).collect()
    }

    /// Returns what differs between this overlay and `after`, one change
    /// per entry added, removed or replaced, map by map in key order.
    ///
    /// # Arguments
    ///
    /// * `after` - The overlay the changes lead to.
    ///
    /// # Returns
    ///
    /// The changes; empty when the two state the same saved facts.
    pub(crate) fn changes(&self, after: &Self) -> Vec<Change> {
        let mut out = Vec::new();
        let names = (self.names.raw(), after.names.raw());
        diff(&mut out, names, Change::Name);
        let comments = (self.comments.raw(), after.comments.raw());
        diff(&mut out, comments, Change::Comment);
        let types = (self.types.raw(), after.types.raw());
        diff(&mut out, types, Change::Type);
        let applied = (self.applied.raw(), after.applied.raw());
        diff(&mut out, applied, Change::Applied);
        let protos = (self.prototypes.raw(), after.prototypes.raw());
        diff(&mut out, protos, Change::Proto);
        diff_nested(&mut out, self.vars.raw(), after.vars.raw(), Change::Var);
        diff_nested(
            &mut out,
            self.fields.raw(),
            after.fields.raw(),
            Change::Field,
        );
        out
    }
}

/// Whether a name another address answers to is taken from it or refused.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Force {
    /// A name another address answers to is refused: two places of one
    /// name make every later lookup of it ambiguous.
    Refuse,
    /// The name is set whoever else answers to it.
    Take,
}

/// One edit a tool asks for, its addresses and values parsed.
#[derive(Debug, Clone)]
pub enum Edit {
    /// Names the function `at` is in, or the address itself when it is in
    /// none.
    Name {
        /// An address inside the function or the data named.
        at: u64,
        /// The name.
        name: String,
    },
    /// Comments an address.
    Comment {
        /// The address.
        at: u64,
        /// The comment.
        text: String,
    },
    /// Defines the types C declarations state, laid out by the binary's
    /// ABI ([`cdecl`]).
    Declare {
        /// The declarations.
        text: String,
    },
    /// States fields of a user struct, of a class borer recovered, or of
    /// a struct it defines ([`stated::plan`]).
    Fields {
        /// The struct or the class.
        name: String,
        /// The struct's size in bytes, when one is stated.
        size: Option<u64>,
        /// The fields by byte offset, in the order stated.
        fields: Vec<(u64, Field)>,
        /// Whether the fields add to what the name states or take its
        /// place.
        mode: Mode,
    },
    /// Defines an enum.
    Enum {
        /// The enum's name.
        name: String,
        /// Its width in bytes.
        size: u64,
        /// Each value and its name, in the order stated.
        values: Vec<(u64, String)>,
    },
    /// Defines a typedef.
    Alias {
        /// The typedef's name.
        name: String,
        /// The type it stands for.
        ty: TypeExpr,
    },
    /// Applies a type at a data global, which the decompiler then types
    /// the variable it renders there by.
    Apply {
        /// The global's address.
        at: u64,
        /// The type.
        ty: TypeExpr,
    },
    /// States a function's prototype.
    Proto {
        /// The function's entry.
        entry: u64,
        /// The prototype.
        proto: Proto,
    },
    /// Names, and types when a type is stated, a variable of a function,
    /// or a field of the class the function's object is of
    /// ([`stated::plan_at`]).
    Var {
        /// The function's entry.
        entry: u64,
        /// The variable as the function's text shows it (`a1`,
        /// `local_58`), or a name stated before.
        var: String,
        /// The offset `var` reads as when it spells an unnamed field as
        /// the text prints one (`field_0x270`).
        field: Option<u64>,
        /// Its new name.
        name: Option<String>,
        /// Its type as C, when one is stated.
        ty: Option<String>,
    },
    /// Defines the struct a recovered layout shows and states the
    /// prototypes that type a pointer with it, the layout read over the
    /// overlay the edit is planned over.
    Layout {
        /// Where the layout is read from.
        from: Laid,
        /// The struct's name.
        name: String,
    },
    /// Puts a project's annotations in place of the overlay's.
    Project(Box<Overlay>),
}

/// Where a layout to define as a struct is read from.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Laid {
    /// The class of that name borer recovered ([`apply::from_class`]).
    Class(String),
    /// The accesses through a pointer, `<address>[,<register>]` as
    /// `borer://layout` reads it ([`apply::from_pointer`]).
    Pointer(String),
}

/// One thing a plan does, as facts a front end spells in its own words.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Line {
    /// An address takes a name.
    Named {
        /// The function's entry, or the data address.
        target: u64,
        /// Whether the target is a function rather than data.
        function: bool,
        /// The name it went by.
        old: String,
        /// The name it takes.
        new: String,
        /// The number the name also reads as, when it reads as one
        /// ([`parse_addr`]).
        number: Option<u64>,
    },
    /// An address takes a comment.
    Commented {
        /// The address.
        at: u64,
    },
    /// Types are defined from C declarations.
    Declared {
        /// How many.
        types: usize,
        /// The ABI they are laid out by.
        abi: &'static str,
        /// One line per type and per thing read loosely
        /// ([`cdecl::describe`]).
        lines: Vec<String>,
    },
    /// A type, a field, a prototype or a variable is stated.
    Stated {
        /// What a dry run says it would do, after `would`.
        would: String,
        /// What was done.
        done: String,
    },
    /// The types a stated prototype or local names whose width as one value
    /// borer is not sure of in the file: a value of one reads as a word, and
    /// a local keeps the type its code shows.
    Unknown(Vec<String>),
    /// A layout is defined as a struct.
    Laid {
        /// The struct's name.
        name: String,
        /// How many prototypes type a pointer with it.
        prototypes: usize,
        /// The struct with its fields, each prototype, then the notes
        /// ([`apply::Plan::describe`]).
        lines: Vec<String>,
    },
}

/// A list of edits checked and worked out over one overlay, ready to be
/// shown and committed; only [`plan`] and [`revert`] make one.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Plan {
    /// The program and the overlay the plan was made over ([`base`]);
    /// [`commit`] writes it to that overlay of that program only.
    base: u64,
    /// The entries it writes, in the order written.
    changes: Vec<Change>,
    /// What it does, one line per thing done, in the order of the edits.
    lines: Vec<Line>,
}

impl Plan {
    /// Returns the entries the plan writes, in the order written: what
    /// [`revert`] takes back once the plan is committed.
    #[must_use]
    pub fn changes(&self) -> &[Change] {
        &self.changes
    }

    /// Returns what the plan does, one line per thing done, in the order
    /// of the edits.
    #[must_use]
    pub fn lines(&self) -> &[Line] {
        &self.lines
    }
}

/// Who made an edit: kept beside a committed plan in a front end's log of
/// changes, never in the overlay, so it never enters
/// [`Overlay::fingerprint`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Author {
    /// The person at the front end.
    Person,
    /// A model whose proposal the person accepted.
    Model {
        /// The provider's name, as its registry row gives it.
        provider: String,
        /// The model's id at that provider.
        model: String,
    },
}

/// Why [`plan`] refused one edit of its list.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Refused {
    /// The index of the edit refused.
    pub edit: usize,
    /// Why, in words any face reads.
    pub why: String,
    /// Whether the name asked for is another address's, which an agent's
    /// call takes with `force`; its words say so ([`TAKE_IT`]).
    pub taken: bool,
}

impl fmt::Display for Refused {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.why)?;
        if self.taken {
            f.write_str(TAKE_IT)?;
        }
        Ok(())
    }
}

impl std::error::Error for Refused {}

/// Why [`commit`] refused a plan: another edit was committed to the overlay
/// since the plan was made over it, so the plan is made again.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Stale;

impl fmt::Display for Stale {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(
            "the annotations changed since this edit was checked; nothing was applied, so check it again",
        )
    }
}

impl std::error::Error for Stale {}

/// A plan as it is worked out: the overlay its edits leave so far, and
/// what they wrote and did.
struct Draft {
    /// The overlay the plan was made over, with the edits so far written.
    overlay: Overlay,
    /// The entries written so far.
    changes: Vec<Change>,
    /// What the edits so far do.
    lines: Vec<Line>,
    /// Whether the last edit checked was refused a name another address has.
    taken: bool,
}

impl Draft {
    /// Refuses a name `target` takes when another address answers to it, or
    /// the name reads as something else that is taken ([`resolve`]), noting
    /// the refusal as one a forced edit would take.
    ///
    /// # Arguments
    ///
    /// * `(p, a)` - The program and its analysis.
    /// * `target` - The function's entry, or the data address.
    /// * `name` - The name.
    ///
    /// # Errors
    ///
    /// When the name resolves anywhere else; the message names where. When
    /// the request was stopped, so whether the name is taken is not known,
    /// which is not noted.
    fn refuse_taken(
        &mut self,
        (p, a): (&Program, &Analysis),
        target: u64,
        name: &str,
    ) -> Result<(), String> {
        let why = match resolve(p, a, &self.overlay, name) {
            Ok(found) if found == target => return Ok(()),
            Ok(found) => format!("'{name}' already names {found:#x}; pick another name"),
            Err(ResolveError::Unknown(why) | ResolveError::Ambiguous(why)) => {
                format!("'{name}' is taken ({why}); pick another name")
            }
            Err(ResolveError::Stopped(why)) => return Err(why),
        };
        self.taken = true;
        Err(why)
    }

    /// Writes a change's new side to the draft's overlay and keeps the
    /// change as written.
    ///
    /// # Arguments
    ///
    /// * `change` - The change; its old side is read as it is written.
    fn put(&mut self, change: Change) {
        let written = self.overlay.assign(change);
        self.changes.push(written);
    }

    /// Returns why each variable of a function that has another's name over
    /// the draft, and had not over the overlay before it, may not have it.
    ///
    /// # Arguments
    ///
    /// * `p` - The program.
    /// * `before` - The overlay the draft was begun over.
    /// * `(entry, record)` - The function, and what the debug information
    ///   records for it.
    /// * `from` - The first of the draft's changes to take for the cause: the
    ///   message names the variable they leave alone.
    ///
    /// # Returns
    ///
    /// The reasons, by the variable and its name.
    fn clashes(
        &self,
        p: &Program,
        before: &Overlay,
        (entry, record): (u64, Option<&Subprogram>),
        from: usize,
    ) -> BTreeMap<(VarKey, String), String> {
        let had = clashes(record, before, entry);
        let written = |key: VarKey| {
            self.changes.iter().skip(from).any(|c| match c {
                Change::Var(at, k, _) => (*at, *k) == (entry, key),
                Change::Proto(at, _) => *at == entry && matches!(key, VarKey::Param(_)),
                Change::Name(..)
                | Change::Comment(..)
                | Change::Type(..)
                | Change::Applied(..)
                | Change::Field(..) => false,
            })
        };
        clashes(record, &self.overlay, entry)
            .into_iter()
            .filter(|(clash, _)| !had.contains_key(clash))
            .map(|((key, name), other)| {
                let holder = if written(key) { other } else { key };
                let (stack, shadow, frame) = protos::slot_words(p, entry);
                let holder = holder.spell(stack, shadow, frame);
                let why = format!("{name} already names {holder} of this function");
                ((key, name.to_owned()), why)
            })
            .collect()
    }

    /// Checks one edit over the draft and writes it there.
    ///
    /// # Arguments
    ///
    /// * `(p, a)` - The program and its analysis.
    /// * `edit` - The edit.
    /// * `force` - Whether a taken name is taken or refused.
    ///
    /// # Errors
    ///
    /// When the edit is refused; the message says why. A name, comment or
    /// applied type at an address no section declares is refused here, for
    /// every caller alike ([`settable::must_be_in_a_section`]).
    fn step(
        &mut self,
        (p, a): (&Program, &Analysis),
        edit: &Edit,
        force: Force,
    ) -> Result<(), String> {
        let word: u64 = if p.is_64 { 8 } else { 4 };
        match edit {
            Edit::Name { at, name } => {
                settable::must_be_in_a_section(p, *at, Annotation::Name)?;
                self.name((p, a), *at, name, force)
            }
            Edit::Comment { at, text } => {
                settable::must_be_in_a_section(p, *at, Annotation::Comment)?;
                self.put(Change::Comment(*at, to(Some(text.clone()))));
                self.lines.push(Line::Commented { at: *at });
                Ok(())
            }
            Edit::Declare { text } => self.declare((p, a), text),
            Edit::Fields {
                name,
                size,
                fields,
                mode,
            } => {
                let statement = Statement {
                    name,
                    size: *size,
                    fields,
                    mode: *mode,
                };
                let plan = stated::plan(p, a, &self.overlay, &statement)?;
                stated::retyped(p, a, &self.overlay, plan.defined())?;
                self.stated(plan);
                Ok(())
            }
            Edit::Enum { name, size, values } => {
                let ty = utypes::build_enum(name, *size, values).map_err(|e| e.to_string())?;
                self.define((p, a), name, ty)
            }
            Edit::Alias { name, ty } => {
                let ty = utypes::build_alias(name, ty, &self.overlay.types, word)
                    .map_err(|e| e.to_string())?;
                self.define((p, a), name, ty)
            }
            Edit::Apply { at, ty } => {
                settable::must_be_in_a_section(p, *at, Annotation::Type)?;
                self.apply_at(a, *at, ty, word)
            }
            Edit::Proto { entry, proto } => self.prototype((p, a), *entry, proto),
            Edit::Var {
                entry,
                var,
                field,
                name,
                ty,
            } => {
                let named = (name.as_deref(), ty.as_deref());
                self.var((p, a), *entry, (var, *field), named)
            }
            Edit::Layout { from, name } => self.layout((p, a), from, name),
            Edit::Project(loaded) => {
                for change in self.overlay.changes(loaded) {
                    self.put(change);
                }
                Ok(())
            }
        }
    }

    /// Defines a recovered layout as a struct and types the pointers it is
    /// read through with it, the layout read over the draft.
    ///
    /// # Arguments
    ///
    /// * `(p, a)` - The program and its analysis.
    /// * `from` - Where the layout is read from.
    /// * `name` - The struct's name.
    ///
    /// # Errors
    ///
    /// When nothing belongs to the class, the pointer is refused, or the
    /// struct is ([`apply::from_class`], [`apply::from_pointer`]).
    fn layout(
        &mut self,
        (p, a): (&Program, &Analysis),
        from: &Laid,
        name: &str,
    ) -> Result<(), String> {
        let o = &self.overlay;
        let plan = match from {
            Laid::Class(class) => {
                apply::from_class(p, a, o, &apply::class_named(p, a, o, class)?, name)?
            }
            Laid::Pointer(spec) => apply::from_pointer(p, a, o, spec, name)?,
        };
        self.lines.push(Line::Laid {
            name: name.to_owned(),
            prototypes: plan.prototypes.len(),
            lines: plan.describe(a, o),
        });
        for change in plan.changes() {
            self.put(change);
        }
        Ok(())
    }

    /// Keeps a line saying what a statement would do and did.
    ///
    /// # Arguments
    ///
    /// * `would` - What a dry run says, after `would`.
    /// * `done` - What was done.
    fn said(&mut self, would: String, done: String) {
        self.lines.push(Line::Stated { would, done });
    }

    /// Writes a statement of fields planned over the draft, and says what
    /// it does.
    ///
    /// # Arguments
    ///
    /// * `plan` - The statement's plan ([`stated::plan`]).
    fn stated(&mut self, plan: stated::Plan) {
        self.said(plan.would(), plan.done());
        let written = plan.write(&mut self.overlay);
        self.changes.extend(written);
    }

    /// Defines the types C declarations state.
    ///
    /// # Arguments
    ///
    /// * `(p, a)` - The program and its analysis.
    /// * `text` - The declarations.
    ///
    /// # Errors
    ///
    /// When the text is refused (a construct the subset does not read, an
    /// offset assertion that fails), or the types with the overlay's would
    /// not validate or would leave a stated field standing no longer
    /// ([`stated::standing`]).
    fn declare(&mut self, (p, a): (&Program, &Analysis), text: &str) -> Result<(), String> {
        let abi = cdecl::Abi::of(p);
        let o = &self.overlay;
        let declared = cdecl::parse(text, &o.types, abi).map_err(|e| e.to_string())?;
        let mut types = BTreeMap::clone(&o.types);
        for (name, ty, _) in &declared.types {
            types.insert(name.clone(), ty.clone());
        }
        utypes::validate(&types, &o.applied).map_err(|e| e.to_string())?;
        if declared
            .types
            .iter()
            .any(|(name, ..)| o.types.contains_key(name))
        {
            stated::standing(p, a, o, &types)?;
        }
        self.lines.push(Line::Declared {
            types: declared.types.len(),
            abi: abi.name(),
            lines: cdecl::describe(&declared),
        });
        for (name, ty, _) in declared.types {
            self.put(Change::Type(name, to(Some(ty))));
        }
        Ok(())
    }

    /// Defines one type, checked as [`stated::retyped`] checks it.
    ///
    /// # Arguments
    ///
    /// * `(p, a)` - The program and its analysis.
    /// * `name` - The type's name.
    /// * `ty` - The type.
    ///
    /// # Errors
    ///
    /// When a field stated with the type it replaces would no longer
    /// stand, or the types it leaves do not validate.
    fn define(
        &mut self,
        (p, a): (&Program, &Analysis),
        name: &str,
        ty: UserType,
    ) -> Result<(), String> {
        stated::retyped(p, a, &self.overlay, Some((name, &ty)))?;
        let described = ty.describe(name);
        self.said(
            format!("define {described}"),
            format!("defined {described}"),
        );
        self.put(Change::Type(name.to_owned(), to(Some(ty))));
        Ok(())
    }

    /// Applies a type at a data global.
    ///
    /// # Arguments
    ///
    /// * `a` - The analysis, for the classes a type may name.
    /// * `at` - The global's address.
    /// * `ty` - The type.
    /// * `word` - The machine word in bytes.
    ///
    /// # Errors
    ///
    /// When the type sizes to nothing ([`stated::undefined`]), or the
    /// overlay would apply more types than a project file holds.
    fn apply_at(&mut self, a: &Analysis, at: u64, ty: &TypeExpr, word: u64) -> Result<(), String> {
        let o = &self.overlay;
        let width = utypes::width_of(&o.types, ty, word).ok_or_else(|| {
            stated::undefined(Some(a), o, ty, "set_type(name=..., fields=[...]) first")
        })?;
        let count = o
            .applied
            .len()
            .saturating_add(usize::from(!o.applied.contains_key(&at)));
        project::room("applied types", count, utypes::APPLIED_MAX)?;
        let renders = if utypes::named_enum(&o.types, ty).is_some() {
            "names its values"
        } else {
            "names its fields"
        };
        let spelled = ty.spell();
        self.said(
            format!("apply {spelled} at {at:#x} ({width} byte(s)); decompile then {renders}"),
            format!("applied {spelled} at {at:#x} ({width} byte(s)); decompile {renders}"),
        );
        self.put(Change::Applied(at, to(Some(ty.clone()))));
        Ok(())
    }

    /// States a function's prototype, noting the types it names that pass
    /// as a word. One read off the function's text is stated so that the text
    /// prints it again, and the line says what became of a `result` it lists
    /// ([`apply::state_own`]).
    ///
    /// # Arguments
    ///
    /// * `(p, a)` - The program and its analysis.
    /// * `entry` - The function's entry.
    /// * `proto` - The prototype.
    ///
    /// # Errors
    ///
    /// When the overlay states as many prototypes as it holds.
    fn prototype(
        &mut self,
        (p, a): (&Program, &Analysis),
        entry: u64,
        proto: &Proto,
    ) -> Result<(), String> {
        let o = &self.overlay;
        if o.prototypes.len() >= protos::PROTOTYPES_MAX && !o.prototypes.contains_key(&entry) {
            return Err(format!(
                "the overlay states {} prototypes, the most it holds",
                o.prototypes.len()
            ));
        }
        let mut proto = proto.clone();
        let result = apply::state_own(p, a, o, entry, &mut proto);
        let fname = name_of(a, o, entry);
        let spelled = proto.spell();
        self.said(
            format!(
                "state {fname} ({entry:#x}) as {spelled}; decompile then renders its signature, its body and every call to it by it{result}"
            ),
            format!("stated {fname} ({entry:#x}) as {spelled}{result}"),
        );
        self.note_unknown(
            p,
            proto.ret.iter().chain(proto.params.iter().map(|q| &q.ty)),
        );
        self.put(Change::Proto(entry, to(Some(proto))));
        Ok(())
    }

    /// Keeps a line naming the types of `types` whose width borer is not sure
    /// of in the file ([`Line::Unknown`]), when there is one.
    ///
    /// # Arguments
    ///
    /// * `p` - The program.
    /// * `types` - The types a statement names.
    fn note_unknown<'t>(&mut self, p: &Program, types: impl Iterator<Item = &'t protos::CType>) {
        let bits = if p.is_64 { 64 } else { 32 };
        let unknown: Vec<String> = types
            .filter(|t| t.pass(&self.overlay.types, bits, p.format).is_none())
            .map(protos::CType::spell)
            .collect();
        if !unknown.is_empty() {
            self.lines.push(Line::Unknown(unknown));
        }
    }

    /// Names, and types when a type is stated, a variable of a function,
    /// or the field of its class a `var` spelling an unnamed field names.
    ///
    /// # Arguments
    ///
    /// * `(p, a)` - The program and its analysis.
    /// * `entry` - The function's entry.
    /// * `(var, field)` - The variable, and the offset it reads as when it
    ///   spells an unnamed field.
    /// * `(name, ty)` - Its new name, and its type if one is stated.
    ///
    /// # Errors
    ///
    /// When the variable, the field or the name is refused, or the
    /// function's text names no such variable.
    fn var(
        &mut self,
        (p, a): (&Program, &Analysis),
        entry: u64,
        (var, field): (&str, Option<u64>),
        (name, ty): (Option<&str>, Option<&str>),
    ) -> Result<(), String> {
        if let Some(off) = field.filter(|_| {
            VarNames::of(p, a, &self.overlay, entry)
                .resolve(var)
                .is_err()
        }) {
            let name =
                name.ok_or("naming a field needs `name`, its new name (`type` is optional)")?;
            let ty = ty
                .map(utypes::parse_type)
                .transpose()
                .map_err(|e| e.to_string())?;
            let field = Field {
                name: name.to_owned(),
                ty,
            };
            let plan = stated::plan_at(p, a, &self.overlay, entry, off, field)?;
            self.stated(plan);
            return Ok(());
        }
        let (key, named) = plan_var((p, a), &self.overlay, entry, var, (name, ty))?;
        let (stack, shadow, frame) = protos::slot_words(p, entry);
        let spelled = key.spell(stack, shadow, frame);
        let printed = |o: &Overlay, name: &str| {
            let beside = Beside::of(p, a, o, entry, p.debug_function(entry));
            let lists = || lists_result(p, a, o, entry);
            variable_name(p.arch, name, &spelled, &beside, lists).into_owned()
        };
        let o = &self.overlay;
        let fname = name_of(a, o, entry);
        let held = o.vars.get(&entry);
        if !held.is_some_and(|v| v.contains_key(&key))
            && let Some(text) = decompile_named(p, a, o, entry)
            && !names_word(&text, var)
            && !names_word(&text, &spelled)
            && !VarNames::of(p, a, o, entry)
                .given(key)
                .is_some_and(|n| names_word(&text, &printed(o, n)))
        {
            return Err(format!(
                "{fname} has no variable {spelled}: its text never names it, so a type there would invent a parameter the code does not take; decompile it for the variables it has"
            ));
        }
        let what = format!("{spelled} of {fname} ({entry:#x}) {}", named.spell());
        let name = named.name.clone();
        let types = &self.overlay.types;
        let sized = named.ty.as_ref().is_some_and(|ty| ty.is_defined(types));
        let noted = matches!(key, VarKey::Slot(_)) && !sized;
        let unsized_slot = named.ty.clone().filter(|_| noted);
        self.put(Change::Var(entry, key, to(Some(named))));
        let shown = Some(printed(&self.overlay, &name)).filter(|shown| *shown != name);
        let shown = shown.map_or_else(|| "so".to_owned(), |shown| format!("as {shown}"));
        self.said(
            format!("name {what}; decompile then renders it {shown}"),
            format!("named {what}"),
        );
        self.note_unknown(p, unsized_slot.iter());
        Ok(())
    }

    /// Names the function `at` is in, or `at` itself when it is in none.
    ///
    /// # Arguments
    ///
    /// * `(p, a)` - The program and its analysis.
    /// * `at` - An address inside the function or the data named.
    /// * `name` - The name.
    /// * `force` - Whether a name another address answers to is taken.
    ///
    /// # Errors
    ///
    /// Under [`Force::Refuse`], when another address answers to the name,
    /// or the name reads as something else that is taken ([`resolve`]).
    fn name(
        &mut self,
        (p, a): (&Program, &Analysis),
        at: u64,
        name: &str,
        force: Force,
    ) -> Result<(), String> {
        let target = a.function_at(at).map_or(at, |f| f.entry);
        let old = name_of(a, &self.overlay, target);
        self.put(Change::Name(target, to(Some(name.to_owned()))));
        if force == Force::Refuse {
            self.refuse_taken((p, a), target, name)?;
        }
        self.lines.push(Line::Named {
            target,
            function: a.function(target).is_some(),
            old,
            new: name.to_owned(),
            number: parse_addr(name),
        });
        Ok(())
    }

    /// Writes a change taken back over the draft, refusing what [`plan`]
    /// refuses of the entry it leaves: a name another address answers to.
    /// It says what it does as a plan does: a name's line, a comment's, else
    /// what it takes back.
    ///
    /// # Arguments
    ///
    /// * `(p, a)` - The program and its analysis.
    /// * `change` - The inverse of a committed change.
    ///
    /// # Errors
    ///
    /// When the entry no longer holds what the change found there, or what
    /// it leaves is refused.
    fn undo(&mut self, (p, a): (&Program, &Analysis), change: Change) -> Result<(), String> {
        if !self.overlay.holds(&change) {
            return Err(changed(&change));
        }
        let named = if let Change::Name(target, s) = &change {
            s.after().map(|n| (*target, n.clone()))
        } else {
            None
        };
        let renamed = if let Change::Name(target, _) = &change {
            Some((*target, name_of(a, &self.overlay, *target)))
        } else {
            None
        };
        let what = change.entry();
        let line = match &change {
            Change::Name(..) => None,
            Change::Comment(at, s) if s.after().is_some() => Some(Line::Commented { at: *at }),
            Change::Comment(..)
            | Change::Type(..)
            | Change::Applied(..)
            | Change::Proto(..)
            | Change::Var(..)
            | Change::Field(..) => Some(Line::Stated {
                would: format!("take back {what}"),
                done: format!("took back {what}"),
            }),
        };
        self.put(change);
        if let Some((target, name)) = &named {
            self.refuse_taken((p, a), *target, name)?;
        }
        if let Some((target, old)) = renamed {
            self.lines.push(Line::Named {
                target,
                function: a.function(target).is_some(),
                old,
                new: name_of(a, &self.overlay, target),
                number: named.as_ref().and_then(|(_, n)| parse_addr(n)),
            });
        }
        self.lines.extend(line);
        Ok(())
    }
}

/// Says that a change's entry no longer holds what the change found there.
///
/// # Arguments
///
/// * `change` - The change.
fn changed(change: &Change) -> String {
    format!(
        "{} changed since this edit was planned; nothing was applied",
        change.entry()
    )
}

/// How an agent reads a refusal of a taken name ([`Refused::taken`]): the
/// way its call takes the name anyway, which a face with no `force` leaves
/// off.
pub const TAKE_IT: &str = ", or force=true to take it";

/// Returns the variables of a function that have the name of another, each
/// with that name and one that has it too.
///
/// A name the debug information itself gives a variable is no clash of that
/// variable: the file may call two alike. A local it names makes way for a
/// statement ([`stated_names`]), so it is not looked at.
///
/// # Arguments
///
/// * `record` - What the debug information records for the function.
/// * `o` - The overlay.
/// * `entry` - The function.
fn clashes<'a>(
    record: Option<&'a Subprogram>,
    o: &'a Overlay,
    entry: u64,
) -> BTreeMap<(VarKey, &'a str), VarKey> {
    let (proto, vars) = (o.prototypes.get(&entry), o.vars.get(&entry));
    let mut named: BTreeMap<&str, BTreeSet<VarKey>> = BTreeMap::new();
    for (key, name) in stated_names(proto, vars) {
        named.entry(name).or_default().insert(key);
    }
    let unstated = record.filter(|_| proto.is_none());
    for (i, q) in (0..=u8::MAX).zip(unstated.into_iter().flat_map(|d| &d.parameters)) {
        let key = VarKey::Param(i);
        if !q.name.is_empty() && !vars.is_some_and(|vs| vs.contains_key(&key)) {
            named.entry(&q.name).or_default().insert(key);
        }
    }
    let mut out = BTreeMap::new();
    for (name, keys) in &named {
        for key in keys {
            let other = keys.iter().find(|k| *k != key);
            if let Some(other) = other.filter(|_| recorded_name(record, *key) != Some(*name)) {
                out.insert((*key, *name), *other);
            }
        }
    }
    out
}

/// Returns the name the debug information gives a variable of a function.
///
/// # Arguments
///
/// * `record` - What the debug information records for the function.
/// * `key` - The variable.
///
/// # Returns
///
/// The name, or `None` where the debug information names it nothing.
fn recorded_name(record: Option<&Subprogram>, key: VarKey) -> Option<&str> {
    let d = record?;
    match key {
        VarKey::Slot(off) => d.locals.get(&off).map(String::as_str),
        VarKey::Param(i) => d
            .parameters
            .get(usize::from(i))
            .map(|q| q.name.as_str())
            .filter(|n| !n.is_empty()),
    }
}

/// Tells whether `text` holds `word` as a whole identifier, not inside a
/// longer one (`a1` is not in `a12` or `data1`).
///
/// # Arguments
///
/// * `text` - The text searched.
/// * `word` - The identifier.
fn names_word(text: &str, word: &str) -> bool {
    let ident = |c: char| c.is_alphanumeric() || c == '_';
    !word.is_empty()
        && text.match_indices(word).any(|(i, _)| {
            !text[..i].chars().next_back().is_some_and(ident)
                && !text[i + word.len()..].chars().next().is_some_and(ident)
        })
}

/// The names of one function's variables, read once however many names are
/// asked of them.
#[derive(Debug, Default)]
pub(crate) struct VarNames<'a> {
    /// The function's debug information, if it has any.
    record: Option<&'a crate::dwarf::Subprogram>,
    /// The variables statements name.
    vars: Option<&'a BTreeMap<VarKey, Var>>,
    /// The parameters of the stated prototype, none without one.
    prototyped: &'a [protos::Param],
    /// The names statements and the stated prototype give ([`stated_names`]):
    /// a local the debug information names so makes way.
    taken: BTreeSet<&'a str>,
    /// How the function's text spells slots ([`protos::slot_words`]).
    words: (i64, i64, i64),
    /// The variable each stated name, as the text prints it, is for: the
    /// first a statement names so, else the first parameter the prototype
    /// does. With it the name as it was given.
    stated: BTreeMap<Cow<'a, str>, (VarKey, &'a str)>,
    /// The variable each debug name, as the text prints it, is for.
    ///
    /// It is the lowest slot named so, else the first parameter where no
    /// prototype is stated, and only where no statement names that variable
    /// otherwise. With it the name as it was given.
    debug: BTreeMap<Cow<'a, str>, (VarKey, &'a str)>,
    /// The variable each of those names is for as it was given.
    ///
    /// `result` is left out, and so is a name that makes way for a global
    /// ([`Beside::moves`]): where the text prints another, it calls the
    /// address of the function's result or the global so.
    given: BTreeMap<&'a str, VarKey>,
}

impl<'a> VarNames<'a> {
    /// Reads the names stated and recorded for a function's variables.
    ///
    /// # Arguments
    ///
    /// * `p` - The loaded program.
    /// * `a` - Its analysis.
    /// * `o` - The overlay.
    /// * `entry` - The function.
    pub(crate) fn of(p: &'a Program, a: &Analysis, o: &'a Overlay, entry: u64) -> Self {
        let record = p.debug_function(entry);
        let vars = o.vars.get(&entry);
        let prototype = o.prototypes.get(&entry);
        let words = protos::slot_words(p, entry);
        let (word, shadow, frame) = words;
        let beside = Beside::of(p, a, o, entry, record);
        let mut given = BTreeMap::new();
        let mut index =
            |names: &mut BTreeMap<Cow<'a, str>, (VarKey, &'a str)>, name: &'a str, key: VarKey| {
                let own = key.spell(word, shadow, frame);
                let lists = || lists_result(p, a, o, entry);
                let printed = variable_name(p.arch, name, &own, &beside, lists);
                names.entry(printed).or_insert((key, name));
                if name != "result" && !beside.moves(name) {
                    given.entry(name).or_insert(key);
                }
            };
        let mut stated = BTreeMap::new();
        for (key, var) in vars.into_iter().flatten() {
            index(&mut stated, &var.name, *key);
        }
        for (i, q) in (0..=u8::MAX).zip(prototype.into_iter().flat_map(|q| &q.params)) {
            index(&mut stated, &q.name, VarKey::Param(i));
        }
        let taken: BTreeSet<&str> = stated_names(prototype, vars)
            .into_iter()
            .map(|(_, name)| name)
            .collect();
        let mut debug = BTreeMap::new();
        let unnamed = |key| vars.is_none_or(|vs| !vs.contains_key(&key));
        for (off, name) in record.into_iter().flat_map(|d| &d.locals) {
            let key = VarKey::Slot(*off);
            if unnamed(key) && !taken.contains(name.as_str()) {
                index(&mut debug, name, key);
            }
        }
        let unstated = record.filter(|_| prototype.is_none());
        for (i, q) in (0..=u8::MAX).zip(unstated.into_iter().flat_map(|d| &d.parameters)) {
            let key = VarKey::Param(i);
            if !q.name.is_empty() && unnamed(key) {
                index(&mut debug, &q.name, key);
            }
        }
        Self {
            record,
            vars,
            prototyped: prototype.map_or(&[], |q| &q.params),
            taken,
            words,
            stated,
            debug,
            given,
        }
    }

    /// Returns the variable the function's text calls by a name a statement,
    /// the stated prototype or the debug information gives it.
    ///
    /// # Arguments
    ///
    /// * `var` - The name, as the text prints it.
    pub(crate) fn named(&self, var: &str) -> Option<VarKey> {
        self.printed(var).map(|(key, _)| key)
    }

    /// Returns the variable a name of the function's text is for, as
    /// [`Self::named`] does, with that name as it was given.
    ///
    /// # Arguments
    ///
    /// * `var` - The name, as the text prints it.
    fn printed(&self, var: &str) -> Option<(VarKey, &'a str)> {
        self.stated
            .get(var)
            .or_else(|| self.debug.get(var))
            .copied()
    }

    /// Returns the variable a name is, as the function's text spells it
    /// first, then as it was given.
    ///
    /// In the text that is one a statement, the stated prototype or the debug
    /// information names ([`Self::named`]), or an `aN`, `local_N`, `home_N`
    /// or `arg_N` read by the distances the text numbers its slots by. No
    /// two print alike ([`variable_name`]): a local the file calls `x1` is
    /// `x1_`, and answers to `x1` too, which spells no variable. An `aN` or a
    /// slot's own spelling also names a variable the text calls otherwise.
    ///
    /// # Arguments
    ///
    /// * `var` - The name.
    ///
    /// # Errors
    ///
    /// When the name is none of these, why ([`VarKey::parse`]).
    pub(crate) fn resolve(&self, var: &str) -> Result<VarKey, String> {
        if let Some(key) = self.named(var) {
            return Ok(key);
        }
        let (stack, _, frame) = self.words;
        let own = VarKey::parse(var, stack, frame);
        match (own, self.given.get(var)) {
            (Ok(own), _) if self.spelled_own(own) => Ok(own),
            (_, Some(given)) => Ok(*given),
            (own, None) => own.map_err(|e| e.to_string()),
        }
    }

    /// Returns the name a statement, the stated prototype or the debug
    /// information gives a variable, as it was given.
    ///
    /// # Arguments
    ///
    /// * `key` - The variable.
    ///
    /// # Returns
    ///
    /// The name, or `None` where the text spells the variable by its place.
    pub(crate) fn given(&self, key: VarKey) -> Option<&'a str> {
        let stated = self.vars.and_then(|vs| vs.get(&key));
        let listed = match key {
            VarKey::Param(i) => self.prototyped.get(usize::from(i)),
            VarKey::Slot(_) => None,
        };
        stated
            .map(|v| v.name.as_str())
            .or_else(|| listed.map(|q| q.name.as_str()))
            .or_else(|| self.recorded(key))
            .filter(|n| !n.is_empty())
    }

    /// Returns the name to state for one the function's text prints, so that
    /// the text prints it the same again.
    ///
    /// That is the name the variable was given, where the text told it apart
    /// from its own with a `_` ([`variable_name`]). Where no statement takes
    /// that name, a control word or the lifter's own `a2`, it is the printed
    /// one.
    ///
    /// # Arguments
    ///
    /// * `printed` - The name, or a word that names no variable, which stays.
    fn restated<'n>(&self, printed: &'n str) -> &'n str
    where
        'a: 'n,
    {
        self.printed(printed)
            .map(|(_, given)| given)
            .filter(|given| local_name_ok(given))
            .unwrap_or(printed)
    }

    /// Names a prototype's parameters by the names to state for those the
    /// function's text prints ([`Self::restated`]), so that a prototype read
    /// off the text prints as it did.
    ///
    /// A name the text prints for a local or for a parameter at another place
    /// alone stays, and so does one whose given name no statement takes or
    /// another parameter is stated by. Of those a first `a2` prints with a `_`
    /// more. A name the parameter that prints it is not stated by is free:
    /// `count_` and `count__` beside a global `count` are `count` and `count_`
    /// again.
    ///
    /// # Arguments
    ///
    /// * `params` - The parameters.
    pub(crate) fn restate(&self, params: &mut [protos::Param]) {
        let given = |(i, q): (u8, &protos::Param)| {
            let key = VarKey::Param(i);
            let own = self
                .printed(&q.name)
                .is_some_and(|(named, given)| named == key || self.given(key) == Some(given));
            let name = if own {
                self.restated(&q.name)
            } else {
                q.name.as_str()
            };
            name.to_owned()
        };
        let mut names: Vec<String> = (0..=u8::MAX).zip(params.iter()).map(given).collect();
        loop {
            let mut uses: BTreeMap<&str, usize> = BTreeMap::new();
            for name in &names {
                *uses.entry(name).or_default() += 1;
            }
            let taken: Vec<usize> = (names.iter().zip(params.iter()).enumerate())
                .filter(|(_, (name, q))| **name != q.name && uses.get(name.as_str()) > Some(&1))
                .map(|(i, _)| i)
                .collect();
            if taken.is_empty() {
                break;
            }
            for i in taken {
                if let (Some(name), Some(q)) = (names.get_mut(i), params.get(i)) {
                    name.clone_from(&q.name);
                }
            }
        }
        for (q, name) in params.iter_mut().zip(names) {
            q.name = name;
        }
    }

    /// Returns the name one of the function's variables has by the debug
    /// information.
    ///
    /// # Arguments
    ///
    /// * `key` - The variable.
    ///
    /// # Returns
    ///
    /// The name, or `None` where the debug information names it nothing, or a
    /// local by a name stated for a variable.
    fn recorded(&self, key: VarKey) -> Option<&'a str> {
        recorded_name(self.record, key).filter(|name| match key {
            VarKey::Param(_) => true,
            VarKey::Slot(_) => !self.taken.contains(name),
        })
    }

    /// Tells whether the function's text spells one of its variables by its
    /// own `aN` or `local_N`: no statement, prototype or debug name names it
    /// otherwise.
    ///
    /// # Arguments
    ///
    /// * `key` - The variable.
    fn spelled_own(&self, key: VarKey) -> bool {
        let stated = self.vars.is_some_and(|vs| vs.contains_key(&key));
        let prototyped = match key {
            VarKey::Param(i) => usize::from(i) < self.prototyped.len(),
            VarKey::Slot(_) => false,
        };
        !stated && !prototyped && self.recorded(key).is_none()
    }

    /// Returns who stated the name the function's text spells one of its
    /// variables by, by the way [`Self::resolve`] reads it.
    ///
    /// A statement's name or a stated prototype's is the user's, a debug
    /// name the file's, and an `aN`, `local_N`, `home_N` or `arg_N` a
    /// placeholder when nothing else names that variable
    /// ([`Self::spelled_own`]).
    ///
    /// # Arguments
    ///
    /// * `var` - The name.
    /// * `key` - The variable [`Self::resolve`] reads it as.
    ///
    /// # Returns
    ///
    /// Who stated it, `None` when the name spells a slot something else
    /// names.
    pub(crate) fn said(&self, var: &str, key: VarKey) -> Option<Said> {
        if self.stated.get(var).is_some_and(|(k, _)| *k == key) {
            Some(Said::User)
        } else if self.debug.get(var).is_some_and(|(k, _)| *k == key) {
            Some(Said::Stated)
        } else {
            self.spelled_own(key).then_some(Said::Placeholder)
        }
    }
}

/// Reads what a statement of a function's variable states: which variable
/// `var` names, and the name and type it takes.
///
/// `var` is the name the text shows (`a1`, `local_58`, `arg_8`, or a name
/// the debug information gives) or one stated before, the variable's or
/// the prototype's parameter's ([`VarNames::resolve`]). A slot's
/// name is read by the distances the function's text numbers its slots by
/// ([`protos::slot_words`]), so `arg_8` names the slot an arm64, ARM32 or
/// RISC-V text calls `arg_10`.
///
/// # Arguments
///
/// * `(p, a)` - The loaded program and its analysis, for the function's
///   convention.
/// * `o` - The overlay.
/// * `entry` - The function.
/// * `var` - The variable.
/// * `(name, ty)` - Its new name, or the one the text prints it by to keep
///   it ([`VarNames::restated`]), and its type if one is stated.
///
/// # Errors
///
/// When `var` names no parameter or slot, `name` is missing or refused,
/// the type does not parse, or the overlay holds as many variables as it can.
fn plan_var(
    (p, a): (&Program, &Analysis),
    o: &Overlay,
    entry: u64,
    var: &str,
    (name, ty): (Option<&str>, Option<&str>),
) -> Result<(VarKey, Var), String> {
    let stated = o.vars.get(&entry);
    let names = VarNames::of(p, a, o, entry);
    let key = names.resolve(var)?;
    let name = name.ok_or("naming a variable needs `name`, its new name (`type` is optional)")?;
    let kept = names.named(name) == Some(key);
    let name = if kept { names.restated(name) } else { name };
    let decl = ty.map_or_else(|| name.to_owned(), |t| format!("{t} {name}"));
    let var = Var::parse(&decl).map_err(|e| e.to_string())?;
    let held: usize = o.vars.values().map(BTreeMap::len).sum();
    if held >= protos::VARS_MAX && !stated.is_some_and(|vs| vs.contains_key(&key)) {
        return Err(format!(
            "the overlay states {held} variables, the most it holds"
        ));
    }
    Ok((key, var))
}

/// Returns what a plan made over `overlay` of `program` is keyed by.
///
/// The program's bytes ([`Program::digest`]) and where they map are
/// folded with the overlay's [`Overlay::edits_key`], so a plan commits to
/// no other program's overlay that happens to state the same.
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `overlay` - The overlay.
fn base(program: &Program, overlay: &Overlay) -> u64 {
    let [b0, b1, b2, b3, b4, b5, b6, b7, ..] = program.digest();
    let file = u64::from_le_bytes([b0, b1, b2, b3, b4, b5, b6, b7]);
    let mapped = super::functions::mix(file, program.image_base);
    super::functions::mix(mapped, overlay.edits_key())
}

/// Checks `edits` in order over `overlay`, each over what the ones before
/// it leave, and works out the changes they make, writing nothing.
///
/// The overlay the edits leave must hold no more than a project file
/// holds ([`project::held`]), so a dry run refuses what its commit would.
/// Two variables of a function may share a name between two of the edits,
/// so that a list can swap two names, but not once all are made.
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `analysis` - Its analysis, for the functions an address is in and
///   the names they go by.
/// * `overlay` - The overlay the edits are made over.
/// * `edits` - The edits.
/// * `force` - Whether a name another address answers to is taken or
///   refused.
///
/// # Returns
///
/// The plan, keyed by `program` and `overlay` ([`base`]).
///
/// # Errors
///
/// A [`Refused`] naming the first edit refused and why, or, when the
/// edits together would take the overlay past a cap, the cap.
pub fn plan(
    program: &Program,
    analysis: &Analysis,
    overlay: &Overlay,
    edits: &[Edit],
    force: Force,
) -> anyhow::Result<Plan> {
    let mut draft = Draft {
        overlay: overlay.clone(),
        changes: Vec::with_capacity(edits.len()),
        lines: Vec::with_capacity(edits.len()),
        taken: false,
    };
    let mut shared: BTreeMap<(u64, (VarKey, String)), (usize, String)> = BTreeMap::new();
    for (i, edit) in edits.iter().enumerate() {
        let from = draft.changes.len();
        draft
            .step((program, analysis), edit, force)
            .map_err(|why| Refused {
                edit: i,
                why,
                taken: draft.taken,
            })?;
        if let Edit::Var { entry, .. } | Edit::Proto { entry, .. } = edit {
            let function = (*entry, program.debug_function(*entry));
            let now = draft.clashes(program, overlay, function, from);
            shared.retain(|(at, clash), _| at != entry || now.contains_key(clash));
            for (clash, why) in now {
                shared.entry((*entry, clash)).or_insert((i, why));
            }
        }
    }
    if let Some((edit, why)) = shared.into_values().min() {
        let taken = false;
        return Err(Refused { edit, why, taken }.into());
    }
    project::held(&draft.overlay).map_err(anyhow::Error::msg)?;
    Ok(Plan {
        base: base(program, overlay),
        changes: draft.changes,
        lines: draft.lines,
    })
}

/// Writes a plan's changes to the overlay it was made over.
///
/// Each goes to an entry that still holds what the change found there;
/// then what the analysis read under the overlay before is carried over
/// to the one it leaves ([`super::Derived::moved`]): a result that read
/// none of the entries written is kept.
///
/// What the plan leaves is held to a project's caps ([`project::held`])
/// and, when it writes a type or an application, to the checks a
/// project's types pass on load ([`utypes::validate`]).
///
/// # Arguments
///
/// * `program` - The loaded image the overlay annotates.
/// * `analysis` - The analysis whose memo is carried over.
/// * `overlay` - The overlay written.
/// * `plan` - The plan.
///
/// # Errors
///
/// [`Stale`] when `overlay`, or `program`, is not the one the plan was
/// made over; else
/// when an entry no longer holds what a change found there (an edit
/// committed since changed it), when the overlay would hold more than a
/// project file holds, or when its types would not validate. Either way
/// nothing was written.
pub fn commit(
    program: &Program,
    analysis: &Analysis,
    overlay: &mut Overlay,
    plan: &Plan,
) -> anyhow::Result<()> {
    if plan.base != base(program, overlay) {
        return Err(Stale.into());
    }
    let before = overlay.clone();
    for change in &plan.changes {
        if !overlay.holds(change) {
            *overlay = before;
            return Err(anyhow::Error::msg(changed(change)));
        }
        overlay.assign(change.clone());
    }
    let typed = plan
        .changes
        .iter()
        .any(|c| matches!(c, Change::Type(..) | Change::Applied(..)));
    let checked = project::held(overlay).and_then(|()| {
        if typed {
            utypes::validate(&overlay.types, &overlay.applied).map_err(|e| e.to_string())
        } else {
            Ok(())
        }
    });
    if let Err(why) = checked {
        *overlay = before;
        return Err(anyhow::Error::msg(why));
    }
    analysis.derived.moved(analysis, &before, overlay);
    Ok(())
}

/// Plans taking back a committed plan's changes ([`Plan::changes`]).
///
/// Their inverses, the last first, are checked over the overlay as it is
/// now as [`plan`] checks what it writes, so an undo leaves nothing a plan
/// refuses, and spelled as its lines ([`Plan::lines`]). A plan made stale
/// by a commit since ([`Stale`]) is made again by its caller.
///
/// # Arguments
///
/// * `program` - The loaded image the overlay annotates.
/// * `analysis` - Its analysis.
/// * `overlay` - The overlay the changes were committed to, as it is now.
/// * `changes` - The changes taken back.
///
/// # Errors
///
/// When an entry no longer holds what its change left there (an edit
/// since changed it), or taking the changes back would leave a name
/// another address answers to, a function's two variables of one name,
/// or a class's stated fields that no longer stand
/// ([`stated::validate`]). Caps and types are checked by [`commit`].
pub fn revert(
    program: &Program,
    analysis: &Analysis,
    overlay: &Overlay,
    changes: &[Change],
) -> anyhow::Result<Plan> {
    let mut draft = Draft {
        overlay: overlay.clone(),
        changes: Vec::with_capacity(changes.len()),
        lines: Vec::new(),
        taken: false,
    };
    for change in changes.iter().rev() {
        draft
            .undo((program, analysis), change.inverse())
            .map_err(anyhow::Error::msg)?;
    }
    let mut named: BTreeMap<u64, Option<&Subprogram>> = BTreeMap::new();
    for change in &draft.changes {
        if let Change::Var(entry, ..) | Change::Proto(entry, _) = change {
            named.insert(*entry, None);
        }
    }
    if !named.is_empty() {
        for record in &program.debug_functions {
            if let Some(function) = named.get_mut(&record.low_pc) {
                function.get_or_insert(record);
            }
        }
    }
    for function in named {
        let shared = draft.clashes(program, overlay, function, 0);
        if let Some(why) = shared.into_values().next() {
            return Err(anyhow::Error::msg(why));
        }
    }
    let fielded = draft
        .changes
        .iter()
        .any(|c| matches!(c, Change::Type(..) | Change::Field(..)));
    if fielded {
        stated::validate(&draft.overlay).map_err(anyhow::Error::msg)?;
    }
    Ok(Plan {
        base: base(program, overlay),
        changes: draft.changes,
        lines: draft.lines,
    })
}

/// Returns what an open question asks: a user's comment that opens with
/// `?`, blanks before it ignored, is one.
///
/// # Arguments
///
/// * `comment` - The comment as the user wrote it.
///
/// # Returns
///
/// The text after the `?`, untrimmed; `None` for a finding.
#[must_use]
pub fn open_question(comment: &str) -> Option<&str> {
    comment.trim_start().strip_prefix('?')
}

/// Class additions, removals and changed members sort by class then offset.
///
/// # Panics
///
/// If the diff repeats unchanged fields or changes key order.
#[test]
fn nested_changes_keep_their_order_and_skip_unchanged_fields() {
    let field = |name: &str| Field {
        name: name.to_owned(),
        ty: None,
    };
    let mut before = Overlay::default();
    before.restate("B", &BTreeMap::from([(8, field("b")), (4, field("c"))]));
    before.restate("C", &BTreeMap::from([(0, field("d"))]));
    let mut after = Overlay::default();
    after.restate("A", &BTreeMap::from([(4, field("a"))]));
    after.restate(
        "B",
        &BTreeMap::from([(8, field("b")), (0, field("e")), (4, field("f"))]),
    );
    let changes = before.changes(&after);
    let keys: Vec<_> = changes
        .iter()
        .filter_map(|change| {
            if let Change::Field(class, off, _) = change {
                Some((class.as_str(), *off))
            } else {
                None
            }
        })
        .collect();
    assert_eq!(keys, [("A", 4), ("B", 0), ("B", 4), ("C", 0)]);
    for change in changes {
        assert!(before.holds(&change));
        before.assign(change);
    }
    assert!(before.changes(&after).is_empty());
}

/// Checks that a variable name stands alone even beside Unicode letters.
///
/// # Panics
///
/// When a Unicode letter splits an identifier or punctuation hides it.
#[test]
fn variable_names_must_end_at_a_word_boundary() {
    assert!(!names_word("a1é + βa1", "a1"));
    assert!(names_word("β + (a1)", "a1"));
}

/// A prototype read off a text takes the given names back, but not a local's,
/// one of a parameter at another place, one another parameter has already, or
/// one no prototype states.
///
/// # Panics
///
/// When a parameter has another name.
#[test]
fn a_restated_name_is_no_other_parameters() {
    let parameter = VarKey::Param(1);
    let names = VarNames {
        debug: [
            ("result_", (parameter, "result")),
            ("a2_", (parameter, "a2")),
            ("x1_", (parameter, "x1")),
            ("x2_", (VarKey::Slot(8), "x2")),
            ("n_", (VarKey::Param(0), "n")),
            ("n__", (parameter, "n_")),
        ]
        .map(|(printed, given)| (printed.into(), given))
        .into(),
        ..VarNames::default()
    };
    for (line, want) in [
        (
            "void (int *result, int result_)",
            &["result", "result_"][..],
        ),
        ("void (int *first, int result_)", &["first", "result"]),
        ("void (int result_, int *second)", &["result_", "second"]),
        ("void (int a2_, int x1_)", &["a2_", "x1"]),
        ("void (int x2_, int x1_)", &["x2_", "x1"]),
        ("void (int n_, int n__)", &["n", "n_"]),
        ("void (int n_, int n__, int n)", &["n_", "n__", "n"]),
    ] {
        let mut proto = Proto::parse(line).expect("a prototype");
        names.restate(&mut proto.params);
        let named = proto.params.iter().map(|q| q.name.as_str());
        assert!(named.eq(want.iter().copied()), "{line}: {:?}", proto.params);
    }
}
