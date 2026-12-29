//! What a walk over debug information may read again, copy and hold, by the
//! size of the file.

use super::{
    Entry, NameMissing, STRING_MAX, Stated, Strings, TAG_SUBPROGRAM, TEXT_MAX, TypeNode, Walked,
    is_type, record_type_node, string_at, take_local,
};
use crate::analysis::utypes::{TypeExpr, UserType};
use crate::fxmap::FxHasher;
use crate::num::from_usize;
use std::borrow::Cow;
use std::collections::BTreeMap;
use std::hash::Hasher;
use std::ops::Range;
use std::sync::Arc;
/// Heap bytes the walk may hold per byte of the file, in the functions, types
/// and variables it keeps and the current unit's maps together.
///
/// A load takes at most 8. The rest is left for the names, which have a
/// budget of their own, and for the list of [`Subprogram`](super::Subprogram)s made while the
/// walk's own still stands: at one function in 32 bytes of file the two take
/// 6.3 together, when the maps are gone.
pub(super) const HEAP_PER_FILE_BYTE: usize = 6;

/// Bytes the walk may read again per byte of the file, in abbreviations,
/// names, strings and the types it spells.
///
/// An entry repeats its abbreviation, whose attributes may take no byte of the
/// entry, and the name it refers to. Compilers' files repeat less than 2: a
/// Clang unit reads 1.1 bytes of abbreviation and up to 1.2 of names for each
/// of its own, and a unit is a part of its file.
pub(super) const WORK_PER_FILE_BYTE: usize = 8;

/// Bytes the walk may read again however small the file.
const WORK_MIN: usize = 1 << 16;

/// Heap bytes one function costs the walk at its highest: 72 for the
/// [`Walked`], 162 while the list grows by a quarter, and the shared copy of
/// a name the entry holds itself.
pub(super) const SUBPROGRAM_HEAP: usize = 192;

/// Heap bytes one type costs a unit's map: 137 for a map filled in order.
pub(super) const NODE_HEAP: usize = 144;

/// Heap bytes a name costs beside its text where no other entry shares it: the
/// shared string's two counts, and what rounds its text up to a word.
const OWN_NAME_HEAP: usize = 24;

/// Heap bytes that hold any type of a unit, whatever its name.
const TYPE_ROOM: usize = NODE_HEAP + STRING_HEAP + STRING_MAX;

/// Heap bytes one array's length costs a unit's map, 34 for a map filled in
/// order.
pub(super) const COUNT_HEAP: usize = 48;

/// Heap bytes one parameter costs the walk at its highest.
///
/// That is 48 for the [`Parameter`](super::Parameter), 108 while the list grows
/// by a quarter, and 32 for the type it waits on, in a list up to half empty.
pub(super) const PARAMETER_HEAP: usize = 172;

/// Heap bytes one struct or enum costs its unit: 88 for the [`Stated`], 198
/// while the list grows by a quarter, and its place in [`Text::closed`].
pub(super) const STATED_HEAP: usize = 232;

/// Heap bytes one member or enumerator costs its unit while its type is open:
/// 48 for the most either takes, 108 while the list grows by a quarter.
pub(super) const MEMBER_HEAP: usize = 108;

/// Heap bytes one member or enumerator costs its unit when its type is closed.
pub(super) const CLOSED_MEMBER_HEAP: usize = 48;

/// Heap bytes one type costs the answer beside its fields or values.
const TYPE_HEAP: usize = 144;

/// Heap bytes one value costs its enum.
const VALUE_HEAP: usize = 32;

/// Heap bytes one typedef costs the answer: its two strings and the base type it
/// ends in, in map nodes half full.
pub(super) const TYPEDEF_HEAP: usize = 168;

/// Bytes of the walk's heap for each byte that marks the typedefs left out
/// ([`Text::refuse`]).
///
/// That is 5 bits or more for each typedef of a file of nothing else, in a tenth
/// of the file's size, held beside [`HEAP_PER_FILE_BYTE`].
const REFUSED_SHARE: usize = 64;

/// Heap bytes one variable of static storage costs its unit: 56, 126 while the
/// list grows by a quarter.
const UNIT_GLOBAL_HEAP: usize = 126;

/// Heap bytes one [`Global`](super::Global) costs the answer: 88, and as much again and a
/// quarter while the list grows ([`keep`]).
const GLOBAL_HEAP: usize = 200;

/// Entries the first node of a map has room for.
const NODE_ENTRIES: usize = 11;

/// Fewest entries a map filled in any order holds per node, with the one between
/// two nodes.
const NODE_ENTRIES_MIN: usize = 6;

/// Bytes of a pointer. This and the sizes below are those of a 64-bit host, so
/// every host keeps the same entries of a file.
const POINTER_SIZE: usize = 8;

/// Bytes of a [`TypeExpr`].
pub(super) const TYPE_EXPR_SIZE: usize = 24;

/// Bytes of a [`UserField`](crate::analysis::utypes::UserField) and its offset.
pub(super) const FIELD_SIZE: usize = 56;

/// Bytes of a local's name and its slot.
pub(super) const LOCAL_SIZE: usize = 32;

/// Bytes of a function's [`Children`](super::Children).
pub(super) const CHILDREN_SIZE: usize = 56;

/// Share of the walk's heap kept for the functions still to come, as one part
/// of so many.
const KEPT_SHARE: usize = 4;

/// Heap bytes one interned string costs beside its text: 61 for a map filled
/// in order, and the shared string's two counts.
const STRING_HEAP: usize = 80;

/// Heap bytes one abbreviation costs its table: its 40 twice over, in map
/// nodes half full, and the links between them.
pub(super) const ABBREVIATION_HEAP: usize = 88;

/// Heap bytes one abbreviation table costs beside its abbreviations: a map's
/// first node, and the table's own place among the tables.
pub(super) const TABLE_HEAP: usize = 640;

/// Heap bytes the place of an offset without a table costs among the tables: its
/// 24, in map nodes half full.
pub(super) const UNPARSED_HEAP: usize = 64;

/// Heap bytes of abbreviation tables the walk may hold beside
/// [`HEAP_PER_FILE_BYTE`], however small the file.
pub(super) const TABLES_HEAP_MIN: usize = 4096;

/// Heap bytes the walk may hold however small the file.
const HEAP_MIN: usize = 32 * (SUBPROGRAM_HEAP + PARAMETER_HEAP);

/// The text one file's walk reads and copies, within its budgets.
///
/// A string-section string is read once per offset and shared by every
/// type or function it names ([`Text::at`]); the distinct ones cost at most
/// twice the string sections' size (an offset into the middle of a string
/// reads its tail, so offsets alone could read the section over and over),
/// and what the walk copies into its answer at most [`TEXT_MAX`].
pub(super) struct Text {
    /// The strings read, by section (`true` for `.debug_line_str`) and
    /// offset.
    pub(super) interned: BTreeMap<(bool, usize), Arc<str>>,
    /// Bytes the interned strings may still take.
    pub(super) intern_left: usize,
    /// Bytes the answer may still copy.
    pub(super) copy_left: usize,
    /// Bytes the walk may still read again ([`WORK_PER_FILE_BYTE`]).
    pub(super) work_left: usize,
    /// Whether the DIE walk has stopped taking further names.
    pub(super) stopped: bool,
    /// Whether a unit was left for its depth.
    pub(super) unread: bool,
    /// Whether the rest of a list was left out ([`Text::lists`]).
    pub(super) capped: bool,
    /// Whether a unit was left where its bytes did not read
    /// ([`Text::leave_unit`]).
    pub(super) unparsed: bool,
    /// Heap bytes the kept functions and the unit's maps may still take, from
    /// the file's length ([`HEAP_PER_FILE_BYTE`]).
    pub(super) heap_left: usize,
    /// Heap bytes the walk may hold in all.
    heap: usize,
    /// Heap bytes of `heap_left` only functions, their parameters and the types
    /// they need may take ([`Text::paces`]).
    floor: usize,
    /// Heap bytes the current unit's maps took, given back at its end.
    pub(super) unit_heap: usize,
    /// Entries left out because that heap was spent.
    pub(super) skipped: usize,
    /// One bit for each hash of the typedef names left out ([`Text::refuse`]).
    /// Empty until there is one.
    refused: Vec<u8>,
    /// The struct layouts and enum constants kept so far, by name.
    pub(super) types: BTreeMap<String, UserType>,
    /// The structs and enums the current unit states.
    pub(super) stated: Vec<Stated>,
    /// How many of those had a name no type kept before has.
    pub(super) fresh: usize,
    /// Which of those have members and take no more.
    closed: Vec<usize>,
}

impl Text {
    /// Starts the budgets for one file.
    ///
    /// # Arguments
    ///
    /// * `strings` - The file's string sections.
    /// * `file_len` - Bytes in the whole file, which bound the heap the
    ///   walk may hold.
    pub(super) fn new(strings: &Strings<'_>, file_len: usize) -> Self {
        let heap = file_len.saturating_mul(HEAP_PER_FILE_BYTE).max(HEAP_MIN);
        Text {
            interned: BTreeMap::new(),
            intern_left: strings
                .text
                .len()
                .saturating_add(strings.lines.len())
                .saturating_mul(2),
            copy_left: TEXT_MAX,
            work_left: file_len.saturating_mul(WORK_PER_FILE_BYTE).max(WORK_MIN),
            stopped: false,
            unread: false,
            capped: false,
            unparsed: false,
            heap_left: heap,
            heap,
            floor: 0,
            unit_heap: 0,
            skipped: 0,
            refused: Vec::new(),
            types: BTreeMap::new(),
            stated: Vec::new(),
            fresh: 0,
            closed: Vec::new(),
        }
    }

    /// Takes heap when it leaves `floor`, counting the entry left out when it
    /// does not.
    ///
    /// # Arguments
    ///
    /// * `heap` - Bytes the entry costs.
    /// * `floor` - Bytes that must stay.
    ///
    /// # Returns
    ///
    /// Whether it fits, as an entry that costs nothing does.
    fn fits(&mut self, heap: usize, floor: usize) -> bool {
        let left = self.heap_left.checked_sub(heap);
        let left = left.filter(|&left| heap == 0 || left >= floor);
        self.skipped = self.skipped.saturating_add(usize::from(left.is_none()));
        self.heap_left = left.unwrap_or(self.heap_left);
        left.is_some()
    }

    /// Takes the heap of an entry a function needs, from the types kept so far
    /// when no other is left.
    ///
    /// A function whose entry comes after a program's types is named before a
    /// struct is laid out. An entry larger than the whole heap drops none.
    ///
    /// # Arguments
    ///
    /// * `heap` - Bytes the entry costs.
    ///
    /// # Returns
    ///
    /// Whether it fits.
    pub(super) fn holds(&mut self, heap: usize) -> bool {
        while self.heap_left < heap && heap <= self.heap && self.drops_type() {}
        self.fits(heap, 0)
    }

    /// Drops the types kept so far until there is room to read another, or none
    /// is left.
    ///
    /// # Returns
    ///
    /// Whether one can be read ([`Text::has_type_room`]).
    pub(super) fn frees_type(&mut self) -> bool {
        while !self.spent() && self.heap_left < TYPE_ROOM && self.drops_type() {}
        self.has_type_room()
    }

    /// Whether a type can be read again: there is work left, and heap for any
    /// name with its place in the unit's map.
    pub(super) fn has_type_room(&self) -> bool {
        !self.spent() && self.heap_left >= TYPE_ROOM
    }

    /// Takes the heap of an entry no function needs, which leaves the part kept
    /// for the functions still to come.
    ///
    /// # Arguments
    ///
    /// * `heap` - Bytes the entry costs.
    ///
    /// # Returns
    ///
    /// Whether it fits.
    pub(super) fn spares(&mut self, heap: usize) -> bool {
        self.fits(heap, self.floor)
    }

    /// Returns the byte and the bit of [`Text::refused`] a name has.
    ///
    /// # Arguments
    ///
    /// * `name` - The typedef's name.
    fn refused_place(&self, name: &str) -> (usize, u8) {
        let mut hasher = FxHasher::default();
        hasher.write(name.as_bytes());
        let bits = from_usize(self.heap / REFUSED_SHARE * 8).max(1);
        let at = usize::try_from((hasher.finish() >> 32) % bits).unwrap_or(0);
        (at / 8, 1 << (at % 8))
    }

    /// Notes a typedef that is left out, so that no later one of its name
    /// passes for the only one.
    ///
    /// # Arguments
    ///
    /// * `name` - The typedef's name.
    pub(super) fn refuse(&mut self, name: &str) {
        let (byte, bit) = self.refused_place(name);
        if self.refused.is_empty() {
            self.refused = vec![0; self.heap / REFUSED_SHARE];
        }
        if let Some(byte) = self.refused.get_mut(byte) {
            *byte |= bit;
        }
    }

    /// Tells whether a typedef of a name may have been left out: always where
    /// one was, and seldom where only others were.
    ///
    /// # Arguments
    ///
    /// * `name` - The typedef's name.
    pub(super) fn may_have_refused(&self, name: &str) -> bool {
        let (byte, bit) = self.refused_place(name);
        self.refused.get(byte).is_some_and(|b| b & bit != 0)
    }

    /// Takes the heap of a variable of static storage ([`Text::spares`]), in its
    /// unit, which gives that part back, and in the answer.
    ///
    /// # Returns
    ///
    /// Whether both fit.
    pub(super) fn takes_global(&mut self) -> bool {
        let fits = self.spares(UNIT_GLOBAL_HEAP + GLOBAL_HEAP);
        self.unit_heap += if fits { UNIT_GLOBAL_HEAP } else { 0 };
        fits
    }

    /// Keeps heap for the functions of the entries still to come, less the
    /// fewer of them there are.
    ///
    /// # Arguments
    ///
    /// * `left` - Bytes of `.debug_info` not walked.
    /// * `all` - Bytes in all of it.
    pub(super) fn paces(&mut self, left: usize, all: usize) {
        /// Steps the part kept goes down in.
        const STEPS: usize = 64;
        let step = left.saturating_mul(STEPS) / all.max(1);
        self.floor = self.heap / KEPT_SHARE / STEPS * step.min(STEPS);
    }

    /// Drops a type to give its heap back: the last by name of those kept, or
    /// the members of the unit's last closed one.
    ///
    /// # Returns
    ///
    /// Whether there was one.
    fn drops_type(&mut self) -> bool {
        let freed = if let Some((_, ty)) = self.types.pop_last() {
            type_heap(&ty)
        } else {
            let Some(at) = self.closed.pop() else {
                return false;
            };
            let Some(s) = self.stated.get_mut(at) else {
                return false;
            };
            let freed = s.entries() * CLOSED_MEMBER_HEAP;
            s.members = Vec::new();
            s.values = Vec::new();
            self.unit_heap = self.unit_heap.saturating_sub(freed);
            freed
        };
        self.heap_left = self.heap_left.saturating_add(freed);
        self.skipped = self.skipped.saturating_add(1);
        true
    }

    /// Leaves out a type the unit states while its members are read, giving back
    /// the heap of those it has.
    ///
    /// # Arguments
    ///
    /// * `at` - The type's place in [`Text::stated`].
    pub(super) fn cut_type(&mut self, at: usize) {
        let Some(s) = self.stated.get_mut(at) else {
            return;
        };
        let freed = s.entries() * MEMBER_HEAP;
        s.cut = true;
        s.members = Vec::new();
        s.values = Vec::new();
        self.unmaps(freed);
    }

    /// Ends the members of a type the unit states, whose list is cut to its
    /// length.
    ///
    /// # Arguments
    ///
    /// * `at` - The type's place in [`Text::stated`].
    pub(super) fn close(&mut self, at: usize) {
        let Some(s) = self.stated.get_mut(at) else {
            return;
        };
        s.members.shrink_to_fit();
        s.values.shrink_to_fit();
        let entries = s.entries();
        if entries > 0 {
            self.closed.push(at);
            self.unmaps(entries * (MEMBER_HEAP - CLOSED_MEMBER_HEAP));
        }
    }

    /// Hands over the types the unit states, and lets go of the strings read
    /// so far when half the heap is spent.
    ///
    /// A later unit that names one reads it again, which is work.
    pub(super) fn end_types(&mut self) -> Vec<Stated> {
        if self.heap_left < self.heap / 2 {
            for text in std::mem::take(&mut self.interned).into_values() {
                self.intern_left = self.intern_left.saturating_add(text.len());
                self.heap_left = self.heap_left.saturating_add(STRING_HEAP + text.len());
            }
        }
        self.closed.clear();
        self.fresh = 0;
        std::mem::take(&mut self.stated)
    }

    /// Adds a type to the answer when there is room for it, in place of one of
    /// the same name an earlier unit stated.
    ///
    /// # Arguments
    ///
    /// * `name` - The type's name.
    /// * `ty` - The type.
    pub(super) fn keep_type(&mut self, name: String, ty: UserType) {
        if self.fits(type_heap(&ty), 0)
            && let Some(old) = self.types.insert(name, ty)
        {
            self.heap_left = self.heap_left.saturating_add(type_heap(&old));
        }
    }

    /// Adds a local to a function when there is room for it.
    ///
    /// # Arguments
    ///
    /// * `f` - The function.
    /// * `slot` - The local's slot offset.
    /// * `name` - Its name.
    pub(super) fn keep_local(&mut self, f: &mut Walked, slot: i64, name: &str) {
        let locals = &mut f.children.get_or_insert_default().locals;
        let held = locals.len();
        take_local(locals, Some(slot), name);
        let grown = locals_heap(locals.len()) - locals_heap(held);
        if locals.len() > held && !self.spares(grown) {
            locals.remove(&slot);
        }
        if locals.is_empty() {
            *locals = BTreeMap::new();
        }
    }

    /// Takes heap for a type the current unit states or a part of one, to be
    /// given back when the unit ends.
    ///
    /// It takes only what is left: past the heap's end each would drop one before
    /// it, and none would stay. A type a function needs is read again
    /// ([`fetch_type`](super::fetch_type)).
    ///
    /// # Arguments
    ///
    /// * `heap` - Bytes the entry costs.
    ///
    /// # Returns
    ///
    /// Whether it fits.
    pub(super) fn maps(&mut self, heap: usize) -> bool {
        let fits = self.fits(heap, 0);
        self.unit_heap += if fits { heap } else { 0 };
        fits
    }

    /// Gives back part of what [`Text::maps`] took, before the unit ends.
    ///
    /// # Arguments
    ///
    /// * `heap` - Bytes the entries no longer held cost.
    pub(super) fn unmaps(&mut self, heap: usize) {
        self.unit_heap = self.unit_heap.saturating_sub(heap);
        self.heap_left = self.heap_left.saturating_add(heap);
    }

    /// Gives back the heap of a unit's maps and of the entries dropped with
    /// them.
    ///
    /// # Arguments
    ///
    /// * `dropped` - Heap bytes of the subprogram entries the unit no longer
    ///   needs.
    pub(super) fn end_unit(&mut self, dropped: usize) {
        let freed = std::mem::take(&mut self.unit_heap) + dropped;
        self.heap_left = self.heap_left.saturating_add(freed);
    }

    /// Returns the name an entry holds itself as text.
    ///
    /// One that is no UTF-8 takes up to three times its bytes of the file, so it
    /// is charged for them, as heap that is not given back.
    ///
    /// # Arguments
    ///
    /// * `name` - The name's bytes.
    ///
    /// # Returns
    ///
    /// The name, or `None` when a budget is spent.
    pub(super) fn own(&mut self, name: &[u8]) -> Option<Arc<str>> {
        let name = String::from_utf8_lossy(name);
        let fits = match &name {
            Cow::Borrowed(_) => true,
            Cow::Owned(text) => self.works(text.len()) && self.spares(text.len()),
        };
        fits.then(|| Arc::from(name))
    }

    /// Reads the string at an offset of a string section, once when it names a
    /// type or a function.
    ///
    /// Any other name, as a member's or a parameter's, is copied into what it is
    /// a part of, so it is not kept here, where it would take 80 bytes beside its
    /// text.
    ///
    /// # Arguments
    ///
    /// * `strings` - The string sections.
    /// * `lines` - Whether the offset is into `.debug_line_str`.
    /// * `at` - The offset.
    /// * `tag` - `DW_TAG_*` of the entry it names.
    ///
    /// # Returns
    ///
    /// The string. The search for its end is work each time it is not shared. A
    /// type's is returned unshared where the heap has no room for it, which has
    /// none for its entry either ([`own_name_heap`]), so what the entry says of
    /// the name is still known.
    ///
    /// # Errors
    ///
    /// Why [`string_at`] or a budget gives none.
    pub(super) fn at(
        &mut self,
        strings: &Strings<'_>,
        lines: bool,
        at: usize,
        tag: u64,
    ) -> Result<Arc<str>, NameMissing> {
        if let Some(s) = self.interned.get(&(lines, at)) {
            return Ok(Arc::clone(s));
        }
        if self.spent() {
            return Err(NameMissing::Unread);
        }
        let section = if lines { strings.lines } else { strings.text };
        let found = string_at(section, at);
        let unended = section.len().saturating_sub(at);
        if !self.works(found.as_deref().map_or(unended.min(STRING_MAX), str::len)) {
            return Err(NameMissing::Unread);
        }
        let Some(found) = found else {
            return Err(if unended > STRING_MAX {
                NameMissing::Long
            } else {
                NameMissing::Unread
            });
        };
        let function = tag == TAG_SUBPROGRAM;
        if !function && !is_type(tag) {
            return Ok(Arc::from(found));
        }
        let left = self.intern_left.checked_sub(found.len());
        let left = left.ok_or(NameMissing::Unread)?;
        let heap = STRING_HEAP.saturating_add(found.len());
        let held = if function {
            self.holds(heap)
        } else {
            self.fits(heap, 0)
        };
        if !held {
            return if function {
                Err(NameMissing::Unread)
            } else {
                Ok(Arc::from(found))
            };
        }
        self.intern_left = left;
        let s: Arc<str> = Arc::from(found);
        self.interned.insert((lines, at), Arc::clone(&s));
        Ok(s)
    }

    /// Takes `n` bytes of the copy budget.
    ///
    /// # Arguments
    ///
    /// * `n` - Bytes about to be copied into the answer.
    ///
    /// # Returns
    ///
    /// Whether they fit; once one does not, none does again.
    pub(super) fn copy(&mut self, n: usize) -> bool {
        match self.copy_left.checked_sub(n) {
            Some(left) => {
                self.copy_left = left;
                true
            }
            None => {
                self.copy_left = 0;
                self.stopped = true;
                false
            }
        }
    }

    /// Takes `n` bytes of the work budget.
    ///
    /// # Arguments
    ///
    /// * `n` - Bytes about to be read again.
    ///
    /// # Returns
    ///
    /// Whether they fit; the walk stops at the first that do not.
    pub(super) fn works(&mut self, n: usize) -> bool {
        let left = self.work_left.checked_sub(n);
        self.work_left = left.unwrap_or(0);
        self.stopped |= left.is_none();
        left.is_some()
    }

    /// Takes `n` bytes when they fit above `floor`, and none otherwise.
    ///
    /// # Arguments
    ///
    /// * `n` - Bytes about to be copied during the DIE walk.
    /// * `floor` - Bytes reserved so gathered entries still resolve their types.
    ///
    /// # Returns
    ///
    /// Whether they fit; the walk goes on either way.
    pub(super) fn takes(&mut self, n: usize, floor: usize) -> bool {
        let left = self.copy_left.checked_sub(n).filter(|&left| left >= floor);
        self.copy_left = left.unwrap_or(self.copy_left);
        left.is_some()
    }

    /// Takes `n` bytes while keeping at least `floor` bytes for type resolution.
    ///
    /// # Arguments
    ///
    /// * `n` - Bytes about to be copied during the DIE walk.
    /// * `floor` - Bytes reserved so gathered entries still resolve their types.
    ///
    /// # Returns
    ///
    /// `true` when `n` fits above `floor`; otherwise marks the walk stopped.
    pub(super) fn copy_above(&mut self, n: usize, floor: usize) -> bool {
        let fits = self.takes(n, floor);
        self.stopped |= !fits;
        fits
    }

    /// Whether a list has room for one more, noting one left out.
    ///
    /// # Arguments
    ///
    /// * `held` - Entries it has.
    /// * `most` - Entries it may have.
    pub(super) fn lists(&mut self, held: usize, most: usize) -> bool {
        self.capped |= held >= most;
        held < most
    }

    /// Whether the DIE walk budget is spent.
    ///
    /// # Returns
    ///
    /// `true` once [`Text::copy`], [`Text::copy_above`] or [`Text::works`]
    /// refused.
    pub(super) fn spent(&self) -> bool {
        self.stopped || self.copy_left == 0
    }

    /// Notes a unit left where its bytes do not read, unless a budget ended it.
    pub(super) fn leave_unit(&mut self) {
        self.unparsed |= !self.spent();
    }

    /// Whether post-walk type resolution still has copy budget left.
    ///
    /// # Returns
    ///
    /// `true` while [`Text::copy_left`] is non-zero.
    pub(super) fn has_copy(&self) -> bool {
        self.copy_left > 0
    }
}

/// The types of a unit its walk passed over and did not take, by where they
/// start.
///
/// Only at a start does an entry read: the bytes inside one may read as another
/// that the file does not state. What stands past the place a walk stopped at has
/// no known start, so it is not among them.
pub(super) struct Missed {
    /// Section offsets the unit's entries stand in.
    span: Range<usize>,
    /// One bit for each byte of them, set where such a type starts. Empty until
    /// there is one. An eighth of the unit's bytes, held beside
    /// [`HEAP_PER_FILE_BYTE`] until the unit ends.
    starts: Vec<u8>,
}

impl Missed {
    /// Starts a unit's walk, which has missed none.
    ///
    /// # Arguments
    ///
    /// * `span` - Section offsets the unit's entries stand in.
    pub(super) fn new(span: Range<usize>) -> Self {
        Self {
            span,
            starts: Vec::new(),
        }
    }

    /// Returns the byte and the bit of [`Missed::starts`] an offset has.
    ///
    /// # Arguments
    ///
    /// * `at` - The section offset.
    ///
    /// # Returns
    ///
    /// The two, or `None` outside the unit.
    pub(super) fn place(&self, at: u64) -> Option<(usize, u8)> {
        let at = usize::try_from(at).ok();
        let k = at.filter(|at| self.span.contains(at))? - self.span.start;
        Some((k / 8, 1 << (k % 8)))
    }

    /// Adds an entry the walk passes to the unit's map ([`record_type_node`]), or
    /// notes its start when it is a type that is not taken.
    ///
    /// # Arguments
    ///
    /// * `nodes` - The unit's type entries, by section offset.
    /// * `text` - The walk's budgets.
    /// * `here` - The entry's section offset.
    /// * `tag` - Its `DW_TAG_*`.
    /// * `entry` - Its attributes.
    pub(super) fn record(
        &mut self,
        nodes: &mut BTreeMap<u64, TypeNode>,
        text: &mut Text,
        here: u64,
        tag: u64,
        entry: &Entry<'_>,
    ) {
        record_type_node(nodes, text, here, tag, entry);
        if !is_type(tag) || nodes.contains_key(&here) {
            return;
        }
        if self.starts.is_empty() {
            self.starts = vec![0; self.span.len().div_ceil(8)];
        }
        if let Some((byte, bit)) = self.place(here)
            && let Some(byte) = self.starts.get_mut(byte)
        {
            *byte |= bit;
        }
    }

    /// Tells whether one starts at an offset.
    ///
    /// # Arguments
    ///
    /// * `at` - The section offset.
    pub(super) fn starts_at(&self, at: u64) -> bool {
        let place = self.place(at);
        place.is_some_and(|(byte, bit)| self.starts.get(byte).is_some_and(|b| b & bit != 0))
    }
}

/// Returns the heap bytes a type's name costs the unit's map: none for one the
/// walk shares, which is charged where it is read ([`Text::at`]).
///
/// # Arguments
///
/// * `name` - The name, held by the type's entry and by no other place but
///   [`Text::interned`].
pub(super) fn own_name_heap(name: &Arc<str>) -> usize {
    if Arc::strong_count(name) > 1 {
        0
    } else {
        OWN_NAME_HEAP + name.len()
    }
}

/// Adds an entry to one of the walk's lists, growing it by a quarter: doubling
/// would hold three times the list at once.
///
/// # Arguments
///
/// * `list` - The entries so far.
/// * `entry` - The next one.
/// * `step` - Entries added beside the quarter, which matter to a short list.
pub(super) fn keep<T>(list: &mut Vec<T>, entry: T, step: usize) {
    if list.len() == list.capacity() {
        list.reserve_exact(list.len() / 4 + step);
    }
    list.push(entry);
}

/// Returns the most heap bytes a map takes.
///
/// # Arguments
///
/// * `leaves` - Nodes at its bottom.
/// * `entry` - Bytes of a key and its value.
fn tree_heap(leaves: usize, entry: usize) -> usize {
    /// Bytes of a node beside its entries.
    const NODE: usize = 16;
    /// Bytes of the links a node above the bottom has beside those.
    const LINKS: usize = (NODE_ENTRIES + 1) * POINTER_SIZE;
    let node = NODE_ENTRIES * entry + NODE;
    let mut heap = leaves * node;
    let mut level = leaves;
    while level > 1 {
        level = (level / NODE_ENTRIES_MIN).max(1);
        heap += level * (node + LINKS);
    }
    heap
}

/// Returns the most heap bytes a function's locals take beside their names,
/// with the [`Children`](super::Children) they are in.
///
/// # Arguments
///
/// * `locals` - How many there are.
fn locals_heap(locals: usize) -> usize {
    let leaves = match locals {
        0 => return 0,
        1..=NODE_ENTRIES => 1,
        _ => (locals + 1) / NODE_ENTRIES_MIN,
    };
    CHILDREN_SIZE + tree_heap(leaves, LOCAL_SIZE)
}

/// Returns the heap bytes a type of the language takes beside itself: a box
/// for each pointer and array.
///
/// # Arguments
///
/// * `ty` - The type.
pub(super) fn boxes_heap(mut ty: &TypeExpr) -> usize {
    let mut heap = 0;
    while let TypeExpr::Ptr(inner) | TypeExpr::Array(inner, _) = ty {
        heap += TYPE_EXPR_SIZE;
        ty = inner;
    }
    heap
}

/// Returns the heap bytes a type costs the answer beside its names, which the
/// copy budget has. A struct's map is filled from a sorted list, so its nodes
/// are full.
///
/// # Arguments
///
/// * `ty` - The type.
fn type_heap(ty: &UserType) -> usize {
    TYPE_HEAP
        + match ty {
            UserType::Struct(s) => {
                let leaves = (s.fields.len() + 1).div_ceil(NODE_ENTRIES + 1);
                let boxes: usize = s.fields.values().map(|f| boxes_heap(&f.ty)).sum();
                tree_heap(leaves, FIELD_SIZE) + boxes
            }
            UserType::Enum(e) => e.values.len() * VALUE_HEAP,
            UserType::Alias(to) => boxes_heap(to),
        }
}
