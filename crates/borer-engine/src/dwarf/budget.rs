//! What a walk over debug information may read again, copy and hold, by the
//! size of the file.

use super::{STRING_MAX, Strings, TEXT_MAX, Walked, string_at};
use crate::analysis::utypes::{TypeExpr, UserType};
use std::collections::BTreeMap;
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
/// [`Walked`](super::Walked), 162 while the list grows by a quarter, and the shared copy of
/// a name the entry holds itself.
pub(super) const SUBPROGRAM_HEAP: usize = 192;

/// Heap bytes one type costs a unit's map: 137 for a map filled in order.
pub(super) const NODE_HEAP: usize = 144;

/// Heap bytes one array's length costs a unit's map, 34 for a map filled in
/// order.
pub(super) const COUNT_HEAP: usize = 48;

/// Heap bytes one parameter costs the walk at its highest: 48 for the
/// [`Parameter`](super::Parameter), three times over while the list doubles, and 32 for the
/// type it waits on, in a list up to half empty.
pub(super) const PARAMETER_HEAP: usize = 208;

/// Heap bytes one struct or enum costs its unit while its members are read.
///
/// 88 for the [`Stated`](super::Stated), three times over while the list doubles, and the
/// first allocation of its members past their own [`MEMBER_HEAP`].
pub(super) const STATED_HEAP: usize = 320;

/// Heap bytes one member or enumerator costs its unit: 48 for the most either
/// takes, three times over while the list doubles.
pub(super) const MEMBER_HEAP: usize = 144;

/// Heap bytes one type costs the answer beside its fields or values.
const TYPE_HEAP: usize = 144;

/// Heap bytes the fields of a struct cost beside [`FIELD_HEAP`] each: the first
/// node of their map, which has room for eleven.
const FIELDS_HEAP: usize = 640;

/// Heap bytes one field costs its struct's map: its 56, in nodes half full.
const FIELD_HEAP: usize = 128;

/// Heap bytes one value costs its enum.
const VALUE_HEAP: usize = 32;

/// Heap bytes one typedef costs the answer: its two strings, in map nodes half
/// full.
pub(super) const TYPEDEF_HEAP: usize = 112;

/// Heap bytes one variable of static storage costs its unit: 56, three times
/// over while the list doubles.
pub(super) const UNIT_GLOBAL_HEAP: usize = 168;

/// Heap bytes one [`Global`](super::Global) costs the answer: 88, and as much again and a
/// quarter while the list grows ([`keep`]).
pub(super) const GLOBAL_HEAP: usize = 200;

/// Heap bytes one local costs its function's map.
const LOCAL_HEAP: usize = 72;

/// Heap bytes the first local of a function costs beside [`LOCAL_HEAP`]: the
/// [`Children`](super::Children), and the map's first node.
const LOCALS_HEAP: usize = 432;

/// Heap bytes one interned string costs beside its text: 61 for a map filled
/// in order, and the shared string's two counts.
const STRING_HEAP: usize = 80;

/// Heap bytes one abbreviation costs its table: its 40 twice over, in map
/// nodes half full, and the links between them.
pub(super) const ABBREVIATION_HEAP: usize = 88;

/// Heap bytes one abbreviation table costs beside its abbreviations: a map's
/// first node, and the table's own place among the tables.
pub(super) const TABLE_HEAP: usize = 640;

/// Heap bytes of abbreviation tables the walk may hold beside
/// [`HEAP_PER_FILE_BYTE`], however small the file.
pub(super) const TABLES_HEAP_MIN: usize = 4096;

/// Heap bytes the walk may hold however small the file.
const HEAP_MIN: usize = 32 * (SUBPROGRAM_HEAP + PARAMETER_HEAP);

/// The text one file's walk reads and copies, within its budgets.
///
/// A string-section string is read once per offset and shared by every
/// entry that names it; the distinct strings read cost at most twice the
/// string sections' size (an offset into the middle of a string reads
/// its tail, so offsets alone could read the section over and over), and
/// what the walk copies into its answer at most [`TEXT_MAX`].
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
    /// Heap bytes the kept functions and the unit's maps may still take, from
    /// the file's length ([`HEAP_PER_FILE_BYTE`]).
    pub(super) heap_left: usize,
    /// Heap bytes the current unit's maps took, given back at its end.
    pub(super) unit_heap: usize,
    /// Entries left out because that heap was spent.
    pub(super) skipped: usize,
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
            heap_left: file_len.saturating_mul(HEAP_PER_FILE_BYTE).max(HEAP_MIN),
            unit_heap: 0,
            skipped: 0,
        }
    }

    /// Takes the heap of an entry the walk is about to keep, counting the
    /// entry left out when it does not fit.
    ///
    /// # Arguments
    ///
    /// * `heap` - Bytes the entry costs.
    ///
    /// # Returns
    ///
    /// Whether it fits.
    pub(super) fn holds(&mut self, heap: usize) -> bool {
        let left = self.heap_left.checked_sub(heap);
        self.skipped = self.skipped.saturating_add(usize::from(left.is_none()));
        self.heap_left = left.unwrap_or(self.heap_left);
        left.is_some()
    }

    /// Takes the heap of an entry of the current unit's maps
    /// ([`Text::holds`]), to be given back when the unit ends.
    ///
    /// # Arguments
    ///
    /// * `heap` - Bytes the entry costs.
    ///
    /// # Returns
    ///
    /// Whether it fits.
    pub(super) fn maps(&mut self, heap: usize) -> bool {
        let fits = self.holds(heap);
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

    /// Takes the heap of a function's next local ([`Text::holds`]).
    ///
    /// # Arguments
    ///
    /// * `f` - The function.
    ///
    /// # Returns
    ///
    /// Whether it fits.
    pub(super) fn holds_local(&mut self, f: &Walked) -> bool {
        let first = f.children.as_ref().is_none_or(|c| c.locals.is_empty());
        self.holds(LOCAL_HEAP + if first { LOCALS_HEAP } else { 0 })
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

    /// Reads the string at an offset of a string section, once.
    ///
    /// # Arguments
    ///
    /// * `strings` - The string sections.
    /// * `lines` - Whether the offset is into `.debug_line_str`.
    /// * `at` - The offset.
    ///
    /// # Returns
    ///
    /// The string, or `None` when [`string_at`] reads none or a budget is
    /// spent. The search for its end is work each time it is not shared.
    pub(super) fn at(&mut self, strings: &Strings<'_>, lines: bool, at: usize) -> Option<Arc<str>> {
        if let Some(s) = self.interned.get(&(lines, at)) {
            return Some(Arc::clone(s));
        }
        let section = if lines { strings.lines } else { strings.text };
        let found = string_at(section, at);
        let unended = section.len().saturating_sub(at).min(STRING_MAX);
        if !self.works(found.as_deref().map_or(unended, str::len)) {
            return None;
        }
        let found = found?;
        self.intern_left = self.intern_left.checked_sub(found.len())?;
        if !self.holds(STRING_HEAP.saturating_add(found.len())) {
            return None;
        }
        let s: Arc<str> = Arc::from(found);
        self.interned.insert((lines, at), Arc::clone(&s));
        Some(s)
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

    /// Whether the DIE walk budget is spent.
    ///
    /// # Returns
    ///
    /// `true` once [`Text::copy`], [`Text::copy_above`] or [`Text::works`]
    /// refused.
    pub(super) fn spent(&self) -> bool {
        self.stopped || self.copy_left == 0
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

/// Adds an entry to one of the walk's lists, growing it by a quarter: doubling
/// would hold three times the list at once.
///
/// # Arguments
///
/// * `list` - The file's entries so far.
/// * `entry` - The next one.
pub(super) fn keep<T>(list: &mut Vec<T>, entry: T) {
    /// Entries added to a list too short for a quarter to matter.
    const STEP: usize = 32;
    if list.len() == list.capacity() {
        list.reserve_exact(list.len() / 4 + STEP);
    }
    list.push(entry);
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
        heap += size_of::<TypeExpr>();
        ty = inner;
    }
    heap
}

/// Returns the heap bytes a type costs the answer beside its names, which the
/// copy budget has.
///
/// # Arguments
///
/// * `ty` - The type.
pub(super) fn type_heap(ty: &UserType) -> usize {
    TYPE_HEAP
        + match ty {
            UserType::Struct(s) => {
                let fields = s.fields.values();
                FIELDS_HEAP
                    + fields
                        .map(|f| FIELD_HEAP + boxes_heap(&f.ty))
                        .sum::<usize>()
            }
            UserType::Enum(e) => e.values.len() * VALUE_HEAP,
            UserType::Alias(to) => boxes_heap(to),
        }
}
