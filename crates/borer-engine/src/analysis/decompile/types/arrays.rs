//! The stack slots a computed index runs across, declared as arrays
//! ([`SlotArrays`]).

use super::*;

/// A declared stack slot of a type an array is made of ([`slot_type`]).
struct Slot<'t> {
    /// The name, `local_N`.
    name: &'t str,
    /// The type.
    ty: &'static str,
    /// The depth of the last slot of its run: the slots of its type that
    /// follow it upward with no gap.
    end: i64,
}

/// An array of the slots from an indexed one to the end of its run.
struct SlotArray<'t> {
    /// The indexed slot's name, which the array takes.
    name: &'t str,
    /// The elements' type.
    ty: &'static str,
    /// How many elements it has.
    len: u64,
    /// The indexed slot's depth below the frame base.
    base: i64,
    /// The next array in the order of the names that holds the indexed slot
    /// as well.
    outer: Option<&'t str>,
}

impl SlotArray<'_> {
    /// Returns the place in the array of the slot at a depth.
    ///
    /// # Arguments
    ///
    /// * `depth` - The slot's depth below the frame base, the array's own or
    ///   a lesser one of its run.
    fn place(&self, depth: i64) -> u64 {
        self.base.abs_diff(depth) / slot_size(self.ty)
    }
}

/// The arrays a function's indexed stack slots are declared as.
///
/// Each indexed slot of a run starts an array of its own, so one slot can lie
/// in as many arrays as slots before it are indexed. Its spelling follows the
/// arrays in the order of their names: it is an element of the first that
/// holds it, that array's name an element of the next that holds that one, and
/// so on, `local_30[1][2]`. Only the first array of each slot and the next
/// array of each array are kept, never the slots of each array: 2,000 indexed
/// slots of one run would be two million.
pub(super) struct SlotArrays<'t> {
    /// The arrays by name.
    arrays: BTreeMap<&'t str, SlotArray<'t>>,
    /// Each slot an array holds, with the name of the first that does and the
    /// slot's depth.
    first: BTreeMap<&'t str, (&'t str, i64)>,
}

impl<'t> SlotArrays<'t> {
    /// Finds the arrays among a function's declared slots.
    ///
    /// The slots are read deepest first, so the arrays that hold a slot are
    /// those its run has started by then.
    ///
    /// # Arguments
    ///
    /// * `declared` - The declared names of a type an array is made of, with
    ///   the type.
    /// * `named` - The depth of every declared slot, whatever its type.
    /// * `indexed` - The names read at an offset the text computes.
    pub(super) fn of(
        declared: &'t BTreeMap<String, &'static str>,
        named: &BTreeSet<i64>,
        indexed: &BTreeSet<&str>,
    ) -> Self {
        let mut arrays = BTreeMap::new();
        let mut first = BTreeMap::new();
        let mut started: BTreeMap<i64, BTreeSet<&'t str>> = BTreeMap::new();
        for (&base, slot) in slots(declared).iter().rev() {
            let &Slot { name, ty, end } = slot;
            let holding = started.entry(end).or_default();
            let size = slot_size(ty);
            let len = if end < base {
                base.abs_diff(end) / size + 1
            } else if holding.is_empty() {
                let top = named.range(..base).next_back().copied().unwrap_or(0);
                u64::try_from(base.saturating_sub(top)).map_or(0, |n| n.div_ceil(size))
            } else {
                0
            };
            if len > 1 && indexed.contains(name) {
                let outer = holding.range(name..).next().copied();
                arrays.insert(
                    name,
                    SlotArray {
                        name,
                        ty,
                        len,
                        base,
                        outer,
                    },
                );
                holding.insert(name);
            }
            if let Some(&array) = holding.first() {
                first.insert(name, (array, base));
            }
        }
        Self { arrays, first }
    }

    /// Tells whether no slot is in an array.
    pub(super) fn is_empty(&self) -> bool {
        self.arrays.is_empty()
    }

    /// Declares the arrays in place of their slots.
    ///
    /// # Arguments
    ///
    /// * `lines` - The function, rewritten in place.
    pub(super) fn declare(&self, lines: &mut Vec<String>) {
        let gone = self.first.keys().copied().collect();
        let decls = (self.arrays.values())
            .map(|a| format!("{} {}[{}];", a.ty, a.name, a.len))
            .collect();
        regions::declare_arrays(lines, &gone, decls);
    }

    /// Spells the slots a line names as the elements they are.
    ///
    /// `local_20` becomes `local_28[1]`, and the address of an array's own slot
    /// the array, `local_28` for `&local_28`.
    ///
    /// # Arguments
    ///
    /// * `line` - One line of code.
    pub(super) fn spell(&self, line: &str) -> String {
        let mut out = String::with_capacity(line.len());
        let mut rest = line;
        while let Some(at) = rest.find(is_ident_char) {
            let (before, from) = rest.split_at(at);
            let end = from.find(|c: char| !is_ident_char(c)).unwrap_or(from.len());
            let (word, after) = from.split_at(end);
            out.push_str(before);
            rest = after;
            let slot = self.first.get(word);
            match slot.and_then(|&(array, depth)| Some((self.arrays.get(array)?, depth))) {
                Some((array, depth)) => self.push_element(&mut out, array, depth),
                None => out.push_str(word),
            }
        }
        out.push_str(rest);
        out
    }

    /// Writes one slot as the element it is.
    ///
    /// An array's name that the `&` before it going away joins to another word
    /// (`x&local_28` in a string) is no name any more, so no further array
    /// changes it.
    ///
    /// # Arguments
    ///
    /// * `out` - The line up to the slot, added to.
    /// * `array` - The first array that holds the slot.
    /// * `depth` - The slot's depth.
    fn push_element(&self, out: &mut String, array: &SlotArray<'t>, depth: i64) {
        let mut array = array;
        let mut places = Vec::new();
        if array.base == depth && out.ends_with('&') {
            out.pop();
        } else {
            places.push(array.place(depth));
        }
        let joined = places.is_empty() && out.ends_with(is_ident_char);
        let mut outer = array.outer.filter(|_| !joined);
        while let Some(holder) = outer.and_then(|name| self.arrays.get(name)) {
            places.push(holder.place(array.base));
            array = holder;
            outer = holder.outer;
        }
        out.push_str(array.name);
        for place in places.iter().rev() {
            out.push_str(&format!("[{place}]"));
        }
    }
}

/// Returns the declared slots of a type an array is made of, by their depth
/// below the frame base.
///
/// # Arguments
///
/// * `declared` - The declared names of such a type, with the type.
fn slots<'t>(declared: &'t BTreeMap<String, &'static str>) -> BTreeMap<i64, Slot<'t>> {
    let by_depth: BTreeMap<i64, (&str, &'static str)> = declared
        .iter()
        .filter_map(|(name, &ty)| Some((local_depth(name)?, (name.as_str(), ty))))
        .collect();
    let mut slots: BTreeMap<i64, Slot<'_>> = BTreeMap::new();
    for (depth, (name, ty)) in by_depth {
        let next = depth.checked_sub_unsigned(slot_size(ty));
        let end = next
            .and_then(|next| slots.get(&next))
            .filter(|next| next.ty == ty)
            .map_or(depth, |next| next.end);
        slots.insert(depth, Slot { name, ty, end });
    }
    slots
}
