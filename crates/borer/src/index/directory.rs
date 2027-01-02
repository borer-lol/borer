//! Trigram lookup for a sparse set of posting lists.

use std::fmt;

use super::TRIGRAMS;

/// One slot number is reserved for a missing trigram.
const VACANT: u16 = u16::MAX;
/// Even a file using every trigram has a slot for each one.
const _: () = assert!(TRIGRAMS < 1 << u16::BITS);

/// Two bytes per possible trigram and a vector only for each one found.
///
/// The builder finds trigrams in text order. The reader sees them in ID
/// order. Neither order affects equality, the encoded file or debug output.
#[derive(Clone, Default)]
pub(super) struct Directory {
    /// Position in `packed`, or [`VACANT`]. Empty until the first insertion.
    slots: Vec<u16>,
    /// Nonempty posting lists in insertion order.
    packed: Vec<Vec<u32>>,
}

impl Directory {
    /// Reserves only the lists the file stores.
    ///
    /// # Arguments
    ///
    /// * `present` - Number of trigrams in the file, bounded by [`TRIGRAMS`].
    pub(super) fn with_capacity(present: usize) -> Self {
        Self {
            slots: Vec::new(),
            packed: Vec::with_capacity(present),
        }
    }

    /// The number of trigrams indexed, zero for a full scan.
    pub(super) fn count(&self) -> usize {
        self.packed.len()
    }

    /// Finds or starts a list for a trigram.
    ///
    /// # Arguments
    ///
    /// * `id` - The trigram ID.
    ///
    /// # Returns
    ///
    /// The list to append to, or `None` for an invalid ID.
    pub(super) fn entry(&mut self, id: usize) -> Option<&mut Vec<u32>> {
        if self.slots.is_empty() {
            self.slots.resize(TRIGRAMS, VACANT);
        }
        let slot = self.slots.get_mut(id)?;
        if *slot == VACANT {
            let len = self.packed.len();
            *slot = u16::try_from(len).ok()?;
            if len == self.packed.capacity() && len > TRIGRAMS / 2 {
                self.packed.reserve_exact(TRIGRAMS - len);
            }
            self.packed.push(Vec::new());
        }
        self.packed.get_mut(usize::from(*slot))
    }

    /// Looks up a trigram without allocating a list for a miss.
    ///
    /// # Arguments
    ///
    /// * `id` - The trigram ID.
    ///
    /// # Returns
    ///
    /// The matching function indices, empty if the trigram is absent.
    pub(super) fn get(&self, id: usize) -> &[u32] {
        self.slots
            .get(id)
            .and_then(|&slot| self.packed.get(usize::from(slot)))
            .map_or(&[], Vec::as_slice)
    }

    /// Every list in trigram order, including empty ones.
    fn all(&self) -> impl Iterator<Item = &[u32]> {
        (0..self.slots.len()).map(move |id| self.get(id))
    }

    /// The nonempty lists and their IDs in file order.
    pub(super) fn present(&self) -> impl Iterator<Item = (usize, &[u32])> {
        self.all().enumerate().filter(|(_, list)| !list.is_empty())
    }
}

impl PartialEq for Directory {
    fn eq(&self, other: &Self) -> bool {
        self.present().eq(other.present())
    }
}

impl Eq for Directory {}

impl fmt::Debug for Directory {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(self.all()).finish()
    }
}

#[cfg(test)]
mod tests {
    use super::{Directory, TRIGRAMS};
    use crate::index::{CodeIndex, IndexKey, IndexedFunction, decode, encode, trigram_postings};

    /// The builder sees the last trigram first, the reader sees it last.
    ///
    /// # Panics
    ///
    /// When missing trigrams take lists, repeated ones take a second list,
    /// or the order changes the file, the debug output or equality.
    #[test]
    fn only_present_trigrams_take_lists_in_any_insertion_order() {
        let functions = vec![
            IndexedFunction {
                entry: 1,
                name: "f".to_owned(),
                text: "___ ___".to_owned(),
            },
            IndexedFunction {
                entry: 2,
                name: "g".to_owned(),
                text: "aaa".to_owned(),
            },
        ];
        let index = CodeIndex {
            key: IndexKey {
                program: 1,
                engine: 2,
            },
            postings: trigram_postings(&functions),
            functions,
        };
        let lists = &index.postings.lists;
        assert_eq!(lists.count(), 2);
        assert!(lists.get(1).is_empty());
        assert_eq!(
            format!("{lists:?}"),
            format!("[[1], {}[0]]", "[], ".repeat(TRIGRAMS - 2))
        );

        let mut bytes = Vec::new();
        encode(&index, &mut bytes).expect("writes");
        let last = u32::try_from(TRIGRAMS - 1).expect("a trigram ID");
        let tail: Vec<_> = [2, 0, 1, 1, last, 1, 0]
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect();
        assert!(bytes.ends_with(&tail));
        let read = decode(&bytes).expect("reads");
        assert_eq!(read, index);
        let mut again = Vec::new();
        encode(&read, &mut again).expect("rewrites");
        assert_eq!(again, bytes);
    }

    /// The empty table allocates nothing and every trigram has a slot.
    ///
    /// # Panics
    ///
    /// When a slot is confused with a miss or two IDs share one.
    #[test]
    fn slot_numbers_cover_the_entire_alphabet() {
        let empty = trigram_postings(&[]).lists;
        assert_eq!((empty.slots.capacity(), empty.packed.capacity()), (0, 0));
        let mut lists = Directory::default();
        for id in (0..TRIGRAMS).rev() {
            let at = u32::try_from(id).expect("a trigram ID");
            lists.entry(id).expect("a slot").push(at);
        }
        assert!(lists.entry(TRIGRAMS).is_none());
        assert_eq!(lists.count(), TRIGRAMS);
        for id in 0..TRIGRAMS {
            assert_eq!(lists.get(id), [u32::try_from(id).expect("a trigram ID")]);
        }
    }
}
