//! The scalar float type each register is declared with, as the lifts of a
//! function's blocks find it.

use std::collections::{BTreeMap, btree_map};

use super::expr::{Key, Ty};

/// The declaration type of each register that held a scalar float, and how
/// often one was set to something new.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(super) struct RegTypes {
    /// The types, by register; a float parameter has one too.
    types: BTreeMap<Key, Ty>,
    /// How many notes and replacements changed [`RegTypes::types`]. It only
    /// grows, so between two equal counts no type changed.
    changes: usize,
}

impl RegTypes {
    /// Notes the type a register is seen at, unless it has one: the first
    /// type seen becomes its declaration's.
    ///
    /// # Arguments
    ///
    /// * `key` - The register.
    /// * `ty` - The type.
    pub(super) fn note(&mut self, key: Key, ty: Ty) {
        self.types.entry(key).or_insert_with(|| {
            self.changes += 1;
            ty
        });
    }

    /// Sets the type of a register, in place of one already noted.
    ///
    /// # Arguments
    ///
    /// * `key` - The register.
    /// * `ty` - The type.
    pub(super) fn replace(&mut self, key: Key, ty: Ty) {
        if self.types.insert(key, ty) != Some(ty) {
            self.changes += 1;
        }
    }

    /// Returns the type noted for a register. A lift asks through
    /// [`Exec::reg_type`](super::lift::Exec::reg_type), which notes that it
    /// did.
    ///
    /// # Arguments
    ///
    /// * `key` - The register.
    pub(super) fn get(&self, key: Key) -> Option<Ty> {
        self.types.get(&key).copied()
    }

    /// Returns every noted type, by register.
    pub(super) fn all(&self) -> btree_map::Iter<'_, Key, Ty> {
        self.types.iter()
    }

    /// Returns how often a type changed so far, 0 while none is noted.
    pub(super) fn changes(&self) -> usize {
        self.changes
    }
}

#[cfg(test)]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
mod tests {
    use super::super::expr::{Key, Ty};
    use super::RegTypes;
    use crate::isa::x86::Register;

    /// The first note stays and a replacement wins. Only what changed a type
    /// is counted.
    #[test]
    fn only_a_changed_type_is_counted() {
        let (xmm0, xmm1) = (Key::Reg(Register::XMM0), Key::Reg(Register::XMM1));
        let mut types = RegTypes::default();
        types.note(xmm0, Ty::F32);
        types.note(xmm0, Ty::F64);
        assert_eq!((types.get(xmm0), types.changes()), (Some(Ty::F32), 1));
        types.replace(xmm0, Ty::U64);
        types.replace(xmm0, Ty::U64);
        assert_eq!((types.get(xmm0), types.changes()), (Some(Ty::U64), 2));
        types.replace(xmm1, Ty::U64);
        assert_eq!((types.get(xmm1), types.changes()), (Some(Ty::U64), 3));
        assert_eq!(types.all().len(), 2);
    }
}
