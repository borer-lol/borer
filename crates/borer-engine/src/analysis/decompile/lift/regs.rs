//! Registers by their one-byte code, and the sets of them a block state and
//! its liveness hold by it.

use std::collections::BTreeSet;
use std::num::NonZeroU8;
use std::ops::{BitAndAssign, BitOrAssign};

use super::super::expr::{Key, a64_code};
use super::{access_reads, access_writes};
use crate::fxmap::FxHashMap;
use crate::isa::x86::{OpAccess, Register};
use crate::isa::{a32, rv};

/// Returns a register's one-byte code.
///
/// Registers of two instruction sets share codes. Nothing here keeps them
/// apart: a lifter names a function's registers by the keys of its own
/// instruction set and no other.
///
/// # Arguments
///
/// * `k` - The variable.
///
/// # Returns
///
/// The code, or `None` for a variable that is no register.
pub(super) fn code(k: Key) -> Option<u8> {
    match k {
        Key::Reg(r) => u8::try_from(r as usize).ok(),
        Key::A64(r) => Some(a64_code(r)),
        Key::A32(r) => Some(a32::code(r)),
        Key::Rv(r) => Some(rv::code(r)),
        Key::Slot(_) | Key::Global(..) | Key::Tmp(_) | Key::Param(_) => None,
    }
}

/// The registers live at a block's entry: each one's [`code`] with the lane
/// width needed in bits, ascending by code.
#[derive(Debug)]
pub(in crate::analysis::decompile) struct LiveRegs(Box<[(u8, NonZeroU8)]>);

impl LiveRegs {
    /// Packs a block's live registers.
    ///
    /// # Arguments
    ///
    /// * `regs` - Each live register's lane.
    pub(in crate::analysis::decompile) fn of(regs: &FxHashMap<Key, u8>) -> Self {
        let mut held: Vec<(u8, NonZeroU8)> = regs
            .iter()
            .filter_map(|(&k, &lane)| Some((code(k)?, NonZeroU8::new(lane)?)))
            .collect();
        held.sort_unstable();
        Self(held.into_boxed_slice())
    }

    /// Returns the lane width in bits a register is needed at.
    ///
    /// # Arguments
    ///
    /// * `k` - The variable.
    ///
    /// # Returns
    ///
    /// The lane, or `None` for a register that is not live and for a
    /// variable that is no register.
    pub(in crate::analysis::decompile) fn lane(&self, k: Key) -> Option<u8> {
        let code = code(k)?;
        let at = self.0.binary_search_by_key(&code, |&(c, _)| c).ok()?;
        self.0.get(at).map(|&(_, lane)| lane.get())
    }
}

/// A set of registers, one bit for each [`code`].
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(in crate::analysis::decompile) struct RegSet([u64; 4]);

impl RegSet {
    /// Returns the word and the bit in it that stand for a register, `None`
    /// for a variable that is no register.
    ///
    /// # Arguments
    ///
    /// * `k` - The variable.
    fn bit(k: Key) -> Option<(usize, u64)> {
        code(k).map(|c| (usize::from(c / 64), 1 << (c % 64)))
    }

    /// Tells whether the set holds a register.
    ///
    /// # Arguments
    ///
    /// * `k` - The variable; one that is no register is never held.
    pub(in crate::analysis::decompile) fn contains(&self, k: &Key) -> bool {
        Self::bit(*k).is_some_and(|(word, bit)| self.0[word] & bit != 0)
    }

    /// Adds a register.
    ///
    /// # Arguments
    ///
    /// * `k` - The variable; one that is no register is passed over.
    pub(in crate::analysis::decompile) fn insert(&mut self, k: Key) {
        if let Some((word, bit)) = Self::bit(k) {
            self.0[word] |= bit;
        }
    }

    /// Takes a register out.
    ///
    /// # Arguments
    ///
    /// * `k` - The variable; one that is no register is passed over.
    pub(in crate::analysis::decompile) fn remove(&mut self, k: &Key) {
        if let Some((word, bit)) = Self::bit(*k) {
            self.0[word] &= !bit;
        }
    }
}

impl FromIterator<Key> for RegSet {
    fn from_iter<I: IntoIterator<Item = Key>>(keys: I) -> Self {
        let mut set = Self::default();
        for k in keys {
            set.insert(k);
        }
        set
    }
}

impl BitAndAssign for RegSet {
    fn bitand_assign(&mut self, other: Self) {
        for (word, with) in self.0.iter_mut().zip(other.0) {
            *word &= with;
        }
    }
}

impl BitOrAssign for RegSet {
    fn bitor_assign(&mut self, other: Self) {
        for (word, with) in self.0.iter_mut().zip(other.0) {
            *word |= with;
        }
    }
}

/// The vector registers a single was last written to, on every path here.
///
/// A double written to one is told as well. A register cleared to zero holds
/// both, as a sum of either starts there, and a path that writes one of them
/// says which where the two meet.
///
/// A register written out says the same of its variable, which C may have
/// widened to the `double` it is declared.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(in crate::analysis::decompile) struct Singles {
    /// The registers whose low lane is a single.
    held: RegSet,
    /// The registers whose bits 63:32 a load of a single cleared.
    cleared: RegSet,
    /// The registers whose low lane is a double.
    doubles: RegSet,
}

impl Singles {
    /// Tells whether a register's low lane is a single, and not only the zero
    /// that is a single and a double alike.
    ///
    /// # Arguments
    ///
    /// * `k` - The register.
    pub(super) fn holds(&self, k: &Key) -> bool {
        self.held.contains(k) && !self.doubles.contains(k)
    }

    /// Tells whether a register's bits 63:32 are the zeros a load of a single
    /// left there.
    ///
    /// # Arguments
    ///
    /// * `k` - The register.
    pub(super) fn cleared_above(&self, k: &Key) -> bool {
        self.cleared.contains(k)
    }

    /// Notes a single written to a register's low lane.
    ///
    /// # Arguments
    ///
    /// * `k` - The register.
    pub(super) fn insert(&mut self, k: Key) {
        self.held.insert(k);
        self.doubles.remove(&k);
    }

    /// Tells whether a register's low lane is a double and cannot be a single.
    ///
    /// # Arguments
    ///
    /// * `k` - The register.
    pub(super) fn holds_double(&self, k: &Key) -> bool {
        self.doubles.contains(k) && !self.held.contains(k)
    }

    /// Notes a double written to a register's low lane.
    ///
    /// # Arguments
    ///
    /// * `k` - The register.
    pub(super) fn insert_double(&mut self, k: Key) {
        self.doubles.insert(k);
    }

    /// Notes that bits 63:32 of a register are zero.
    ///
    /// # Arguments
    ///
    /// * `k` - The register.
    pub(super) fn clear_above(&mut self, k: Key) {
        self.cleared.insert(k);
    }

    /// Forgets that bits 63:32 of a register are zero.
    ///
    /// # Arguments
    ///
    /// * `k` - The register.
    pub(super) fn forget_above(&mut self, k: &Key) {
        self.cleared.remove(k);
    }

    /// Forgets a register something else is written to.
    ///
    /// # Arguments
    ///
    /// * `k` - The register.
    pub(super) fn forget(&mut self, k: &Key) {
        self.held.remove(k);
        self.cleared.remove(k);
        self.doubles.remove(k);
    }

    /// Notes that a register is a copy of another.
    ///
    /// # Arguments
    ///
    /// * `from` - The register copied.
    /// * `to` - The copy.
    pub(super) fn copy(&mut self, from: Key, to: Key) {
        for set in [&mut self.held, &mut self.cleared, &mut self.doubles] {
            if set.contains(&from) {
                set.insert(to);
            } else {
                set.remove(&to);
            }
        }
    }

    /// Keeps what another path agrees on.
    ///
    /// # Arguments
    ///
    /// * `other` - The registers of the other path.
    pub(super) fn meet(&mut self, other: Self) {
        self.held &= other.held;
        self.cleared &= other.cleared;
        self.doubles &= other.doubles;
    }
}

/// The registers that became `double` after the text had given them another
/// type.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(in crate::analysis::decompile) struct Widened {
    /// Those declared `float` before.
    pub(super) singles: RegSet,
    /// Those declared an integer before, for the bits a mask left.
    pub(super) bits: RegSet,
}

impl Widened {
    /// Forgets every register, as a dataflow does before its first lift.
    ///
    /// # Returns
    ///
    /// The empty sets.
    pub(in crate::analysis::decompile) fn restart(&mut self) -> Self {
        *self = Self::default();
        *self
    }
}

/// The registers and stack slots some instruction wrote.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(in crate::analysis::decompile) struct Written {
    /// The registers.
    registers: RegSet,
    /// The offsets of the slots.
    slots: BTreeSet<i64>,
}

impl Written {
    /// Tells whether a register or slot was written.
    ///
    /// # Arguments
    ///
    /// * `k` - The variable; one that is neither never was.
    pub(in crate::analysis::decompile) fn contains(&self, k: &Key) -> bool {
        match k {
            Key::Slot(o) => self.slots.contains(o),
            Key::Reg(_)
            | Key::A64(_)
            | Key::A32(_)
            | Key::Rv(_)
            | Key::Global(..)
            | Key::Tmp(_)
            | Key::Param(_) => self.registers.contains(k),
        }
    }

    /// Notes a write.
    ///
    /// # Arguments
    ///
    /// * `k` - The register or slot; any other variable is passed over.
    pub(super) fn insert(&mut self, k: Key) {
        match k {
            Key::Slot(o) => {
                self.slots.insert(o);
            }
            Key::Reg(_)
            | Key::A64(_)
            | Key::A32(_)
            | Key::Rv(_)
            | Key::Global(..)
            | Key::Tmp(_)
            | Key::Param(_) => self.registers.insert(k),
        }
    }

    /// Forgets the write of a register or slot.
    ///
    /// # Arguments
    ///
    /// * `k` - The register or slot; any other variable is passed over.
    pub(super) fn remove(&mut self, k: &Key) {
        match k {
            Key::Slot(o) => {
                self.slots.remove(o);
            }
            Key::Reg(_)
            | Key::A64(_)
            | Key::A32(_)
            | Key::Rv(_)
            | Key::Global(..)
            | Key::Tmp(_)
            | Key::Param(_) => self.registers.remove(k),
        }
    }

    /// Forgets every write.
    pub(in crate::analysis::decompile) fn clear(&mut self) {
        *self = Self::default();
    }

    /// Keeps only what another path wrote too.
    ///
    /// # Arguments
    ///
    /// * `other` - What was written on the other path.
    pub(super) fn meet(&mut self, other: &Self) {
        self.registers &= other.registers;
        self.slots.retain(|o| other.slots.contains(o));
    }
}

/// Tells whether an instruction without a model may leave bits of the
/// register as they were: it reads it, writes it under a condition, or
/// writes its low byte or word only.
///
/// # Arguments
///
/// * `r` - The register.
/// * `access` - How the instruction uses it.
pub(super) fn access_keeps(r: Register, access: OpAccess) -> bool {
    let part = r.is_gpr() && r.size() < 4;
    access_reads(access) || access == OpAccess::CondWrite || (part && access_writes(access))
}

#[cfg(test)]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
mod tests {
    use std::collections::BTreeSet;

    use super::{Key, LiveRegs, RegSet, Written, code};
    use crate::analysis::decompile::expr::Ty;
    use crate::isa::x86::Register;
    use crate::isa::{a32, a64, rv};

    /// Every register of an instruction set has a code of its own, and no
    /// other variable has one.
    #[test]
    fn each_register_has_a_code_of_its_own() {
        let x86: Vec<Key> = Register::values().map(Key::Reg).collect();
        let a64: Vec<Key> = (0..31)
            .map(a64::Reg::X)
            .chain([a64::Reg::Sp, a64::Reg::Zr])
            .chain((0..32).map(a64::Reg::V))
            .map(Key::A64)
            .collect();
        let a32: Vec<Key> = (0..16)
            .map(a32::Reg::R)
            .chain((0..32).map(a32::Reg::S))
            .chain((0..32).map(a32::Reg::D))
            .map(Key::A32)
            .collect();
        let rv: Vec<Key> = (0..32)
            .map(rv::Reg::X)
            .chain((0..32).map(rv::Reg::F))
            .map(Key::Rv)
            .collect();
        for (keys, count) in [(x86, 256), (a64, 65), (a32, 80), (rv, 64)] {
            let codes: BTreeSet<u8> = keys.iter().filter_map(|&k| code(k)).collect();
            assert_eq!((keys.len(), codes.len()), (count, count), "{:?}", keys[0]);
        }
        for k in [
            Key::Slot(-8),
            Key::Global(0x1000, Ty::U32),
            Key::Tmp(1),
            Key::Param(1),
        ] {
            assert_eq!(code(k), None, "{k:?}");
        }
    }

    /// The live registers of a block give back the lane of each and hold
    /// no other.
    #[test]
    fn live_registers_keep_their_lanes() {
        let live = LiveRegs::of(
            &[
                (Key::Reg(Register::RAX), 8),
                (Key::Reg(Register::XMM15), 1),
                (Key::Reg(Register::ST7), 64),
            ]
            .into_iter()
            .collect(),
        );
        for (r, lane) in [
            (Register::RAX, Some(8)),
            (Register::XMM15, Some(1)),
            (Register::ST7, Some(64)),
            (Register::EAX, None),
            (Register::AL, None),
            (Register::XMM14, None),
            (Register::ST6, None),
        ] {
            assert_eq!(live.lane(Key::Reg(r)), lane, "{r:?}");
        }
        assert_eq!(live.lane(Key::Slot(0)), None);
    }

    /// Returns the x86 registers a set holds, asked of each there is.
    ///
    /// # Arguments
    ///
    /// * `holds` - Tells whether the set holds a register.
    fn held(holds: impl Fn(&Key) -> bool) -> Vec<Register> {
        Register::values()
            .filter(|&r| holds(&Key::Reg(r)))
            .collect()
    }

    /// What was written keeps slots apart from registers and from each
    /// other, through a meet, a comparison and a clear.
    #[test]
    fn written_slots_and_registers_are_both_held() {
        use Register::{RAX, RCX};
        let written = |regs: &[Register], slots: &[i64]| {
            let mut w = Written::default();
            regs.iter().for_each(|&r| w.insert(Key::Reg(r)));
            slots.iter().for_each(|&o| w.insert(Key::Slot(o)));
            w
        };
        let slots = |w: &Written| {
            [0x20, 0x28, 0x30]
                .into_iter()
                .filter(|&o| w.contains(&Key::Slot(o)))
                .collect::<Vec<i64>>()
        };
        let mut one = written(&[RAX], &[0x20, 0x28]);
        assert_eq!(held(|k| one.contains(k)), [RAX]);
        assert_eq!(slots(&one), [0x20, 0x28]);
        assert_ne!(one, written(&[RAX], &[0x20]));
        assert_ne!(one, written(&[RCX], &[0x20, 0x28]));
        one.meet(&written(&[RAX, RCX], &[0x28]));
        assert_eq!(held(|k| one.contains(k)), [RAX]);
        assert_eq!(slots(&one), [0x28]);
        let mut less = one.clone();
        less.remove(&Key::Slot(0x28));
        less.remove(&Key::Reg(RAX));
        assert_eq!(less, Written::default());
        one.clear();
        assert!(held(|k| one.contains(k)).is_empty());
        assert!(slots(&one).is_empty());
    }

    /// A set holds the registers put in it and no other, a meet keeps what
    /// both sides hold and a join what either does.
    #[test]
    fn register_sets_meet_and_join() {
        use Register::{R15, RAX, RCX, ST7, XMM15};
        let set = |regs: &[Register]| regs.iter().copied().map(Key::Reg).collect::<RegSet>();
        let mut one = set(&[RAX, RCX]);
        let other = set(&[RCX, R15]);
        let (mut met, mut joined) = (one, one);
        met &= other;
        joined |= other;
        assert_eq!(held(|k| met.contains(k)), [RCX]);
        assert_eq!(held(|k| joined.contains(k)), [RAX, RCX, R15]);
        let apart = set(&[XMM15, ST7]);
        let apart = held(|k| apart.contains(k));
        assert!(
            apart.len() == 2 && apart.contains(&XMM15) && apart.contains(&ST7),
            "{apart:?}"
        );
        one.remove(&Key::Reg(RCX));
        assert_eq!(held(|k| one.contains(k)), [RAX]);
        one.insert(Key::Slot(8));
        assert!(!one.contains(&Key::Slot(8)));
        one.remove(&Key::Slot(8));
        assert_eq!(held(|k| one.contains(k)), [RAX]);
    }
}
