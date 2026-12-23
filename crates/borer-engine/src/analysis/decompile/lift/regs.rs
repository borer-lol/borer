//! Registers by their one-byte code, and the live ones of a block held by it.

use std::num::NonZeroU8;

use super::super::expr::{Key, a64_code};
use crate::fxmap::FxHashMap;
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

#[cfg(test)]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
mod tests {
    use std::collections::BTreeSet;

    use super::{Key, LiveRegs, code};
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
            Key::Global(0x1000, 32),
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
}
