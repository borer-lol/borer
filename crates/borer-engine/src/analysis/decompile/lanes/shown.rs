//! What an instruction shows of the float in the low lane of a vector register.

use std::collections::BTreeSet;

use crate::isa::x86::{Instruction, Mnemonic, OpKind};

/// What an instruction shows of the low lane it reads, with the bytes it reads.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(in crate::analysis::decompile) enum LaneRead {
    /// It works on a scalar of that width.
    Worked(usize),
    /// It moves that many bytes, which may hold a narrower scalar.
    Moved(usize),
}

/// Returns the float type the reads of one low lane show.
///
/// The width something works at decides. A lane that is only moved is as wide
/// as the widest move, since a narrower type would lose bits.
///
/// # Arguments
///
/// * `reads` - The reads.
///
/// # Returns
///
/// `float` or `double`, or `None` without a read or where the work is done at
/// two widths.
pub(in crate::analysis::decompile) fn shown_type(
    reads: &BTreeSet<LaneRead>,
) -> Option<&'static str> {
    let (mut worked, mut moved) = (BTreeSet::new(), 0);
    for read in reads {
        match *read {
            LaneRead::Worked(bytes) => {
                worked.insert(bytes);
            }
            LaneRead::Moved(bytes) => moved = moved.max(bytes),
        }
    }
    let bytes = match (worked.first(), worked.last()) {
        (Some(low), Some(high)) if low == high => *low,
        (None, None) => moved,
        _ => return None,
    };
    match bytes {
        4 => Some("float"),
        8 => Some("double"),
        _ => None,
    }
}

/// Tells whether an instruction copies a register's low lane into another
/// register of its kind: a whole move, or a `movq` between vector registers.
///
/// # Arguments
///
/// * `instr` - The instruction.
pub(in crate::analysis::decompile) fn copies_low_lane(instr: &Instruction) -> bool {
    instr.op1_kind() == OpKind::Register
        && match instr.mnemonic() {
            Mnemonic::Mov
            | Mnemonic::Movaps
            | Mnemonic::Movapd
            | Mnemonic::Movups
            | Mnemonic::Movupd
            | Mnemonic::Movdqa
            | Mnemonic::Movdqu => true,
            Mnemonic::Movq | Mnemonic::Vmovq => {
                instr.op0_register().is_vector_register()
                    && instr.op1_register().is_vector_register()
            }
            _ => false,
        }
}

/// Returns what an instruction shows of the float in the vector registers it
/// reads.
///
/// A conversion names its source after `cvt` or `cvtt` (`cvtsd2ss` reads a
/// double, `cvtsi2sd` an integer); any other scalar instruction names it
/// as its suffix (`ucomisd`, `movss`). A packed double instruction names a
/// double too (`andpd`, `movapd`): no compiler picks one for singles. A
/// packed single one names none, since compilers use `andps` and `movaps`
/// on doubles as well, and an integer one names none. A move into another
/// register or to memory reads the width it moves: `movd` 4 bytes, `movq` and a
/// `movlps` store 8.
///
/// # Arguments
///
/// * `instr` - The instruction.
pub(in crate::analysis::decompile) fn lane_read(instr: &Instruction) -> Option<LaneRead> {
    let from_vector =
        instr.op1_kind() == OpKind::Register && instr.op1_register().is_vector_register();
    match instr.mnemonic() {
        Mnemonic::Movd | Mnemonic::Vmovd if from_vector => return Some(LaneRead::Moved(4)),
        Mnemonic::Movq | Mnemonic::Vmovq if from_vector => return Some(LaneRead::Moved(8)),
        Mnemonic::Movlps | Mnemonic::Vmovlps | Mnemonic::Movlpd | Mnemonic::Vmovlpd
            if from_vector && instr.op0_kind() == OpKind::Memory =>
        {
            return Some(LaneRead::Moved(8));
        }
        _ => {}
    }
    let name = format!("{:?}", instr.mnemonic()).to_ascii_lowercase();
    let name = name
        .strip_prefix('v')
        .filter(|n| n.starts_with("cvt"))
        .unwrap_or(&name);
    let lane = match name
        .strip_prefix("cvtt")
        .or_else(|| name.strip_prefix("cvt"))
    {
        Some(rest) => rest.get(..2)?,
        None => name.get(name.len().checked_sub(2)?..)?,
    };
    match lane {
        "ss" => Some(LaneRead::Worked(4)),
        "sd" | "pd" => Some(LaneRead::Worked(8)),
        _ => None,
    }
}
