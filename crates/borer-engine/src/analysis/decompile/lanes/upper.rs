//! Which scalar results something reads above their low quadword.
//!
//! A scalar instruction leaves those bits as its destination, or the first
//! source of a VEX form, had them. Most code never reads them: a sum's vector
//! ends in one `addsd`, and the register is a vector again only after it is
//! written whole. So this follows each register from the instruction on, where
//! [`super::Lanes`] says what the whole function does with it.
//!
//! What a call is handed or a return hands back is no read here, for most hand
//! over the scalar alone.

use std::collections::BTreeSet;

use super::{Use, reg, result_width, uses};
use crate::isa::x86::{
    FlowControl, Instruction, InstructionInfoFactory, Mnemonic, OpAccess, OpKind,
};

/// Most rounds over the blocks. Past it a read is missed, and the result stays
/// a scalar.
const ROUNDS_MAX: usize = 64;

/// The selector bits of a four-lane shuffle that name an upper lane.
const UPPER_SINGLES: u8 = 0xaa;

/// The selector bits of a two-lane shuffle, each naming an upper lane.
const UPPER_DOUBLES: u8 = 0x3;

/// The vector registers a call changes under every convention, a bit each.
const CALL_WRITES: u32 = 0x3f;

/// What one instruction does with the bits of vector registers above their low
/// quadword, a bit per register.
#[derive(Debug, Clone, Copy, Default)]
struct Flow {
    /// The instruction's address.
    at: u64,
    /// The register it computes a scalar in.
    scalar: u32,
    /// The register it writes.
    dst: u32,
    /// The registers whose bits it leaves in `dst`.
    sources: u32,
    /// The registers whose bits it replaces.
    writes: u32,
    /// The registers whose bits it reads for anything else.
    reads: u32,
}

impl Flow {
    /// Returns the registers read before the instruction, of those read after.
    ///
    /// # Arguments
    ///
    /// * `after` - The registers something reads after it.
    fn before(self, after: u32) -> u32 {
        let copied = if after & self.dst == 0 {
            0
        } else {
            self.sources
        };
        (after & !self.writes) | copied | self.reads
    }
}

/// Returns the bit of the vector register an operand names, zero for none.
///
/// # Arguments
///
/// * `i` - The instruction.
/// * `op` - The operand's position.
fn bit(i: &Instruction, op: u32) -> u32 {
    if op < i.op_count() {
        reg(i, op).map_or(0, |r| 1 << r)
    } else {
        0
    }
}

/// Tells whether an instruction writes the whole of an `xmm` register from
/// nothing above the low quadword of its sources.
///
/// # Arguments
///
/// * `i` - The instruction.
fn reads_low(i: &Instruction) -> bool {
    if i.op0_kind() != OpKind::Register || !i.op0_register().is_xmm() {
        return false;
    }
    match i.mnemonic() {
        Mnemonic::Unpcklps
        | Mnemonic::Unpcklpd
        | Mnemonic::Punpcklbw
        | Mnemonic::Punpcklwd
        | Mnemonic::Punpckldq
        | Mnemonic::Punpcklqdq
        | Mnemonic::Movlhps
        | Mnemonic::Movhps
        | Mnemonic::Movhpd
        | Mnemonic::Movddup
        | Mnemonic::Cvtps2pd
        | Mnemonic::Cvtdq2pd
        | Mnemonic::Vunpcklps
        | Mnemonic::Vunpcklpd
        | Mnemonic::Vpunpcklbw
        | Mnemonic::Vpunpcklwd
        | Mnemonic::Vpunpckldq
        | Mnemonic::Vpunpcklqdq
        | Mnemonic::Vmovlhps
        | Mnemonic::Vmovhps
        | Mnemonic::Vmovhpd
        | Mnemonic::Vmovddup
        | Mnemonic::Vcvtps2pd
        | Mnemonic::Vcvtdq2pd
        | Mnemonic::Vbroadcastss => true,
        Mnemonic::Pshufd | Mnemonic::Vpshufd | Mnemonic::Shufps | Mnemonic::Vshufps => {
            i.immediate8() & UPPER_SINGLES == 0
        }
        Mnemonic::Shufpd | Mnemonic::Vshufpd => i.immediate8() & UPPER_DOUBLES == 0,
        _ => false,
    }
}

/// Returns what a scalar instruction leaves above the low quadword of the
/// vector register it writes.
///
/// A load clears those bits, a legacy form and a fused multiply-add keep the
/// destination's, and any other VEX form takes its first source's.
///
/// # Arguments
///
/// * `i` - The instruction.
///
/// # Returns
///
/// The bits' flow, or `None` for an instruction that is no scalar one or
/// writes no vector register.
fn scalar(i: &Instruction) -> Option<Flow> {
    let dst = bit(i, 0);
    if dst == 0 {
        return None;
    }
    let mn = i.mnemonic();
    let flow = Flow {
        at: i.ip(),
        scalar: dst,
        dst,
        ..Flow::default()
    };
    let first_source = Flow {
        sources: bit(i, 1),
        writes: dst,
        ..flow
    };
    if matches!(
        mn,
        Mnemonic::Movss | Mnemonic::Movsd | Mnemonic::Vmovss | Mnemonic::Vmovsd
    ) && i.op1_kind() == OpKind::Memory
    {
        return Some(Flow {
            scalar: 0,
            writes: dst,
            ..flow
        });
    }
    if result_width(mn).is_some() {
        return Some(if i.op_count() == 3 {
            first_source
        } else {
            flow
        });
    }
    if matches!(
        mn,
        Mnemonic::Movlps | Mnemonic::Movlpd | Mnemonic::Vmovlps | Mnemonic::Vmovlpd
    ) {
        return Some(if i.op_count() == 3 {
            first_source
        } else {
            flow
        });
    }
    if uses(i).is_some() {
        return None;
    }
    let name = format!("{mn:?}");
    (name.ends_with("ss") || name.ends_with("sd")).then(|| {
        if name.starts_with('V') && !name.starts_with("Vf") {
            first_source
        } else {
            flow
        }
    })
}

/// Returns what an instruction does with the bits of vector registers above
/// their low quadword, or `None` for nothing.
///
/// # Arguments
///
/// * `i` - The instruction.
/// * `info` - Reused instruction-info factory.
fn flow(i: &Instruction, info: &mut InstructionInfoFactory) -> Option<Flow> {
    let dst = bit(i, 0);
    let mut flow = Flow {
        at: i.ip(),
        dst,
        ..Flow::default()
    };
    if matches!(
        i.flow_control(),
        FlowControl::Call | FlowControl::IndirectCall
    ) {
        flow.writes = CALL_WRITES;
        return Some(flow);
    }
    if reads_low(i) {
        flow.writes = dst;
        return Some(flow);
    }
    if let Some(scalar) = scalar(i) {
        return Some(scalar);
    }
    let low_store = matches!(
        i.mnemonic(),
        Mnemonic::Movlps | Mnemonic::Movlpd | Mnemonic::Vmovlps | Mnemonic::Vmovlpd
    );
    if low_store {
        return None;
    }
    let Some(modeled) = uses(i) else {
        for u in info.info(i).used_registers() {
            let r = super::index(u.register()).map_or(0, |r| 1 << r);
            match u.access() {
                OpAccess::Write => flow.writes |= r,
                OpAccess::Read
                | OpAccess::CondRead
                | OpAccess::ReadWrite
                | OpAccess::ReadCondWrite => flow.reads |= r,
                _ => {}
            }
        }
        return (flow.writes | flow.reads != 0).then_some(flow);
    };
    let mut zeroed = false;
    for used in modeled {
        match used {
            Use::Read(r, width) if width > 64 => flow.reads |= 1 << r,
            Use::Join(_, source) => flow.sources |= 1 << source,
            Use::Write(_, width) => zeroed |= width == 0,
            Use::Read(..) => {}
        }
    }
    if zeroed || dst != 0 && info.info(i).op0_access() == OpAccess::Write {
        flow.writes = dst;
    }
    (flow.writes | flow.sources | flow.reads != 0).then_some(flow)
}

/// Returns the addresses of the scalar instructions whose destination
/// something reads above its low quadword before it is written whole.
///
/// # Arguments
///
/// * `code` - Each block's instructions.
/// * `succs` - Successor block indices per block.
pub(in crate::analysis::decompile) fn read_above(
    code: &[Vec<Instruction>],
    succs: &[Vec<usize>],
) -> BTreeSet<u64> {
    let mut found = BTreeSet::new();
    let computes = |i: &Instruction| result_width(i.mnemonic()).is_some() && bit(i, 0) != 0;
    if !code.iter().flatten().any(computes) {
        return found;
    }
    let mut info = InstructionInfoFactory::new();
    let flows: Vec<Vec<Flow>> = code
        .iter()
        .map(|b| b.iter().filter_map(|i| flow(i, &mut info)).collect())
        .collect();
    let mut entry = vec![0u32; code.len()];
    let after = |entry: &[u32], b: usize| {
        let next = succs.get(b).into_iter().flatten();
        next.filter_map(|&s| entry.get(s)).fold(0, |all, r| all | r)
    };
    for _ in 0..ROUNDS_MAX {
        let mut settled = true;
        for (b, block) in flows.iter().enumerate().rev() {
            let live = block
                .iter()
                .rev()
                .fold(after(&entry, b), |live, f| f.before(live));
            if let Some(at_entry) = entry.get_mut(b)
                && *at_entry != live
            {
                *at_entry = live;
                settled = false;
            }
        }
        if settled {
            break;
        }
    }
    for (b, block) in flows.iter().enumerate() {
        let mut live = after(&entry, b);
        for f in block.iter().rev() {
            if live & f.scalar != 0 {
                found.insert(f.at);
            }
            live = f.before(live);
        }
    }
    found
}

#[cfg(test)]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
mod tests {
    use super::read_above;
    use crate::isa::x86::{Decoder, DecoderOptions};

    /// Tells whether `addsd xmm1,xmm2` before some code has its upper half read.
    ///
    /// # Arguments
    ///
    /// * `after` - The code's bytes, one block with the `addsd`.
    fn read(after: &[u8]) -> bool {
        let code = [&[0xf2, 0x0f, 0x58, 0xca][..], after].concat(); // ASM: addsd xmm1,xmm2
        let block = Decoder::with_ip(64, &code, 0x1000, DecoderOptions::NONE)
            .into_iter()
            .collect();
        read_above(&[block], &[Vec::new()]).contains(&0x1000)
    }

    /// The upper half is read by a store of the register or of a copy, and by
    /// nothing that takes the low half or comes after the register is replaced.
    #[test]
    fn an_upper_half_is_read_until_it_is_replaced() {
        let cases: [(&[u8], bool); 9] = [
            (&[0x0f, 0x29, 0x09], true), // ASM: movaps [rcx],xmm1
            // ASM: movaps xmm3,xmm1; movups [rcx],xmm3
            (&[0x0f, 0x28, 0xd9, 0x0f, 0x11, 0x19], true),
            // ASM: vaddsd xmm3,xmm1,xmm2; movups [rcx],xmm3
            (&[0xc5, 0xf3, 0x58, 0xda, 0x0f, 0x11, 0x19], true),
            (&[0x66, 0x0f, 0x15, 0xc9], true), // ASM: unpckhpd xmm1,xmm1
            (&[0xf2, 0x0f, 0x11, 0x09], false), // ASM: movsd [rcx],xmm1
            (&[0x66, 0x0f, 0x14, 0xc9, 0x0f, 0x29, 0x09], false), // ASM: unpcklpd xmm1,xmm1; movaps [rcx],xmm1
            // ASM: movaps xmm1,[rdx]; movaps [rcx],xmm1
            (&[0x0f, 0x28, 0x0a, 0x0f, 0x29, 0x09], false),
            // ASM: xorps xmm1,xmm1; movaps [rcx],xmm1
            (&[0x0f, 0x57, 0xc9, 0x0f, 0x29, 0x09], false),
            // ASM: call 0x2009; movaps [rcx],xmm1
            (&[0xe8, 0x00, 0x10, 0x00, 0x00, 0x0f, 0x29, 0x09], false),
        ];
        for (after, expected) in cases {
            assert_eq!(read(after), expected, "{after:x?}");
        }
    }

    /// A read in a later block counts, around a loop too.
    #[test]
    fn an_upper_half_is_read_by_a_later_block() {
        let decoded = |code: &[u8], at: u64| {
            Decoder::with_ip(64, code, at, DecoderOptions::NONE)
                .into_iter()
                .collect::<Vec<_>>()
        };
        let sum = decoded(&[0xf2, 0x0f, 0x58, 0xca], 0x1000); // ASM: addsd xmm1,xmm2
        let store = decoded(&[0x0f, 0x29, 0x09], 0x2000); // ASM: movaps [rcx],xmm1
        let read = |succs: [Vec<usize>; 2]| {
            read_above(&[store.clone(), sum.clone()], &succs).contains(&0x1000)
        };
        assert!(read([vec![1], vec![0]]));
        assert!(!read([vec![1], Vec::new()]));
    }
}
