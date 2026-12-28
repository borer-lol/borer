//! Which scalar results something reads above their low quadword.
//!
//! A scalar instruction leaves those bits as its destination, or the first
//! source of a VEX form, had them. Most code never reads them: a sum's vector
//! ends in one `addsd`, and the register is a vector again only after it is
//! written whole. So this follows each register from the instruction on, where
//! [`super::Lanes`] says what the whole function does with it.
//!
//! What a call is handed or a return hands back is no read here, for most hand
//! over the scalar alone. Nor is an instruction this does not know: scalar code
//! goes through vector ones too (`cvtpd2ps` of one `double`), so it only passes on
//! what is asked of its destination, and a read of the upper half is one listed
//! here ([`uses_high`]).

use std::collections::BTreeSet;

use super::{Use, reg, result_width, uses};
use crate::isa::x86::{
    EncodingKind, FlowControl, Instruction, InstructionInfoFactory, Mnemonic, OpAccess, OpKind,
};

/// Most rounds over the blocks. Past it a read is missed, and the result stays
/// a scalar.
const ROUNDS_MAX: usize = 64;

/// The selector bits of a four-lane shuffle that name an upper lane.
const UPPER_SINGLES: u8 = 0xaa;

/// Those of [`UPPER_SINGLES`] that move an upper lane into the low quadword.
const UPPER_SINGLES_DOWN: u8 = 0xa;

/// The selector bits of a two-lane shuffle, each naming an upper lane.
const UPPER_DOUBLES: u8 = 0x3;

/// The one of [`UPPER_DOUBLES`] that moves an upper lane into the low quadword.
const UPPER_DOUBLES_DOWN: u8 = 0x1;

/// The immediate bits of a blend that pick a lane above the low quadword of an
/// `xmm` register: of two doubles, four singles or eight words.
const BLEND_UPPER: [u8; 3] = [0x2, 0xc, 0xf0];

/// The immediate bit of an `insertps` that takes the lane from the upper half of
/// its second source.
const INSERT_FROM_UPPER: u8 = 0x80;

/// The immediate bits of an `insertps` that each clear a lane of the result.
const INSERT_CLEARS: u8 = 0xf;

/// The bits of [`INSERT_CLEARS`] for the lanes above the low quadword.
const INSERT_UPPER: u8 = 0xc;

/// Where the immediate of an `insertps` names the lane it writes.
const INSERT_TO_SHIFT: u32 = 4;

/// The lane numbers that field of an `insertps` holds.
const INSERT_TO_LANES: u8 = 0x3;

/// The bytes of an `xmm` register.
const XMM_BYTES: usize = 16;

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

/// Returns the immediate that picks a shuffle's lanes, or `None` where a
/// register or memory does (`vpermilps xmm1,xmm2,xmm3`).
///
/// # Arguments
///
/// * `i` - The instruction.
fn selector(i: &Instruction) -> Option<u8> {
    let last = i.op_count().checked_sub(1)?;
    (i.op_kind(last) == OpKind::Immediate8).then(|| i.immediate8())
}

/// Tells whether an instruction writes the whole of a vector register from
/// nothing above the low quadword of its sources.
///
/// # Arguments
///
/// * `i` - The instruction.
fn reads_low(i: &Instruction) -> bool {
    if bit(i, 0) == 0 {
        return false;
    }
    let one_lane = i.op0_register().is_xmm();
    match i.mnemonic() {
        Mnemonic::Vbroadcastss
        | Mnemonic::Vbroadcastsd
        | Mnemonic::Vpbroadcastb
        | Mnemonic::Vpbroadcastw
        | Mnemonic::Vpbroadcastd
        | Mnemonic::Vpbroadcastq => true,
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
        | Mnemonic::Vcvtdq2pd => one_lane,
        Mnemonic::Pshufd
        | Mnemonic::Vpshufd
        | Mnemonic::Shufps
        | Mnemonic::Vshufps
        | Mnemonic::Vpermilps => one_lane && selector(i).is_some_and(|s| s & UPPER_SINGLES == 0),
        Mnemonic::Shufpd | Mnemonic::Vshufpd | Mnemonic::Vpermilpd => {
            one_lane && selector(i).is_some_and(|s| s & UPPER_DOUBLES == 0)
        }
        _ => false,
    }
}

/// Tells whether an instruction [`uses`] does not model is known to take the
/// upper half of a vector register it names: it stores that half, or moves it
/// into a low quadword or a general register.
///
/// `movmskps` and `movmskpd` are left out, for compilers take the sign of one
/// scalar with them.
///
/// # Arguments
///
/// * `i` - The instruction.
fn uses_high(i: &Instruction) -> bool {
    match i.mnemonic() {
        Mnemonic::Unpckhps
        | Mnemonic::Unpckhpd
        | Mnemonic::Punpckhbw
        | Mnemonic::Punpckhwd
        | Mnemonic::Punpckhdq
        | Mnemonic::Punpckhqdq
        | Mnemonic::Movhlps
        | Mnemonic::Movhps
        | Mnemonic::Movhpd
        | Mnemonic::Haddps
        | Mnemonic::Haddpd
        | Mnemonic::Hsubps
        | Mnemonic::Hsubpd
        | Mnemonic::Dpps
        | Mnemonic::Dppd
        | Mnemonic::Psrldq
        | Mnemonic::Palignr
        | Mnemonic::Ptest
        | Mnemonic::Pmovmskb
        | Mnemonic::Vunpckhps
        | Mnemonic::Vunpckhpd
        | Mnemonic::Vpunpckhbw
        | Mnemonic::Vpunpckhwd
        | Mnemonic::Vpunpckhdq
        | Mnemonic::Vpunpckhqdq
        | Mnemonic::Vmovhlps
        | Mnemonic::Vmovhps
        | Mnemonic::Vmovhpd
        | Mnemonic::Vhaddps
        | Mnemonic::Vhaddpd
        | Mnemonic::Vhsubps
        | Mnemonic::Vhsubpd
        | Mnemonic::Vdpps
        | Mnemonic::Vdppd
        | Mnemonic::Vpsrldq
        | Mnemonic::Vpalignr
        | Mnemonic::Vptest
        | Mnemonic::Vpmovmskb => true,
        Mnemonic::Pshufd
        | Mnemonic::Vpshufd
        | Mnemonic::Shufps
        | Mnemonic::Vshufps
        | Mnemonic::Vpermilps => selector(i).is_some_and(|s| s & UPPER_SINGLES_DOWN != 0),
        Mnemonic::Shufpd | Mnemonic::Vshufpd | Mnemonic::Vpermilpd => {
            selector(i).is_some_and(|s| s & UPPER_DOUBLES_DOWN != 0)
        }
        Mnemonic::Pextrq | Mnemonic::Vpextrq => i.immediate8() & 1 != 0,
        Mnemonic::Pextrd | Mnemonic::Vpextrd | Mnemonic::Extractps | Mnemonic::Vextractps => {
            i.immediate8() & 2 != 0
        }
        Mnemonic::Pextrw | Mnemonic::Vpextrw => i.immediate8() & 4 != 0,
        Mnemonic::Pextrb | Mnemonic::Vpextrb => i.immediate8() & 8 != 0,
        _ => i.op0_kind() == OpKind::Memory && i.memory_size().size() >= XMM_BYTES,
    }
}

/// Returns what a scalar instruction leaves above the low quadword of the
/// vector register it writes.
///
/// A load clears those bits, a legacy form keeps the destination's, and a VEX
/// form takes its first source's.
///
/// # Arguments
///
/// * `i` - The instruction.
///
/// # Returns
///
/// The bits' flow, or `None` for an instruction that is no scalar one listed
/// here or writes no vector register.
fn scalar(i: &Instruction) -> Option<Flow> {
    let mn = i.mnemonic();
    let dst = bit(i, 0);
    let computes = result_width(mn).is_some()
        || matches!(
            mn,
            Mnemonic::Cmpss
                | Mnemonic::Cmpsd
                | Mnemonic::Roundss
                | Mnemonic::Roundsd
                | Mnemonic::Rcpss
                | Mnemonic::Rsqrtss
                | Mnemonic::Vcmpss
                | Mnemonic::Vcmpsd
                | Mnemonic::Vroundss
                | Mnemonic::Vroundsd
                | Mnemonic::Vrcpss
                | Mnemonic::Vrsqrtss
        );
    if dst == 0 || !computes {
        return None;
    }
    let loads = i.op1_kind() == OpKind::Memory
        && matches!(
            mn,
            Mnemonic::Movss | Mnemonic::Movsd | Mnemonic::Vmovss | Mnemonic::Vmovsd
        );
    let vex = i.encoding() != EncodingKind::Legacy;
    Some(Flow {
        at: i.ip(),
        scalar: if loads { 0 } else { dst },
        dst,
        sources: if vex { bit(i, 1) } else { 0 },
        writes: if vex || loads { dst } else { 0 },
        reads: 0,
    })
}

/// Returns what a blend by an immediate leaves above the low quadword of the
/// register it writes: the bits of the sources the immediate names there.
///
/// # Arguments
///
/// * `i` - The instruction.
///
/// # Returns
///
/// The bits' flow, or `None` for any other instruction and for a `ymm` one.
fn blend(i: &Instruction) -> Option<Flow> {
    let [doubles, singles, words] = BLEND_UPPER;
    let upper = match i.mnemonic() {
        Mnemonic::Blendpd | Mnemonic::Vblendpd => doubles,
        Mnemonic::Blendps | Mnemonic::Vblendps | Mnemonic::Vpblendd => singles,
        Mnemonic::Pblendw | Mnemonic::Vpblendw => words,
        _ => return None,
    };
    if !i.op0_register().is_xmm() {
        return None;
    }
    let second = i.op_count().checked_sub(2)?;
    let picked = selector(i)? & upper;
    let named = |op: u32, any: bool| if any { bit(i, op) } else { 0 };
    let dst = bit(i, 0);
    Some(Flow {
        at: i.ip(),
        dst,
        sources: named(second - 1, picked != upper) | named(second, picked != 0),
        writes: dst,
        ..Flow::default()
    })
}

/// Returns what an `insertps` leaves above the low quadword of its result.
///
/// These are the first source's lanes it neither replaces nor clears, and the
/// second's lane where the immediate moves an upper one.
///
/// # Arguments
///
/// * `i` - The instruction.
///
/// # Returns
///
/// The bits' flow, or `None` for any other instruction.
fn insert(i: &Instruction) -> Option<Flow> {
    if !matches!(i.mnemonic(), Mnemonic::Insertps | Mnemonic::Vinsertps) {
        return None;
    }
    let second = i.op_count().checked_sub(2)?;
    let select = selector(i)?;
    let cleared = select & INSERT_CLEARS;
    let to = 1u8 << ((select >> INSERT_TO_SHIFT) & INSERT_TO_LANES);
    let moved = if select & INSERT_FROM_UPPER != 0 && to & cleared == 0 {
        bit(i, second)
    } else {
        0
    };
    let kept = if INSERT_UPPER & !(cleared | to) != 0 {
        bit(i, second - 1)
    } else {
        0
    };
    let stays = to & INSERT_UPPER != 0;
    let dst = bit(i, 0);
    Some(Flow {
        at: i.ip(),
        dst,
        sources: kept | if stays { moved } else { 0 },
        writes: dst,
        reads: if stays { 0 } else { moved },
        ..Flow::default()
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
    if let Some(known) = scalar(i).or_else(|| blend(i)).or_else(|| insert(i)) {
        return Some(known);
    }
    let written = info.info(i).op0_access();
    let Some(modeled) = uses(i) else {
        let sources = (1..i.op_count()).fold(0, |all, op| all | bit(i, op));
        let kept = if written == OpAccess::Write { 0 } else { dst };
        flow.writes = dst & !kept;
        if uses_high(i) {
            let merges = i.mnemonic() == Mnemonic::Movhlps;
            flow.reads = sources | if merges { 0 } else { kept };
        } else if matches!(written, OpAccess::Read | OpAccess::CondRead) {
            return None;
        } else {
            flow.sources = sources;
        }
        return Some(flow);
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
    if zeroed || dst != 0 && written == OpAccess::Write {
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

    /// A lane-wise instruction reads the upper half where its result's is read,
    /// and one that only scalar code needs reads none.
    #[test]
    fn a_vector_instruction_passes_on_what_its_result_is_read_for() {
        let store = [0x0f, 0x11, 0x19]; // ASM: movups [rcx],xmm3
        let low = [0xf2, 0x0f, 0x11, 0x19]; // ASM: movsd [rcx],xmm3
        let lanewise: [&[u8]; 3] = [
            &[0x66, 0x0f, 0x51, 0xd9],             // ASM: sqrtpd xmm3,xmm1
            &[0x0f, 0x58, 0xd9],                   // ASM: addps xmm3,xmm1
            &[0xc4, 0xe3, 0x71, 0x4b, 0xda, 0x40], // ASM: vblendvpd xmm3,xmm1,xmm2,xmm4
        ];
        for work in lanewise {
            assert!(read(&[work, &store].concat()), "{work:x?}");
            assert!(!read(&[work, &low].concat()), "{work:x?}");
        }
        let picked: [(&[u8], bool); 9] = [
            (&[0x66, 0x0f, 0x3a, 0x0d, 0xd9, 0x01], false), // ASM: blendpd xmm3,xmm1,1
            (&[0x66, 0x0f, 0x3a, 0x0d, 0xd9, 0x02], true),  // ASM: blendpd xmm3,xmm1,2
            (&[0xc4, 0xe3, 0x71, 0x0d, 0xdc, 0x02], false), // ASM: vblendpd xmm3,xmm1,xmm4,2
            (&[0x66, 0x0f, 0x3a, 0x0c, 0xd9, 0x03], false), // ASM: blendps xmm3,xmm1,3
            (&[0x66, 0x0f, 0x3a, 0x0e, 0xd9, 0x10], true),  // ASM: pblendw xmm3,xmm1,0x10
            (&[0x66, 0x0f, 0x3a, 0x21, 0xd9, 0x10], false), // ASM: insertps xmm3,xmm1,0x10
            (&[0x66, 0x0f, 0x3a, 0x21, 0xd9, 0x90], true),  // ASM: insertps xmm3,xmm1,0x90
            (&[0xc4, 0xe3, 0x71, 0x21, 0xdc, 0x10], true),  // ASM: vinsertps xmm3,xmm1,xmm4,0x10
            (&[0xc4, 0xe3, 0x71, 0x21, 0xdc, 0x1c], false), // ASM: vinsertps xmm3,xmm1,xmm4,0x1c
        ];
        for (work, expected) in picked {
            assert_eq!(read(&[work, &store].concat()), expected, "{work:x?}");
        }
        let cases: [(&[u8], bool); 14] = [
            (&[0xc4, 0xe3, 0x79, 0x05, 0xd9, 0x01], true), // ASM: vpermilpd xmm3,xmm1,1
            (&[0xc4, 0xe3, 0x79, 0x04, 0xd9, 0x02], true), // ASM: vpermilps xmm3,xmm1,2
            (&[0xc5, 0xf9, 0xc5, 0xc1, 0x04], true),       // ASM: vpextrw eax,xmm1,4
            (&[0xc5, 0xf9, 0xc5, 0xc1, 0x03], false),      // ASM: vpextrw eax,xmm1,3
            (&[0x66, 0x0f, 0x3a, 0x14, 0xc8, 0x08], true), // ASM: pextrb eax,xmm1,8
            // ASM: vpermilps xmm1,xmm1,0; vmovups [rcx],xmm1
            (
                &[0xc4, 0xe3, 0x79, 0x04, 0xc9, 0x00, 0xc5, 0xf8, 0x11, 0x09],
                false,
            ),
            (&[0x66, 0x0f, 0x7c, 0xd9], true), // ASM: haddpd xmm3,xmm1
            (&[0x0f, 0x17, 0x09], true),       // ASM: movhps [rcx],xmm1
            (&[0x66, 0x0f, 0x70, 0xd9, 0xee], true), // ASM: pshufd xmm3,xmm1,0xee
            (&[0x66, 0x0f, 0x70, 0xd9, 0x55], false), // ASM: pshufd xmm3,xmm1,0x55
            (&[0x66, 0x0f, 0xe6, 0xd9], false), // ASM: cvttpd2dq xmm3,xmm1
            (&[0x66, 0x0f, 0x50, 0xc1], false), // ASM: movmskpd eax,xmm1
            (&[0x66, 0x0f, 0x3a, 0x0b, 0xd9, 0x03], false), // ASM: roundsd xmm3,xmm1,3
            // ASM: vbroadcastsd ymm1,xmm1; vmovupd [rcx],ymm1
            (
                &[0xc4, 0xe2, 0x7d, 0x19, 0xc9, 0xc5, 0xfd, 0x11, 0x09],
                false,
            ),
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
