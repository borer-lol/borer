//! Which scalar a function certainly takes in a vector register.

use std::collections::{BTreeMap, BTreeSet};

use super::{Use, index, reg, result_width, source_width, uses};
use crate::analysis::decompile::abi::Conv;
use crate::analysis::{BasicBlock, BlockTerm};
use crate::isa::x86::{
    FlowControl, Instruction, InstructionInfoFactory, Mnemonic, OpAccess, OpKind, Register,
};

/// Most instructions read for one parameter, a block read again counted again.
/// Past it there is no answer, or where only bits above a result are followed,
/// none on those.
const CODE_MAX: usize = 1024;

/// The bits of `xmm0`, the register a float or a pair of singles returns in.
const RESULT: u32 = 1;

/// The bits of `xmm1`, the register the second pair of four singles returns in.
const SECOND_RESULT: u32 = 1 << 1;

/// The scalar a function takes in a vector register.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::analysis::decompile) struct Taken {
    /// Its width, 32 or 64.
    pub bits: u8,
    /// Whether the code may read bits of the register above it, so that a
    /// caller holding a whole vector there may pass all of it.
    pub more: bool,
}

/// The registers a parameter is in, a bit each.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
struct Held {
    /// Those with its bits 0 to 31.
    low: u32,
    /// Those with its bits 32 to 63, all of [`Held::low`] among them.
    high: u32,
    /// Those of [`Held::high`] whose low single a scalar operation wrote and
    /// nothing read since.
    results: u32,
    /// Those with its bits 64 to 127, which a scalar operation on the register
    /// leaves in place.
    above: u32,
}

/// What an instruction shows of a parameter's width.
enum Shown {
    /// Nothing.
    Nothing,
    /// It reads a single.
    Single,
    /// It reads 64 bits as one scalar.
    Double,
    /// It may read bits 32 to 63.
    Open,
    /// It may read bits 64 to 127, of a register whose lower ones are replaced.
    Above,
}

/// What the scalar operations found so far read of a parameter.
#[derive(Debug, Clone, Copy, Default)]
struct Read {
    /// One reads a single.
    single: bool,
    /// One reads 64 bits.
    double: bool,
    /// Something may read more than they do ([`Taken::more`]).
    more: bool,
}

/// Returns the width of the scalar a function certainly takes in a vector
/// register.
///
/// A single is certain where every use of the register, up to where its bits 32
/// to 63 are replaced, is a scalar operation on its low 32 bits, and one reads
/// them. Whole copies are followed. A structure of two singles travels in the
/// same 64 bits, so any other use leaves the width open: a shuffle, a mask, a
/// store of more, an unknown instruction, a call or a jump that may hand the
/// bits on, and a return of a convention that returns such a pair in `xmm0`, or
/// two of them in `xmm0` and `xmm1`.
///
/// A single on one path and 64 bits on another leave it open as well: two
/// branches on one condition may keep the two apart in registers of their own.
///
/// A vector register may carry a whole vector under every convention
/// (`__vectorcall` passes them on Microsoft x64), so other work on it after a
/// read of 64 bits, or packed work on the bits a scalar result leaves above it,
/// is marked ([`Taken::more`]). A return is not, nor is a call or a jump out of
/// the function that hands on only what is above a result.
///
/// # Arguments
///
/// * `blocks` - The function's blocks, by address.
/// * `entry` - Its entry.
/// * `decode` - Decodes the instruction at an address.
/// * `r` - The register.
/// * `conv` - The calling convention.
///
/// # Returns
///
/// A single, 64 bits where a scalar operation or a `movq` reads them and nothing
/// found reads a single, or `None` where the code does not say.
pub(in crate::analysis::decompile) fn taken_width(
    blocks: &[BasicBlock],
    entry: u64,
    decode: impl Fn(u64) -> Option<Instruction>,
    r: Register,
    conv: &Conv,
) -> Option<Taken> {
    let mut read = Read::default();
    let followed = read.follow(blocks, entry, decode, 1u32 << index(r)?, conv);
    let bits = match (read.single, read.double) {
        (false, true) => 64,
        (true, false) => followed.map(|()| 32)?,
        (true, true) | (false, false) => return None,
    };
    Some(Taken {
        bits,
        more: read.more,
    })
}

impl Read {
    /// Records what a function's scalar operations read of a parameter.
    ///
    /// # Arguments
    ///
    /// * `blocks` - The function's blocks, by address.
    /// * `entry` - Its entry.
    /// * `decode` - Decodes the instruction at an address.
    /// * `param` - The parameter's register, its bit set.
    /// * `conv` - The calling convention.
    ///
    /// # Returns
    ///
    /// `None` where the code is not followed to its end, or does something
    /// else with the parameter's bits 32 to 63 before anything reads all 64.
    fn follow(
        &mut self,
        blocks: &[BasicBlock],
        entry: u64,
        decode: impl Fn(u64) -> Option<Instruction>,
        param: u32,
        conv: &Conv,
    ) -> Option<()> {
        let find = |at: u64| {
            let i = blocks.binary_search_by_key(&at, |b| b.start).ok()?;
            blocks.get(i)
        };
        let whole = Held {
            low: param,
            high: param,
            results: 0,
            above: param,
        };
        let mut entries = BTreeMap::from([(entry, whole)]);
        let mut pending = BTreeSet::from([entry]);
        let mut info = InstructionInfoFactory::new();
        let (mut left, mut left_above) = (CODE_MAX, CODE_MAX);
        while let Some(start) = pending.pop_first() {
            let block = find(start)?;
            let mut held = *entries.get(&start)?;
            let mut va = start;
            while va < block.end && held.any() {
                let budget = if held.high == 0 {
                    &mut left_above
                } else {
                    &mut left
                };
                let within = budget.checked_sub(1);
                *budget = within.unwrap_or(0);
                let Some(i) = within.and_then(|_| decode(va)) else {
                    self.more = true;
                    if held.high != 0 {
                        return None;
                    }
                    held = Held::default();
                    break;
                };
                match held.step(&i, &mut info, conv) {
                    Shown::Nothing => {}
                    Shown::Single => self.single = true,
                    Shown::Double => self.double = true,
                    Shown::Open if self.double => {
                        self.more |= i.flow_control() != FlowControl::Return;
                    }
                    Shown::Open => return None,
                    Shown::Above => self.more = true,
                }
                va = i.next_ip();
            }
            if !held.any() {
                continue;
            }
            let ways = match block.term {
                BlockTerm::Jmp | BlockTerm::Indirect | BlockTerm::Fall => 1,
                BlockTerm::Cond => 2,
                BlockTerm::Ret | BlockTerm::Call | BlockTerm::Invalid => 0,
            };
            let leaves = block.successors.len() < ways
                || block.successors.iter().any(|&next| find(next).is_none());
            if leaves && held.high != 0 {
                self.more = true;
                return None;
            }
            for &next in block.successors.iter().filter(|&&n| find(n).is_some()) {
                let known = entries.entry(next).or_default();
                let joined = Held {
                    low: known.low | held.low,
                    high: known.high | held.high,
                    results: known.results | held.results,
                    above: known.above | held.above,
                };
                if *known != joined {
                    *known = joined;
                    pending.insert(next);
                }
            }
        }
        Some(())
    }
}

impl Held {
    /// Tells whether any register still holds a part of the parameter that
    /// counts.
    fn any(self) -> bool {
        self.high | self.above != 0
    }

    /// Follows the parameter over one instruction.
    ///
    /// # Arguments
    ///
    /// * `i` - The instruction.
    /// * `info` - Reused instruction-info factory.
    /// * `conv` - The calling convention.
    ///
    /// # Returns
    ///
    /// What the instruction shows of the parameter's width.
    fn step(&mut self, i: &Instruction, info: &mut InstructionInfoFactory, conv: &Conv) -> Shown {
        let bits = |of: &[Register]| {
            of.iter()
                .filter_map(|r| index(*r))
                .fold(0u32, |all, n| all | 1 << n)
        };
        match i.flow_control() {
            FlowControl::Next => {}
            FlowControl::Return => {
                let returned = RESULT | (self.results & SECOND_RESULT);
                let pair = !conv.lone_params && self.high & returned != 0;
                self.forget(u32::MAX);
                return if pair { Shown::Open } else { Shown::Nothing };
            }
            FlowControl::Call | FlowControl::IndirectCall => {
                let handed = self.high & bits(conv.float_args) != 0;
                self.forget(bits(conv.volatile));
                return if handed { Shown::Open } else { Shown::Nothing };
            }
            FlowControl::UnconditionalBranch
            | FlowControl::ConditionalBranch
            | FlowControl::IndirectBranch
            | FlowControl::Interrupt
            | FlowControl::XbeginXabortXend
            | FlowControl::Exception => return Shown::Nothing,
        }
        match source_width(i.mnemonic()) {
            Some(width) => self.scalar(i, width),
            None => self.other(i, info),
        }
    }

    /// Forgets the parameter's bits in some registers.
    ///
    /// # Arguments
    ///
    /// * `registers` - A bit per register.
    fn forget(&mut self, registers: u32) {
        self.low &= !registers;
        self.high &= !registers;
        self.results &= !registers;
        self.above &= !registers;
    }

    /// Follows the parameter over a scalar operation.
    ///
    /// Its result replaces the low lane. The bits above a single come from the
    /// destination, or from the first source of a VEX form, but for those a
    /// load clears.
    ///
    /// # Arguments
    ///
    /// * `i` - The instruction.
    /// * `width` - The width it reads its source at ([`source_width`]).
    fn scalar(&mut self, i: &Instruction, width: u8) -> Shown {
        let (mn, n) = (i.mnemonic(), i.op_count());
        let named = |op: u32| reg(i, op).map_or(0, |x| 1u32 << x);
        let result = result_width(mn);
        let moves = matches!(
            mn,
            Mnemonic::Movss | Mnemonic::Vmovss | Mnemonic::Movsd | Mnemonic::Vmovsd
        );
        let last_only = moves
            || matches!(
                mn,
                Mnemonic::Sqrtss
                    | Mnemonic::Vsqrtss
                    | Mnemonic::Sqrtsd
                    | Mnemonic::Vsqrtsd
                    | Mnemonic::Cvtss2sd
                    | Mnemonic::Vcvtss2sd
                    | Mnemonic::Cvtsd2ss
                    | Mnemonic::Vcvtsd2ss
                    | Mnemonic::Cvtsi2ss
                    | Mnemonic::Vcvtsi2ss
                    | Mnemonic::Cvtsi2sd
                    | Mnemonic::Vcvtsi2sd
            );
        let read = (0..n)
            .filter(|&op| match result {
                Some(_) => op + 1 == n || !last_only && (n == 2 || op > 0),
                None => true,
            })
            .fold(0, |all, op| all | named(op));
        let shown = if width != 32 && self.high & read != 0 {
            Shown::Double
        } else if self.low & read != 0 {
            Shown::Single
        } else {
            Shown::Nothing
        };
        self.results &= !read;
        if let (Some(bits), Some(to)) = (result, reg(i, 0)) {
            let loads = moves && i.op1_kind() == OpKind::Memory;
            let kept = if loads { 0 } else { named(u32::from(n == 3)) };
            let keeps = bits == 32 && self.high & kept != 0;
            let above = self.above & kept != 0;
            self.forget(1 << to);
            self.above |= u32::from(above) << to;
            if keeps {
                self.high |= 1 << to;
                self.results |= 1 << to;
            }
        }
        shown
    }

    /// Follows the parameter over any other instruction: a whole copy, or one
    /// that may read bits 32 to 63 of what it names.
    ///
    /// # Arguments
    ///
    /// * `i` - The instruction.
    /// * `info` - Reused instruction-info factory.
    fn other(&mut self, i: &Instruction, info: &mut InstructionInfoFactory) -> Shown {
        let info = info.info(i);
        let replaced = info.op0_access() == OpAccess::Write;
        if let Some(&[Use::Join(to, from)]) = uses(i).as_deref()
            && i.op_count() == 2
            && replaced
        {
            for held in [
                &mut self.low,
                &mut self.high,
                &mut self.results,
                &mut self.above,
            ] {
                *held = (*held & !(1 << to)) | (((*held >> from) & 1) << to);
            }
            if to != from {
                self.results &= !(1 << from);
            }
            return Shown::Nothing;
        }
        let (mut read, mut changed) = (0, 0);
        for u in info.used_registers() {
            let bit = index(u.register()).map_or(0, |x| 1u32 << x);
            if u.access() != OpAccess::Write {
                read |= bit;
            }
            if !matches!(u.access(), OpAccess::Read | OpAccess::CondRead) {
                changed |= bit;
            }
        }
        let mn = i.mnemonic();
        let quad = matches!(mn, Mnemonic::Movq | Mnemonic::Vmovq);
        let shown = if self.high & read != 0 {
            if quad { Shown::Double } else { Shown::Open }
        } else if self.above & read != 0 && !quad && !matches!(mn, Mnemonic::Movd | Mnemonic::Vmovd)
        {
            Shown::Above
        } else {
            Shown::Nothing
        };
        self.forget(changed);
        shown
    }
}

#[cfg(test)]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
mod tests {
    use super::super::super::abi::{MS_X64, SYSV_X64};
    use super::{BasicBlock, BlockTerm, Conv, Register, taken_width};
    use crate::isa::x86::{Decoder, DecoderOptions};

    /// Returns the width taken in a register by blocks at 0x1000, where they
    /// read no more of it.
    ///
    /// # Arguments
    ///
    /// * `code` - Their bytes.
    /// * `blocks` - Each block's end, how it ends and the starts it goes to,
    ///   as offsets into `code`.
    /// * `r` - The register.
    /// * `conv` - The calling convention.
    fn width(
        code: &[u8],
        blocks: &[(u64, BlockTerm, &[u64])],
        r: Register,
        conv: &Conv,
    ) -> Option<u8> {
        let mut start = 0x1000;
        let blocks: Vec<_> = blocks
            .iter()
            .map(|&(end, term, next)| {
                let at = std::mem::replace(&mut start, 0x1000 + end);
                BasicBlock {
                    start: at,
                    end: start,
                    term,
                    successors: next.iter().map(|to| 0x1000 + to).collect(),
                }
            })
            .collect();
        let decode = |va: u64| {
            let at = usize::try_from(va - 0x1000).ok()?;
            let bytes = code.get(at..).filter(|b| !b.is_empty())?;
            Some(Decoder::with_ip(64, bytes, va, DecoderOptions::NONE).decode())
        };
        let taken = taken_width(&blocks, 0x1000, decode, r, conv)?;
        (!taken.more).then_some(taken.bits)
    }

    /// A parameter is a single where every use of it reads one, up to where
    /// it is overwritten.
    ///
    /// Two singles travel in the same register, so a mask, a shuffle, a call or
    /// a System V return that may hand the second one on leaves it open.
    #[test]
    fn a_single_is_taken_only_where_nothing_else_is_done_with_it() {
        let cases: [(&[u8], &Conv, Option<u8>); 14] = [
            // ASM: mulss xmm1,xmm1; ret
            (&[0xf3, 0x0f, 0x59, 0xc9, 0xc3], &MS_X64, Some(32)),
            (&[0xf3, 0x0f, 0x59, 0xc9, 0xc3], &SYSV_X64, None),
            // ASM: mulss xmm1,xmm1; movss [rcx],xmm1; ret
            (
                &[0xf3, 0x0f, 0x59, 0xc9, 0xf3, 0x0f, 0x11, 0x09, 0xc3],
                &SYSV_X64,
                Some(32),
            ),
            // ASM: movss [rcx],xmm1; sqrtsd xmm1,xmm2; ret
            (
                &[0xf3, 0x0f, 0x11, 0x09, 0xf2, 0x0f, 0x51, 0xca, 0xc3],
                &MS_X64,
                Some(32),
            ),
            // ASM: movss [rcx],xmm1; cvtsi2ss xmm1,eax; ret
            (
                &[0xf3, 0x0f, 0x11, 0x09, 0xf3, 0x0f, 0x2a, 0xc8, 0xc3],
                &MS_X64,
                Some(32),
            ),
            // ASM: movq rax,xmm1; ret
            (&[0x66, 0x48, 0x0f, 0x7e, 0xc8, 0xc3], &MS_X64, Some(64)),
            // ASM: comiss xmm1,[rcx]; andps xmm1,[rcx]; ret
            (&[0x0f, 0x2f, 0x09, 0x0f, 0x54, 0x09, 0xc3], &MS_X64, None),
            // ASM: comiss xmm1,[rcx]; movshdup xmm2,xmm1; ret
            (
                &[0x0f, 0x2f, 0x09, 0xf3, 0x0f, 0x16, 0xd1, 0xc3],
                &MS_X64,
                None,
            ),
            // ASM: movaps xmm0,xmm1; addss xmm0,xmm0; ret
            (
                &[0x0f, 0x28, 0xc1, 0xf3, 0x0f, 0x58, 0xc0, 0xc3],
                &SYSV_X64,
                None,
            ),
            (
                &[0x0f, 0x28, 0xc1, 0xf3, 0x0f, 0x58, 0xc0, 0xc3],
                &MS_X64,
                Some(32),
            ),
            // ASM: movss xmm1,xmm2; movss [rcx],xmm1; ret
            (
                &[0xf3, 0x0f, 0x10, 0xca, 0xf3, 0x0f, 0x11, 0x09, 0xc3],
                &MS_X64,
                None,
            ),
            // ASM: cvtss2sd xmm1,xmm1; mulsd xmm1,xmm1; ret
            (
                &[0xf3, 0x0f, 0x5a, 0xc9, 0xf2, 0x0f, 0x59, 0xc9, 0xc3],
                &SYSV_X64,
                Some(32),
            ),
            (&[0xf2, 0x0f, 0x59, 0xc9, 0xc3], &MS_X64, Some(64)), // ASM: mulsd xmm1,xmm1; ret
            (&[0x66, 0x0f, 0x7e, 0xc8, 0xc3], &MS_X64, None),     // ASM: movd eax,xmm1; ret
        ];
        for (code, conv, taken) in cases {
            let end = u64::try_from(code.len()).unwrap_or_default();
            let shown = width(code, &[(end, BlockTerm::Ret, &[])], Register::XMM1, conv);
            assert_eq!(shown, taken, "{code:x?}");
        }
    }

    /// A load replaces the whole parameter, and a return hands on only what is
    /// left of it in `xmm0`, under a convention that returns a pair there.
    ///
    /// Packed work after a read of 64 bits may read a vector passed whole, also
    /// where a scalar result replaced its low half.
    #[test]
    fn a_return_hands_on_what_no_load_replaced() {
        let spilled = [
            0xf3, 0x0f, 0x11, 0x44, 0x24, 0x08, // ASM: movss [rsp+8],xmm0
            0xf3, 0x0f, 0x10, 0x44, 0x24, 0x08, // ASM: movss xmm0,[rsp+8]
            0xf3, 0x0f, 0x59, 0x44, 0x24, 0x08, // ASM: mulss xmm0,[rsp+8]
            0xc3, // ASM: ret
        ];
        let scaled = [0xf3, 0x0f, 0x59, 0x01, 0xc3]; // ASM: mulss xmm0,[rcx]; ret
        let stored = [0xf2, 0x0f, 0x11, 0x01, 0xc3]; // ASM: movsd [rcx],xmm0; ret
        // ASM: movsd [rcx],xmm0; addpd xmm0,xmm0; ret
        let packed = [0xf2, 0x0f, 0x11, 0x01, 0x66, 0x0f, 0x58, 0xc0, 0xc3];
        // ASM: mulsd xmm0,xmm0; addpd xmm0,xmm0; ret
        let squared = [0xf2, 0x0f, 0x59, 0xc0, 0x66, 0x0f, 0x58, 0xc0, 0xc3];
        let cases: [(&[u8], u64, &Conv, Option<u8>); 9] = [
            (&spilled, 19, &MS_X64, Some(32)),
            (&spilled, 19, &SYSV_X64, Some(32)),
            (&scaled, 5, &MS_X64, Some(32)),
            (&scaled, 5, &SYSV_X64, None),
            (&stored, 5, &SYSV_X64, Some(64)),
            (&packed, 9, &MS_X64, None),
            (&packed, 9, &SYSV_X64, None),
            (&squared, 9, &MS_X64, None),
            (&squared, 9, &SYSV_X64, None),
        ];
        for (code, end, conv, taken) in cases {
            let shown = width(code, &[(end, BlockTerm::Ret, &[])], Register::XMM0, conv);
            assert_eq!(shown, taken, "{code:x?}");
        }
    }

    /// Every way through the function counts, and one that leaves it with the
    /// parameter hands the parameter on.
    ///
    /// `comiss xmm1,[rcx]` and `movsd [rcx],xmm1` lie on one path, so the
    /// parameter holds 64 bits there. That precision is given up: the width is
    /// open wherever both widths are read.
    #[test]
    fn a_single_is_followed_through_branches() {
        let mut code = vec![
            0x0f, 0x2f, 0x09, // ASM: comiss xmm1,[rcx]
            0x76, 0x04, // ASM: jbe 0x1009
            0xf3, 0x0f, 0x11, 0x09, // ASM: movss [rcx],xmm1
            0xc3, // ASM: ret
        ];
        let test = (5, BlockTerm::Cond, &[5, 9][..]);
        let ret = (10, BlockTerm::Ret, &[][..]);
        let shown = |code: &[u8], blocks: &[_]| width(code, blocks, Register::XMM1, &MS_X64);
        let blocks = [test, (9, BlockTerm::Fall, &[9]), ret];
        assert_eq!(shown(&code, &blocks), Some(32));
        let looped = [test, (9, BlockTerm::Fall, &[0]), ret];
        assert_eq!(shown(&code, &looped), Some(32));
        let left = [(5, BlockTerm::Cond, &[5][..]), blocks[1], ret];
        assert_eq!(shown(&code, &left), None);
        code[5] = 0xf2; // ASM: movsd [rcx],xmm1
        assert_eq!(shown(&code, &blocks), None);
        code[0..3].copy_from_slice(&[0x48, 0x85, 0xc9]); // ASM: test rcx,rcx
        assert_eq!(shown(&code, &blocks), Some(64));
    }

    /// A single in a block after a read of 64 bits leaves the width open, also
    /// where a System V return between them may hand the parameter on.
    #[test]
    fn a_single_and_a_double_leave_the_width_open() {
        let code = [
            0x48, 0x85, 0xc9, // ASM: test rcx,rcx
            0x74, 0x05, // ASM: je 0x100a
            0xf2, 0x0f, 0x11, 0x01, // ASM: movsd [rcx],xmm0
            0xc3, // ASM: ret
            0xf3, 0x0f, 0x11, 0x02, // ASM: movss [rdx],xmm0
            0xc3, // ASM: ret
        ];
        let blocks = [
            (5, BlockTerm::Cond, &[5, 10][..]),
            (10, BlockTerm::Ret, &[][..]),
            (15, BlockTerm::Ret, &[][..]),
        ];
        for conv in [&MS_X64, &SYSV_X64] {
            assert_eq!(width(&code, &blocks, Register::XMM0, conv), None);
        }
    }

    /// A call takes the registers its convention passes floats in, and leaves
    /// a copy in one it preserves. What is above a result it is handed says
    /// nothing.
    #[test]
    fn a_call_may_take_the_parameter() {
        let copied = [
            0x0f, 0x28, 0xf1, // ASM: movaps xmm6,xmm1
            0x0f, 0x57, 0xc9, // ASM: xorps xmm1,xmm1
            0xe8, 0x00, 0x00, 0x00, 0x00, // ASM: call 0x100b
            0xf3, 0x0f, 0x11, 0x31, // ASM: movss [rcx],xmm6
            0xc3, // ASM: ret
        ];
        let blocks = [
            (11, BlockTerm::Call, &[11][..]),
            (16, BlockTerm::Ret, &[][..]),
        ];
        let shown = |code: &[u8]| width(code, &blocks, Register::XMM1, &MS_X64);
        assert_eq!(shown(&copied), Some(32));
        let mut live = copied;
        live[5] = 0xd2; // ASM: xorps xmm2,xmm2
        assert_eq!(shown(&live), None);
        let converted = [
            0xf3, 0x0f, 0x5a, 0xc9, // ASM: cvtss2sd xmm1,xmm1
            0xe8, 0x00, 0x00, 0x00, 0x00, // ASM: call 0x1009
            0xc3, // ASM: ret
        ];
        let blocks = [
            (9, BlockTerm::Call, &[9][..]),
            (10, BlockTerm::Ret, &[][..]),
        ];
        assert_eq!(
            width(&converted, &blocks, Register::XMM1, &MS_X64),
            Some(32)
        );
    }
}
