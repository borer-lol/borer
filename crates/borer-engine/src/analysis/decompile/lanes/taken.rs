//! Which scalar a function certainly takes in a vector register.

use std::collections::{BTreeMap, BTreeSet};

use super::{Use, index, reg, result_width, source_width, uses};
use crate::analysis::decompile::abi::Conv;
use crate::analysis::{BasicBlock, BlockTerm};
use crate::isa::x86::{
    FlowControl, Instruction, InstructionInfoFactory, Mnemonic, OpAccess, OpKind, Register,
};

/// Most instructions read for one parameter, a block read again counted again.
/// Past it there is no answer.
const CODE_MAX: usize = 1024;

/// The bits of `xmm0`, the register a float or a pair of singles returns in.
const RESULT: u32 = 1;

/// The registers a parameter is in, a bit each.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Held {
    /// Those with its bits 0 to 31.
    low: u32,
    /// Those with its bits 32 to 63, all of [`Held::low`] among them.
    high: u32,
}

/// What an instruction shows of a parameter's width.
enum Shown {
    /// Nothing.
    Nothing,
    /// It reads a single.
    Single,
    /// It may read bits 32 to 63: as a double's where a width is given.
    More(Option<u8>),
}

/// Returns the width of the scalar a function certainly takes in a vector
/// register.
///
/// A single is certain where every use of the register, up to where its bits 32
/// to 63 are replaced, is a scalar operation on its low 32 bits, and one reads
/// them. Whole copies are followed. A structure of two singles travels in the
/// same 64 bits, so any other use leaves the width open: a shuffle, a mask, a
/// store of more, an unknown instruction, a call or a jump that may hand the
/// bits on, and a return of a convention that returns such a pair.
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
/// 32, 64 where a scalar operation reads a double first, or `None` where the
/// code does not say.
pub(in crate::analysis::decompile) fn taken_width(
    blocks: &[BasicBlock],
    entry: u64,
    decode: impl Fn(u64) -> Option<Instruction>,
    r: Register,
    conv: &Conv,
) -> Option<u8> {
    let find = |at: u64| {
        let i = blocks.binary_search_by_key(&at, |b| b.start).ok()?;
        blocks.get(i)
    };
    let param = 1u32 << index(r)?;
    let whole = Held {
        low: param,
        high: param,
    };
    let mut entries = BTreeMap::from([(entry, whole)]);
    let mut pending = BTreeSet::from([entry]);
    let mut info = InstructionInfoFactory::new();
    let (mut single, mut left) = (false, CODE_MAX);
    while let Some(start) = pending.pop_first() {
        let block = find(start)?;
        let mut held = *entries.get(&start)?;
        let mut va = start;
        while va < block.end && held.high != 0 {
            left = left.checked_sub(1)?;
            let i = decode(va)?;
            match held.step(&i, &mut info, conv) {
                Shown::Nothing => {}
                Shown::Single => single = true,
                Shown::More(width) => return width,
            }
            va = i.next_ip();
        }
        if held.high == 0 {
            continue;
        }
        let ways = match block.term {
            BlockTerm::Jmp | BlockTerm::Indirect | BlockTerm::Fall => 1,
            BlockTerm::Cond => 2,
            BlockTerm::Ret | BlockTerm::Call | BlockTerm::Invalid => 0,
        };
        if block.successors.len() < ways {
            return None;
        }
        for &next in &block.successors {
            find(next)?;
            let known = entries.entry(next).or_insert(Held { low: 0, high: 0 });
            let joined = Held {
                low: known.low | held.low,
                high: known.high | held.high,
            };
            if *known != joined {
                *known = joined;
                pending.insert(next);
            }
        }
    }
    single.then_some(32)
}

impl Held {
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
                let pair = !conv.lone_params && self.high & RESULT != 0;
                self.forget(u32::MAX);
                return if pair {
                    Shown::More(None)
                } else {
                    Shown::Nothing
                };
            }
            FlowControl::Call | FlowControl::IndirectCall => {
                if self.high & bits(conv.float_args) != 0 {
                    return Shown::More(None);
                }
                self.forget(bits(conv.volatile));
                return Shown::Nothing;
            }
            FlowControl::UnconditionalBranch
            | FlowControl::ConditionalBranch
            | FlowControl::IndirectBranch
            | FlowControl::Interrupt
            | FlowControl::XbeginXabortXend
            | FlowControl::Exception => return Shown::Nothing,
        }
        if source_width(i.mnemonic()) == Some(32) {
            self.single(i)
        } else {
            self.other(i, info)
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
    }

    /// Follows the parameter over a scalar operation that reads singles.
    ///
    /// Its result replaces the low 32 bits. The bits above come from the
    /// destination, or from the first source of a VEX form, but for a double's
    /// and those a load clears.
    ///
    /// # Arguments
    ///
    /// * `i` - The instruction.
    fn single(&mut self, i: &Instruction) -> Shown {
        let (mn, n) = (i.mnemonic(), i.op_count());
        let holds = |held: u32, op: u32| reg(i, op).is_some_and(|x| held & (1 << x) != 0);
        let result = result_width(mn);
        let moves = matches!(mn, Mnemonic::Movss | Mnemonic::Vmovss);
        let last_only = moves
            || matches!(
                mn,
                Mnemonic::Sqrtss | Mnemonic::Vsqrtss | Mnemonic::Cvtss2sd | Mnemonic::Vcvtss2sd
            );
        let reads = |op: u32| match result {
            Some(_) => op + 1 == n || !last_only && (n == 2 || op > 0),
            None => true,
        };
        let single = (0..n).any(|op| reads(op) && holds(self.low, op));
        if let (Some(width), Some(to)) = (result, reg(i, 0)) {
            let loads = moves && i.op1_kind() == OpKind::Memory;
            let keeps = width == 32 && !loads && holds(self.high, u32::from(n == 3));
            self.forget(1 << to);
            self.high |= u32::from(keeps) << to;
        }
        if single {
            Shown::Single
        } else {
            Shown::Nothing
        }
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
            for held in [&mut self.low, &mut self.high] {
                *held = (*held & !(1 << to)) | (((*held >> from) & 1) << to);
            }
            return Shown::Nothing;
        }
        let (mut read, mut written) = (0, 0);
        for u in info.used_registers() {
            let bit = index(u.register()).map_or(0, |x| 1u32 << x);
            if u.access() == OpAccess::Write {
                written |= bit;
            } else {
                read |= bit;
            }
        }
        if self.high & read != 0 {
            let width = source_width(i.mnemonic()).filter(|w| *w == 64);
            return Shown::More(width);
        }
        self.forget(written);
        Shown::Nothing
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

    /// Returns the width taken in a register by blocks at 0x1000.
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
        taken_width(&blocks, 0x1000, decode, r, conv)
    }

    /// A parameter is a single where every use of it reads one, up to where
    /// it is overwritten.
    ///
    /// Two singles travel in the same register, so a mask, a shuffle, a call or
    /// a System V return that may hand the second one on leaves it open.
    #[test]
    fn a_single_is_taken_only_where_nothing_else_is_done_with_it() {
        let cases: [(&[u8], &Conv, Option<u8>); 9] = [
            // ASM: mulss xmm1,xmm1; ret
            (&[0xf3, 0x0f, 0x59, 0xc9, 0xc3], &MS_X64, Some(32)),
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
    #[test]
    fn a_return_hands_on_what_no_load_replaced() {
        let spilled = [
            0xf3, 0x0f, 0x11, 0x44, 0x24, 0x08, // ASM: movss [rsp+8],xmm0
            0xf3, 0x0f, 0x10, 0x44, 0x24, 0x08, // ASM: movss xmm0,[rsp+8]
            0xf3, 0x0f, 0x59, 0x44, 0x24, 0x08, // ASM: mulss xmm0,[rsp+8]
            0xc3, // ASM: ret
        ];
        let scaled = [0xf3, 0x0f, 0x59, 0x01, 0xc3]; // ASM: mulss xmm0,[rcx]; ret
        let cases: [(&[u8], u64, &Conv, Option<u8>); 4] = [
            (&spilled, 19, &MS_X64, Some(32)),
            (&spilled, 19, &SYSV_X64, Some(32)),
            (&scaled, 5, &MS_X64, Some(32)),
            (&scaled, 5, &SYSV_X64, None),
        ];
        for (code, end, conv, taken) in cases {
            let shown = width(code, &[(end, BlockTerm::Ret, &[])], Register::XMM0, conv);
            assert_eq!(shown, taken, "{code:x?}");
        }
    }

    /// Every way through the function counts, and one that leaves it with the
    /// parameter hands the parameter on.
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
        assert_eq!(shown(&code, &blocks), Some(64));
    }

    /// A call takes the registers its convention passes floats in, and leaves
    /// a copy in one it preserves.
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
    }
}
