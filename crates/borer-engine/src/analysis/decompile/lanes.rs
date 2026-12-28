//! Which vector registers a function only ever uses as a single.
//!
//! A legacy scalar single (`addss`, `cvtsi2ss`, `movss xmm, xmm`) replaces
//! the low 32 bits of its destination and keeps the bits above, so the
//! lifter spells it as a merge of the new lane into the old register,
//! `(v & 0xffffffff00000000) | (e & 0xffffffff)`: an integer operation on
//! a float's bits, which C cannot write and which leaves the register an
//! integer. When nothing in the function reads those kept bits, they are
//! dead and the register holds just the single.
//!
//! This is solved once over the whole function, flow-insensitively, like a
//! type: every instruction says how many low bits of each vector register
//! it reads (a single's 32, a double's 64, the whole register) and what it
//! writes there (a single, a double, a zero, anything else), and a copy or
//! a lane-wise operation between two registers joins them, since the bits
//! of one flow into the other. A register whose joined reads all stop at 32
//! bits needs nothing above its single ([`Lanes::read`]); one whose joined
//! writes are all singles or zeros holds a `float` wherever it is read
//! ([`Lanes::single`]). An instruction this does not know reads the whole of
//! every vector register it does not only write, and writes the whole of every
//! one it does not only read, so a guess never drops a bit something reads nor
//! calls an integer a float.
//!
//! The same reads say whose upper half the machine may read
//! ([`Lanes::reads_upper`]). A call counts there by what its convention
//! hands over in a vector register: a scalar alone, or a whole vector.
//! [`Lanes::uses_upper`] leaves calls out: most hand over a scalar all the
//! same.

use std::collections::BTreeSet;

use super::abi::Conv;
use crate::isa::x86::{
    FlowControl, Instruction, InstructionInfoFactory, Mnemonic, OpAccess, OpKind, Register,
};

/// Number of vector registers tracked, `xmm0` to `xmm31`.
const REGS: usize = 32;

/// Width in bits of the whole register: what an unknown access reads or
/// writes.
const WHOLE: u8 = 128;

/// The vector registers a call may pass arguments in, which it reads whole.
const CALL_ARGS: usize = 8;

/// The vector registers a call may change: the caller-saved ones of every
/// convention borer reads, which a callee leaves holding anything.
const CALL_CLOBBERS: usize = 16;

/// The vector registers solved over one function, a bit per register.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(super) struct Lanes {
    /// Bit `n` set when nothing reads `xmm{n}` above its low 32 bits.
    pub(super) read: u32,
    /// Bit `n` set when everything `xmm{n}` is given is a single or a zero.
    pub(super) single: u32,
    /// Bit `n` set when nothing reads `xmm{n}` above its low 64 bits, a
    /// call counted by its convention.
    lower: u32,
    /// Bit `n` set when no instruction of the function's own reads `xmm{n}`
    /// above its low 64 bits.
    unused: u32,
}

impl Lanes {
    /// Tells whether something in the function may read a register above
    /// its low 64 bits.
    ///
    /// Every instruction not modeled here reads whole what it uses, and a
    /// callee or a jump out of the function reads whole every register its
    /// convention may pass a vector in. A Microsoft x64 callee takes a
    /// vector by address ([`Conv::lone_params`]) and reads a scalar. A
    /// return reads the float the function returns.
    ///
    /// This is what the machine reads. The text may compute with more: an
    /// argument or a store of 64 bits can be written as an expression over
    /// a 128-bit value.
    ///
    /// # Arguments
    ///
    /// * `r` - The register.
    pub(super) fn reads_upper(self, r: Register) -> bool {
        index(r).is_none_or(|n| self.lower & (1 << n) == 0)
    }

    /// Tells whether an instruction of the function's own may read a register
    /// above its low 64 bits, whatever a callee may take.
    ///
    /// # Arguments
    ///
    /// * `r` - The register.
    pub(super) fn uses_upper(self, r: Register) -> bool {
        index(r).is_none_or(|n| self.unused & (1 << n) == 0)
    }
}

/// Solves the vector registers of a function.
///
/// # Arguments
///
/// * `code` - Each block's instructions.
/// * `ret_float` - The width in bits of the float the function returns in
///   `xmm0`, or `None` when it returns none there.
/// * `conv` - The calling convention.
pub(super) fn solve(code: &[Vec<Instruction>], ret_float: Option<u8>, conv: &Conv) -> Lanes {
    let starts: BTreeSet<u64> = code
        .iter()
        .filter_map(|b| b.first())
        .map(Instruction::ip)
        .collect();
    let (mut calls, mut leaves) = (false, false);
    let mut parent: [usize; REGS] = std::array::from_fn(|i| i);
    let mut read = [0u8; REGS];
    let mut written = [0u8; REGS];
    let mut info = InstructionInfoFactory::new();
    for i in code.iter().flatten() {
        match uses(i) {
            Some(us) => {
                for u in us {
                    match u {
                        Use::Read(r, w) => read[r] = read[r].max(w),
                        Use::Write(r, w) => written[r] = written[r].max(w),
                        Use::Join(a, b) => {
                            let (ra, rb) = (root(&parent, a), root(&parent, b));
                            parent[ra] = rb;
                        }
                    }
                }
            }
            None => {
                for u in info.info(i).used_registers() {
                    let Some(r) = index(u.register()) else {
                        continue;
                    };
                    if u.access() != OpAccess::Write {
                        read[r] = WHOLE;
                    }
                    if !matches!(u.access(), OpAccess::Read | OpAccess::CondRead) {
                        written[r] = WHOLE;
                    }
                }
            }
        }
        match i.flow_control() {
            FlowControl::Call | FlowControl::IndirectCall => {
                calls = true;
                for w in written.iter_mut().take(CALL_CLOBBERS) {
                    *w = WHOLE;
                }
            }
            FlowControl::Return => {
                if let Some(w) = ret_float {
                    read[0] = read[0].max(w);
                }
            }
            FlowControl::UnconditionalBranch
            | FlowControl::IndirectBranch
            | FlowControl::ConditionalBranch => {
                leaves |= !starts.contains(&i.near_branch_target());
            }
            FlowControl::Next
            | FlowControl::Interrupt
            | FlowControl::XbeginXabortXend
            | FlowControl::Exception => {}
        }
    }
    let handed = |mut read: [u8; REGS], hands: bool| {
        if hands {
            read.iter_mut().take(CALL_ARGS).for_each(|r| *r = WHOLE);
        }
        read
    };
    let mask = |of: &[u8; REGS], bits: u8| {
        let mut widest = [0u8; REGS];
        for (r, &width) in of.iter().enumerate() {
            let top = root(&parent, r);
            widest[top] = widest[top].max(width);
        }
        (0..REGS)
            .filter(|&r| widest[root(&parent, r)] <= bits)
            .fold(0u32, |m, r| m | (1 << r))
    };
    let seen = handed(read, (calls || leaves) && !conv.lone_params);
    Lanes {
        read: mask(&handed(read, calls), 32),
        single: mask(&written, 32),
        lower: mask(&seen, 64),
        unused: mask(&read, 64),
    }
}

/// Tells whether a function certainly takes a single in a vector register.
///
/// Every use of the register, up to where its bits 32 to 63 are overwritten,
/// has to be a scalar operation on its low 32 bits, and one has to read them.
/// Whole copies are followed. A structure of two singles travels in the same
/// 64 bits, so any other use says no: a shuffle, a mask, a store of more, an
/// unknown instruction, and a call, a branch or a return that may hand the
/// bits on.
///
/// # Arguments
///
/// * `code` - The instructions of the function's entry block.
/// * `r` - The register.
/// * `conv` - The calling convention.
pub(super) fn reads_single(
    code: impl Iterator<Item = Instruction>,
    r: Register,
    conv: &Conv,
) -> bool {
    let Some(param) = index(r) else {
        return false;
    };
    let (mut low, mut high) = (1u32 << param, 1u32 << param);
    let mut single = false;
    let mut factory = InstructionInfoFactory::new();
    for i in code {
        match i.flow_control() {
            FlowControl::Next => {}
            FlowControl::Return => {
                let results = if conv.lone_params { 0b01 } else { 0b11 };
                return single && high & results == 0;
            }
            _ => return false,
        }
        let (mn, n) = (i.mnemonic(), i.op_count());
        let holds = |held: u32, op: u32| reg(&i, op).is_some_and(|x| held & (1 << x) != 0);
        if source_width(mn) == Some(32) {
            let result = result_width(mn);
            let last_only = matches!(
                mn,
                Mnemonic::Movss
                    | Mnemonic::Vmovss
                    | Mnemonic::Sqrtss
                    | Mnemonic::Vsqrtss
                    | Mnemonic::Cvtss2sd
                    | Mnemonic::Vcvtss2sd
            );
            let reads = |op: u32| match result {
                Some(_) => op + 1 == n || !last_only && (n == 2 || op > 0),
                None => true,
            };
            single |= (0..n).any(|op| reads(op) && holds(low, op));
            if let (Some(width), Some(to)) = (result, reg(&i, 0)) {
                let keeps = width == 32 && holds(high, u32::from(n == 3));
                low &= !(1 << to);
                high = (high & !(1 << to)) | (u32::from(keeps) << to);
            }
        } else {
            let info = factory.info(&i);
            let replaced = info.op0_access() == OpAccess::Write;
            if let Some(&[Use::Join(to, from)]) = uses(&i).as_deref()
                && n == 2
                && replaced
            {
                for held in [&mut low, &mut high] {
                    *held = (*held & !(1 << to)) | (((*held >> from) & 1) << to);
                }
                continue;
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
            if high & read != 0 {
                return false;
            }
            low &= !written;
            high &= !written;
        }
        if high == 0 {
            return single;
        }
    }
    false
}

/// What one instruction does with a vector register.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Use {
    /// It reads the register's low bits, this many.
    Read(usize, u8),
    /// It writes the register with a value of this many bits: a single's
    /// 32, a double's 64, 0 for a zero, [`WHOLE`] for anything else.
    Write(usize, u8),
    /// The bits of one register flow into the other.
    Join(usize, usize),
}

/// Finds a register's representative.
///
/// # Arguments
///
/// * `parent` - Each register's parent in the union-find forest.
/// * `r` - The register.
///
/// # Returns
///
/// The root of its tree.
fn root(parent: &[usize; REGS], mut r: usize) -> usize {
    while let Some(&p) = parent.get(r).filter(|&&p| p != r) {
        r = p;
    }
    r
}

/// Returns a vector register's number, `xmm`, `ymm` or `zmm` alike.
///
/// # Arguments
///
/// * `r` - Any register.
///
/// # Returns
///
/// The number, or `None` for a register that is no vector register.
fn index(r: Register) -> Option<usize> {
    (r.is_xmm() || r.is_ymm() || r.is_zmm())
        .then(|| r.number())
        .filter(|&n| n < REGS)
}

/// Returns the vector register an operand names.
///
/// # Arguments
///
/// * `i` - The instruction.
/// * `op` - The operand's position.
fn reg(i: &Instruction, op: u32) -> Option<usize> {
    (i.op_kind(op) == OpKind::Register)
        .then(|| index(i.op_register(op)))
        .flatten()
}

/// Says what an instruction does with the vector registers it names.
///
/// A legacy scalar operation reads its source at the scalar's width and
/// keeps its destination's bits above the lane in the destination itself,
/// which reads nothing. The VEX form takes those bits from its first source
/// instead, which joins the two. A move to a vector register from memory or
/// a general register writes it whole; one out of a vector register reads
/// the bits it moves. A copy or a lane-wise logical operation between two
/// registers joins them, and with itself it zeroes or keeps the register.
///
/// # Arguments
///
/// * `i` - The instruction.
///
/// # Returns
///
/// The uses, or `None` for an instruction this does not model, which reads
/// and writes whole what it uses.
fn uses(i: &Instruction) -> Option<Vec<Use>> {
    let mn = i.mnemonic();
    let n = i.op_count();
    let regs: Vec<Option<usize>> = (0..n).map(|op| reg(i, op)).collect();
    let at = |op: usize| regs.get(op).copied().flatten();
    if regs.iter().all(Option::is_none) {
        return Some(Vec::new());
    }
    let reads = |from: usize, w: u8| -> Vec<Use> {
        (from..regs.len())
            .filter_map(|op| Some(Use::Read(at(op)?, w)))
            .collect()
    };
    let out = match mn {
        Mnemonic::Comiss
        | Mnemonic::Ucomiss
        | Mnemonic::Comisd
        | Mnemonic::Ucomisd
        | Mnemonic::Vcomiss
        | Mnemonic::Vucomiss
        | Mnemonic::Vcomisd
        | Mnemonic::Vucomisd
        | Mnemonic::Cvttss2si
        | Mnemonic::Cvtss2si
        | Mnemonic::Cvttsd2si
        | Mnemonic::Cvtsd2si
        | Mnemonic::Vcvttss2si
        | Mnemonic::Vcvtss2si
        | Mnemonic::Vcvttsd2si
        | Mnemonic::Vcvtsd2si => reads(0, source_width(mn)?),
        Mnemonic::Addss
        | Mnemonic::Subss
        | Mnemonic::Mulss
        | Mnemonic::Divss
        | Mnemonic::Minss
        | Mnemonic::Maxss
        | Mnemonic::Sqrtss
        | Mnemonic::Cvtss2sd
        | Mnemonic::Cvtsi2ss
        | Mnemonic::Cvtsi2sd
        | Mnemonic::Addsd
        | Mnemonic::Subsd
        | Mnemonic::Mulsd
        | Mnemonic::Divsd
        | Mnemonic::Minsd
        | Mnemonic::Maxsd
        | Mnemonic::Sqrtsd
        | Mnemonic::Cvtsd2ss
            if n == 2 =>
        {
            let mut us = vec![Use::Write(at(0)?, result_width(mn)?)];
            us.extend(reads(1, source_width(mn)?));
            us
        }
        Mnemonic::Vaddss
        | Mnemonic::Vsubss
        | Mnemonic::Vmulss
        | Mnemonic::Vdivss
        | Mnemonic::Vminss
        | Mnemonic::Vmaxss
        | Mnemonic::Vsqrtss
        | Mnemonic::Vcvtss2sd
        | Mnemonic::Vcvtsi2ss
        | Mnemonic::Vcvtsi2sd
        | Mnemonic::Vaddsd
        | Mnemonic::Vsubsd
        | Mnemonic::Vmulsd
        | Mnemonic::Vdivsd
        | Mnemonic::Vminsd
        | Mnemonic::Vmaxsd
        | Mnemonic::Vsqrtsd
        | Mnemonic::Vcvtsd2ss
        | Mnemonic::Vmovss
        | Mnemonic::Vmovsd
            if n == 3 =>
        {
            let (d, upper) = (at(0)?, at(1)?);
            let mut us = vec![Use::Join(d, upper), Use::Write(d, result_width(mn)?)];
            us.extend(reads(1, source_width(mn)?));
            us
        }
        Mnemonic::Movss | Mnemonic::Movsd | Mnemonic::Vmovss | Mnemonic::Vmovsd if n == 2 => {
            let w = result_width(mn)?;
            match (at(0), at(1)) {
                (Some(d), Some(s)) => vec![Use::Write(d, w), Use::Read(s, w)],
                (None, Some(s)) => vec![Use::Read(s, w)],
                (Some(d), None) => vec![Use::Write(d, w)],
                (None, None) => return None,
            }
        }
        Mnemonic::Movd | Mnemonic::Vmovd | Mnemonic::Movq | Mnemonic::Vmovq if n == 2 => {
            let w = if matches!(mn, Mnemonic::Movd | Mnemonic::Vmovd) {
                32
            } else {
                64
            };
            let mut us: Vec<Use> = at(1).map(|s| Use::Read(s, w)).into_iter().collect();
            us.extend(at(0).map(|d| Use::Write(d, WHOLE)));
            us
        }
        Mnemonic::Movaps
        | Mnemonic::Movapd
        | Mnemonic::Movups
        | Mnemonic::Movupd
        | Mnemonic::Movdqa
        | Mnemonic::Movdqu
        | Mnemonic::Vmovaps
        | Mnemonic::Vmovapd
        | Mnemonic::Vmovups
        | Mnemonic::Vmovupd
        | Mnemonic::Vmovdqa
        | Mnemonic::Vmovdqu
            if n == 2 =>
        {
            match (at(0), at(1)) {
                (Some(d), Some(s)) => vec![Use::Join(d, s)],
                (None, Some(s)) => vec![Use::Read(s, WHOLE)],
                (Some(d), None) => vec![Use::Write(d, WHOLE)],
                (None, None) => return None,
            }
        }
        Mnemonic::Xorps
        | Mnemonic::Xorpd
        | Mnemonic::Andps
        | Mnemonic::Andpd
        | Mnemonic::Andnps
        | Mnemonic::Andnpd
        | Mnemonic::Orps
        | Mnemonic::Orpd
        | Mnemonic::Pxor
        | Mnemonic::Pand
        | Mnemonic::Por
        | Mnemonic::Vxorps
        | Mnemonic::Vxorpd
        | Mnemonic::Vandps
        | Mnemonic::Vandpd
        | Mnemonic::Vandnps
        | Mnemonic::Vandnpd
        | Mnemonic::Vorps
        | Mnemonic::Vorpd
        | Mnemonic::Vpxor
        | Mnemonic::Vpand
        | Mnemonic::Vpor => {
            let d = at(0)?;
            let zero = matches!(
                mn,
                Mnemonic::Xorps
                    | Mnemonic::Xorpd
                    | Mnemonic::Pxor
                    | Mnemonic::Vxorps
                    | Mnemonic::Vxorpd
                    | Mnemonic::Vpxor
            ) && regs.iter().skip(1).all(|r| *r == Some(d));
            if zero {
                vec![Use::Write(d, 0)]
            } else {
                regs.iter()
                    .skip(1)
                    .flatten()
                    .map(|&s| Use::Join(d, s))
                    .collect()
            }
        }
        _ => return None,
    };
    Some(out)
}

/// Returns the width in bits a scalar instruction reads its vector source
/// at: a single's 32, a double's 64.
///
/// # Arguments
///
/// * `mn` - The mnemonic.
///
/// # Returns
///
/// The width, or `None` for a mnemonic that is no scalar operation.
fn source_width(mn: Mnemonic) -> Option<u8> {
    match mn {
        Mnemonic::Cvtss2sd | Mnemonic::Vcvtss2sd => Some(32),
        Mnemonic::Cvtsd2ss | Mnemonic::Vcvtsd2ss => Some(64),
        Mnemonic::Cvtsi2ss | Mnemonic::Cvtsi2sd | Mnemonic::Vcvtsi2ss | Mnemonic::Vcvtsi2sd => {
            Some(WHOLE)
        }
        Mnemonic::Comiss
        | Mnemonic::Ucomiss
        | Mnemonic::Vcomiss
        | Mnemonic::Vucomiss
        | Mnemonic::Cvttss2si
        | Mnemonic::Cvtss2si
        | Mnemonic::Vcvttss2si
        | Mnemonic::Vcvtss2si => Some(32),
        Mnemonic::Comisd
        | Mnemonic::Ucomisd
        | Mnemonic::Vcomisd
        | Mnemonic::Vucomisd
        | Mnemonic::Cvttsd2si
        | Mnemonic::Cvtsd2si
        | Mnemonic::Vcvttsd2si
        | Mnemonic::Vcvtsd2si => Some(64),
        _ => result_width(mn),
    }
}

/// Returns the width in bits of the float a scalar instruction writes to
/// its destination's low lane: a single's 32, a double's 64.
///
/// # Arguments
///
/// * `mn` - The mnemonic.
///
/// # Returns
///
/// The width, or `None` for a mnemonic that writes no scalar float.
fn result_width(mn: Mnemonic) -> Option<u8> {
    Some(match mn {
        Mnemonic::Addss
        | Mnemonic::Subss
        | Mnemonic::Mulss
        | Mnemonic::Divss
        | Mnemonic::Minss
        | Mnemonic::Maxss
        | Mnemonic::Sqrtss
        | Mnemonic::Cvtsd2ss
        | Mnemonic::Cvtsi2ss
        | Mnemonic::Movss
        | Mnemonic::Vaddss
        | Mnemonic::Vsubss
        | Mnemonic::Vmulss
        | Mnemonic::Vdivss
        | Mnemonic::Vminss
        | Mnemonic::Vmaxss
        | Mnemonic::Vsqrtss
        | Mnemonic::Vcvtsd2ss
        | Mnemonic::Vcvtsi2ss
        | Mnemonic::Vmovss => 32,
        Mnemonic::Addsd
        | Mnemonic::Subsd
        | Mnemonic::Mulsd
        | Mnemonic::Divsd
        | Mnemonic::Minsd
        | Mnemonic::Maxsd
        | Mnemonic::Sqrtsd
        | Mnemonic::Cvtss2sd
        | Mnemonic::Cvtsi2sd
        | Mnemonic::Movsd
        | Mnemonic::Vaddsd
        | Mnemonic::Vsubsd
        | Mnemonic::Vmulsd
        | Mnemonic::Vdivsd
        | Mnemonic::Vminsd
        | Mnemonic::Vmaxsd
        | Mnemonic::Vsqrtsd
        | Mnemonic::Vcvtss2sd
        | Mnemonic::Vcvtsi2sd
        | Mnemonic::Vmovsd => 64,
        _ => return None,
    })
}

#[cfg(test)]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
mod tests {
    use super::super::abi::{MS_X64, SYSV_X64};
    use super::{Conv, Lanes, Register, reads_single, solve};
    use crate::isa::x86::{Decoder, DecoderOptions};

    /// Solves one block of code at 0x1000.
    ///
    /// # Arguments
    ///
    /// * `code` - Its bytes.
    /// * `conv` - The calling convention.
    fn solved(code: &[u8], conv: &Conv) -> Lanes {
        let block = Decoder::with_ip(64, code, 0x1000, DecoderOptions::NONE)
            .into_iter()
            .collect();
        solve(&[block], None, conv)
    }

    /// A callee that may take a whole vector in a register reads the
    /// argument registers whole, reached by a call or by a jump out of the
    /// function.
    ///
    /// One handed scalars alone does not, and a jump inside the
    /// function hands over nothing.
    #[test]
    fn a_callee_reads_whole_what_its_convention_passes_whole() {
        let call = [0xe8, 0x00, 0x10, 0x00, 0x00]; // ASM: call 0x2005
        let leave = [0xe9, 0x00, 0x10, 0x00, 0x00]; // ASM: jmp 0x2005
        let stay = [0xeb, 0xfe]; // ASM: jmp 0x1000
        for code in [&call[..], &leave] {
            let sysv = solved(code, &SYSV_X64);
            assert!(sysv.reads_upper(Register::XMM0), "{code:x?}");
            assert!(!sysv.reads_upper(Register::XMM8), "{code:x?}");
            assert!(!sysv.uses_upper(Register::XMM0), "{code:x?}");
            let ms = solved(code, &MS_X64);
            assert!(!ms.reads_upper(Register::XMM0), "{code:x?}");
        }
        assert!(!solved(&stay, &SYSV_X64).reads_upper(Register::XMM0));
    }

    /// An instruction with no model here reads whole what it reads, and nothing
    /// of a register it only writes.
    #[test]
    fn a_packed_result_is_no_read_of_its_register() {
        let code = [
            0x0f, 0x51, 0xca, // ASM: sqrtps xmm1,xmm2
            0x0f, 0x58, 0xdc, // ASM: addps xmm3,xmm4
        ];
        let lanes = solved(&code, &MS_X64);
        assert!(!lanes.reads_upper(Register::XMM1));
        for r in [Register::XMM2, Register::XMM3, Register::XMM4] {
            assert!(lanes.reads_upper(r), "{r:?}");
        }
    }

    /// A parameter is a single where every use of it reads one, up to where
    /// it is overwritten.
    ///
    /// Two singles travel in the same register, so a mask, a shuffle or a
    /// return that may hand the second one on leaves the parameter open.
    #[test]
    fn a_single_is_taken_only_where_nothing_else_is_done_with_it() {
        let cases: [(&[u8], &Conv, bool); 9] = [
            // ASM: mulss xmm1,xmm1; ret
            (&[0xf3, 0x0f, 0x59, 0xc9, 0xc3], &MS_X64, true),
            (&[0xf3, 0x0f, 0x59, 0xc9, 0xc3], &SYSV_X64, false),
            // ASM: comiss xmm1,[rcx]; xorps xmm1,xmm1; jmp 0x1000
            (
                &[0x0f, 0x2f, 0x09, 0x0f, 0x57, 0xc9, 0xeb, 0xf8],
                &SYSV_X64,
                true,
            ),
            // ASM: comiss xmm1,[rcx]; jmp 0x1000
            (&[0x0f, 0x2f, 0x09, 0xeb, 0xfb], &MS_X64, false),
            // ASM: comiss xmm1,[rcx]; andps xmm1,[rcx]; ret
            (&[0x0f, 0x2f, 0x09, 0x0f, 0x54, 0x09, 0xc3], &MS_X64, false),
            // ASM: comiss xmm1,[rcx]; movshdup xmm2,xmm1; ret
            (
                &[0x0f, 0x2f, 0x09, 0xf3, 0x0f, 0x16, 0xd1, 0xc3],
                &MS_X64,
                false,
            ),
            // ASM: movaps xmm0,xmm1; addss xmm0,xmm0; ret
            (
                &[0x0f, 0x28, 0xc1, 0xf3, 0x0f, 0x58, 0xc0, 0xc3],
                &MS_X64,
                false,
            ),
            // ASM: movss xmm1,xmm2; movss [rcx],xmm1; ret
            (
                &[0xf3, 0x0f, 0x10, 0xca, 0xf3, 0x0f, 0x11, 0x09, 0xc3],
                &MS_X64,
                false,
            ),
            // ASM: cvtss2sd xmm1,xmm1; mulsd xmm1,xmm1; ret
            (
                &[0xf3, 0x0f, 0x5a, 0xc9, 0xf2, 0x0f, 0x59, 0xc9, 0xc3],
                &SYSV_X64,
                true,
            ),
        ];
        for (code, conv, single) in cases {
            let decoder = Decoder::with_ip(64, code, 0x1000, DecoderOptions::NONE);
            let shown = reads_single(decoder.into_iter(), Register::XMM1, conv);
            assert_eq!(shown, single, "{code:x?}");
        }
    }

    /// A read counts at its own width, and through a copy.
    #[test]
    fn an_upper_half_is_read_through_a_copy() {
        let double = [
            0x0f, 0x28, 0xc8, // ASM: movaps xmm1,xmm0
            0xf2, 0x0f, 0x11, 0x09, // ASM: movsd [rcx],xmm1
        ];
        assert!(!solved(&double, &MS_X64).reads_upper(Register::XMM0));
        let whole = [
            0x0f, 0x28, 0xc8, // ASM: movaps xmm1,xmm0
            0x0f, 0x11, 0x09, // ASM: movups [rcx],xmm1
        ];
        assert!(solved(&whole, &MS_X64).reads_upper(Register::XMM0));
        assert!(solved(&whole, &MS_X64).uses_upper(Register::XMM0));
    }
}
