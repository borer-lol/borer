//! The registers of the words without a model ([`super::Op::Unknown`]), read
//! from the encoding class each is in.
//!
//! A class is one of the Arm architecture's encoding tables: the layout of
//! its register fields is fixed whether or not the engine computes what the
//! instruction does. A call to a hypervisor or a monitor (`hvc`, `smc`) names
//! what the calling convention of ARM firmware passes and returns.
//!
//! A word of no class known here names nothing, which says only that the
//! engine knows no register of it. Most such words are unallocated, but some
//! are instructions: of the vector extension of M-profile cores only the
//! transfers, reductions and generators that write a core register are known,
//! not the vector registers of any, nor the core register an operation of a
//! vector and a scalar reads.

use super::arm::{bit, reg};
use super::vfp::{self, vreg};
use super::{Insn, LR, Mode, PC, Reg, Registers, listed, run};

/// The coprocessor number of the VFP instructions on half precision.
const HALF: u32 = 9;

/// Builds the registers of one instruction.
///
/// # Arguments
///
/// * `reads` - The registers read.
/// * `writes` - The registers written.
fn uses<const R: usize, const W: usize>(reads: [Reg; R], writes: [Reg; W]) -> Registers {
    Registers {
        reads: reads.to_vec(),
        writes: writes.to_vec(),
        ..Registers::default()
    }
}

/// The two registers of a doubleword: the one the field at `at` names and
/// the next, the program counter standing for one past it.
///
/// # Arguments
///
/// * `w` - The word.
/// * `at` - The field's lowest bit.
fn pair(w: u32, at: u32) -> [Reg; 2] {
    let next = (((w >> at) & 0xf) + 1).min(0xf);
    [reg(w, at), reg(next, 0)]
}

/// Returns the registers an instruction decoded as [`super::Op::Unknown`]
/// reads and writes, the program counter among them where a field names it.
///
/// # Arguments
///
/// * `i` - The instruction.
///
/// # Returns
///
/// The registers, none for a word of no known class.
pub(super) fn registers(i: &Insn) -> Registers {
    if calls_firmware(i) {
        return firmware_call();
    }
    if (i.word >> 26) & 3 == 3 && (i.word >> 8) & 0xf == HALF {
        return half(i);
    }
    match i.mode {
        Mode::Arm => arm(i.word),
        Mode::Thumb => thumb(i.word),
    }
}

/// The registers of a VFP instruction on half precision: those of the same
/// instruction on singles, whose fields it shares.
///
/// Of the transfers only the load and the store of one register at an offset
/// exist on halves. A block or a pair of them is no instruction and names
/// nothing.
///
/// # Arguments
///
/// * `i` - The instruction, of coprocessor [`HALF`].
fn half(i: &Insn) -> Registers {
    /// What turns coprocessor 9 into 10, the singles'.
    const TO_SINGLE: u32 = 0x300;
    let transfer = (i.word >> 25) & 7 == 6;
    if transfer && (!bit(i.word, 24) || bit(i.word, 21)) {
        return Registers::default();
    }
    let word = i.word ^ TO_SINGLE;
    Insn {
        op: vfp::decode(word),
        word,
        ..*i
    }
    .registers()
}

/// Tells whether an instruction decoded as [`super::Op::Unknown`] calls a
/// hypervisor or a monitor (`hvc`, `smc`).
///
/// # Arguments
///
/// * `i` - The instruction.
pub(super) fn calls_firmware(i: &Insn) -> bool {
    let (fixed, call) = match i.mode {
        Mode::Arm => (0x0fd0_00f0, 0x0140_0070),
        Mode::Thumb => (0xffe0_f000, 0xf7e0_8000),
    };
    i.word & fixed == call
}

/// The registers of a call to a hypervisor or a monitor.
///
/// The convention of ARM firmware passes the function's number in `r0`, its
/// arguments from `r1` up, and hands results back in `r0` to `r3`. Which
/// arguments a function takes, the call does not say.
fn firmware_call() -> Registers {
    /// The registers it passes and hands back.
    const PASSED: [Reg; 4] = [Reg::R(0), Reg::R(1), Reg::R(2), Reg::R(3)];
    let [_, arguments @ ..] = PASSED;
    Registers {
        unsure: arguments.to_vec(),
        ..uses(PASSED, PASSED)
    }
}

/// The registers of an A32 word.
///
/// # Arguments
///
/// * `w` - The word.
fn arm(w: u32) -> Registers {
    match (w >> 25) & 7 {
        0 if bit(w, 4) && bit(w, 7) => arm_extra(w),
        0 => arm_misc(w),
        3 => arm_media(w),
        4 => arm_banked_block(w),
        6 | 7 => coprocessor(w),
        _ => Registers::default(),
    }
}

/// `umaal`, `swp`, the doubleword exclusives, and the halfword, signed and
/// dual transfers whose reserved bits or register pair are not allowed.
///
/// A processor may run such a transfer as if they were, so it names what
/// the transfer would.
///
/// # Arguments
///
/// * `w` - The word.
fn arm_extra(w: u32) -> Registers {
    let (rn, rt, rs, rm) = (reg(w, 16), reg(w, 12), reg(w, 8), reg(w, 0));
    match ((w >> 5) & 3, (w >> 20) & 0x1f) {
        (0, 0x04) => uses([rm, rs, rt, rn], [rt, rn]),
        (0, 0x10 | 0x14) => uses([rn, rm], [rt]),
        (0, 0x1a) => {
            let [low, high] = pair(w, 0);
            uses([rn, low, high], [rt])
        }
        (0, 0x1b) => uses([rn], pair(w, 12)),
        (0, _) => Registers::default(),
        (kind, _) => {
            let dual = !bit(w, 20) && kind >= 2;
            let data = if dual { pair(w, 12) } else { [rt, rt] };
            let mut r = uses([rn], []);
            if !bit(w, 22) {
                r.reads.push(rm);
            }
            if bit(w, 20) || kind == 2 {
                r.writes.extend(data);
            } else {
                r.reads.extend(data);
            }
            r.write_back((!bit(w, 24) || bit(w, 21)).then_some(rn));
            r
        }
    }
}

/// The status register moves, `bxj`, `crc32`, the saturating additions, the
/// halfword multiplies, `hvc` and `smc` of the miscellaneous space.
///
/// # Arguments
///
/// * `w` - The word.
fn arm_misc(w: u32) -> Registers {
    let (hi, lo, rs, rm) = (reg(w, 16), reg(w, 12), reg(w, 8), reg(w, 0));
    match ((w >> 4) & 0xf, (w >> 21) & 3) {
        (0, 0 | 2) => uses([], [lo]),
        (0, _) | (2, 1) => uses([rm], []),
        (4 | 5, _) => uses([hi, rm], [lo]),
        (8 | 0xc, 1) => uses([rm, rs, lo], [hi]),
        (0xa | 0xe, 1) => uses([rm, rs], [hi]),
        (8 | 0xa | 0xc | 0xe, 2) => uses([rm, rs, lo, hi], [lo, hi]),
        _ => Registers::default(),
    }
}

/// The media space: the parallel additions, `pkhbt`, `sel`, the halfword
/// extensions and saturations, the dual multiplies, `smmls` and `usad8`.
///
/// An accumulator field of `pc` stands for none.
///
/// # Arguments
///
/// * `w` - The word.
fn arm_media(w: u32) -> Registers {
    let (hi, lo, rs, rm) = (reg(w, 16), reg(w, 12), reg(w, 8), reg(w, 0));
    match ((w >> 20) & 0x1f, (w >> 5) & 7) {
        (1..=3 | 5..=7, 0..=4 | 7) | (8, 0 | 2..=6) | (0xc, 3) => uses([hi, rm], [lo]),
        (0xa | 0xe, 1) => uses([rm], [lo]),
        (0x1c | 0x1d, 0 | 4) => uses([lo, rm], [lo]),
        (0x10, 0..=3) | (0x11 | 0x13 | 0x18, 0) | (0x15, 1 | 6 | 7) => uses([rm, rs, lo], [hi]),
        (0x14, 0..=3) => uses([rm, rs, lo, hi], [lo, hi]),
        _ => Registers::default(),
    }
}

/// The block transfers of the user-mode registers and the exception return
/// (`ldm sp!, {r0, pc}^`).
///
/// The user-mode stack pointer and link register are banked apart from the
/// current ones, which only the exception return loads.
///
/// # Arguments
///
/// * `w` - The word.
fn arm_banked_block(w: u32) -> Registers {
    /// The registers of a list every mode but `FIQ` shares, `r0` to `r12`.
    const SHARED: u16 = 0x1fff;
    let regs = u16::try_from(w & 0xffff).unwrap_or(0);
    let returns = bit(w, 20) && bit(w, 15);
    let data = listed(if returns { regs } else { regs & SHARED });
    let mut r = uses([reg(w, 16)], []);
    if bit(w, 20) {
        r.writes.extend(data);
    } else {
        r.reads.extend(data);
    }
    r.write_back(bit(w, 21).then_some(reg(w, 16)));
    r
}

/// The registers of a T32 instruction.
///
/// `srs` stores the link register through the stack pointer of the mode it
/// names, not the current one.
///
/// # Arguments
///
/// * `w` - The first halfword above the second, or a 16-bit one alone, none
///   of whose unmodeled forms names a register.
fn thumb(w: u32) -> Registers {
    let (rn, rt, rd, rm) = (reg(w, 16), reg(w, 12), reg(w, 8), reg(w, 0));
    match (w >> 27) & 3 {
        1 | 3 if bit(w, 26) => vector(w).unwrap_or_else(|| coprocessor(w)),
        1 if bit(w, 25) => match (w >> 20) & 0x1f {
            0x0c => uses([rn, rm], [rd]),
            _ => Registers::default(),
        },
        1 if bit(w, 22) => match (bit(w, 20), (w >> 4) & 0xf) {
            (true, 7 | 0xf) => uses([rn], [rt, rd]),
            (true, 8..=0xa | 0xc..=0xe) => uses([rn], [rt]),
            (false, 7 | 0xf) => uses([rn, rt, rd], [rm]),
            (false, 8..=0xa) => uses([rn, rt], []),
            (false, 0xc..=0xe) => uses([rn, rt], [rm]),
            _ => Registers::default(),
        },
        1 if !bit(w, 20) => uses([LR], []),
        1 => {
            let mut r = uses([rn], []);
            r.write_back(bit(w, 21).then_some(rn));
            r
        }
        2 if bit(w, 15) => match (w >> 20) & 0x7f {
            0x38 | 0x39 | 0x3c => uses([rn], []),
            0x3e | 0x3f => uses([], [rd]),
            _ => Registers::default(),
        },
        2 if bit(w, 25) => match (w >> 20) & 0x1f {
            0x12 | 0x1a => uses([rn], [rd]),
            0x16 => uses([rd, rn], [rd]),
            _ => Registers::default(),
        },
        3 => thumb_register(w),
        _ => Registers::default(),
    }
}

/// The T32 data processing over registers and the multiplies.
///
/// An accumulator field of `pc` stands for none.
///
/// # Arguments
///
/// * `w` - The first halfword above the second.
fn thumb_register(w: u32) -> Registers {
    let (rn, ra, rd, rm) = (reg(w, 16), reg(w, 12), reg(w, 8), reg(w, 0));
    let op2 = (w >> 4) & 0xf;
    match ((w >> 23) & 0xf, (w >> 20) & 7) {
        (4, 2 | 3) if ra == PC && (8..=0xb).contains(&op2) => uses([rn, rm], [rd]),
        (5, op1) if ra == PC => match (op1, op2) {
            (0..=2 | 4..=6, 0..=2 | 4..=6) | (0, 8..=0xb) | (2, 8) | (4 | 5, 8..=0xa) => {
                uses([rn, rm], [rd])
            }
            _ => Registers::default(),
        },
        (6, 2..=6) if op2 <= 1 => uses([rn, rm, ra], [rd]),
        (6, 7) if op2 == 0 => uses([rn, rm, ra], [rd]),
        (7, op1) => match (op1, op2) {
            (4, 8..=0xd) | (5, 0xc | 0xd) | (6, 6) => uses([rn, rm, ra, rd], [ra, rd]),
            _ => Registers::default(),
        },
        _ => Registers::default(),
    }
}

/// The core registers of a T32 instruction of the vector extension of
/// M-profile cores.
///
/// Those are the moves of two lanes, the reductions of a vector into one or
/// two core registers, `vshlc`, and the generators that step a core register
/// (`vidup`, `viwdup`).
///
/// It uses the numbers of coprocessors 14 and 15 where they have no
/// instruction. A transfer that widens or narrows its elements
/// (`vstrh.32 q5, [r4, #56]!`) has a base below `r8`, the field's top bit
/// telling halfwords from bytes.
///
/// # Arguments
///
/// * `w` - The first halfword above the second, bit 26 set.
///
/// # Returns
///
/// `None` for an instruction of a coprocessor, or one that writes no core
/// register but a base written back and lays it out as a coprocessor's.
fn vector(w: u32) -> Option<Registers> {
    if (w >> 9) & 7 != 7 {
        return None;
    }
    let (rn, rt, rm, unsigned) = (reg(w, 16), reg(w, 12), reg(w, 0), bit(w, 28));
    if !bit(w, 25) {
        /// The bits that tell a transfer of words that become halfwords in
        /// memory: its indexing, the size and what marks it widening.
        const HALFWORDS: u32 = 0x0048_1180;
        /// What they are for one.
        const FROM_HALFWORDS: u32 = 0x0008_0100;
        /// The bit of the base's field that is part of its size.
        const WIDER: u32 = 1 << 19;
        let indexed = bit(w, 24) || bit(w, 21);
        return match (w >> 21) & 0xf {
            _ if indexed && w & HALFWORDS == FROM_HALFWORDS => Some(coprocessor(w & !WIDER)),
            0 if !unsigned && bit(w, 8) && bit(w, 20) => Some(uses([rm, rn], [])),
            0 if !unsigned && bit(w, 8) => Some(uses([], [rm, rn])),
            8.. if unsigned && bit(w, 12) => Some(Registers::default()),
            _ => None,
        };
    }
    let halved = |at: u32, odd: u32| reg((((w >> at) & 7) << 1) | odd, 0);
    let (op, wide) = ((w >> 4) & 7, bit(w, 8));
    match (bit(w, 23), (w >> 20) & 7) {
        _ if bit(w, 4) => None,
        (true, 6) if !bit(w, 6) => wide.then(|| uses([rt], [rt])),
        (true, _) if !bit(w, 6) && wide && bit(w, 0) => Some(uses([rt], [rt])),
        (true, high) if !bit(w, 6) => {
            let mut sum = vec![halved(13, 0)];
            if high != 7 {
                sum.push(halved(20, 1));
            }
            Some(Registers {
                reads: if bit(w, 5) { sum.clone() } else { Vec::new() },
                writes: sum,
                ..Registers::default()
            })
        }
        (true, _) if !unsigned && bit(w, 21) && (w >> 4) & 0x1ff == 0xfc => Some(uses([rm], [rm])),
        (false, size) if !unsigned && size & 3 != 3 && op == 6 && wide && bit(w, 16) => {
            let start = halved(17, 0);
            let mut r = uses([start], []);
            r.write_back(Some(start));
            if (w >> 1) & 7 != 7 {
                r.reads.push(halved(1, 1));
            }
            Some(r)
        }
        _ => None,
    }
}

/// The coprocessor moves, loads and stores, which A32 and T32 lay out
/// alike, and the VFP words among them the engine does not model.
///
/// A coprocessor's own registers are not the engine's to name. A move that
/// names `pc` (`mrc p15, 0, apsr_nzcv, c7, c14, 3`) writes the flags.
///
/// # Arguments
///
/// * `w` - The word; bits 31 to 28 are not read.
fn coprocessor(w: u32) -> Registers {
    let (rn, rt, load) = (reg(w, 16), reg(w, 12), bit(w, 20));
    let (vfp, double) = ((w >> 9) & 7 == 5, bit(w, 8));
    let moved = |to_core: bool, core: &[Reg], other: Vec<Reg>| {
        let (reads, writes) = if to_core {
            (other, core.to_vec())
        } else {
            (core.to_vec(), other)
        };
        Registers {
            reads,
            writes,
            ..Registers::default()
        }
    };
    match ((w >> 25) & 7, (w >> 21) & 0xf) {
        (6, 2) if !vfp => moved(load, &[rt, rn], Vec::new()),
        (6, 2) if !double && (w >> 4) & 0xd == 1 => {
            moved(load, &[rt, rn], run(vreg(w, 0, 5, false), 2).collect())
        }
        (6, 0 | 2) => Registers::default(),
        (6, _) if vfp && bit(w, 24) == bit(w, 23) => Registers::default(),
        (6, _) => {
            let mut r = uses([rn], []);
            if vfp {
                let words = u8::try_from(w & 0xff).unwrap_or(0);
                let count = if double { words / 2 } else { words };
                let data = run(vreg(w, 12, 22, double), count);
                if load {
                    r.writes.extend(data);
                } else {
                    r.reads.extend(data);
                }
            }
            r.write_back(bit(w, 21).then_some(rn));
            r
        }
        (7, _) if vfp => vfp_data(w, double),
        (7, _) if bit(w, 4) => moved(load, &[rt], Vec::new()),
        _ => Registers::default(),
    }
}

/// The conversions to and from half precision and fixed point, `vjcvt`, and
/// the roundings to an integer in floating point.
///
/// A conversion to half precision keeps the other half of its destination,
/// which counts as used only when it is the source too. A fixed-point one
/// works in place.
///
/// # Arguments
///
/// * `w` - The word.
/// * `double` - Bit 8.
fn vfp_data(w: u32, double: bool) -> Registers {
    if (w >> 20) & 0xb != 0xb || !bit(w, 6) {
        return Registers::default();
    }
    let vd = |double| vreg(w, 12, 22, double);
    let vm = |double| vreg(w, 0, 5, double);
    match ((w >> 16) & 0xf, bit(w, 7)) {
        (2, _) => uses([vm(false)], [vd(double)]),
        (3, _) => {
            let (from, kept) = (vm(double), vd(false));
            Registers {
                unsure: (from != kept).then_some(kept).into_iter().collect(),
                ..uses([from, kept], [kept])
            }
        }
        (6, _) | (7, false) => uses([vm(double)], [vd(double)]),
        (9, true) if double => uses([vm(true)], [vd(false)]),
        (0xa | 0xb | 0xe | 0xf, _) => uses([vd(double)], [vd(double)]),
        _ => Registers::default(),
    }
}
