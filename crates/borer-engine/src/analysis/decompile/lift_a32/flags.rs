//! The flags an ARM32 block sets and reads, in the vocabulary the arm64
//! lifter reads them in ([`super::super::lift_a64::flags::condition`]).
//!
//! A `cmp` (and `subs`) leaves a [`Flags::Cmp`], a `cmn` (and `adds`) a
//! [`Flags::Add`], with A32's carry the arm64 one. A logical or shifting
//! instruction sets N and Z from its result, C from the shifter (or leaves
//! it) and leaves V: when the next reader in the block asks only of N and
//! Z, that is [`Flags::Result`] of the value, and otherwise the whole word
//! in [`Flags::Carry`], C and V taken from the flags before it when the
//! instruction leaves them. An add or subtract with carry leaves the word
//! too, its carry and overflow computed.

use super::super::expr::{Cc, Cond as XCond, Expr, Flags, Op, fold, ternary};
use super::super::lift::{FLAGS_MAX, StatusUse};
use crate::isa::a32::{Cond, DpKind, Flow, Insn, Op as AOp, Operand, PC, Reg, Shift};
use crate::isa::x86::ConditionCode;

/// What a conditional branch tests.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Test {
    /// A `b<cond>`: a condition on the flags.
    Flags(Cond),
    /// `cbz` or `cbnz`: a register against zero.
    Zero {
        /// The register.
        reg: Reg,
        /// Taken when the register is zero (`cbz`).
        zero: bool,
    },
}

/// Reads what a conditional branch tests.
///
/// # Arguments
///
/// * `i` - The branch.
pub(super) fn test(i: &Insn) -> Option<Test> {
    if let AOp::Cbz { rn, nonzero, .. } = i.op {
        return Some(Test::Zero {
            reg: rn,
            zero: !nonzero,
        });
    }
    matches!(i.op, AOp::B { .. }).then_some(Test::Flags(i.cond))
}

/// The condition a register equals (or differs from) zero.
///
/// # Arguments
///
/// * `v` - The register's value.
/// * `zero` - Taken when it is zero.
pub(super) fn zero_test(v: Expr, zero: bool) -> XCond {
    XCond {
        cc: Cc(if zero {
            ConditionCode::e
        } else {
            ConditionCode::ne
        }),
        flags: Flags::Cmp(v, Expr::Const(0), 32),
    }
}

/// The condition an instruction reads the flags for: its own when it runs
/// under one or is a conditional branch, `hs` for the carry an add or
/// subtract with carry or a rotate through the carry reads.
///
/// # Arguments
///
/// * `i` - The instruction.
pub(in crate::analysis::decompile) fn reads(i: &Insn) -> Option<Cond> {
    if !matches!(i.cond, Cond::Al | Cond::Nv) {
        return Some(i.cond);
    }
    let carry = if let AOp::Dp { kind, src, .. } = i.op {
        matches!(kind, DpKind::Adc | DpKind::Sbc | DpKind::Rsc)
            || matches!(
                src,
                Operand::Reg {
                    shift: Shift::Rrx,
                    ..
                }
            )
    } else {
        false
    };
    carry.then_some(Cond::Hs)
}

/// Tells whether an instruction sets the flags, a call among them, after
/// which they hold nothing the caller set.
///
/// # Arguments
///
/// * `i` - The instruction.
pub(in crate::analysis::decompile) fn sets_flags(i: &Insn) -> bool {
    i.flow() == Flow::Call
        || i.sets
        || matches!(i.op, AOp::Msr { sys: None, .. } | AOp::Vmrs { rt: PC })
}

/// What a condition asks of the flags, as far as one form of them can
/// answer it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Question {
    /// `eq`, `ne`, `mi` or `pl`: the result alone answers.
    ZeroSign,
    /// `lt` or `ge`: a signed compare answers.
    Signed,
    /// `lo` or `hs`: an unsigned compare answers.
    Unsigned,
    /// Any other condition.
    Other,
}

/// Returns what a condition asks of the flags.
///
/// # Arguments
///
/// * `c` - The condition.
fn question(c: Cond) -> Question {
    match c {
        Cond::Eq | Cond::Ne | Cond::Mi | Cond::Pl => Question::ZeroSign,
        Cond::Lt | Cond::Ge => Question::Signed,
        Cond::Lo | Cond::Hs => Question::Unsigned,
        Cond::Vs | Cond::Vc | Cond::Hi | Cond::Ls | Cond::Gt | Cond::Le | Cond::Al | Cond::Nv => {
            Question::Other
        }
    }
}

/// The readers of the flags an instruction leaves, up to the next one that
/// sets them whatever they hold.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(super) struct Readers {
    /// The condition the next one in the block asks.
    pub(super) next: Option<Cond>,
    /// They ask different questions, or a successor may read the flags.
    mixed: bool,
}

impl Readers {
    /// Returns the condition the next reader asks when every reader asks
    /// the same question.
    fn alike(self) -> Option<Cond> {
        self.next.filter(|_| !self.mixed)
    }
}

/// Returns the readers of the flags each instruction of a block leaves.
///
/// One walk backwards: a conditional setter is a reader that ends nothing,
/// so in a run of them each has all those after it.
///
/// # Arguments
///
/// * `instrs` - The block's instructions.
/// * `flags_out` - Some successor reads the flags the block leaves.
pub(super) fn readers_after(instrs: &[Insn], flags_out: bool) -> Vec<Readers> {
    let mut readers = Readers {
        next: None,
        mixed: flags_out,
    };
    let mut after = vec![readers; instrs.len()];
    for (slot, i) in after.iter_mut().zip(instrs).rev() {
        *slot = readers;
        if sets_flags(i) && !i.predicated() {
            readers = Readers::default();
        }
        if let Some(c) = reads(i) {
            readers.mixed |= readers.next.is_some_and(|n| question(n) != question(c));
            readers.next = Some(c);
        }
    }
    after
}

/// Which flags each instruction of a block leaves for a later reader:
/// every bit where one reads them before they are set again, in the block
/// or, when `flags_out`, after it.
///
/// A logical instruction that sets the flags keeps the overflow it found,
/// and the carry too unless its shifter sets one, so it reads them only for
/// a reader of its own flags: a run of `movs` and `eors` nothing tests
/// needs none of them. An `mrs` reads every flag as a word.
///
/// # Arguments
///
/// * `instrs` - The block's instructions.
/// * `flags_out` - Some successor reads the flags the block leaves.
pub(super) fn live_after(instrs: &[Insn], flags_out: bool) -> Vec<u32> {
    let mut live = if flags_out { u32::MAX } else { 0 };
    let mut after = vec![0; instrs.len()];
    for (slot, i) in after.iter_mut().zip(instrs).rev() {
        *slot = live;
        let passes = live != 0;
        if sets_flags(i) && !i.predicated() {
            live = 0;
        }
        if reads(i).is_some()
            || matches!(i.op, AOp::Mrs { sys: None, .. })
            || (passes && i.sets && !matches!(i.op, AOp::Dp { kind, .. } if kind.arithmetic()))
        {
            live = u32::MAX;
        }
    }
    after
}

/// Returns what an instruction does with the outcome of a float compare in
/// the status word. One that may not run ends nothing.
///
/// # Arguments
///
/// * `i` - The instruction.
pub(super) fn status_use(i: &Insn) -> StatusUse {
    match i.op {
        AOp::Vmrs { rt: PC } => StatusUse::Reads,
        _ if i.predicated() => StatusUse::Keeps,
        AOp::FpCmp { .. } | AOp::Vmsr { .. } => StatusUse::Sets,
        _ if matches!(i.flow(), Flow::Call | Flow::Return) => StatusUse::Ends,
        _ => StatusUse::Keeps,
    }
}

/// Tells whether a block reads the flags before it sets them.
///
/// # Arguments
///
/// * `instrs` - The block's instructions.
pub(in crate::analysis::decompile) fn reads_inherited_flags(instrs: &[Insn]) -> bool {
    for i in instrs {
        if reads(i).is_some() {
            return true;
        }
        if sets_flags(i) {
            return false;
        }
    }
    false
}

/// A flag as 1 or 0: the truth of a condition on the flags.
///
/// # Arguments
///
/// * `flags` - What set them.
/// * `c` - The condition.
fn bit(flags: &Flags, c: Cond) -> Expr {
    super::super::lift_a64::flags::value(flags, c)
}

/// N, Z, C and V as bits 31 to 28 of one word.
///
/// # Arguments
///
/// * `n` - N, 1 or 0.
/// * `z` - Z, 1 or 0.
/// * `c` - C, 1 or 0.
/// * `v` - V, 1 or 0.
fn pack(n: Expr, z: Expr, c: Expr, v: Expr) -> Flags {
    let place = |b: Expr, at: u64| fold(Op::Shl, b, Expr::Const(at), 32);
    Flags::Carry(fold(
        Op::Or,
        fold(Op::Or, place(n, 31), place(z, 30), 32),
        fold(Op::Or, place(c, 29), place(v, 28), 32),
        32,
    ))
}

/// N and Z of a 32-bit result, as 1 or 0.
///
/// # Arguments
///
/// * `r` - The result.
fn nz(r: &Expr) -> (Expr, Expr) {
    let n = fold(
        Op::And,
        fold(Op::Shr(32), r.clone(), Expr::Const(31), 32),
        Expr::Const(1),
        32,
    );
    let z = ternary(zero_test(r.clone(), true), Expr::Const(1), Expr::Const(0));
    (n, z)
}

/// The flags a logical or shifting instruction leaves.
///
/// The carry and overflow it keeps are read out of the flags before it,
/// so a run of such instructions nests every earlier state twice over.
/// Past [`FLAGS_MAX`] nodes the kept bits are unknown instead: a reader of
/// them then stays as the instruction it is.
///
/// # Arguments
///
/// * `r` - The result.
/// * `carry` - The shifter's carry, 1 or 0; `None` leaves the carry.
/// * `old` - The flags before it.
/// * `readers` - Who reads the flags. The result alone is enough only when
///   every one asks of N and Z, since it answers no reader of the carry or
///   the overflow, which an A32 logical instruction leaves as they were.
pub(super) fn logical(r: Expr, carry: Option<Expr>, old: &Flags, readers: Readers) -> Flags {
    if readers.alike().map(question) == Some(Question::ZeroSign) {
        return Flags::Result(r, 32);
    }
    let c = match carry {
        Some(c) => c,
        None if matches!(old, Flags::Unknown) => return Flags::Unknown,
        None => bit(old, Cond::Hs),
    };
    if matches!(old, Flags::Unknown)
        && !matches!(
            readers.next,
            Some(Cond::Hs | Cond::Lo | Cond::Hi | Cond::Ls)
        )
    {
        return Flags::Unknown;
    }
    let v = if matches!(old, Flags::Unknown) {
        Expr::Const(0)
    } else {
        bit(old, Cond::Vs)
    };
    if c.size() + v.size() > FLAGS_MAX {
        return Flags::Unknown;
    }
    let (n, z) = nz(&r);
    pack(n, z, c, v)
}

/// Returns the 64-bit compare a `sbcs` after a compare of low words leaves.
///
/// A `sbcs` that subtracts the high words of a pair whose low words a
/// `subs` or `cmp` just compared leaves, for a reader that asks `lt`,
/// `ge`, `lo` or `hs`, the compare of the two pairs.
///
/// # Arguments
///
/// * `old` - The flags before it, the low words' compare.
/// * `hi_a` - The first pair's high word.
/// * `hi_b` - The second pair's.
/// * `readers` - Who reads the flags, all of which must ask the one
///   compare.
///
/// # Returns
///
/// The answer to those conditions, or `None` when the low words were not
/// compared or a reader asks of the equality, which a `sbcs` does not
/// leave for the pair.
pub(super) fn wide_compare(
    old: &Flags,
    hi_a: &Expr,
    hi_b: &Expr,
    readers: Readers,
) -> Option<Flags> {
    let Flags::Cmp(lo_a, lo_b, 32) = old else {
        return None;
    };
    let (below, cc) = match question(readers.alike()?) {
        Question::Signed => (ConditionCode::l, Cond::Lt),
        Question::Unsigned => (ConditionCode::b, Cond::Lo),
        Question::ZeroSign | Question::Other => return None,
    };
    let test = |cc, a: &Expr, b: &Expr| {
        Expr::Cond(Box::new(XCond {
            cc: Cc(cc),
            flags: Flags::Cmp(a.clone(), b.clone(), 32),
        }))
    };
    let high = test(below, hi_a, hi_b);
    let tie = fold(
        Op::And,
        test(ConditionCode::e, hi_a, hi_b),
        test(ConditionCode::b, lo_a, lo_b),
        32,
    );
    Some(super::super::lift_a64::flags::answer(
        cc,
        fold(Op::Or, high, tie, 32),
    ))
}

/// The flags an add or subtract with carry leaves: `x + y + c`, with
/// `y` already inverted for a subtraction.
///
/// # Arguments
///
/// * `x` - The first operand.
/// * `y` - The second, as added.
/// * `cin` - The carry in, 1 or 0.
/// * `r` - The 32-bit result.
pub(super) fn with_carry(x: &Expr, y: &Expr, cin: &Expr, r: &Expr) -> Flags {
    let sum = fold(Op::Add, x.clone(), y.clone(), 32);
    let all_ones = XCond {
        cc: Cc(ConditionCode::e),
        flags: Flags::Cmp(sum, Expr::Const(0xffff_ffff), 32),
    };
    let carry = fold(
        Op::Or,
        fold(Op::UAddO(32), x.clone(), y.clone(), 32),
        fold(
            Op::And,
            ternary(all_ones, Expr::Const(1), Expr::Const(0)),
            cin.clone(),
            32,
        ),
        32,
    );
    let signs = fold(
        Op::And,
        fold(
            Op::Xor,
            fold(Op::Xor, x.clone(), y.clone(), 32),
            Expr::Const(0xffff_ffff),
            32,
        ),
        fold(Op::Xor, x.clone(), r.clone(), 32),
        32,
    );
    let v = fold(
        Op::And,
        fold(Op::Shr(32), signs, Expr::Const(31), 32),
        Expr::Const(1),
        32,
    );
    let (n, z) = nz(r);
    pack(n, z, carry, v)
}

#[cfg(test)]
mod tests {
    use super::live_after;
    use crate::isa::a32::{ItState, Mode, decode};

    /// Decodes Thumb code laid out from `0x1000`.
    fn thumb(bytes: &[u8]) -> Vec<crate::isa::a32::Insn> {
        let mut it = ItState::default();
        let mut out = Vec::new();
        let mut at = 0usize;
        while let Some(i) = bytes.get(at..).and_then(|b| {
            decode(
                b,
                0x1000 + u64::try_from(at).unwrap_or_default(),
                Mode::Thumb,
                &mut it,
            )
        }) {
            at += usize::from(i.len);
            out.push(i);
        }
        out
    }

    /// A run of `movs` and `eors` that nothing tests leaves no flags live,
    /// a test after the run keeps every flag it passes on live, and an
    /// `mrs` keeps the flags of the compare before it.
    ///
    /// # Panics
    ///
    /// When the flags of the run read as live, or a test's as dead.
    #[test]
    fn a_logical_run_nothing_tests_needs_no_flags() {
        let run = [
            0x03, 0x21, // ASM: movs r1, #3
            0x48, 0x40, // ASM: eors r0, r1
            0x05, 0x21, // ASM: movs r1, #5
            0x48, 0x40, // ASM: eors r0, r1
        ];
        assert_eq!(live_after(&thumb(&run), false), vec![0; 4]);
        let tested = [
            0x03, 0x21, // ASM: movs r1, #3
            0x48, 0x40, // ASM: eors r0, r1
            0x00, 0xd0, // ASM: beq .+4
        ];
        let live = live_after(&thumb(&tested), false);
        assert!(live.first().is_some_and(|&l| l != 0), "{live:?}");
        assert!(live.get(1).is_some_and(|&l| l != 0), "{live:?}");
        let saved = [
            0x80, 0x42, // ASM: cmp r0, r0
            0xef, 0xf3, 0x00, 0x81, // ASM: mrs r1, apsr
        ];
        let live = live_after(&thumb(&saved), false);
        assert!(live.first().is_some_and(|&l| l != 0), "{live:?}");
    }
}
