//! What each instruction of a block leaves needed, held as the changes from
//! one instruction to the next.
//!
//! Neighbouring instructions need nearly the same registers, so a full table
//! for each would say the same thing over and over. The changes are noted
//! while the block is walked back from its exit, and the full table exists
//! once, in the [`Walk`] of the block being run.

use std::collections::BTreeSet;
use std::num::NonZeroU8;

use super::super::expr::Key;
use super::regs::code;
use super::{
    CastKind, Effects, Exec, Expr, Flags, IntCast, Lanes, Op, UnOp, WHOLE, add_reads, near_target,
    transfer,
};
use crate::analysis::returns::{reads_vector, writes_xmm0};
use crate::fxmap::FxHashMap;
use crate::isa::x86::{FlowControl, Instruction, Register};

/// Most instructions read after a call to learn which register its result is in
/// ([`Exec::takes_float`]).
const RESULT_MAX: usize = 64;

/// The lane width in bits each register is needed at, by its [`code`]:
/// `None` where nothing reads it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::analysis::decompile) struct Needed([Option<NonZeroU8>; 256]);

impl Needed {
    /// No register needed.
    const NOTHING: Self = Self([None; 256]);

    /// Returns the lane a register is needed at.
    ///
    /// # Arguments
    ///
    /// * `k` - The variable.
    ///
    /// # Returns
    ///
    /// The lane, or `None` for a register nothing reads and for a variable
    /// that is no register.
    pub(in crate::analysis::decompile) fn get(&self, k: &Key) -> Option<u8> {
        self.0[usize::from(code(*k)?)].map(NonZeroU8::get)
    }

    /// Tells whether a register is needed.
    ///
    /// # Arguments
    ///
    /// * `k` - The variable; one that is no register never is.
    pub(super) fn contains_key(&self, k: &Key) -> bool {
        self.get(k).is_some()
    }

    /// Makes a register needed.
    ///
    /// # Arguments
    ///
    /// * `k` - The variable; one that is no register is passed over.
    /// * `lane` - The lane it is needed at from here on; none of it is no
    ///   need.
    pub(in crate::analysis::decompile) fn insert(&mut self, k: Key, lane: u8) {
        if let Some(c) = code(k) {
            self.0[usize::from(c)] = NonZeroU8::new(lane);
        }
    }

    /// Makes a register no longer needed.
    ///
    /// # Arguments
    ///
    /// * `k` - The variable; one that is no register is passed over.
    pub(super) fn remove(&mut self, k: &Key) {
        self.insert(*k, 0);
    }
}

/// A register's [`code`] and the lane it is needed at from an instruction
/// on, `None` where nothing reads it any more.
type Change = (u8, Option<NonZeroU8>);

/// The registers needed at each instruction of a block, as changes.
///
/// Both lists run from the last instruction to the first, the order the walk
/// back finds them in.
#[derive(Debug)]
pub(in crate::analysis::decompile) struct Needs {
    /// What changes at each instruction from the one before it, at the first
    /// from nothing needed.
    changes: Box<[Change]>,
    /// How many of `changes` are each instruction's: at most one for each
    /// code.
    counts: Box<[u16]>,
}

impl Needs {
    /// Notes, for every instruction of a block, the registers some later
    /// instruction reads.
    ///
    /// # Arguments
    ///
    /// * `effects` - What each instruction reads and writes.
    /// * `out` - Each register live at the block's exit, with its lane.
    pub(in crate::analysis::decompile) fn after(
        effects: &[Effects],
        out: FxHashMap<Key, u8>,
    ) -> Self {
        Self::walked_back(effects, out, |_| &[])
    }

    /// Notes, for every instruction of a block, the registers some later
    /// instruction reads and those it reads itself, each at the wider lane.
    ///
    /// # Arguments
    ///
    /// * `effects` - What each instruction reads and writes.
    /// * `out` - Each register live at the block's exit, with its lane.
    pub(in crate::analysis::decompile) fn with_reads(
        effects: &[Effects],
        out: FxHashMap<Key, u8>,
    ) -> Self {
        Self::walked_back(effects, out, |(reads, _)| reads.as_slice())
    }

    /// Walks a block back from its exit and notes what changes at each
    /// instruction.
    ///
    /// One map holds the needs all the way. An instruction's own reads may
    /// be in it when [`transfer`] passes over the instruction: that adds the
    /// same reads, so the needs before it are those it gives without them.
    ///
    /// # Arguments
    ///
    /// * `effects` - What each instruction reads and writes.
    /// * `need` - Each register live at the block's exit, with its lane.
    /// * `own` - Returns the reads needed at the instruction itself.
    fn walked_back(
        effects: &[Effects],
        mut need: FxHashMap<Key, u8>,
        own: fn(&Effects) -> &[(Key, u8)],
    ) -> Self {
        let mut changes = Vec::new();
        let mut counts = Vec::with_capacity(effects.len());
        let mut held: Lanes = Vec::new();
        if let Some(last) = effects.last() {
            add_reads(&mut need, own(last));
        }
        for [earlier, (reads, writes)] in effects.array_windows().rev() {
            held.clear();
            for (k, _) in reads.iter().chain(writes).chain(own(earlier)) {
                if held.iter().all(|(seen, _)| seen != k) {
                    held.push((*k, need.get(k).copied().unwrap_or(0)));
                }
            }
            transfer(&mut need, reads, writes);
            add_reads(&mut need, own(earlier));
            counts.push(note(&held, &need, &mut changes));
        }
        if !effects.is_empty() {
            let first: Lanes = need.drain().collect();
            counts.push(note(&first, &need, &mut changes));
        }
        Self {
            changes: changes.as_slice().into(),
            counts: counts.into_boxed_slice(),
        }
    }

    /// Starts before the block's first instruction, where nothing is held.
    pub(in crate::analysis::decompile) fn walk(&self) -> Walk<'_> {
        Walk {
            changes: &self.changes,
            counts: &self.counts,
            steps: 0,
            now: Needed::NOTHING,
        }
    }
}

/// Notes the lanes some registers had that the needs no longer give them.
///
/// # Arguments
///
/// * `held` - Each register once, with the lane it had, 0 for none.
/// * `need` - The lanes needed now.
/// * `changes` - Receives the lanes registers had.
///
/// # Returns
///
/// How many it noted.
fn note(held: &[(Key, u8)], need: &FxHashMap<Key, u8>, changes: &mut Vec<Change>) -> u16 {
    let mut count = 0;
    for (k, lane) in held {
        if let Some(c) = code(*k)
            && need.get(k).copied().unwrap_or(0) != *lane
        {
            changes.push((c, NonZeroU8::new(*lane)));
            count += 1;
        }
    }
    count
}

/// One pass over a block's [`Needs`], first instruction to last.
#[derive(Debug)]
pub(in crate::analysis::decompile) struct Walk<'n> {
    /// The changes of the instructions not stepped over, the next one's last.
    changes: &'n [Change],
    /// How many are each one's, the next one's last.
    counts: &'n [u16],
    /// Instructions stepped over.
    steps: usize,
    /// The registers needed at the last instruction stepped over.
    now: Needed,
}

impl Walk<'_> {
    /// Walks forward to an instruction, over any not asked about.
    ///
    /// # Arguments
    ///
    /// * `idx` - Its index in the block.
    ///
    /// # Returns
    ///
    /// The registers needed there, `None` past the last instruction and for
    /// one before the last asked about, which the walk has left behind.
    pub(in crate::analysis::decompile) fn at(&mut self, idx: usize) -> Option<&Needed> {
        if idx.saturating_add(1) < self.steps {
            return None;
        }
        while self.steps <= idx {
            self.step()?;
        }
        Some(&self.now)
    }

    /// Steps over the next instruction, or returns `None` past the last.
    fn step(&mut self) -> Option<()> {
        let (&count, counts) = self.counts.split_last()?;
        let rest = self.changes.len().checked_sub(usize::from(count))?;
        let (changes, step) = self.changes.split_at_checked(rest)?;
        for &(code, lane) in step {
            self.now.0[usize::from(code)] = lane;
        }
        self.changes = changes;
        self.counts = counts;
        self.steps += 1;
        Some(())
    }
}

impl Exec<'_, '_> {
    /// Moves [`Exec::regs_needed`] on to an instruction of the block; for
    /// one the walk cannot give ([`Walk::at`]) every register is needed.
    ///
    /// The instruction gets a copy of its own, because a call adds to it
    /// while its arguments are written out.
    ///
    /// # Arguments
    ///
    /// * `idx` - The instruction's index in the block.
    pub(in crate::analysis::decompile) fn need_at(&mut self, idx: usize) {
        self.regs_needed = self.needs.as_mut().and_then(|walk| walk.at(idx)).copied();
    }

    /// Decides whether the instructions after a call read its result.
    ///
    /// The block's remaining instructions are scanned in order: a read of
    /// the register before a full write of it means the result is used, a
    /// full write or another call before any read means it is not. A `ret`
    /// ends the scan: it counts as a read of rax only when the function's
    /// result is not known to be unused and no float result was found. When
    /// the block ends undecided, rax follows the successors' liveness.
    ///
    /// # Arguments
    ///
    /// * `rest` - The instructions after the call in its block.
    /// * `rax` - The integer return register.
    /// * `xmm0` - The float return register.
    ///
    /// # Returns
    ///
    /// `(rax is used, the result is a float in xmm0)`.
    pub(super) fn result_use(&mut self, rest: &[Instruction], rax: Key, xmm0: Key) -> (bool, bool) {
        let mut rax_used: Option<bool> = None;
        let mut xmm_used: Option<bool> = None;
        let mut saw_ret = false;
        for i in rest {
            if matches!(i.flow_control(), FlowControl::Return) {
                saw_ret = true;
                break;
            }
            if rax_used.is_none() {
                if self.reads_register(i, rax) {
                    rax_used = Some(true);
                } else if self.writes_register(i, rax) {
                    rax_used = Some(false);
                }
            }
            if xmm_used.is_none() {
                if self.reads_register(i, xmm0) {
                    xmm_used = Some(true);
                } else if self.writes_register(i, xmm0) {
                    xmm_used = Some(false);
                }
            }
            if matches!(
                i.flow_control(),
                FlowControl::Call | FlowControl::IndirectCall
            ) {
                rax_used.get_or_insert(false);
                xmm_used.get_or_insert(false);
            }
            if rax_used.is_some() && xmm_used.is_some() {
                break;
            }
        }
        let xmm = xmm_used == Some(true);
        let rax = rax_used.unwrap_or_else(|| {
            if saw_ret {
                !xmm && !self.ctx.unused_result
            } else {
                self.rax_live_out.unwrap_or(true)
            }
        });
        (rax, xmm && !rax)
    }

    /// Tells whether what a call left is a float some instruction reads, where the
    /// integer register is read by nothing but a `ret`.
    ///
    /// Every path from the return address is read up to where both registers are
    /// written, another call, a `ret` or a jump out of the function.
    ///
    /// # Arguments
    ///
    /// * `from` - The address the call returns to.
    /// * `rax` - The integer return register.
    ///
    /// # Returns
    ///
    /// False too where a path is not followed, or they hold more than
    /// [`RESULT_MAX`] instructions.
    pub(super) fn takes_float(&mut self, from: u64, rax: Key) -> bool {
        let (mut paths, mut seen) = (vec![(from, true, true)], BTreeSet::new());
        let mut taken = false;
        while let Some(at) = paths.pop() {
            let (va, integer, float) = at;
            if !(integer || float) || !seen.insert(at) {
                continue;
            }
            let Some(i) = self.ctx.decode(va).filter(|_| seen.len() <= RESULT_MAX) else {
                return false;
            };
            let flow = i.flow_control();
            if flow == FlowControl::Return {
                continue;
            }
            if integer && self.reads_register(&i, rax) {
                return false;
            }
            taken |= float && reads_vector(&mut self.info, &i, Register::ZMM0);
            let integer = integer && !self.writes_register(&i, rax);
            let float = float && !writes_xmm0(&mut self.info, &i);
            let inside = near_target(&i).filter(|t| self.ctx.block_starts.contains(t));
            let falls = match flow {
                FlowControl::Next | FlowControl::ConditionalBranch => Some(i.next_ip()),
                FlowControl::UnconditionalBranch => None,
                FlowControl::Call | FlowControl::IndirectCall => continue,
                _ => return false,
            };
            paths.extend(
                falls
                    .into_iter()
                    .chain(inside)
                    .map(|to| (to, integer, float)),
            );
        }
        taken
    }
}

/// Returns how many low bits of a value a read of an expression over it may
/// look at, 0 when the expression does not hold the value.
///
/// A 32-bit register read is not masked, so the expression may hold more bits
/// than its reader looks at. A carry moves up only, so a sum's low bits come
/// from the low bits of its operands.
///
/// # Arguments
///
/// * `e` - The expression.
/// * `value` - The value.
/// * `bits` - The low bits of the expression its reader looks at.
pub(super) fn bits_read(e: &Expr, value: &Expr, bits: u8) -> u8 {
    if e == value {
        return bits;
    }
    let of = |x: &Expr, bits: u8| bits_read(x, value, bits);
    match e {
        Expr::Const(_) | Expr::Var(_) | Expr::Str(_) | Expr::Sp(_) | Expr::FConst(..) => 0,
        Expr::Bin(Op::And, x, m) if let Expr::Const(m) = **m => {
            let top = u8::try_from(m.bit_width()).unwrap_or(WHOLE);
            of(x, bits.min(top))
        }
        Expr::Bin(Op::Shr(_), x, n) if let Expr::Const(n @ ..64) = **n => {
            let n = u8::try_from(n).unwrap_or(WHOLE);
            of(x, bits.saturating_add(n).min(WHOLE))
        }
        Expr::Bin(Op::Shl, x, n) if matches!(**n, Expr::Const(_)) => of(x, bits),
        Expr::Bin(Op::Add | Op::Sub | Op::Mul | Op::And | Op::Or | Op::Xor, l, r) => {
            of(l, bits).max(of(r, bits))
        }
        Expr::Bin(_, l, r) => of(l, WHOLE).max(of(r, WHOLE)),
        Expr::Un(UnOp::Neg | UnOp::Not, x) => of(x, bits),
        Expr::Sext(x, from) => of(x, bits.min(*from)),
        Expr::Cast(x, ty, CastKind::Int(IntCast::Trunc | IntCast::Zext)) => {
            of(x, bits.min(ty.bits()))
        }
        Expr::Un(_, x) | Expr::Deref(x, _) | Expr::Cast(x, ..) | Expr::Bitcast(x, _) => {
            of(x, WHOLE)
        }
        Expr::Cond(c) => flag_bits_read(&c.flags, value),
        Expr::Ternary(c, a, b) => flag_bits_read(&c.flags, value)
            .max(of(a, bits))
            .max(of(b, bits)),
        Expr::Call(_, args) | Expr::Helper(_, args) => {
            args.iter().map(|x| of(x, WHOLE)).max().unwrap_or(0)
        }
    }
}

/// Returns how many low bits of a value a condition's flags may look at
/// ([`bits_read`]).
///
/// # Arguments
///
/// * `flags` - The flags.
/// * `value` - The value.
fn flag_bits_read(flags: &Flags, value: &Expr) -> u8 {
    let of = |x: &Expr, bits: u8| bits_read(x, value, bits);
    match flags {
        Flags::Cmp(l, r, b)
        | Flags::Float(l, r, b)
        | Flags::FCmp(_, l, r, b)
        | Flags::Test(l, r, b)
        | Flags::Add(l, r, b) => of(l, *b).max(of(r, *b)),
        Flags::Result(e, b) => of(e, *b),
        Flags::Shift(e, b, out) => of(e, *b).max(of(out, WHOLE)),
        Flags::Carry(e) | Flags::Truth(e, _) => of(e, WHOLE),
        Flags::Unknown => 0,
    }
}

#[cfg(test)]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
mod tests {
    use super::{Effects, FxHashMap, Key, Needed, Needs, Register};

    impl Needed {
        /// Tells whether the registers needed are those of a row, each at
        /// its lane, and no other.
        ///
        /// # Arguments
        ///
        /// * `row` - Each needed register's lane.
        pub(in crate::analysis::decompile) fn holds(&self, row: &FxHashMap<Key, u8>) -> bool {
            self.0.iter().flatten().count() == row.len()
                && row.iter().all(|(k, &lane)| self.get(k) == Some(lane))
        }
    }

    /// The walk gives back the registers needed at each instruction, and only
    /// what changes between two of them is stored, `mm7` among them.
    ///
    /// An instruction left out shifts no later one, and one already passed
    /// has no answer. Row 4 is row 3 though the instruction between reads and
    /// writes `rcx`, and no row shows what the first instruction does.
    #[test]
    fn needs_walk_back_to_the_rows_they_were_packed_from() {
        use Register::{MM7, RAX, RCX, RDX, XMM0};
        let [rax, rcx, rdx, xmm0, mm7] = [RAX, RCX, RDX, XMM0, MM7].map(Key::Reg);
        let effects: [Effects; 10] = [
            (vec![], vec![(rax, 64)]),
            (vec![(rax, 32)], vec![]),
            (vec![], vec![(rdx, 32)]),
            (vec![(rdx, 32)], vec![(rdx, 64)]),
            (vec![(rcx, 64)], vec![(rcx, 64)]),
            (vec![(rcx, 64), (rdx, 64)], vec![]),
            (vec![], vec![(rdx, 8)]),
            (vec![], vec![(xmm0, 1), (mm7, 32)]),
            (vec![(xmm0, 1), (mm7, 32)], vec![(xmm0, 64), (mm7, 64)]),
            (vec![(xmm0, 64), (mm7, 64)], vec![]),
        ];
        let rows: Vec<FxHashMap<Key, u8>> = [
            vec![(rax, 32), (rcx, 64)],
            vec![(rcx, 64)],
            vec![(rcx, 64), (rdx, 32)],
            vec![(rcx, 64), (rdx, 64)],
            vec![(rcx, 64), (rdx, 64)],
            vec![],
            vec![(rdx, 8)],
            vec![(rdx, 8), (xmm0, 1), (mm7, 32)],
            vec![(rdx, 8), (xmm0, 64), (mm7, 64)],
            vec![(rdx, 8)],
        ]
        .into_iter()
        .map(|row| row.into_iter().collect())
        .collect();
        let needs = Needs::after(&effects, rows[9].clone());
        assert_eq!(*needs.counts, [2, 2, 2, 1, 2, 0, 1, 1, 1, 2]);
        assert_eq!(needs.changes.len(), 14);
        let mut walk = needs.walk();
        for (n, row) in rows.iter().enumerate() {
            let now = walk.at(n).expect("the needs of each row");
            assert!(now.holds(row), "row {n}: {row:?}");
        }
        assert_eq!(walk.at(rows.len()), None);
        let mut skipping = needs.walk();
        for n in [2, 6, 6, 9] {
            let now = skipping.at(n).expect("the needs past a skipped row");
            assert!(now.holds(&rows[n]), "row {n}: {:?}", rows[n]);
        }
        assert_eq!(skipping.at(8), None);
        assert_eq!(Needs::after(&[], rows[0].clone()).walk().at(0), None);
    }
}
