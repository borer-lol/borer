//! Accesses to the stack frame that reach past one slot: through a computed
//! address, or over the bytes of slots at other offsets.
//!
//! Such an access may touch many slots at once, so the values still pending
//! for them are written out before it.

use std::ops::Bound;

use smallvec::SmallVec;

use super::state::{memory_len, operand_bytes};
use super::*;
use crate::analysis::decompile::expr::reach::{FrameRead, FrameSource};
use crate::analysis::decompile::expr::{CastKind, min_opt};
use crate::analysis::decompile::line::ARG_AFTER_CALL;
use crate::analysis::decompile::stack_params::changed_past;
use crate::analysis::prototypes::Prototype;

/// The longest store in bytes a slot takes: a `zmm` register's.
pub(in crate::analysis::decompile) const STORE_BYTES_MAX: i64 = 64;

/// The frame bytes one store wrote past its first [`SLOT_BYTES_MAX`]
/// ([`Env::wide_stores`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(in crate::analysis::decompile) struct WideTail {
    /// The offset they end before, at most [`STORE_BYTES_MAX`] past `slot`.
    end: i64,
    /// The offset of the slot stored.
    slot: i64,
}

/// How often an instruction's memory operand is settled before its registers
/// are read, its address read anew each time.
///
/// Writing a store out may write out the index register that held what its
/// slot held (`ldr r2, [sp, #0xc]; and r2, r2, #1; str r0, [sp, #0xc]`), and
/// the name alone does not say the index is small: the address then reaches
/// every slot ([`Region::Any`]). No region is larger, so the second round is
/// the last that finds a store.
pub(in crate::analysis::decompile) const SETTLE_ROUNDS: usize = 2;

/// The stores to the frame an access may touch.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Region {
    /// Those over the bytes from the first offset up to the second.
    Span(i64, i64),
    /// Those that end past an offset.
    From(i64),
    /// Every one, its address having no floor ([`Expr::frame_floor`]). With
    /// the offset it starts at where its index only steps up
    /// ([`Expr::frame_start`]), `i64::MIN` where nothing says one.
    Any(i64),
}

impl Region {
    /// Tells whether the access may touch the bytes between two offsets.
    ///
    /// # Arguments
    ///
    /// * `start` - Their first offset.
    /// * `end` - The offset they end before.
    fn covers(self, start: i64, end: i64) -> bool {
        match self {
            Region::Span(lo, hi) => start < hi && lo < end,
            Region::From(lo) => end > lo,
            Region::Any(_) => true,
        }
    }

    /// Tells whether an expression names a slot the access may touch.
    ///
    /// # Arguments
    ///
    /// * `e` - The expression.
    /// * `wide` - The bytes a slot read past [`SLOT_BYTES_MAX`] is read for
    ///   ([`Env::wide_reads`]).
    fn named_by(self, e: &Expr, wide: &BTreeMap<i64, i64>) -> bool {
        let length = |o: i64| wide.get(&o).copied().unwrap_or(SLOT_BYTES_MAX);
        e.any_var(&|k| matches!(k, Key::Slot(o) if self.covers(o, o.saturating_add(length(o)))))
    }

    /// Tells whether a read of the frame may read bytes the access touches.
    ///
    /// # Arguments
    ///
    /// * `read` - The read.
    /// * `word` - The bytes a slot read by its name alone is read for.
    /// * `wide` - The bytes a slot read past [`SLOT_BYTES_MAX`] is read for
    ///   ([`Env::wide_reads`]).
    fn reaches(self, read: FrameRead, word: i64, wide: &BTreeMap<i64, i64>) -> bool {
        let (start, bytes) = match read {
            FrameRead::At(o, Ty::U128) => (o, wide.get(&o).copied().unwrap_or(SLOT_BYTES_MAX)),
            FrameRead::At(o, ty) => (o, bytes_of(ty.bits())),
            FrameRead::Named(o) => (o, word),
            FrameRead::From(b) => (b, i64::MAX),
        };
        self.covers(start, start.saturating_add(bytes))
    }

    /// Returns the lowest offset a store the access touches may start at,
    /// whatever its length.
    fn first(self) -> i64 {
        match self {
            Region::Span(lo, _) | Region::From(lo) => lo.saturating_sub(STORE_BYTES_MAX),
            Region::Any(_) => i64::MIN,
        }
    }

    /// Returns the end of the offsets such a store may start at.
    fn end(self) -> Bound<i64> {
        match self {
            Region::Span(_, hi) => Bound::Excluded(hi),
            Region::From(_) | Region::Any(_) => Bound::Included(i64::MAX),
        }
    }

    /// Returns what a read of the region says to slot liveness.
    fn seen(self) -> SlotUse {
        match self {
            Region::Span(lo, hi) => SlotUse::Window(lo, hi),
            Region::From(lo) => SlotUse::Window(lo, i64::MAX),
            Region::Any(start) => SlotUse::All(start),
        }
    }
}

/// Which facts a block's lift read that other blocks' lifts change while
/// the dataflow runs: with none of them, a lift from the same state gives the
/// same result whatever they became.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(in crate::analysis::decompile) struct Asked {
    /// The lowest frame offset whose address escaped
    /// ([`Exec::escape_floor`]). A lift that only lowers it asks nothing:
    /// lowered again to the same offset, it stays as it is.
    pub(in crate::analysis::decompile) floor: bool,
    /// Which slots are read after the block ([`Exec::read_later`]), which
    /// only the second dataflow round knows.
    pub(in crate::analysis::decompile) past_calls: bool,
}

/// The outgoing stack words a call shows as its arguments, counted up from
/// the home space.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(super) struct StackWords {
    /// How many the call's argument list shows.
    pub(super) shown: usize,
    /// How many of the callee's parameters lie there, as its prototype, the
    /// format it is passed or its own body states
    /// ([`Exec::callee_stack_args`]). A word shown past them is a guess from
    /// what the caller stored, and may be a local of its own.
    stated: usize,
    /// A bit per word the callee changes, itself
    /// ([`Changes`](crate::analysis::decompile::stack_params::Changes)) or past
    /// its jumps out ([`changed_past`]).
    changed: u32,
}

/// Where an instruction touches memory: the address, and the length in
/// bytes when known.
pub(in crate::analysis::decompile) type Place = (Expr, Option<u32>);

/// What an instruction without a model does to the memory it touches.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::analysis::decompile) enum Touch {
    /// Reads it.
    Read,
    /// Writes it.
    Write,
    /// Reads it, then writes it.
    Update,
}

/// Keeps the entries of a map of the frame another state holds alike, for facts
/// that must hold on every path.
///
/// # Arguments
///
/// * `into` - The map narrowed.
/// * `from` - The other state's.
pub(super) fn agree<T: PartialEq>(into: &mut BTreeMap<i64, T>, from: &BTreeMap<i64, T>) {
    into.retain(|o, v| from.get(o) == Some(v));
}

/// Raises each entry of a map of the frame to the one another state holds
/// there, for facts that need only hold on some path.
///
/// # Arguments
///
/// * `into` - The map raised.
/// * `from` - The other state's.
pub(super) fn raise<T: Copy + Ord>(into: &mut BTreeMap<i64, T>, from: &BTreeMap<i64, T>) {
    for (&o, &v) in from {
        let held = into.entry(o).or_insert(v);
        *held = v.max(*held);
    }
}

/// Returns how many bytes an access of `bits` bits spans, at least one.
///
/// # Arguments
///
/// * `bits` - The width in bits.
pub(in crate::analysis::decompile) fn bytes_of(bits: u8) -> i64 {
    i64::from(bits / 8).max(1)
}

/// Tells whether an instruction is a string instruction under a repeat
/// prefix.
///
/// # Arguments
///
/// * `instr` - The instruction.
fn repeats(instr: &Instruction) -> bool {
    instr.is_string_instruction() && (instr.has_rep_prefix() || instr.has_repne_prefix())
}

/// Tells whether two stack accesses overlap.
///
/// # Arguments
///
/// * `a` - Offset of the first access.
/// * `a_bytes` - Its length in bytes.
/// * `b` - Offset of the second access.
/// * `b_bytes` - Its length in bytes.
pub(in crate::analysis::decompile) fn ranges_overlap(
    a: i64,
    a_bytes: i64,
    b: i64,
    b_bytes: i64,
) -> bool {
    a < b.saturating_add(b_bytes) && b < a.saturating_add(a_bytes)
}

/// The bytes of the frame whose address reached a callee or memory on some
/// path to a point ([`Exec::note_escape`]), which a callee may write.
///
/// A local's address reaches the locals above it. The parameters lie in the
/// caller's frame, and only the part of a structure passed in registers
/// ([`Conv::split_bytes`]) reaches them from below.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(in crate::analysis::decompile) struct Escapes {
    /// The lowest local, below offset zero.
    local: Option<i64>,
    /// The lowest offset in the caller's frame, zero or up.
    caller: Option<i64>,
    /// The words of the caller's frame handed out each as an object of its
    /// own ([`Conv::lone_params`]), a bit per word from offset zero up.
    words: u64,
    /// One may lie outside the frame, stored there or handed to a callee,
    /// where the others are in slots alone ([`Exec::note_kept`]).
    left: bool,
    /// The words of the caller's frame that may hold one, a bit each as in
    /// `words`: the function wrote there ([`Exec::note_given`]).
    given: u64,
}

/// Returns the bit of the word of the caller's frame an offset lies in, `None`
/// below that frame and past the words a mask holds.
///
/// # Arguments
///
/// * `o` - The offset.
/// * `word` - A word's size in bytes.
fn word_bit(o: i64, word: i64) -> Option<u64> {
    u32::try_from(o.div_euclid(word))
        .ok()
        .and_then(|n| 1u64.checked_shl(n))
}

impl Escapes {
    /// Returns what a value reaches once it escapes.
    ///
    /// An address based in the caller's frame that may land anywhere (`&a1 +
    /// eax * 4` once a register holds it) reaches every parameter, wherever
    /// below them it lands.
    ///
    /// # Arguments
    ///
    /// * `e` - The value.
    /// * `lowest` - The lowest offset it reaches ([`Expr::frame_escape`]).
    /// * `held` - The variables that hold a frame address.
    /// * `conv` - The calling convention.
    /// * `joined` - The offset from which an address reaches the parameters:
    ///   zero, or that of a structure's part passed in registers.
    pub(super) fn of(
        e: &Expr,
        lowest: i64,
        held: &FramePointers,
        conv: &Conv,
        joined: i64,
    ) -> Escapes {
        let word = match e {
            Expr::Sp(k) if conv.lone_params => word_bit(*k, conv.word),
            _ => None,
        };
        let above = word.is_none() && (lowest >= joined || e.names_caller(held, joined));
        Escapes {
            local: (lowest < 0).then_some(lowest),
            caller: above.then_some(lowest.max(0)),
            words: word.unwrap_or(0),
            left: true,
            given: 0,
        }
    }

    /// Returns what escaped on either of two paths.
    ///
    /// # Arguments
    ///
    /// * `other` - What escaped on the other.
    pub(in crate::analysis::decompile) fn join(self, other: Escapes) -> Escapes {
        Escapes {
            local: min_opt(self.local, other.local),
            caller: min_opt(self.caller, other.caller),
            words: self.words | other.words,
            left: self.left || other.left,
            given: self.given | other.given,
        }
    }

    /// Tells whether a value that is no frame address by itself may be one of
    /// those that escaped. What the caller passed on the stack is none while no
    /// address of it escaped and nothing wrote there.
    ///
    /// # Arguments
    ///
    /// * `e` - The value.
    /// * `word` - A word's size in bytes.
    fn may_reach(self, e: &Expr, word: i64) -> bool {
        match e.frame_source(&|o| self.passed_still(o, word)) {
            FrameSource::Never => false,
            FrameSource::Memory => self.left,
            FrameSource::Frame => true,
        }
    }

    /// Tells whether a slot holds what the caller passed there still, or a
    /// value that is no address into the frame either.
    ///
    /// # Arguments
    ///
    /// * `o` - The slot's offset.
    /// * `word` - A word's size in bytes.
    fn passed_still(self, o: i64, word: i64) -> bool {
        self.caller.is_none()
            && word_bit(o, word).is_some_and(|bit| (self.words | self.given) & bit == 0)
    }
}

/// The bytes of the frame a call may write ([`Env::callee_reach`]).
#[derive(Debug, Clone, Copy)]
pub(in crate::analysis::decompile) struct CalleeReach {
    /// Those whose address escaped.
    escapes: Escapes,
    /// The stack words the callee owns: its home space and its arguments.
    passed: Option<Region>,
    /// A word's size in bytes.
    word: i64,
}

impl CalleeReach {
    /// Returns the bytes a call may write when other addresses escaped.
    ///
    /// # Arguments
    ///
    /// * `escapes` - What escaped.
    pub(in crate::analysis::decompile) fn given(self, escapes: Escapes) -> CalleeReach {
        CalleeReach { escapes, ..self }
    }

    /// Returns the parts of the frame they make up.
    fn regions(self) -> impl Iterator<Item = Region> {
        let Escapes {
            local,
            caller,
            words,
            left: _,
            given: _,
        } = self.escapes;
        let alone = (0..words.bit_width())
            .filter(move |n| (words >> n) & 1 == 1)
            .map(move |n| {
                let start = i64::from(n).saturating_mul(self.word);
                Region::Span(start, start.saturating_add(self.word))
            });
        let local = local.map(|lo| Region::Span(lo, 0));
        let above = caller.map(Region::From);
        [local, above, self.passed]
            .into_iter()
            .flatten()
            .chain(alone)
    }

    /// Tells whether they reach the bytes between two offsets.
    ///
    /// # Arguments
    ///
    /// * `start` - Their first offset.
    /// * `end` - The offset they end before.
    fn covers(self, start: i64, end: i64) -> bool {
        self.regions().any(|part| part.covers(start, end))
    }

    /// Tells whether a value reads any of them.
    ///
    /// # Arguments
    ///
    /// * `e` - The value.
    /// * `held` - The variables that hold a frame address.
    /// * `wide` - The bytes a slot read past [`SLOT_BYTES_MAX`] is read for
    ///   ([`Env::wide_reads`]).
    fn read_by(self, e: &Expr, held: &FramePointers, wide: &BTreeMap<i64, i64>) -> bool {
        self.regions().next().is_some()
            && e.reads_frame(held, &|read| {
                self.regions()
                    .any(|part| part.reaches(read, self.word, wide))
            })
    }
}

impl Env {
    /// Returns the bytes of the frame a call made here may write: those whose
    /// address escaped on some path here, and the stack words it is passed. A
    /// slot no address was handed out for is none of them.
    ///
    /// # Arguments
    ///
    /// * `conv` - The calling convention.
    /// * `words` - The stack words the call passes past the home space.
    pub(in crate::analysis::decompile) fn callee_reach(
        &self,
        conv: &Conv,
        words: usize,
    ) -> CalleeReach {
        let words = i64::try_from(words).unwrap_or(i64::MAX);
        let bytes = conv.shadow.saturating_add(words.saturating_mul(conv.word));
        let own = self.sp.filter(|_| bytes > 0);
        CalleeReach {
            escapes: self.escapes,
            passed: own.map(|sp| Region::Span(sp, sp.saturating_add(bytes))),
            word: conv.word,
        }
    }

    /// Tells whether a value reads bytes of the frame a call may write: after
    /// the call the same text reads what the callee left.
    ///
    /// # Arguments
    ///
    /// * `e` - The value.
    /// * `reach` - Those bytes.
    pub(in crate::analysis::decompile) fn reads_reached(
        &self,
        e: &Expr,
        reach: CalleeReach,
    ) -> bool {
        reach.read_by(e, &self.pointers, &self.wide_reads)
    }
}

impl Exec<'_, '_> {
    /// Lowers the escape floor when a stack address flows somewhere a callee can see it.
    ///
    /// Everything from that offset up to the caller frame may then be read by
    /// calls anywhere in the function, and the calls this point reaches may
    /// write what the address does ([`Env::escapes`]). A register no path here
    /// set hands out nothing.
    ///
    /// # Arguments
    ///
    /// * `e` - The value that escaped (an argument or a stored value).
    pub(in crate::analysis::decompile) fn note_escape(&mut self, e: &Expr) {
        let empty = matches!(e, Expr::Var(k) if is_register(*k)
            && (self.env.unset.contains(k)
                || !(self.env.touched.contains(k) || self.written_here.contains(k))));
        self.env.escapes.left |= !empty && self.source_of(e) == FrameSource::Frame;
        if let Some(k) = e.frame_escape(&self.env.pointers, self.env.sp) {
            self.ctx.escape_floor = Some(self.ctx.escape_floor.map_or(k, |f| f.min(k)));
            let conv = self.ctx.conv;
            let joined = self.ctx.frame.reaches_parameters_from(conv);
            let reached = Escapes::of(e, k, &self.env.pointers, conv, joined);
            self.env.escapes = self.env.escapes.join(reached);
        }
    }

    /// Returns where a value may have an address into the frame from here
    /// ([`Escapes::passed_still`]).
    ///
    /// # Arguments
    ///
    /// * `e` - The value.
    fn source_of(&self, e: &Expr) -> FrameSource {
        let (escapes, word) = (self.env.escapes, self.ctx.conv.word);
        e.frame_source(&|o| escapes.passed_still(o, word))
    }

    /// Notes a write to words of the caller's frame, whose slots may hold an
    /// address into this one after it ([`Escapes::passed_still`]).
    ///
    /// # Arguments
    ///
    /// * `written` - The bytes written.
    fn note_given(&mut self, written: Region) {
        let word = self.ctx.conv.word;
        self.env.escapes.given |= (0..u64::BITS)
            .filter(|&n| {
                let start = i64::from(n).saturating_mul(word);
                written.covers(start, start.saturating_add(word))
            })
            .fold(0, |bits, n| bits | (1 << n));
    }

    /// Notes the address a store to a slot keeps in the frame, as
    /// [`Exec::note_escape`] does: no memory outside the frame holds it yet,
    /// unless the slot may be a word passed to the next callee.
    ///
    /// # Arguments
    ///
    /// * `k` - The slot's offset.
    /// * `bytes` - The store's length.
    /// * `v` - The stored value.
    pub(super) fn note_kept(&mut self, k: i64, bytes: i64, v: &Expr) {
        let (conv, left) = (self.ctx.conv, self.env.escapes.left);
        if self.source_of(v) != FrameSource::Never {
            self.note_given(Region::Span(k, k.saturating_add(bytes)));
        }
        self.note_escape(v);
        let passed = conv.shadow.saturating_add(conv.word);
        if self.env.sp.is_some_and(|sp| k.saturating_sub(sp) >= passed) {
            self.env.escapes.left = left;
        }
    }

    /// Notes the addresses argument registers hand a callee
    /// ([`Exec::note_escape`]), before the call decides which values the
    /// callee may change.
    ///
    /// A callee of no known body may use a register no argument shows, so a
    /// call to one names them all.
    ///
    /// # Arguments
    ///
    /// * `registers` - The registers the callee may read.
    pub(in crate::analysis::decompile) fn note_handed(
        &mut self,
        registers: impl IntoIterator<Item = Key>,
    ) {
        for k in registers {
            let held = self.env.get(k);
            self.note_escape(&held);
        }
    }

    /// Copies the pending flag operands a call may change under them into
    /// temporaries ([`Exec::protect_flags`]): those that read memory, and
    /// those that read the frame bytes it may write.
    ///
    /// # Arguments
    ///
    /// * `reach` - Those bytes.
    pub(super) fn protect_flags_from(&mut self, reach: CalleeReach) {
        let wide = std::mem::take(&mut self.env.wide_reads);
        let held = self.env.pointers.clone();
        self.protect_flags(&|e: &Expr| e.mem_dependent() || reach.read_by(e, &held, &wide));
        self.env.wide_reads = wide;
    }

    /// Tells whether a value is the security cookie mixed with the stack or
    /// the frame pointer, what a `/GS` prologue stores in its guard slot
    /// ([`Headers::security_cookie`](crate::headers::Headers::security_cookie)).
    ///
    /// Only the check at the return reads it, so no address leaves with it.
    /// Any other address mixed with the cookie is an encoded pointer, which
    /// may be taken apart again, and escapes.
    ///
    /// # Arguments
    ///
    /// * `v` - The value stored to a slot.
    pub(super) fn mixes_cookie(&self, v: &Expr) -> bool {
        let Expr::Bin(Op::Xor, l, r) = v else {
            return false;
        };
        let cookie = |e: &Expr| {
            matches!(e, Expr::Var(Key::Global(a, _))
                if self.ctx.program.headers.security_cookie == Some(*a))
        };
        let frame = self.env.get(self.canon(Register::RBP));
        let own = |e: &Expr| *e == frame || self.env.sp.is_some_and(|sp| *e == Expr::Sp(sp));
        cookie(l) && own(r) || cookie(r) && own(l)
    }

    /// Returns how many bytes the last store to a slot wrote.
    ///
    /// The tail of a `ymm` store outlives an `xmm` store over its first
    /// half, whose length is then said too long: a store past its end
    /// writes it out for nothing.
    ///
    /// # Arguments
    ///
    /// * `k` - The slot's offset.
    /// * `bits` - The width [`Env::slot_bits`] holds for it.
    pub(super) fn stored_bytes(&self, k: i64, bits: u8) -> i64 {
        let past = k.saturating_add(SLOT_BYTES_MAX);
        match self.env.wide_stores.get(&past) {
            Some(tail) if bytes_of(bits) == SLOT_BYTES_MAX => tail.end.saturating_sub(k),
            _ => bytes_of(bits),
        }
    }

    /// Records a read of a slot for slot liveness, unless one store of the
    /// block wrote all of it before.
    ///
    /// # Arguments
    ///
    /// * `k` - Slot offset from the entry rsp.
    /// * `bits` - The width read.
    pub(super) fn note_slot_use(&mut self, k: i64, bits: u8) {
        let end = k.saturating_add(bytes_of(bits));
        let covered = self
            .slot_def
            .range(k.saturating_sub(STORE_BYTES_MAX - 1)..=k)
            .any(|(d, n)| d.saturating_add(*n) >= end);
        if !covered {
            let widest = self.slot_use.entry(k).or_default();
            *widest = (*widest).max(bits);
        }
    }

    /// Returns the lowest frame offset whose address escaped so far, and
    /// notes that the block's lift depends on it ([`Asked::floor`]).
    pub(super) fn escape_floor(&self) -> Option<i64> {
        self.asked.set(Asked {
            floor: true,
            ..self.asked.get()
        });
        self.ctx.escape_floor
    }

    /// Returns the slots read after each block and this block's row in them
    /// ([`BlockFacts::past_calls`]), and notes that the block's lift depends
    /// on them ([`Asked::past_calls`]).
    fn read_later(&self) -> Option<(&PastCalls, usize)> {
        self.asked.set(Asked {
            past_calls: true,
            ..self.asked.get()
        });
        self.past_calls
    }

    /// Tells whether a callee may reach bytes of a slot: its last store
    /// ends past the escape floor, wherever it starts (`movups [rsp+0x60],
    /// xmm0; lea rcx, [rsp+0x68]; call f`).
    ///
    /// # Arguments
    ///
    /// * `o` - The slot's offset.
    pub(super) fn exposed(&self, o: i64) -> bool {
        let Some(floor) = self.escape_floor() else {
            return false;
        };
        o >= floor
            || o.saturating_add(STORE_BYTES_MAX) > floor
                && self
                    .env
                    .slot_bits
                    .get(&o)
                    .is_some_and(|&bits| o.saturating_add(self.stored_bytes(o, bits)) > floor)
    }

    /// Tells whether a slot's value does not outlive a call: the callee may
    /// reach it ([`Exec::exposed`]), it lies in the callee's home slots, or
    /// an unknown stack pointer leaves open that it does.
    ///
    /// What a call forgets it writes out first where something may read it
    /// ([`Exec::kept_past_call`]).
    ///
    /// # Arguments
    ///
    /// * `o` - The slot's offset.
    pub(super) fn lost_to_call(&self, o: i64) -> bool {
        let home = |sp: i64| (sp..sp.saturating_add(self.ctx.conv.shadow)).contains(&o);
        self.exposed(o) || self.env.sp.is_none_or(home)
    }

    /// Tells whether a call has to leave a slot's pending value in the text:
    /// the callee may reach it, or the call loses it
    /// ([`Exec::lost_to_call`]) and something after the call may read the
    /// slot: the rest of the call's block ([`Ahead::is_last`]), taken to read
    /// every slot, or what runs after the block
    /// ([`BlockFacts::past_calls`]).
    ///
    /// # Arguments
    ///
    /// * `o` - The slot's offset.
    pub(super) fn kept_past_call(&self, o: i64) -> bool {
        let read = || {
            self.past_call()
                .is_none_or(|(slots, b)| slots.lost.contains(b, o))
        };
        self.exposed(o) || self.lost_to_call(o) && read()
    }

    /// Returns the slots something after the current call may read, with the
    /// block's row in them; `None` where every slot counts as read, as in the
    /// middle of a block.
    fn past_call(&self) -> Option<(&PastCalls, usize)> {
        self.ahead.is_last().then(|| self.read_later()).flatten()
    }

    /// Tells whether a slot's value ends at a call: the call loses it
    /// ([`Exec::lost_to_call`]), or took it for good
    /// ([`Exec::handed_over`]).
    ///
    /// # Arguments
    ///
    /// * `o` - The slot's offset.
    /// * `rendered` - The stack words the call shows as arguments.
    pub(super) fn ends_at_call(&self, o: i64, rendered: StackWords) -> bool {
        self.lost_to_call(o) || self.handed_over(o, rendered)
    }

    /// Tells whether a call takes a slot's pending value as a stack argument
    /// the text shows there, and nothing of the function reads it after.
    ///
    /// A stack argument is the callee's from the call on, so a later call has
    /// none of it without a new store. A value left pending would be written
    /// out once what it reads changes, or before an access that may reach any
    /// slot. A store some of whose bytes the call did not take stays, for the
    /// call they are meant for.
    ///
    /// A word the callee is stated to take is no part of a local array, so an
    /// index of no known bound reads it only from its own address up. A
    /// guessed one may be the array's first, which such an index reaches
    /// however it counts, or a local a later call is handed the address of.
    ///
    /// # Arguments
    ///
    /// * `o` - The slot's offset.
    /// * `rendered` - The stack words the call shows as arguments.
    pub(super) fn handed_over(&self, o: i64, rendered: StackWords) -> bool {
        if rendered.shown == 0
            || !self.env.vals.contains_key(&Key::Slot(o))
            || !self.taken_whole(o, rendered.shown)
        {
            return false;
        }
        let Some((slots, b)) = self.past_call() else {
            return false;
        };
        let read = if self.taken_whole(o, rendered.stated) {
            &slots.passed
        } else {
            &slots.lost
        };
        !read.contains(b, o)
    }

    /// Tells whether every byte of a slot's last store lies in the first
    /// stack words of a call.
    ///
    /// # Arguments
    ///
    /// * `o` - The slot's offset.
    /// * `words` - How many words.
    fn taken_whole(&self, o: i64, words: usize) -> bool {
        self.rendered_arg(o, words) && self.rendered_arg(self.stored_end(o) - 1, words)
    }

    /// Returns the offset a slot's last store ends before.
    ///
    /// # Arguments
    ///
    /// * `o` - The slot's offset.
    fn stored_end(&self, o: i64) -> i64 {
        let bits = self.env.slot_bits.get(&o).copied().unwrap_or(0);
        o.saturating_add(self.stored_bytes(o, bits))
    }

    /// Tells whether a stack word a call shows needs no store where the callee
    /// may change what its value reads: nothing reads the word again
    /// ([`Exec::handed_over`]), or the first dataflow round, which knows no
    /// later reads, is running and writes nothing for them.
    ///
    /// # Arguments
    ///
    /// * `o` - The slot's offset.
    /// * `rendered` - The stack words the call shows as arguments.
    fn left_to_callee(&self, o: i64, rendered: StackWords) -> bool {
        self.rendered_arg(o, rendered.shown)
            && (self.read_later().is_none() || self.handed_over(o, rendered))
    }

    /// Tells whether a call may change what a pending value reads: memory, or
    /// bytes of the frame the callee may write. A slot's value left to the
    /// callee ([`Exec::left_to_callee`]) is read before those change.
    ///
    /// # Arguments
    ///
    /// * `k` - The variable.
    /// * `v` - Its value.
    /// * `reach` - The bytes the callee may write.
    /// * `rendered` - The stack words the call shows as arguments.
    pub(super) fn changed_by_call(
        &self,
        k: Key,
        v: &Expr,
        reach: CalleeReach,
        rendered: StackWords,
    ) -> bool {
        let passed = || matches!(k, Key::Slot(o) if self.left_to_callee(o, rendered));
        v.mem_dependent() || !passed() && self.env.reads_reached(v, reach)
    }

    /// Tells whether a stack word a call shows is stored before it as well:
    /// the call loses the value ([`Exec::lost_to_call`]) and the function
    /// reads it again, or the word is only guessed to be an argument and its
    /// address escaped, so the callee may read it as a local (`x = 0;
    /// f(&x);`).
    ///
    /// # Arguments
    ///
    /// * `o` - The slot's offset.
    /// * `rendered` - The stack words the call shows as arguments.
    pub(super) fn stored_for_call(&self, o: i64, rendered: StackWords) -> bool {
        let read = || self.lost_to_call(o) && !self.handed_over(o, rendered);
        let local = || {
            let escaped = self.env.callee_reach(self.ctx.conv, 0);
            !self.taken_whole(o, rendered.stated) && escaped.covers(o, self.stored_end(o))
        };
        self.rendered_arg(o, rendered.shown) && self.read_later().is_some() && (read() || local())
    }

    /// Returns how many stack words the call being lifted passes.
    ///
    /// What the callee is stated to read ([`Exec::callee_stack_args`]),
    /// or the words its caller cleans up after it when those are more
    /// ([`Exec::cleaned`]); for an unknown callee on a 32-bit target, what
    /// was pushed for it since the last call.
    ///
    /// # Arguments
    ///
    /// * `target` - The callee's entry when the call is direct, or the
    ///   import slot it calls through.
    /// * `prototype` - What declares it ([`Exec::callee_prototype`]).
    ///
    /// # Returns
    ///
    /// The count, or `None` when nothing states it.
    pub(super) fn call_stack_args(
        &self,
        target: Option<u64>,
        prototype: Option<Prototype>,
    ) -> Option<u32> {
        self.callee_stack_args(target, prototype)
            .map(|c| self.cleaned.map_or(c, |n| c.max(n)))
            .or_else(|| self.fallback_stack_args(target))
    }

    /// Returns how many stack arguments the callee at `target` reads.
    ///
    /// # Arguments
    ///
    /// * `target` - The callee's entry, when the call is direct.
    /// * `prototype` - What declares it ([`Exec::callee_prototype`]).
    ///
    /// # Returns
    ///
    /// The count, as an import's prototype or the callee's own signature
    /// states it ([`callee_shape`]), or `None` for an unknown callee, an
    /// import thunk without a prototype, a system call stub nothing declares
    /// ([`stack_passed`]) or code outside the analysis.
    pub(super) fn callee_stack_args(
        &self,
        target: Option<u64>,
        prototype: Option<Prototype>,
    ) -> Option<u32> {
        if let Some(p) = prototype {
            if self.bitness() == 32 {
                return Some(u32::from(p.stack_params()));
            }
            let (count, floats) = p.positions();
            return Some(self.ctx.conv.stack_words(count, floats));
        }
        callee_shape(self.ctx, target?)?.passed
    }

    /// Returns the stack words a call shows, with those its body changes and
    /// how many of them its callee is stated to take: none where it takes more
    /// parameters than say where each passes ([`Conv::masks`]), so one may be a
    /// local.
    ///
    /// PERF: what the callee is stated to take only tells the words shown
    /// apart, so a call that shows none, as most 64-bit ones, does not ask.
    ///
    /// # Arguments
    ///
    /// * `target` - The callee's entry when the call is direct, or the
    ///   import slot it calls through.
    /// * `prototype` - What declares it ([`Exec::callee_prototype`]).
    /// * `shown` - How many the call's argument list shows.
    pub(super) fn stack_words(
        &self,
        target: Option<u64>,
        prototype: Option<Prototype>,
        shown: usize,
    ) -> StackWords {
        if shown == 0 {
            return StackWords::default();
        }
        let shape = target.and_then(|t| callee_shape(self.ctx, t));
        let changes = shape.as_ref().map(|s| s.changes).unwrap_or_default();
        let past = target.filter(|_| changes.hands_on);
        let past = past.map_or(0, |t| changed_past(self.ctx, t));
        let positions = match prototype {
            Some(p) => Some(p.positions().0),
            None => shape.as_ref().map(|s| s.count),
        };
        let stated = positions
            .filter(|&n| self.ctx.conv.masks(n))
            .and_then(|_| self.callee_stack_args(target, prototype))
            .and_then(|n| usize::try_from(n).ok());
        StackWords {
            shown,
            stated: stated.unwrap_or(0),
            changed: changes.own | past,
        }
    }

    /// Forgets every slot whose value does not outlive a call
    /// ([`Exec::ends_at_call`]), and gives each other one the callee stored
    /// to the value it left there ([`Exec::left_by_callee`]).
    ///
    /// # Arguments
    ///
    /// * `rendered` - The stack words the call shows as arguments.
    pub(super) fn end_slots_at_call(&mut self, rendered: StackWords) {
        let slots: Vec<i64> = self.env.slot_bits.keys().copied().collect();
        for o in slots {
            if self.ends_at_call(o, rendered) {
                self.env.vals.remove(&Key::Slot(o));
                self.env.slot_bits.remove(&o);
            } else if let Some(v) = self.left_by_callee(o, rendered) {
                self.env.narrow.remove(&Key::Slot(o));
                self.put([(Key::Slot(o), v)]);
            }
        }
    }

    /// Returns what a call left in a stack word its callee's body stores to:
    /// `arg_after_call(0x401009, 0)`, the first argument word of the call at
    /// that address.
    ///
    /// The word is the callee's own parameter, so in C the caller cannot read
    /// it back. Like `flags_b(x)`, the name is one nothing defines, and says
    /// the text does not know the value. A slot inside the word holds its bits
    /// from there up, `arg_after_call(0x140001019, 0) >> 32`.
    ///
    /// # Arguments
    ///
    /// * `o` - The slot's offset.
    /// * `rendered` - The stack words the call shows as arguments.
    ///
    /// # Returns
    ///
    /// `None` for a slot the callee is not known to change, and for one that
    /// holds a float or does not lie in one word.
    fn left_by_callee(&self, o: i64, rendered: StackWords) -> Option<Expr> {
        if rendered.changed == 0 || !self.rendered_arg(o, rendered.shown) {
            return None;
        }
        let (first, word) = (self.env.sp? + self.ctx.conv.shadow, self.ctx.conv.word);
        let nth = u32::try_from((o - first).div_euclid(word)).ok()?;
        let below = (o - first).rem_euclid(word) * 8;
        let ty = self.ty_of(Key::Slot(o));
        let float = matches!(ty, Ty::F32 | Ty::F64)
            || self.env.vals.get(&Key::Slot(o)).is_some_and(Expr::is_float);
        let bits = *self.env.slot_bits.get(&o)?;
        let within = below + i64::from(bits) <= word * 8;
        if float || !within || rendered.changed.checked_shr(nth).unwrap_or(0) & 1 == 0 {
            return None;
        }
        let full = self.word_ty().bits();
        let whole = Expr::Call(
            ARG_AFTER_CALL.to_owned(),
            vec![Expr::Const(self.at), Expr::Const(u64::from(nth))],
        );
        let below = Expr::Const(u64::try_from(below).ok()?);
        let part = fold(Op::Shr(full), whole, below, full);
        Some(if bits < full {
            mask(part, mask_bits(bits))
        } else {
            part
        })
    }

    /// Tells whether slot `o` is one of the outgoing stack arguments the
    /// next call's rendering shows.
    ///
    /// # Arguments
    ///
    /// * `o` - Slot offset.
    /// * `rendered` - How many argument slots above the shadow space the
    ///   call renders; zero when the stack pointer is unknown.
    pub(super) fn rendered_arg(&self, o: i64, rendered: usize) -> bool {
        let Some(sp) = self.env.sp else {
            return false;
        };
        let lo = sp + self.ctx.conv.shadow;
        let len = i64::try_from(rendered).unwrap_or(0) * self.ctx.conv.word;
        o >= lo && o < lo + len
    }

    /// Lifts a pop: reads the word at the stack pointer into the operand and
    /// moves the stack pointer up past it.
    ///
    /// A word popped into a register nothing reads later is no read of its
    /// slot: `pop ecx` after a call only takes its argument off the stack.
    ///
    /// # Arguments
    ///
    /// * `instr` - The instruction.
    /// * `word` - The bytes popped.
    /// * `ty` - Their type.
    pub(super) fn pop(&mut self, instr: &Instruction, word: i64, ty: Ty) {
        let unread = (instr.op0_kind() == OpKind::Register)
            .then(|| self.canon(instr.op0_register()))
            .filter(|k| self.dead_reg(*k));
        match (self.sp_slot(), unread) {
            (Some(sp), _) => {
                let read = self.slot_use.contains_key(&sp);
                let v = self.slot_read(sp, ty);
                if unread.is_some() && !read {
                    self.slot_use.remove(&sp);
                }
                self.env.sp = sp.checked_add(word);
                self.pop_arg(word);
                self.write_op0(instr, v);
            }
            (None, Some(k)) => self.clobber(k),
            (None, None) => self.unmodeled(instr),
        }
    }

    /// Lifts a push: moves the stack pointer down a word and stores there,
    /// or only makes room where the register holds nothing
    /// ([`Exec::makes_room`]).
    ///
    /// # Arguments
    ///
    /// * `word` - The bytes pushed.
    /// * `ty` - Their type.
    /// * `v` - The pushed value.
    pub(super) fn push(&mut self, word: i64, ty: Ty, v: Expr) {
        self.env.sp = self.env.sp.and_then(|sp| sp.checked_sub(word));
        let Some(sp) = self.sp_slot() else {
            return;
        };
        if self.makes_room(&v) {
            return self.make_room(sp, &v);
        }
        if self.seh_registered && !self.is_register_save(ty, &v) {
            self.push_arg(word);
        }
        self.slot_write(sp, ty, word, v);
    }

    /// Makes room for a word a push reserves ([`Exec::makes_room`]): its
    /// slot holds no value, and is pushed for the next call.
    ///
    /// The word holds nothing the text can name ([`Env::rooms`]) only where
    /// a call left the register so on every path: one that may hold its
    /// entry value ([`Env::inherited`]) may pass it on.
    ///
    /// # Arguments
    ///
    /// * `o` - The slot's offset.
    /// * `v` - The pushed value.
    pub(super) fn make_room(&mut self, o: i64, v: &Expr) {
        self.env.vals.remove(&Key::Slot(o));
        self.env.slot_bits.remove(&o);
        self.env.fresh.insert(Key::Slot(o));
        if matches!(v, Expr::Var(k) if self.env.inherited.contains(k)) {
            self.env.rooms.remove(&o);
        } else {
            self.env.rooms.insert(o);
        }
    }

    /// Ends the rooms a write may fill ([`Env::rooms`]), one the text shows
    /// no store for included, such as a register's save.
    ///
    /// PERF: only the rooms near the write are visited, so many stores
    /// beside many rooms stay linear.
    ///
    /// # Arguments
    ///
    /// * `written` - What the write may touch.
    pub(super) fn fill_rooms(&mut self, written: Region) {
        let word = self.ctx.conv.word;
        self.env
            .rooms
            .extract_if((Bound::Included(written.first()), written.end()), |&o| {
                written.covers(o, o.saturating_add(word))
            })
            .for_each(drop);
    }

    /// Ends what the wide stores wrote at or above the escape floor, which
    /// a call may have overwritten: a read there names its own slot, whose
    /// address the callee was handed. The callee may have filled the rooms
    /// there too ([`Env::rooms`]), and may have left another address in a slot
    /// it was handed the address of.
    pub(super) fn end_exposed_tails(&mut self) {
        let (reach, word) = (self.env.callee_reach(self.ctx.conv, 0), self.ctx.conv.word);
        self.env
            .pointers
            .lose_slot_floors(|o| reach.covers(o, o.saturating_add(word)));
        if let Some(floor) = self.escape_floor() {
            self.fill_rooms(Region::From(floor));
            self.env.wide_stores.retain(|&at, tail| {
                tail.end = tail.end.min(floor);
                at < floor
            });
        }
    }

    /// Returns the slots whose last store overlaps an access of the frame,
    /// each with the width [`Env::slot_bits`] holds for it, lowest first.
    ///
    /// # Arguments
    ///
    /// * `k` - The access's offset.
    /// * `bytes` - Its length.
    pub(super) fn stores_over(&self, k: i64, bytes: i64) -> Vec<(i64, u8)> {
        let near = k.saturating_sub(STORE_BYTES_MAX)..k.saturating_add(bytes);
        self.env
            .slot_bits
            .range(near)
            .map(|(&o, &bits)| (o, bits))
            .filter(|&(o, bits)| ranges_overlap(o, self.stored_bytes(o, bits), k, bytes))
            .collect()
    }

    /// Notes which bytes a store to a slot wrote past what its variable
    /// says ([`Env::wide_stores`]), and that the bytes it wrote are no
    /// longer an earlier store's, nor part of a frame address another slot
    /// held ([`Env::pointers`]).
    ///
    /// # Arguments
    ///
    /// * `k` - The slot's offset.
    /// * `bytes` - The store's length; one past [`STORE_BYTES_MAX`] is no
    ///   vector store, and only ends what it covers.
    pub(super) fn note_wide_store(&mut self, k: i64, bytes: i64) {
        let end = k.saturating_add(bytes);
        self.env
            .pointers
            .forget_span(k, end, self.ctx.conv.word, Some(k));
        let covered: Vec<(i64, WideTail)> = self
            .env
            .wide_stores
            .range(k.saturating_sub(STORE_BYTES_MAX)..end)
            .filter(|(_, tail)| tail.end > k)
            .map(|(&at, &tail)| (at, tail))
            .collect();
        for (at, tail) in covered {
            self.env.wide_stores.remove(&at);
            if at < k {
                self.env.wide_stores.insert(at, WideTail { end: k, ..tail });
            }
            if end < tail.end {
                raise(&mut self.env.wide_stores, &BTreeMap::from([(end, tail)]));
            }
        }
        if (SLOT_BYTES_MAX + 1..=STORE_BYTES_MAX).contains(&bytes) {
            let past = k.saturating_add(SLOT_BYTES_MAX);
            self.env.wide_stores.insert(past, WideTail { end, slot: k });
            self.ctx.frame.note_length(k, bytes);
        }
    }

    /// Returns the slot of the wide store that wrote bytes of a range past
    /// its first sixteen, if one did.
    ///
    /// # Arguments
    ///
    /// * `k` - The range's first offset.
    /// * `end` - The offset it ends before.
    fn wide_store_over(&self, k: i64, end: i64) -> Option<i64> {
        self.env
            .wide_stores
            .range(k.saturating_sub(STORE_BYTES_MAX)..end)
            .find(|(_, tail)| tail.end > k)
            .map(|(_, tail)| tail.slot)
    }

    /// Returns the lowest offset a store a slot's read writes out may
    /// cover: the read's own, or the start of the store it is read as a
    /// view of ([`Exec::read_wide_tail`], [`Exec::slot_view`]), which a
    /// later, shorter store there no longer reaches past.
    ///
    /// # Arguments
    ///
    /// * `k` - The offset read.
    /// * `bytes` - The read's length.
    fn read_start(&self, k: i64, bytes: i64) -> i64 {
        let viewed = self
            .slot_def
            .range(k.saturating_sub(STORE_BYTES_MAX)..k)
            .find(|&(&d, &n)| d.saturating_add(n) > k)
            .map(|(&d, _)| d);
        let wide = self.wide_store_over(k, k.saturating_add(bytes));
        viewed.into_iter().chain(wide).fold(k, i64::min)
    }

    /// Reads bytes a `ymm` or `zmm` store wrote past the first sixteen,
    /// through the slot stored: after `vmovups [rsp+0x30], ymm0` the qword
    /// at `[rsp+0x48]` is `*(uint64_t*)(&local_48 + 0x18)`, and `local_30`
    /// still names what an older store left there.
    ///
    /// The stores pending over those bytes are written out first, the wide
    /// one among them.
    ///
    /// # Arguments
    ///
    /// * `k` - The offset read.
    /// * `ty` - The access type.
    ///
    /// # Returns
    ///
    /// The read, or `None` when it touches no such bytes.
    pub(super) fn read_wide_tail(&mut self, k: i64, ty: Ty) -> Option<Expr> {
        let end = k.saturating_add(bytes_of(ty.bits()));
        let slot = self.wide_store_over(k, end)?;
        let into = u64::try_from(k.checked_sub(slot)?).ok()?;
        let len = u32::try_from(end.checked_sub(slot)?).ok()?;
        self.note_slot(slot, Ty::U128);
        self.ctx.frame.note_read_past(slot);
        let base = Expr::Sp(slot);
        self.settle_load(&base, Some(len));
        let addr = Expr::Bin(Op::Add, Box::new(base), Box::new(Expr::Const(into)));
        Some(Expr::deref(addr, ty))
    }

    /// Accounts for the bytes a load of a slot reads past the
    /// [`SLOT_BYTES_MAX`] its value says: the stores to other slots pending
    /// there are written out, slot liveness sees them read, and the load's
    /// length is kept for a store that overwrites them
    /// ([`Env::wide_reads`]).
    ///
    /// # Arguments
    ///
    /// * `k` - The slot's offset.
    /// * `bytes` - The load's length, more than [`SLOT_BYTES_MAX`].
    pub(super) fn read_past_slot(&mut self, k: i64, bytes: i64) {
        let past = k.saturating_add(SLOT_BYTES_MAX);
        self.note_frame_read(SlotUse::Window(past, k.saturating_add(bytes)));
        for (o, _) in self.stores_over(past, bytes - SLOT_BYTES_MAX) {
            if o != k {
                self.materialize(Key::Slot(o), &mut Vec::new(), None);
            }
        }
        let widest = self.env.wide_reads.entry(k).or_default();
        *widest = bytes.max(*widest);
    }

    /// Writes out every value that reads bytes a store to a slot is about
    /// to overwrite through another offset than the slot's.
    ///
    /// The store stays pending, and writing it out protects the readers of
    /// the slot it names ([`Exec::protect_readers`]), not a read of its
    /// bytes at another offset: `mov eax, [rsp+0xc]` before `mov [rsp+8],
    /// rcx` would read the new bytes.
    ///
    /// # Arguments
    ///
    /// * `k` - The slot's offset.
    /// * `bytes` - The store's length.
    /// * `covered` - The pending stores the caller writes out next, each
    ///   with its width in bits.
    /// * `stored` - The stored value, where it has a model, and its type:
    ///   copied into a temporary when it reads a variable written out here
    ///   or by the caller ([`Exec::written_with`]), or bytes it overwrites.
    pub(super) fn settle_overwritten(
        &mut self,
        k: i64,
        bytes: i64,
        covered: &[(i64, u8)],
        stored: Option<(&mut Expr, Ty)>,
    ) {
        let wide = std::mem::take(&mut self.env.wide_reads);
        let held = self.env.pointers.clone();
        let word = self.ctx.conv.word;
        let over = |o: i64, len: i64| o != k && ranges_overlap(o, len, k, bytes);
        let reads = |e: &Expr| {
            e.reads_frame(&held, &|read| match read {
                FrameRead::At(o, Ty::U128) => {
                    over(o, wide.get(&o).copied().unwrap_or(SLOT_BYTES_MAX))
                }
                FrameRead::At(o, ty) => over(o, bytes_of(ty.bits())),
                FrameRead::Named(o) => over(o, word),
                FrameRead::From(b) => b > k && b < k.saturating_add(bytes),
            })
        };
        let settles = !self.ctx.symbolic_only;
        let readers = if settles {
            self.frame_readers(&|r, e| r != Key::Slot(k) && reads(e))
        } else {
            Vec::new()
        };
        let pending = self.pending(!covered.is_empty() || !readers.is_empty());
        let changes = |v: &Expr| {
            let written = self.written_with(&|r, _| {
                readers.binary_search(&r).is_ok() || covered.iter().any(|&(o, _)| r == Key::Slot(o))
            });
            written.iter().any(|r| v.may_read(*r, &held))
        };
        if let Some((v, ty)) = stored
            && ((settles && reads(v))
                || (pending.iter().any(|r| v.may_read(*r, &held)) && changes(v)))
        {
            *v = self.tmp_of(v, ty);
        }
        self.write_out_readers(readers);
        if settles {
            self.protect_flags(&reads);
        }
        self.env.wide_reads = wide;
    }

    /// Returns the variables whose pending value reads the frame and
    /// satisfies `pred`, in the order they are written out.
    ///
    /// PERF: the first call visits every pending value; a later one visits
    /// only those [`Exec::note_reader`] noted, so a store costs the pending
    /// reads of the frame: none in a block that spills registers and
    /// constants, and at most one visit per store and pending read in one
    /// that copies slot to slot. A variable whose value was written out or
    /// forgotten leaves the visited ones here.
    ///
    /// # Arguments
    ///
    /// * `pred` - Predicate over a variable and its value.
    fn frame_readers(&mut self, pred: &dyn Fn(Key, &Expr) -> bool) -> Vec<Key> {
        let (vals, held) = (&self.env.vals, &self.env.pointers);
        let readers = self.readers.get_or_insert_with(|| {
            vals.iter()
                .filter(|(_, v)| v.reads_frame(held, &|_| true))
                .map(|(k, _)| *k)
                .collect()
        });
        let mut found = Vec::new();
        readers.retain(|&k| {
            let value = vals.get(&k);
            if value.is_some_and(|v| pred(k, v)) {
                found.push(k);
            }
            value.is_some()
        });
        found
    }

    /// Notes whether the value a variable is about to hold reads the frame,
    /// once [`Exec::frame_readers`] has asked.
    ///
    /// # Arguments
    ///
    /// * `k` - The variable.
    /// * `v` - Its new value.
    fn note_reader(&mut self, k: Key, v: &Expr) {
        let Some(readers) = &mut self.readers else {
            return;
        };
        if v.reads_frame(&self.env.pointers, &|_| true) {
            readers.insert(k);
        } else {
            readers.remove(&k);
        }
    }

    /// Records a value as [`Env::set`] does.
    ///
    /// # Arguments
    ///
    /// * `k` - The variable.
    /// * `v` - Its new value.
    pub(super) fn set(&mut self, k: Key, v: Expr) {
        self.note_reader(k, &v);
        self.shown.remove(&k);
        self.env.set(k, v);
    }

    /// Puts values in the environment and leaves every other fact about
    /// their variables as it is.
    ///
    /// # Arguments
    ///
    /// * `values` - The variables, each with its value.
    pub(in crate::analysis::decompile) fn put(
        &mut self,
        values: impl IntoIterator<Item = (Key, Expr)>,
    ) {
        for (k, v) in values {
            self.note_reader(k, &v);
            self.shown.remove(&k);
            self.env.vals.insert(k, v);
        }
    }

    /// Returns the address of the memory operand an instruction reads of the
    /// frame, for a bit string the word its bit index names.
    ///
    /// # Arguments
    ///
    /// * `instr` - The instruction.
    ///
    /// # Returns
    ///
    /// `None` when it reads no memory operand, or none of the frame.
    fn frame_read(&mut self, instr: &Instruction) -> Option<Expr> {
        let op = (0..instr.op_count()).find(|&op| instr.op_kind(op) == OpKind::Memory)?;
        let word = match instr.mnemonic() {
            Mnemonic::Bt | Mnemonic::Bts | Mnemonic::Btr | Mnemonic::Btc => {
                self.bit_string(instr, op_bits(instr))
            }
            _ => None,
        };
        let addr = word.map_or_else(|| self.addr(instr, op), |(addr, _)| addr);
        let reads = addr.frame_base(&self.env.pointers).is_some()
            && access_reads(self.info.info(instr).op_access(op));
        reads.then_some(addr)
    }

    /// Settles the frame before a load whose value has no model: the stores
    /// it reads are written out, and slot liveness sees them read.
    ///
    /// # Arguments
    ///
    /// * `addr` - The load's address.
    /// * `len` - Its length in bytes, when known.
    pub(in crate::analysis::decompile) fn settle_load(&mut self, addr: &Expr, len: Option<u32>) {
        let len = len.map(|n| Expr::Const(u64::from(n)));
        self.settle_frame_region(addr, len.as_ref(), false, false);
    }

    /// Returns each place in memory an instruction touches, with how: the
    /// operand it spells, and what it reaches through a register it does
    /// not (`lodsb` at `rsi`, `popf` at `rsp`, `maskmovdqu` at `rdi`, the
    /// store of `movdir64b rcx, [rdx]` at `rcx`).
    ///
    /// A repeated string instruction touches as many elements as its count
    /// says, when a constant does.
    ///
    /// # Arguments
    ///
    /// * `instr` - The instruction.
    ///
    /// # Returns
    ///
    /// The place is `None` when it may be any slot of the frame: that of a
    /// repeated string instruction there, with the direction flag not known
    /// clear.
    pub(super) fn touched(&mut self, instr: &Instruction) -> Vec<(Option<Place>, OpAccess)> {
        let info = self.info.info(instr);
        let spelled = (0..instr.op_count())
            .find(|&op| instr.op_kind(op) == OpKind::Memory)
            .map(|op| (op, info.op_access(op)));
        let used = info.used_memory().to_vec();
        let part = |r: Register| match r {
            Register::None => Expr::Const(0),
            _ => self.reg_read(r),
        };
        let place = |m: &UsedMemory| {
            let element = memory_len(instr.memory_size());
            if let Some((op, access)) = spelled
                && access == m.access()
            {
                return Some((self.addr(instr, op), element));
            }
            let base = fold(Op::Add, part(m.base()), Expr::Const(m.displacement()), 64);
            let index = fold(Op::Mul, part(m.index()), Expr::Const(m.scale().into()), 64);
            let at = fold(Op::Add, base, index, 64);
            if !repeats(instr) {
                return Some((at, memory_len(m.memory_size())));
            }
            if self.env.df != Some(false) && at.frame_base(&self.env.pointers).is_some() {
                return None;
            }
            let len = self
                .string_count()
                .zip(element)
                .and_then(|(n, size)| u32::try_from(n.checked_mul(size.into())?).ok());
            Some((at, len))
        };
        used.iter().map(|m| (place(m), m.access())).collect()
    }

    /// Settles the frame before an instruction reads memory with no model
    /// of the read ([`Exec::settle_unmodeled`]).
    ///
    /// # Arguments
    ///
    /// * `instr` - The instruction.
    pub(super) fn settle_reads(&mut self, instr: &Instruction) {
        for (place, access) in self.touched(instr) {
            if access_reads(access) {
                self.settle_unmodeled(place.as_ref(), Touch::Read);
            }
        }
    }

    /// Settles the frame, and for a write every value read from memory,
    /// before an instruction without a model touches a place in memory.
    ///
    /// What it reads is settled before what it writes: the stores pending
    /// there are written out for the read, then what the slots held is
    /// forgotten.
    ///
    /// # Arguments
    ///
    /// * `place` - The place, `None` when it may be any slot.
    /// * `touch` - What it does there.
    pub(in crate::analysis::decompile) fn settle_unmodeled(
        &mut self,
        place: Option<&Place>,
        touch: Touch,
    ) {
        self.env.escapes.left = true;
        let (reads, writes) = match touch {
            Touch::Read => (true, false),
            Touch::Write => (false, true),
            Touch::Update => (true, true),
        };
        if reads {
            match place {
                Some((at, len)) => self.settle_load(at, *len),
                None => self.settle_region(Region::Any(i64::MIN), false),
            }
        }
        if writes {
            if let Some(p) = &mut self.ctx.probe {
                p.asm();
            }
            match place {
                Some((at, len)) => self.settle_store(at, *len),
                None => self.settle_region(Region::Any(i64::MIN), true),
            }
            self.protect_memory();
        }
    }

    /// Returns the stores an instruction's read writes out.
    ///
    /// # Arguments
    ///
    /// * `at` - The address read.
    /// * `len` - The read's length, when known.
    ///
    /// # Returns
    ///
    /// `None` when the address is none of the frame.
    fn read_region(&self, at: &Expr, len: Option<u32>) -> Option<Region> {
        match (at, len.map(i64::from)) {
            (Expr::Sp(k), Some(n)) => {
                Some(Region::Span(self.read_start(*k, n), k.saturating_add(n)))
            }
            _ => self.region(at, None, false),
        }
    }

    /// Settles the frame before an access through a computed address, whose
    /// index is copied out when it reads a variable with a pending value. An
    /// access that puts nothing in the text first needs no copy
    /// ([`Exec::settles`]).
    ///
    /// The slots the access may touch are taken from the address as the
    /// instruction gives it. The copy says nothing of its value, so an index
    /// kept small by a mask would seem to reach below its base once copied,
    /// and stores the access cannot reach would be written out around
    /// operands already read.
    ///
    /// A stored value that is no address of the frame leaves none in the
    /// parameters it may land on ([`Escapes::passed_still`]).
    ///
    /// # Arguments
    ///
    /// * `addr` - The address.
    /// * `stored` - The value a store writes there and its type, copied out
    ///   as the index is; `None` for a load.
    ///
    /// # Returns
    ///
    /// The address to access.
    pub(super) fn settle_computed(&mut self, addr: Expr, stored: Option<(&mut Expr, Ty)>) -> Expr {
        let Some(region) = self.region(&addr, None, false) else {
            let mut addr = addr;
            match (self.escaped(&addr), stored) {
                (Some(reach), Some((v, ty))) => {
                    self.settle_escaped(reach, Touch::Write, Some(&mut addr), &mut [(v, ty)]);
                }
                (Some(reach), None) => {
                    self.settle_escaped(reach, Touch::Read, Some(&mut addr), &mut []);
                }
                (None, _) => {}
            }
            return addr;
        };
        let given = self.env.escapes.given;
        let number =
            (stored.as_ref()).is_some_and(|(v, _)| self.source_of(v) == FrameSource::Never);
        let settles = self.settles(region, stored.is_some());
        let pending = self.pending(settles);
        let addr = self.hold_index(addr, &pending);
        if let Some((v, ty)) = stored {
            *v = self.hold_pending_reads(v.clone(), ty, &pending);
            self.settle_region(region, true);
            self.join_stored(region, v);
        } else {
            self.settle_region(region, false);
        }
        if number {
            self.env.escapes.given = given;
        }
        addr
    }

    /// Adds where a stored value points to each slot that holds a frame
    /// address and that the store may write: `*pp = &b` for a `pp` that may
    /// be `&p`. One that may be an address nothing says is one, as a loaded one
    /// may, points anywhere, where what float arithmetic leaves is none.
    ///
    /// # Arguments
    ///
    /// * `region` - The bytes the store may write.
    /// * `v` - The value.
    fn join_stored(&mut self, region: Region, v: &Expr) {
        let word = self.ctx.conv.word;
        let computed = matches!(v, Expr::Bin(..) | Expr::Un(..) | Expr::Cast(..)) && v.is_float();
        let hidden = !computed && self.env.pointers.may_hide(v);
        let at = self.env.pointers.of(v);
        if self.ctx.symbolic_only || !(hidden || at.is_some()) {
            return;
        }
        let written: Vec<i64> = self
            .env
            .pointers
            .slots(region.first())
            .filter(|&o| region.covers(o, o.saturating_add(word)))
            .collect();
        for o in written {
            self.env.pointers.join(Key::Slot(o), at);
            if hidden {
                self.env.pointers.lose_floor(Key::Slot(o));
            }
        }
    }

    /// Reads the elements of one load of several, each as memory was before
    /// the instruction.
    ///
    /// Reading one may write out a store whose slot the value of another
    /// names (`str r2, [sp]; strb r3, [sp, #4]; ldrd r0, r1, [sp]` with
    /// `r2` the old word at `[sp, #4]`), so every store the reads write out
    /// is written out before a value is kept.
    ///
    /// What each may touch is taken from its address before the index is
    /// copied out, as [`Exec::settle_computed`] takes it.
    ///
    /// PERF: only a computed address has an index to hold, and only against
    /// a store written out, so any other load costs no visit of the pending
    /// values.
    ///
    /// # Arguments
    ///
    /// * `at` - The elements' addresses.
    /// * `ty` - What each moves.
    ///
    /// # Returns
    ///
    /// The values, in the order of the addresses.
    pub(in crate::analysis::decompile) fn read_each(
        &mut self,
        mut at: Vec<Expr>,
        ty: Ty,
    ) -> Vec<Expr> {
        if let Some(reach) = at.iter().find_map(|a| self.escaped(a)) {
            let word = self.word_ty();
            let mut held: Vec<_> = at.iter_mut().map(|a| (a, word)).collect();
            self.settle_escaped(reach, Touch::Read, None, &mut held);
        }
        let regions = self.element_regions(&at, ty);
        let computed =
            |(a, region): (&Expr, &Option<Region>)| !matches!(a, Expr::Sp(_)) && region.is_some();
        let pending = self.pending(
            at.iter().zip(&regions).any(computed)
                && regions.iter().flatten().any(|&r| self.writes_out(r)),
        );
        for a in &mut at {
            *a = self.hold_index(a.clone(), &pending);
        }
        self.settle_regions(&at, &regions, ty);
        at.into_iter()
            .map(|a| match a {
                Expr::Sp(_) | Expr::Const(_) => self.read_at(a, ty),
                computed => Expr::deref(computed, ty),
            })
            .collect()
    }

    /// Returns the stores to the frame each element of a load reads, `None`
    /// for one that reads none.
    ///
    /// # Arguments
    ///
    /// * `at` - The elements' addresses.
    /// * `ty` - What each moves.
    fn element_regions(&self, at: &[Expr], ty: Ty) -> Vec<Option<Region>> {
        let len = u32::try_from(bytes_of(ty.bits())).ok();
        at.iter().map(|a| self.read_region(a, len)).collect()
    }

    /// Writes out the stores to the frame that a load's reads of its
    /// elements write out.
    ///
    /// A store an element reads whole stays pending, its value the
    /// element's.
    ///
    /// # Arguments
    ///
    /// * `at` - The elements' addresses.
    /// * `ty` - What each moves.
    pub(in crate::analysis::decompile) fn settle_elements(&mut self, at: &[Expr], ty: Ty) {
        let regions = self.element_regions(at, ty);
        self.settle_regions(at, &regions, ty);
    }

    /// Settles the frame as [`Exec::settle_elements`] does, for elements
    /// whose stores are known.
    ///
    /// # Arguments
    ///
    /// * `at` - The elements' addresses.
    /// * `regions` - The stores each reads ([`Exec::element_regions`]).
    /// * `ty` - What each moves.
    fn settle_regions(&mut self, at: &[Expr], regions: &[Option<Region>], ty: Ty) {
        for (a, region) in at.iter().zip(regions) {
            let Some(region) = *region else {
                self.settle_load(a, None);
                continue;
            };
            let Expr::Sp(k) = *a else {
                self.settle_region(region, false);
                continue;
            };
            let bits = ty.bits();
            let partial = self
                .pending_stores(region.first(), region)
                .any(|o| o != k || self.env.slot_bits.get(&o) != Some(&bits));
            if partial {
                self.read_at(a.clone(), ty);
            }
        }
    }

    /// Writes out the stores to the frame that a write through `at` may
    /// overwrite, before the instruction that writes there reads its
    /// registers: one that holds what such a slot held is written out with
    /// it, and only its name then says what the machine reads.
    ///
    /// # Arguments
    ///
    /// * `at` - The address.
    pub(in crate::analysis::decompile) fn write_out_over(&mut self, at: &Expr) {
        if let Some(region) = self.region(at, None, false) {
            self.write_out_slots(region);
        }
    }

    /// Reads an instruction's memory operand ahead of its registers, where
    /// that read writes out a store to the frame a pending value may read
    /// around.
    ///
    /// The store changes what its slot's name reads. After `mov eax,
    /// [rsp+8]; movsd [rsp+8], xmm0`, the `eax` of `xor eax, [rsp+0xc]`
    /// is the old slot, and the operand writes the new one out: a register
    /// taken before that would name the new bytes, and one no later
    /// instruction reads would be dropped. Written out here, with every
    /// register and flag the instruction reads kept, they read right in any
    /// order. A string instruction reads through registers, and a repeated
    /// one also writes out the stores to what it writes, so both count.
    ///
    /// A round that writes a store out is followed by another
    /// ([`SETTLE_ROUNDS`]).
    ///
    /// PERF: only the stores the read writes out are held against the
    /// pending reads of the frame, and each is written out once, so a read
    /// that finds none costs no visit of those reads.
    ///
    /// # Arguments
    ///
    /// * `instr` - The instruction about to be lifted.
    pub(super) fn settle_operand_read(&mut self, instr: &Instruction) {
        self.settle_pointed(instr);
        for _ in 0..SETTLE_ROUNDS {
            if !self.settle_operand_round(instr) {
                return;
            }
        }
    }

    /// Writes out the stores an instruction may read through an address handed
    /// out ([`Exec::settle_escaped`]), ahead of its registers as
    /// [`Exec::settle_operand_read`] does those of the frame.
    ///
    /// # Arguments
    ///
    /// * `instr` - The instruction about to be lifted.
    fn settle_pointed(&mut self, instr: &Instruction) {
        if self.env.slot_bits.is_empty() || self.env.escapes == Escapes::default() {
            return;
        }
        let pointed = self
            .touched(instr)
            .into_iter()
            .filter(|&(_, access)| access_reads(access))
            .find_map(|(place, _)| self.escaped(&place?.0));
        if let Some(reach) = pointed {
            let flags = instr.rflags_read() & !RflagsBits::DF;
            self.keeping_operands(instr, flags, |ex| {
                ex.settle_escaped(reach, Touch::Read, None, &mut []);
            });
        }
    }

    /// Settles the frame with every register and flag an instruction reads
    /// kept, so that what is written out leaves them right.
    ///
    /// # Arguments
    ///
    /// * `instr` - The instruction about to be lifted.
    /// * `flags` - The flags it reads.
    /// * `settle` - Writes out what the instruction reads.
    fn keeping_operands(
        &mut self,
        instr: &Instruction,
        flags: u32,
        settle: impl FnOnce(&mut Self),
    ) {
        let bitness = self.ctx.bitness;
        let used = self.info.info(instr).used_registers();
        let read: Vec<Key> = used
            .iter()
            .filter(|r| access_reads(r.access()))
            .map(|r| Key::Reg(canon(r.register(), bitness)))
            .collect();
        let kept = self.keep_reads(read);
        let flags_needed = self.flags_needed;
        self.flags_needed |= flags;
        settle(self);
        self.flags_needed = flags_needed;
        self.release_reads(&kept);
    }

    /// Runs one round of [`Exec::settle_operand_read`].
    ///
    /// # Arguments
    ///
    /// * `instr` - The instruction about to be lifted.
    ///
    /// # Returns
    ///
    /// Whether it wrote a store out.
    fn settle_operand_round(&mut self, instr: &Instruction) -> bool {
        let flags = instr.rflags_read() & !RflagsBits::DF;
        let unread = self.readers.as_ref().is_some_and(BTreeSet::is_empty);
        let settled = self.env.slot_bits.is_empty();
        if self.ctx.symbolic_only || settled || (unread && flags == 0) {
            return false;
        }
        let addr = self.frame_read(instr);
        let ty = Self::mem_ty(instr);
        let regions: SmallVec<[Region; 2]> = match &addr {
            Some(at) => self
                .read_region(at, memory_len(instr.memory_size()))
                .into_iter()
                .collect(),
            None if instr.is_string_instruction() => self
                .touched(instr)
                .into_iter()
                .filter(|&(_, access)| repeats(instr) || access_reads(access))
                .filter_map(|(place, _)| match place {
                    Some((at, len)) => self.read_region(&at, len),
                    None => Some(Region::Any(i64::MIN)),
                })
                .collect(),
            None => return false,
        };
        let whole =
            |o: i64| addr == Some(Expr::Sp(o)) && self.env.slot_bits.get(&o) == Some(&ty.bits());
        let held: Vec<Key> = regions
            .iter()
            .flat_map(|&region| self.pending_stores(region.first(), region))
            .filter(|&o| !whole(o))
            .map(Key::Slot)
            .collect();
        let pointers = self.env.pointers.clone();
        let read_around =
            |r: Key, v: &Expr| held.iter().any(|&k| k != r && v.may_read(k, &pointers));
        if held.is_empty() || (flags == 0 && self.frame_readers(&read_around).is_empty()) {
            return false;
        }
        self.keeping_operands(instr, flags, |ex| {
            if let Some(at @ Expr::Sp(_)) = addr {
                ex.read_operand(at, ty, operand_bytes(instr));
            } else {
                for region in regions {
                    ex.write_out_slots(region);
                }
            }
        });
        true
    }

    /// Settles the frame before a store the environment holds no value for,
    /// by an instruction without a model or an atomic: the pending stores
    /// and reads of the bytes it writes are written out, and what the slots
    /// there held is forgotten.
    ///
    /// # Arguments
    ///
    /// * `addr` - The store's address.
    /// * `len` - Its length in bytes, when known: it reaches every slot
    ///   from its address up otherwise.
    pub(in crate::analysis::decompile) fn settle_store(&mut self, addr: &Expr, len: Option<u32>) {
        let Expr::Sp(k) = *addr else {
            return self.settle_frame_region(addr, None, false, true);
        };
        let bytes = len.map_or(i64::MAX, i64::from);
        let stores = self.stores_over(k, bytes);
        self.settle_overwritten(k, bytes, &[], None);
        for (o, _) in stores {
            self.materialize(Key::Slot(o), &mut Vec::new(), None);
            self.clobber(Key::Slot(o));
        }
        self.clobber(Key::Slot(k));
        let written = Region::Span(k, k.saturating_add(bytes));
        self.fill_rooms(written);
        self.note_given(written);
        self.note_wide_store(k, bytes);
    }

    /// Settles the frame before an atomic read-modify-write of it: the
    /// stores it reads are written out, slot liveness sees them read, and
    /// the slots it writes are settled as [`Exec::settle_store`] settles
    /// them.
    ///
    /// An operand that reads a variable these writes may change is copied
    /// into a temporary first, and so is one that reads the bytes the
    /// atomic writes when a later flag reader may ask for it.
    ///
    /// # Arguments
    ///
    /// * `addr` - The address, whose index may be copied out.
    /// * `ty` - The access type.
    /// * `flight` - The other operands.
    pub(super) fn settle_atomic(&mut self, addr: &mut Expr, ty: Ty, flight: &mut [&mut Expr]) {
        let len = u32::try_from(bytes_of(ty.bits())).ok();
        let bytes = len.map(|n| Expr::Const(u64::from(n)));
        let Some(region) = self.region(addr, bytes.as_ref(), false) else {
            if let Some(reach) = self.escaped(addr) {
                let mut operands: Vec<_> = flight.iter_mut().map(|e| (&mut **e, ty)).collect();
                self.settle_escaped(reach, Touch::Update, Some(addr), &mut operands);
            }
            return;
        };
        let word = self.ctx.conv.word;
        let pending = self.pending(true);
        for e in flight.iter_mut() {
            let changed = e.reads_frame(&self.env.pointers, &|read| {
                region.reaches(read, word, &self.env.wide_reads)
            });
            **e = if self.flags_needed != 0 && changed {
                self.tmp_of(e, ty)
            } else {
                self.hold_pending_reads(e.clone(), ty, &pending)
            };
        }
        *addr = self.hold_index(addr.clone(), &pending);
        if matches!(addr, Expr::Sp(_)) {
            self.settle_load(addr, len);
            self.settle_store(addr, len);
        } else {
            self.settle_region(region, false);
            self.settle_region(region, true);
        }
    }

    /// Returns the stores an access of the frame may touch
    /// ([`Exec::settle_frame_region`]).
    ///
    /// # Arguments
    ///
    /// * `addr` - The access's address.
    /// * `len` - Its length in bytes, when known.
    /// * `backward` - The access ends at `addr`.
    ///
    /// # Returns
    ///
    /// `None` when the address is none of the frame.
    fn region(&self, addr: &Expr, len: Option<&Expr>, backward: bool) -> Option<Region> {
        let held = &self.env.pointers;
        addr.frame_base(held)?;
        let Some(lo) = addr.frame_floor(held).filter(|_| !backward) else {
            let start = addr.frame_start(held).filter(|_| !backward);
            return Some(Region::Any(start.unwrap_or(i64::MIN)));
        };
        let len = match len {
            Some(Expr::Const(n)) => i64::try_from(*n).ok(),
            _ => None,
        };
        Some(match (addr, len) {
            (Expr::Sp(k), Some(n)) => Region::Span(*k, k.saturating_add(n)),
            _ => Region::From(lo),
        })
    }

    /// Writes out the pending stores of the frame slots an access through
    /// a computed address may touch, and, for a write, every value that
    /// reads one, forgetting what the slots held.
    ///
    /// The slots are text variables while such an access reads or writes
    /// the frame's bytes: a store still pending in the environment would
    /// print after a copy over it and undo the copy (`memcpy(&local_74, p,
    /// 112); local_34 = 0.0;`), a read through the address would miss it,
    /// and a value that reads a slot would read what the write left. A
    /// region at a known slot with a known length covers what it spans; any
    /// other may cover every slot from its floor up, or, copying backward,
    /// any slot at all. An address with no lowest offset
    /// ([`Expr::frame_floor`]) may cover any slot as well: arm64
    /// `va_arg` reads the register save area below the `__gr_top` it adds
    /// a negative offset to, an x64 `movsxd` index may be negative, and a
    /// word-wide index may wrap. The
    /// verifier's symbolic pass writes nothing out; it forgets what the
    /// written slots held.
    ///
    /// # Arguments
    ///
    /// * `addr` - The access's address: the region's start, or its end when
    ///   copying backward.
    /// * `len` - Its length in bytes, when known.
    /// * `backward` - The direction flag is set: the region ends at `addr`.
    /// * `writes` - The access writes the region.
    pub(in crate::analysis::decompile) fn settle_frame_region(
        &mut self,
        addr: &Expr,
        len: Option<&Expr>,
        backward: bool,
        writes: bool,
    ) {
        if let Some(region) = self.region(addr, len, backward) {
            self.env.escapes.left |= !writes;
            self.settle_region(region, writes);
        } else if let Some(reach) = self.escaped(addr) {
            let touch = if writes { Touch::Write } else { Touch::Read };
            self.settle_escaped(reach, touch, None, &mut []);
        }
    }

    /// Settles the frame before a store, as [`Exec::settle_frame_region`]
    /// does, keeping right the operands the instruction already read.
    ///
    /// The values written out change what their variables' names read: after
    /// `mov ecx, ebx; mov ebx, [rsp+60h]; lea rdi, [rsp+20h]`, the count of
    /// `rep stosd` is `rbx`, and the fill over `[rsp+60h]` writes out `rbx =
    /// local_10`. An operand that reads a variable written out is copied
    /// into a temporary before.
    ///
    /// # Arguments
    ///
    /// * `addr` - The store's address, whose index may be copied out.
    /// * `len` - Its length in bytes, when known.
    /// * `backward` - The direction flag is set: the region ends at `addr`.
    /// * `flight` - The other operands, each with the type of a temporary
    ///   that holds it.
    pub(in crate::analysis::decompile) fn settle_write_around(
        &mut self,
        addr: &mut Expr,
        len: Option<&Expr>,
        backward: bool,
        flight: &mut [(&mut Expr, Ty)],
    ) {
        let Some(region) = self.region(addr, len, backward) else {
            if let Some(reach) = self.escaped(addr) {
                self.settle_escaped(reach, Touch::Write, Some(addr), flight);
            }
            return;
        };
        let pending = |k: Key| self.env.vals.contains_key(&k);
        let may_change =
            |e: &Expr| e.any_var(&pending) || e.reads_frame(&self.env.pointers, &|_| true);
        if !self.ctx.symbolic_only
            && (may_change(addr) || flight.iter().any(|(e, _)| may_change(e)))
        {
            let env = &self.env;
            let stored = |o: i64| {
                env.slot_bits
                    .get(&o)
                    .is_some_and(|&b| region.covers(o, o.saturating_add(self.stored_bytes(o, b))))
            };
            let written = self.written_with(&|k, v| {
                matches!(k, Key::Slot(o) if stored(o)) || region.named_by(v, &env.wide_reads)
            });
            self.hold_operands(&written, Some(addr), flight);
        }
        self.settle_region(region, true);
        if let (Expr::Sp(_), Region::Span(start, end)) = (&*addr, region)
            && matches!(len, Some(Expr::Const(_)))
        {
            self.env
                .pointers
                .forget_span(start, end, self.ctx.conv.word, None);
        }
    }

    /// Returns the escaped bytes of the frame an access may touch whose address
    /// is none of the frame by itself.
    ///
    /// # Arguments
    ///
    /// * `addr` - The address.
    ///
    /// # Returns
    ///
    /// `None` when nothing escaped, or the address can be none that did
    /// ([`Escapes::may_reach`]).
    fn escaped(&self, addr: &Expr) -> Option<CalleeReach> {
        let reach = CalleeReach {
            escapes: self.env.escapes,
            passed: None,
            word: self.ctx.conv.word,
        };
        let open = !self.ctx.symbolic_only
            && reach.regions().next().is_some()
            && addr.frame_base(&self.env.pointers).is_none()
            && reach.escapes.may_reach(addr, reach.word);
        open.then_some(reach)
    }

    /// Writes out the pending stores of the slots whose address escaped, the
    /// caller's among them, before an access through an address that may be one
    /// handed out ([`Exec::escaped`]). A write also writes out the pending reads
    /// of those slots.
    ///
    /// After `rbx = x; *p = 5;` with `&x` stored somewhere earlier, `rbx` is
    /// what `x` held before the store, and `x` what it left there. A register's
    /// save and the guard slot's cookie stay pending: only the return reads them.
    /// A write may also leave another address in such a slot
    /// ([`FramePointers::lose_slot_floors`]).
    ///
    /// A store written out changes what an earlier load through such an address
    /// reads too. So all that still reads memory as it was goes first, the flags
    /// and then the loads ([`Exec::loads_first`]), and the stores after it.
    ///
    /// PERF: an access costs the pending stores and reads of the frame, as one
    /// to a slot does ([`Exec::frame_readers`]), and leaves none of the stores.
    ///
    /// # Arguments
    ///
    /// * `reach` - Those slots.
    /// * `touch` - What the access does.
    /// * `addr` - Its address, whose index may be copied out; `None` when the
    ///   caller holds none.
    /// * `flight` - The other operands, each with the type of a temporary
    ///   that holds it.
    fn settle_escaped(
        &mut self,
        reach: CalleeReach,
        touch: Touch,
        mut addr: Option<&mut Expr>,
        flight: &mut [(&mut Expr, Ty)],
    ) {
        let (seen, writes) = match touch {
            Touch::Read => (true, false),
            Touch::Write => (false, true),
            Touch::Update => (true, true),
        };
        if seen {
            for part in reach.regions() {
                self.note_frame_read(part.seen());
            }
        }
        let left = |o: &i64| {
            let slot = Key::Slot(*o);
            self.env
                .vals
                .get(&slot)
                .is_some_and(|v| *v != Expr::Var(slot) && !self.is_save(v) && !self.mixes_cookie(v))
        };
        let stores: BTreeSet<i64> = reach
            .regions()
            .flat_map(|part| self.pending_stores(part.first(), part))
            .filter(left)
            .collect();
        if stores.is_empty() && !writes {
            return;
        }
        let wide = std::mem::take(&mut self.env.wide_reads);
        let held = self.env.pointers.clone();
        let reads = |e: &Expr| writes && reach.read_by(e, &held, &wide);
        let handed_back = |read: &Expr| {
            matches!(read, Expr::Deref(a, _)
                if a.frame_base(&held).is_none() && reach.escapes.may_reach(a, reach.word))
        };
        let loads = |e: &Expr| !stores.is_empty() && e.any_read(&handed_back);
        self.protect_flags(&|e: &Expr| reads(e) || loads(e));
        let word = self.word_ty();
        let mut operands: Vec<(&mut Expr, Ty)> = flight
            .iter_mut()
            .map(|(e, ty)| (&mut **e, *ty))
            .chain(addr.as_deref_mut().map(|a| (a, word)))
            .collect();
        let first = self.loads_first(&stores, &loads, &mut operands);
        let readers = self.frame_readers(&|_, v| reads(v));
        if !(readers.is_empty() && stores.is_empty()) {
            let written = self.written_with(&|k, _| {
                readers.binary_search(&k).is_ok()
                    || matches!(k, Key::Slot(o) if stores.contains(&o))
            });
            self.hold_operands(&written, addr, flight);
        }
        for k in first
            .into_iter()
            .chain(stores.iter().map(|&o| Key::Slot(o)))
        {
            self.materialize(k, &mut Vec::new(), None);
        }
        self.write_out_readers(readers);
        self.env.wide_reads = wide;
        if writes {
            self.env
                .pointers
                .lose_slot_floors(|o| reach.covers(o, o.saturating_add(reach.word)));
        }
    }

    /// Reads every pending load the stores of some slots may change, before any
    /// of them is written.
    ///
    /// A temporary changes nothing another value reads, so the loads may go in
    /// any order. A variable no other value reads is written itself instead, and
    /// one such slot of `stores` keeps its load, as long as it is stored first.
    ///
    /// PERF: visits the pending values once, and once more for each load, which
    /// is no load after it.
    ///
    /// # Arguments
    ///
    /// * `stores` - The slots.
    /// * `loads` - Tells whether a value loads what a store there may change.
    /// * `operands` - The instruction's operands, each with the type of a
    ///   temporary that holds it.
    ///
    /// # Returns
    ///
    /// The slot to store first, when one keeps its load.
    fn loads_first(
        &mut self,
        stores: &BTreeSet<i64>,
        loads: &dyn Fn(&Expr) -> bool,
        operands: &mut [(&mut Expr, Ty)],
    ) -> Option<Key> {
        let vals = self.env.vals.iter();
        let loaded: Vec<(Key, Expr)> = vals
            .filter(|(_, v)| loads(v))
            .map(|(k, v)| (*k, v.clone()))
            .collect();
        let mut first = None;
        let mut read: Vec<(Expr, Expr)> = Vec::new();
        for (k, v) in loaded {
            if self.dead_reg(k) {
                self.forget_dead(k);
                continue;
            }
            let alone = !self.read_elsewhere(k, operands);
            let stored = matches!(k, Key::Slot(o) if stores.contains(&o));
            if alone && stored && first.is_none() {
                first = Some(k);
                continue;
            }
            let name = if alone && !stored {
                self.materialize(k, &mut Vec::new(), None);
                Expr::Var(k)
            } else {
                self.hold_load(k, &v)
            };
            if is_register(k) {
                read.push((v, name));
            }
        }
        for (e, ty) in operands.iter_mut().filter(|(e, _)| loads(e)) {
            let name = read.iter().find(|(v, _)| *v == **e);
            **e = match name {
                Some((_, name)) => name.clone(),
                None => self.tmp_of(e, *ty),
            };
        }
        first
    }

    /// Tells whether an operand, or a pending value something reads later, may
    /// read what the text holds of a variable.
    ///
    /// # Arguments
    ///
    /// * `k` - The variable; its own pending value does not count.
    /// * `operands` - The instruction's operands, each with its type.
    fn read_elsewhere(&self, k: Key, operands: &[(&mut Expr, Ty)]) -> bool {
        let reads = |e: &Expr| e.may_read(k, &self.env.pointers);
        operands.iter().any(|(e, _)| reads(e))
            || (self.env.vals.iter()).any(|(j, v)| *j != k && reads(v) && !self.dead_reg(*j))
    }

    /// Copies a variable's pending load into a temporary of the variable's own
    /// width.
    ///
    /// # Arguments
    ///
    /// * `k` - The variable.
    /// * `v` - Its value.
    ///
    /// # Returns
    ///
    /// The temporary, which the variable holds from here.
    fn hold_load(&mut self, k: Key, v: &Expr) -> Expr {
        let stored = match k {
            Key::Slot(o) => self.env.slot_bits.get(&o),
            Key::Reg(_)
            | Key::Tmp(_)
            | Key::Global(..)
            | Key::Param(_)
            | Key::A64(_)
            | Key::A32(_)
            | Key::Rv(_) => None,
        };
        let ty = stored.map_or_else(
            || self.ty_of(k),
            |&bits| Ty::from_size(usize::from(bits / 8), v.is_float()),
        );
        let held = self.tmp_of(v, ty);
        self.env.vals.insert(k, held.clone());
        held
    }

    /// Settles the stores of a region of the frame, as
    /// [`Exec::settle_frame_region`] does for the one an address names. A
    /// write ends the rooms it may fill ([`Env::rooms`]) and may leave an address
    /// in the parameters it reaches ([`Exec::note_given`]).
    ///
    /// A slot a write may touch keeps the frame address it may hold: a loop
    /// that stores through the pointer a slot holds seldom writes that slot. A
    /// caller that knows the slot is written forgets the address.
    ///
    /// # Arguments
    ///
    /// * `region` - The region.
    /// * `writes` - The access writes it.
    fn settle_region(&mut self, region: Region, writes: bool) {
        if !writes {
            self.note_frame_read(region.seen());
        }
        let range = (Bound::Included(region.first()), region.end());
        if writes {
            let word = self.ctx.conv.word;
            let held: Vec<i64> = self
                .env
                .slot_types
                .range(range)
                .filter_map(|(&o, _)| region.covers(o, o.saturating_add(word)).then_some(o))
                .collect();
            for o in held {
                self.forget_interface(o);
            }
        }
        self.write_out_slots(region);
        if !writes {
            return;
        }
        self.fill_rooms(region);
        self.note_given(region);
        let stores: Vec<i64> = self
            .env
            .slot_bits
            .range(range)
            .map(|(&o, &bits)| (o, o.saturating_add(self.stored_bytes(o, bits))))
            .filter(|&(o, end)| region.covers(o, end))
            .map(|(o, _)| o)
            .collect();
        if self.ctx.symbolic_only {
            for o in stores {
                self.env.vals.remove(&Key::Slot(o));
                self.env.slot_bits.remove(&o);
            }
            return;
        }
        let wide = std::mem::take(&mut self.env.wide_reads);
        let reads = |e: &Expr| region.named_by(e, &wide);
        let readers = self.frame_readers(&|k, v| {
            !matches!(k, Key::Slot(o) if stores.binary_search(&o).is_ok()) && reads(v)
        });
        self.write_out_readers(readers);
        self.protect_flags(&reads);
        self.env.wide_reads = wide;
        for o in stores {
            self.env.vals.remove(&Key::Slot(o));
            self.env.forget_class(Key::Slot(o));
            self.env.slot_bits.remove(&o);
        }
    }

    /// Returns the stored slots of a region that still hold a value not
    /// written, lowest first.
    ///
    /// # Arguments
    ///
    /// * `from` - The offset to look from.
    /// * `region` - The region.
    fn pending_stores(&self, from: i64, region: Region) -> impl Iterator<Item = i64> {
        let range = (
            Bound::Included(Key::Slot(from)),
            region.end().map(Key::Slot),
        );
        self.env.vals.range(range).filter_map(move |(k, _)| {
            let Key::Slot(o) = *k else { return None };
            let bits = *self.env.slot_bits.get(&o)?;
            let end = o.saturating_add(self.stored_bytes(o, bits));
            region.covers(o, end).then_some(o)
        })
    }

    /// Tells whether settling a region puts an assignment in the text
    /// ([`Exec::settle_region`]): of a store pending there or, for a write,
    /// of a value that reads it.
    ///
    /// # Arguments
    ///
    /// * `region` - The region.
    /// * `writes` - The access writes it.
    fn settles(&mut self, region: Region, writes: bool) -> bool {
        if self.writes_out(region) {
            return true;
        }
        if !writes {
            return false;
        }
        let wide = std::mem::take(&mut self.env.wide_reads);
        let readers = self.frame_readers(&|k, v| *v != Expr::Var(k) && region.named_by(v, &wide));
        self.env.wide_reads = wide;
        !readers.is_empty()
    }

    /// Tells whether a read of a region puts a store in the text
    /// ([`Exec::write_out_slots`]).
    ///
    /// # Arguments
    ///
    /// * `region` - The region.
    fn writes_out(&self, region: Region) -> bool {
        self.pending_stores(region.first(), region).any(|o| {
            let slot = Key::Slot(o);
            self.env.vals.get(&slot) != Some(&Expr::Var(slot))
        })
    }

    /// Writes out each stored slot of a region that still holds a value not
    /// written, lowest first.
    ///
    /// Writing one slot out may leave or settle the value of another, so
    /// the next is looked up after each. A slot already written out costs
    /// nothing, and the look-ups pass only the pending slots between the
    /// region's first and last offset, so reads of one frame cost its stores
    /// once, not once each, and a pending slot further below an access's
    /// base than the widest store, or at or past its end, costs that access
    /// nothing.
    ///
    /// # Arguments
    ///
    /// * `region` - The region.
    fn write_out_slots(&mut self, region: Region) {
        if self.ctx.symbolic_only {
            return;
        }
        let mut from = Some(region.first());
        while let Some(at) = from {
            let pending = self.pending_stores(at, region).next();
            if let Some(o) = pending {
                self.materialize(Key::Slot(o), &mut Vec::new(), None);
            }
            from = pending.and_then(|o| o.checked_add(1));
        }
    }

    /// Reads the stack-word argument at `o`, combining two half-word stores
    /// when both halves were written in this block.
    pub(super) fn slot_arg(&mut self, o: i64) -> Option<Expr> {
        let word = self.word_ty();
        if self
            .slot_def
            .get(&o)
            .is_some_and(|&n| n < self.ctx.conv.word)
            && let Some(v) = self.slot_view(o, word)
        {
            return Some(v);
        }
        self.env.vals.get(&Key::Slot(o)).cloned()
    }
    /// Returns what reads a variable's pending value back once it is
    /// written out: the variable itself, or a stack slot read at the width
    /// the value was stored at when its name is declared at another.
    ///
    /// A slot's name reads as many bits as it is declared with, so a
    /// `uint32_t local_58` holds only the low half of the qword stored to
    /// it (`*(uint64_t*)&local_58 = x;`), and a dword stored to a `uint64_t`
    /// leaves the name's high half what it was. A read at the store's width
    /// is the value when the value is an integer the store keeps whole, or
    /// when its reader looks at no bit above the store's; the name itself
    /// is when its reader looks at exactly the bits it is declared with, all
    /// of them stored. A slot declared wider than a word is named bare at
    /// every width ([`Names::slot_at`]), so no read of it is spelled at the
    /// store's. A register's name keeps the bits its last write did
    /// ([`Exec::kept_bits`]). One declared as a whole vector holds a float's
    /// bits, so its first lane is the value ([`Exec::written_lane`]).
    ///
    /// # Arguments
    ///
    /// * `key` - The variable.
    /// * `value` - Its pending value.
    /// * `need` - The low bits of the value its reader looks at, when that
    ///   is all it looks at: a compare of that width of the value itself.
    /// * `seen` - The low bits of the value its reader may look at
    ///   ([`bits_read`]).
    ///
    /// # Returns
    ///
    /// The read, or `None` when no read of the variable is the value: a
    /// float, a slot declared wider than a word, or bits the store did not
    /// keep.
    pub(super) fn read_back(
        &self,
        key: Key,
        value: &Expr,
        need: Option<u8>,
        seen: u8,
    ) -> Option<Expr> {
        let (declared, stored) = match key {
            Key::Slot(o) => {
                let declared = self.ty_of(key).bits();
                let stored = self.env.slot_bits.get(&o).copied();
                (declared, stored.unwrap_or(declared))
            }
            Key::Global(_, ty) => (ty.bits(), ty.bits()),
            Key::Reg(_) | Key::Tmp(_) | Key::Param(_) | Key::A64(_) | Key::A32(_) | Key::Rv(_) => {
                match self.kept_bits(key) {
                    WHOLE => return Some(self.written_lane(key, self.ty_of(key).bits(), value)),
                    kept => (kept, kept),
                }
            }
        };
        let fits = |k: Key| !self.env.vals.contains_key(&k) && self.kept_bits(k) <= stored;
        let whole = known_bits(value) & !mask_bits(stored) == 0
            || matches!(value, Expr::Var(k) if fits(*k));
        let same = match value {
            Expr::Cast(x, ty, CastKind::Int(IntCast::Trunc | IntCast::Zext)) => {
                known_bits(x) & mask_bits(ty.bits()) & !mask_bits(stored) == 0
            }
            _ => whole || value.is_float(),
        };
        let seen = seen.min(self.word_ty().bits());
        if need == Some(declared) && declared < stored {
            return Some(Expr::Var(key));
        }
        let read = stored == declared && (same || seen <= stored);
        let Key::Slot(o) = key else {
            return read.then(|| self.written_lane(key, declared, value));
        };
        if read {
            return Some(self.slot_read_back(o, value, stored));
        }
        let kept = whole || need.is_some_and(|b| b <= stored);
        (stored != declared && declared <= 64 && stored <= 64 && !value.is_float() && kept)
            .then(|| Expr::deref(Expr::Sp(o), Ty::from_bits(stored)))
    }

    /// Returns how many low bits of a variable's pending value its name holds
    /// once written out: 32 after a 32-bit write of a 64-bit register, which
    /// clears the rest ([`Env::narrow`]), else all.
    ///
    /// # Arguments
    ///
    /// * `key` - The variable.
    pub(in crate::analysis::decompile) fn kept_bits(&self, key: Key) -> u8 {
        if self.ctx.bitness == 64 && self.env.narrow.get(&key) == Some(&32) {
            32
        } else {
            WHOLE
        }
    }

    /// Writes the line that sets a function's second result before its
    /// `return`.
    ///
    /// The caller reads all 64 bits, so a value a 32-bit write left is cut to
    /// them, but where C computes it in `unsigned int`, which wraps as the write
    /// does and widens with zeros ([`returned_text`]).
    ///
    /// # Arguments
    ///
    /// * `key` - The register it is handed back in.
    /// * `pending` - Its value as the environment holds it.
    pub(in crate::analysis::decompile) fn set_second(&mut self, key: Key, pending: &Expr) {
        self.declare(key, Ty::U64);
        if !self.emit {
            return;
        }
        let (text, value) = self.whole_result(key, pending);
        let line = format!("{} = {text};", self.names().key(key));
        self.lines.push(line);
        self.record(EffectKind::Assign(key, value, 64));
    }

    /// Returns the text and the value of a result whose register the caller
    /// reads whole ([`Exec::set_second`]).
    ///
    /// # Arguments
    ///
    /// * `key` - The register it is handed back in.
    /// * `pending` - Its value, what a 32-bit write computed not yet cut.
    pub(in crate::analysis::decompile) fn whole_result(
        &self,
        key: Key,
        pending: &Expr,
    ) -> (String, Expr) {
        let names = self.names();
        let value = if self.kept_bits(key) == 32 {
            mask(pending.clone(), mask_bits(32))
        } else {
            pending.clone()
        };
        let text = if pending.computes_uint32(&names) {
            returned_text(pending, &names, true, self.env.narrow.get(&key))
        } else {
            returned_text(&value, &names, true, None)
        };
        (text, value)
    }

    /// Tells whether a function's result is computed by a 32-bit write whose
    /// cleared bits its declared type hands back ([`Ctx::returns_64_bits`]).
    ///
    /// What a callee returned, and a variable, are 32 bits as they stand. A value
    /// C computes with a sign is the choice point of the return
    /// ([`Exec::returned`]).
    ///
    /// # Arguments
    ///
    /// * `key` - The register it is handed back in.
    /// * `value` - The result.
    pub(in crate::analysis::decompile) fn clears_result(&self, key: Key, value: &Expr) -> bool {
        self.kept_bits(key) == 32
            && !matches!(value, Expr::Var(_) | Expr::Call(..))
            && value.computes_uint64(&self.names())
            && self.ctx.returns_64_bits()
    }

    /// Returns what stands for a variable's pending value once it is written
    /// out, for a reader that looks only at bits the write keeps
    /// ([`Exec::read_back`]).
    ///
    /// # Arguments
    ///
    /// * `key` - The variable.
    /// * `value` - Its pending value.
    pub(super) fn written_name(&self, key: Key, value: &Expr) -> Expr {
        self.read_back(key, value, None, 0)
            .unwrap_or(Expr::Var(key))
    }

    /// Returns an expression with a marker in place of a pending value, or as
    /// it is where it reads bits of the value the write does not keep
    /// ([`Exec::read_back`]).
    ///
    /// # Arguments
    ///
    /// * `e` - The expression.
    /// * `pending` - The variable and its pending value.
    /// * `bits` - The low bits of the expression its reader looks at.
    /// * `marker` - What takes the value's place.
    pub(super) fn named(&self, e: &Expr, pending: (Key, &Expr), bits: u8, marker: &Expr) -> Expr {
        let (key, value) = pending;
        match self.read_back(key, value, None, bits_read(e, value, bits)) {
            Some(_) => e.subst(value, marker),
            None => e.clone(),
        }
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
