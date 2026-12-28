//! The guarded regions of a 32-bit function whose frame registers an
//! exception handler: `_except_handler3` or `_except_handler4` for
//! `__try`, a `__CxxFrameHandler3` thunk for C++ `try`.
//!
//! A 32-bit frame keeps no table of instruction ranges. It stores the
//! index of the `__try` it is in (the C++ state) into its registration
//! ([`Level`]) as it enters and leaves each region, and the handler reads
//! it when something is raised. So the ranges come from the code: the index
//! is followed through the blocks from the entry, each store changing it,
//! and a region holds the instructions run while the index is its own or
//! one of the regions it encloses. A block reached with two different
//! indexes, or a store of something other than a constant, leaves the
//! function unread rather than guessed.

use std::collections::{BTreeMap, BTreeSet};

use super::guards::{Clause, ClauseKind, Dialect, Guard, merged};
use super::{Analysis, Function, read_u32};
use crate::isa::Isa;
use crate::isa::x86::{
    Decoder, DecoderOptions, FlowControl, Instruction, InstructionInfoFactory, Mnemonic, OpAccess,
    OpKind, Register, immediate_dword,
};
use crate::num::lo32;
use crate::program::Program;

/// Most passes the index is followed through the blocks.
const PASSES_MAX: usize = 64;
/// Most try blocks read from one `FuncInfo`.
const TRY_BLOCKS_MAX: u32 = 256;
/// Most catch clauses read from one try block.
const CATCHES_MAX: u32 = 64;

/// Most instructions of a prologue read for its registration, those of the
/// helper it calls among them.
const PROLOGUE_MAX: usize = 64;
/// Bytes of a stack word.
const WORD: i64 = 4;
/// The stack probe's names; discovery gives its code the first.
const PROBES: [&str; 4] = ["__chkstk", "_chkstk", "__alloca_probe", "_alloca_probe"];
/// The helper the CRT exports to build a C++ frame.
const EH_PROLOG: [&str; 1] = ["_EH_prolog"];
/// The index outside every region: -1, or -2 for `_except_handler4`.
const OUTERMOST: [u32; 2] = [0xffff_ffff, 0xffff_fffe];

/// Whose code built the frame that holds a registration.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Builder {
    /// The function's own prologue.
    Inline,
    /// A helper the prologue calls, which moves the stack pointer in a way
    /// the call does not show.
    Helper {
        /// The address the helper returns to.
        past: u64,
        /// The stack pointer's offset there.
        esp: i64,
    },
    /// The prologue around a call that moves the stack pointer unseen by the
    /// lifter too: the imported `_EH_prolog`, or a stack probe. Only `ebp`
    /// names the slot for sure.
    Unseen {
        /// The address the call returns to.
        past: u64,
        /// The stack pointer's offset there.
        esp: i64,
    },
    /// The function a funclet belongs to: the funclet's own stack pointer
    /// says nothing of the frame.
    Parent,
}

/// Where a function's registration keeps the index.
#[derive(Debug, Clone, Copy)]
pub(super) struct Level {
    /// Its offset from the stack pointer at the entry of the function whose
    /// frame it is in.
    slot: i64,
    /// The offset `ebp` holds from the prologue to the epilogue, handlers
    /// included; `None` where the function may write it in between.
    frame: Option<i64>,
    /// Who built the frame.
    pub(super) builder: Builder,
}

impl Level {
    /// Finds the index's slot from the registration the prologue builds.
    ///
    /// The record is the chain's previous head, read from `fs:[0]`, with the
    /// handler above it, and above that the index (C++) or the scope table
    /// and the index (`__try`). The index holds its outermost value before
    /// the record is linked, so a store to `fs:[0]` with no record by then
    /// ends the search.
    ///
    /// `_EH_prolog` of a CRT in a DLL is known by its import's name: `push -1;
    /// push eax; push fs:[0]`, `ebp` over the return address and one more word
    /// pushed. A stack probe takes `eax` bytes off the stack pointer.
    ///
    /// The prologue is followed from the entry to its first jump, into the
    /// first function it calls while there is no record yet. That callee is a
    /// helper that builds the frame when the whole record outlives its `ret`;
    /// an ordinary function has taken its own down.
    ///
    /// # Arguments
    ///
    /// * `program` - The loaded image.
    /// * `analysis` - Discovery results, for the callees' names.
    /// * `f` - The function.
    ///
    /// # Returns
    ///
    /// The slot, or `None` when no such record is built.
    pub(super) fn of(program: &Program, analysis: &Analysis, f: &Function) -> Option<Level> {
        if !matches!(program.arch.isa(), Some(Isa::X86 { bits: 32 })) {
            return None;
        }
        let mut prologue = Prologue::default();
        let mut slot = None;
        let mut at = f.entry;
        let mut back = None;
        let mut builder = Builder::Inline;
        for _ in 0..PROLOGUE_MAX {
            let Some(i) = super::functions::decode_at(program, 32, at) else {
                break;
            };
            at = i.next_ip();
            match (i.flow_control(), back) {
                (FlowControl::Next, _) => prologue.step(&i),
                (FlowControl::Call, None)
                    if slot.is_none() && callee_among(program, analysis, &i, &PROBES) =>
                {
                    let esp = prologue.probe()?;
                    builder = Builder::Unseen { past: at, esp };
                }
                (FlowControl::Call, None)
                    if slot.is_none() && callee_among(program, analysis, &i, &EH_PROLOG) =>
                {
                    let esp = prologue.frame_in(Register::ESP)?;
                    return Some(Level {
                        slot: esp.checked_sub(2 * WORD)?,
                        frame: Some(esp - WORD).filter(|_| keeps_frame(program, f, at)),
                        builder: Builder::Unseen {
                            past: at,
                            esp: esp.checked_sub(4 * WORD)?,
                        },
                    });
                }
                (FlowControl::Call, None)
                    if slot.is_none() && i.op0_kind() == OpKind::NearBranch32 =>
                {
                    prologue.push(WORD, None);
                    back = Some(at);
                    at = i.near_branch_target();
                    continue;
                }
                (FlowControl::Return, Some(back)) => {
                    let popped = i64::from(i.stack_pointer_increment());
                    let esp = prologue.frame_in(Register::ESP)?.checked_add(popped)?;
                    let slot = prologue.index().filter(|_| prologue.head >= Some(esp))?;
                    let ebp = prologue.frame_in(Register::EBP);
                    return Some(Level {
                        slot,
                        frame: ebp.filter(|_| keeps_frame(program, f, back)),
                        builder: Builder::Helper { past: back, esp },
                    });
                }
                _ => break,
            }
            let found = slot.or_else(|| prologue.index());
            if found.is_none() && is_seh_link(&i) {
                return None;
            }
            if back.is_some() {
                continue;
            }
            slot = found;
            if let Some(slot) = slot
                && let Some(ebp) = prologue.frame_in(Register::EBP)
            {
                return Some(Level {
                    slot,
                    frame: keeps_frame(program, f, at).then_some(ebp),
                    builder,
                });
            }
        }
        slot.map(|slot| Level {
            slot,
            frame: None,
            builder,
        })
    }

    /// Finds the index's slot ([`Level::of`]) where neither the function nor
    /// a funclet on its frame reads it through `ebp`.
    ///
    /// Where `ebp` holds no frame, the function's own reads are left to a
    /// caller that follows its stack pointer ([`Level::read_by`]).
    ///
    /// # Arguments
    ///
    /// * `program` - The loaded image.
    /// * `analysis` - Discovery results, for the funclets.
    /// * `f` - The function.
    pub(super) fn unread(program: &Program, analysis: &Analysis, f: &Function) -> Option<Level> {
        let level = Level::of(program, analysis, f)?;
        let funclets = analysis.derived.get_or_build("funclets_by_parent", (), || {
            let mut by_parent: BTreeMap<u64, Vec<u64>> = BTreeMap::new();
            for g in &analysis.functions {
                if let Some(funclet) = g.funclet {
                    by_parent.entry(funclet.parent).or_default().push(g.entry);
                }
            }
            by_parent
        });
        let mut info = InstructionInfoFactory::new();
        let read = funclets
            .get(&f.entry)
            .into_iter()
            .flatten()
            .filter_map(|&entry| analysis.function(entry))
            .chain(level.frame.map(|_| f))
            .flat_map(|g| &g.blocks)
            .flat_map(|b| decode(program, b.start, b.end))
            .any(|i| level.read_by(&mut info, &i, None));
        (!read).then_some(level)
    }

    /// Finds the slot a C++ funclet moves the index of its parent in.
    ///
    /// The funclet runs on the parent's `ebp`, which both must leave alone.
    ///
    /// # Arguments
    ///
    /// * `program` - The loaded image.
    /// * `analysis` - Discovery results, holding the parent's slot once read.
    /// * `parent` - The entry of the function whose frame it is.
    /// * `f` - The funclet.
    ///
    /// # Returns
    ///
    /// The slot, or `None` when the parent registers no index, or it or one
    /// of its funclets reads it.
    pub(super) fn inherited(
        program: &Program,
        analysis: &Analysis,
        parent: u64,
        f: &Function,
    ) -> Option<Level> {
        let level = (*analysis
            .derived
            .get_or_build("parent_try_level", parent, || {
                Level::unread(program, analysis, analysis.function(parent)?)
            }))?;
        (level.frame.is_some() && keeps_frame(program, f, f.entry)).then_some(Level {
            builder: Builder::Parent,
            ..level
        })
    }

    /// Tells whether an instruction is a store that keeps the index: one of
    /// the forms compilers write, into its slot.
    ///
    /// # Arguments
    ///
    /// * `i` - The instruction.
    /// * `at` - The offset from the function's own entry stack pointer it is
    ///   known to store at. `ebp` names the slot only where there is none, or
    ///   none to rely on ([`Builder::Unseen`]).
    pub(super) fn kept_by(self, i: &Instruction, at: Option<i64>) -> bool {
        let known = match self.builder {
            Builder::Inline | Builder::Helper { .. } => at,
            Builder::Unseen { .. } | Builder::Parent => None,
        };
        keeps_index(i) && known.map_or_else(|| self.named_by(i), |at| at == self.slot)
    }

    /// Tells whether an instruction's memory operand is the slot, through
    /// the frame pointer.
    ///
    /// # Arguments
    ///
    /// * `i` - The instruction.
    fn named_by(self, i: &Instruction) -> bool {
        i.memory_index() == Register::None && self.address(i, None) == Some(self.slot)
    }

    /// Tells whether an instruction loads the index or takes its address.
    ///
    /// The forms that store it (`and` with 0, `or` with -1) are no loads. An
    /// `lea` or an indexed load counts only for the exact address, any index
    /// left out. Where `ebp` holds no frame, an operand through it or `esp`
    /// at an unknown offset counts.
    ///
    /// # Arguments
    ///
    /// * `info` - The decoder's register tables.
    /// * `i` - The instruction.
    /// * `esp` - The stack pointer's offset before it, where known.
    pub(super) fn read_by(
        self,
        info: &mut InstructionInfoFactory,
        i: &Instruction,
        esp: Option<i64>,
    ) -> bool {
        let Some(n) = (0..i.op_count()).find(|&n| i.op_kind(n) == OpKind::Memory) else {
            return false;
        };
        let taken = i.mnemonic() == Mnemonic::Lea;
        let loaded = matches!(
            info.info(i).op_access(n),
            OpAccess::Read | OpAccess::CondRead | OpAccess::ReadWrite | OpAccess::ReadCondWrite
        );
        if !(taken || loaded) || (n == 0 && keeps_index(i)) {
            return false;
        }
        let based = taken || i.memory_index() != Register::None;
        let bytes = i64::try_from(i.memory_size().size()).unwrap_or(i64::MAX);
        match self.address(i, esp) {
            Some(at) if based => at == self.slot,
            Some(at) => at < self.slot + WORD && self.slot < at.saturating_add(bytes),
            None => {
                self.frame.is_none() && matches!(i.memory_base(), Register::EBP | Register::ESP)
            }
        }
    }

    /// Returns the frame offset a memory operand addresses, any index left
    /// out.
    ///
    /// # Arguments
    ///
    /// * `i` - The instruction.
    /// * `esp` - The stack pointer's offset before it, where known.
    fn address(self, i: &Instruction, esp: Option<i64>) -> Option<i64> {
        match i.memory_base() {
            Register::EBP => frame_offset(i, self.frame?),
            Register::ESP => frame_offset(i, esp?),
            _ => None,
        }
    }
}

/// Tells whether a direct call goes to a function of one of some names: the
/// import its thunk jumps to, or one of the image's.
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `analysis` - Discovery results.
/// * `i` - The call.
/// * `names` - The names, without a module.
fn callee_among(program: &Program, analysis: &Analysis, i: &Instruction, names: &[&str]) -> bool {
    let callee = (i.op0_kind() == OpKind::NearBranch32)
        .then(|| analysis.function(i.near_branch_target()))
        .flatten();
    callee.is_some_and(|callee| {
        let import = (callee.thunk).and_then(|slot| analysis.import_at(program, slot));
        import
            .map(|s| s.name.as_str())
            .or(callee.name.as_deref())
            .is_some_and(|name| names.contains(&super::bare_name(name)))
    })
}

/// Returns the frame offset a memory operand addresses from its base, any
/// index left out.
///
/// # Arguments
///
/// * `i` - The instruction.
/// * `base` - The offset its base register holds.
///
/// # Returns
///
/// The offset, or `None` with a segment.
fn frame_offset(i: &Instruction, base: i64) -> Option<i64> {
    (i.segment_prefix() == Register::None)
        .then(|| base.checked_add(crate::disasm::displacement(i, 32)))
        .flatten()
}

/// Tells whether a memory operand is `fs:[0]`, the head of the structured
/// exception handler chain.
///
/// # Arguments
///
/// * `i` - The instruction.
fn at_chain_head(i: &Instruction) -> bool {
    i.segment_prefix() == Register::FS
        && i.memory_base() == Register::None
        && i.memory_index() == Register::None
        && i.memory_displacement64() == 0
}

/// Tells whether an instruction stores to `fs:[0]`, the head of the
/// structured exception handler chain: the registration in a prologue,
/// the unlink before a return.
///
/// # Arguments
///
/// * `i` - The instruction.
pub(super) fn is_seh_link(i: &Instruction) -> bool {
    i.mnemonic() == Mnemonic::Mov && i.op0_kind() == OpKind::Memory && at_chain_head(i)
}

/// Tells whether a store to the index has a form compilers write: a `mov`
/// of the whole or of its low byte, an `and` with 0 or an `or` with -1.
///
/// # Arguments
///
/// * `i` - The instruction, its destination memory.
fn keeps_index(i: &Instruction) -> bool {
    let constant = (i.op_count() == 2 && i.op1_kind() != OpKind::Register)
        .then(|| i.try_immediate(1).ok().map(lo32))
        .flatten();
    matches!(i.memory_size().size(), 1 | 4)
        && match i.mnemonic() {
            Mnemonic::Mov => true,
            Mnemonic::And => constant == Some(0),
            Mnemonic::Or => constant == Some(u32::MAX),
            _ => false,
        }
}

/// Tells whether `ebp` holds one value from the prologue to the epilogue.
///
/// Nothing past the prologue writes it but the `pop` or `leave` of a block
/// that ends the function, after which nothing is addressed through it.
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `f` - The function.
/// * `past` - The address past the prologue.
fn keeps_frame(program: &Program, f: &Function, past: u64) -> bool {
    let mut info = InstructionInfoFactory::new();
    f.blocks.iter().all(|b| {
        let code = decode(program, b.start, b.end);
        code.iter().enumerate().all(|(n, i)| {
            (f.entry..past).contains(&i.ip())
                || !written(&mut info, i).contains(&Register::EBP)
                || (b.successors.is_empty()
                    && matches!(i.mnemonic(), Mnemonic::Pop | Mnemonic::Leave)
                    && code[n + 1..]
                        .iter()
                        .all(|later| later.memory_base() != Register::EBP))
        })
    })
}

/// Lists the registers an instruction may write, each as its whole 32 bits.
///
/// # Arguments
///
/// * `info` - The decoder's register tables.
/// * `i` - The instruction.
fn written(info: &mut InstructionInfoFactory, i: &Instruction) -> Vec<Register> {
    info.info(i)
        .used_registers()
        .iter()
        .filter(|used| {
            matches!(
                used.access(),
                OpAccess::Write
                    | OpAccess::CondWrite
                    | OpAccess::ReadWrite
                    | OpAccess::ReadCondWrite
            )
        })
        .map(|used| used.register().full_register32())
        .collect()
}

/// What a prologue is known to keep in a register or a stack word.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Word {
    /// An address in the frame, as its offset from the entry stack pointer.
    Frame(i64),
    /// A constant.
    Const(u32),
    /// The head of the handler chain, read from `fs:[0]`.
    Head,
}

/// The registers and stack words a prologue has set so far; one absent is
/// unknown, as is a word popped again.
struct Prologue {
    /// By 32-bit register.
    registers: BTreeMap<Register, Word>,
    /// By offset from the entry stack pointer.
    words: BTreeMap<i64, Word>,
    /// Where the head of the handler chain was saved last.
    head: Option<i64>,
    /// The decoder's register tables.
    info: InstructionInfoFactory,
}

impl Default for Prologue {
    fn default() -> Self {
        Self {
            registers: BTreeMap::from([(Register::ESP, Word::Frame(0))]),
            words: BTreeMap::new(),
            head: None,
            info: InstructionInfoFactory::new(),
        }
    }
}

impl Prologue {
    /// Returns the slot of the index, once the record around it is whole
    /// ([`Level::of`]).
    fn index(&self) -> Option<i64> {
        let head = self.head?;
        let word = |up: i64| self.words.get(&(head + up * WORD)).copied();
        let linked = word(0) == Some(Word::Head) && matches!(word(1), Some(Word::Const(_)));
        [2, 3]
            .into_iter()
            .find(|&up| OUTERMOST.iter().any(|&v| word(up) == Some(Word::Const(v))))
            .filter(|_| linked)
            .map(|up| head + up * WORD)
    }

    /// Returns the frame offset a memory operand addresses.
    ///
    /// # Arguments
    ///
    /// * `i` - The instruction.
    fn address(&self, i: &Instruction) -> Option<i64> {
        let base = self.frame_in(i.memory_base())?;
        frame_offset(i, base).filter(|_| i.memory_index() == Register::None)
    }

    /// Returns the frame offset a register holds.
    ///
    /// # Arguments
    ///
    /// * `r` - The 32-bit register.
    fn frame_in(&self, r: Register) -> Option<i64> {
        match self.registers.get(&r) {
            Some(&Word::Frame(at)) => Some(at),
            Some(Word::Const(_) | Word::Head) | None => None,
        }
    }

    /// Returns what an operand holds.
    ///
    /// # Arguments
    ///
    /// * `i` - The instruction.
    /// * `op` - The operand's index.
    fn value(&self, i: &Instruction, op: u32) -> Option<Word> {
        match i.op_kind(op) {
            OpKind::Register => self.registers.get(&i.op_register(op)).copied(),
            OpKind::Immediate32 | OpKind::Immediate8to32 => {
                Some(Word::Const(immediate_dword(i, op)))
            }
            OpKind::Memory if i.memory_size().size() != 4 => None,
            OpKind::Memory if at_chain_head(i) => Some(Word::Head),
            OpKind::Memory => self.words.get(&self.address(i)?).copied(),
            _ => None,
        }
    }

    /// Writes a stack word, or forgets those a store of another size or of
    /// an unknown value touches.
    ///
    /// # Arguments
    ///
    /// * `at` - The offset stored at.
    /// * `bytes` - The store's length.
    /// * `v` - The value, `None` for an unknown one.
    fn store(&mut self, at: i64, bytes: i64, v: Option<Word>) {
        self.words
            .retain(|&k, _| k.saturating_add(WORD) <= at || k >= at.saturating_add(bytes));
        if let Some(v) = v.filter(|_| bytes == WORD) {
            self.words.insert(at, v);
            if v == Word::Head {
                self.head = Some(at);
            }
        }
    }

    /// Writes an instruction's first operand.
    ///
    /// # Arguments
    ///
    /// * `i` - The instruction.
    /// * `v` - The value, `None` for an unknown one.
    fn write(&mut self, i: &Instruction, v: Option<Word>) {
        if i.op0_kind() == OpKind::Memory {
            if let Some(at) = self.address(i) {
                let bytes = i64::try_from(i.memory_size().size()).unwrap_or(i64::MAX);
                self.store(at, bytes, v);
            }
            return;
        }
        let r = i.op0_register();
        let whole = r.full_register32();
        match v.filter(|_| r == whole) {
            Some(v) => self.registers.insert(whole, v),
            None => self.registers.remove(&whole),
        };
    }

    /// Moves the stack pointer.
    ///
    /// # Arguments
    ///
    /// * `by` - The bytes added to it.
    ///
    /// # Returns
    ///
    /// Where it pointed and where it points, or `None` where it is unknown.
    fn move_stack(&mut self, by: i64) -> Option<(i64, i64)> {
        let from = self.frame_in(Register::ESP)?;
        let to = from.checked_add(by)?;
        self.registers.insert(Register::ESP, Word::Frame(to));
        Some((from, to))
    }

    /// Runs a stack probe, which takes `eax` bytes off the stack pointer and
    /// leaves nothing in `eax`.
    ///
    /// # Returns
    ///
    /// The stack pointer's offset after it, or `None` when `eax` is unknown.
    fn probe(&mut self) -> Option<i64> {
        let Some(Word::Const(bytes)) = self.registers.remove(&Register::EAX) else {
            return None;
        };
        self.move_stack(-i64::from(bytes)).map(|(_, to)| to)
    }

    /// Pushes a value.
    ///
    /// # Arguments
    ///
    /// * `bytes` - Its length.
    /// * `v` - The value, `None` for an unknown one.
    fn push(&mut self, bytes: i64, v: Option<Word>) {
        if let Some((_, to)) = self.move_stack(-bytes) {
            self.store(to, bytes, v);
        }
    }

    /// Runs one instruction that does not jump.
    ///
    /// # Arguments
    ///
    /// * `i` - The instruction.
    fn step(&mut self, i: &Instruction) {
        let moved = i64::from(i.stack_pointer_increment());
        let to_register = i.op_count() == 2 && i.op0_kind() == OpKind::Register;
        match i.mnemonic() {
            Mnemonic::Push => {
                let v = self.value(i, 0);
                self.push(-moved, v);
            }
            Mnemonic::Pop => {
                let top = self.move_stack(moved);
                let v = top.and_then(|(from, _)| self.words.get(&from).copied());
                self.write(i, v);
            }
            Mnemonic::Mov => {
                let v = self.value(i, 1);
                self.write(i, v);
            }
            Mnemonic::Lea => {
                let v = self.address(i).map(Word::Frame);
                self.write(i, v);
            }
            Mnemonic::Add | Mnemonic::Sub if to_register => {
                let sign = if i.mnemonic() == Mnemonic::Add { 1 } else { -1 };
                let v = if let (Some(Word::Frame(k)), Some(Word::Const(c))) =
                    (self.value(i, 0), self.value(i, 1))
                {
                    k.checked_add(sign * i64::from(c.cast_signed()))
                        .map(Word::Frame)
                } else {
                    None
                };
                self.write(i, v);
            }
            Mnemonic::And
                if to_register
                    && i.op0_register() == Register::ESP
                    && matches!(self.value(i, 1), Some(Word::Const(c)) if c.wrapping_neg().is_power_of_two()) =>
                {}
            _ => {
                for r in written(&mut self.info, i) {
                    self.registers.remove(&r);
                }
                if i.op_count() > 0 && i.op0_kind() == OpKind::Memory {
                    self.write(i, None);
                }
            }
        }
        if let Some(esp) = self.frame_in(Register::ESP) {
            self.words.retain(|&at, _| at >= esp);
        }
    }
}

/// The handler a frame registers, and the table it reads.
enum Frame {
    /// `_except_handler4` or `_except_handler3`: the scope table's
    /// records, and the outermost level.
    Seh(Vec<super::functions::ScopeRecord>, i64),
    /// A C++ frame handler: the `FuncInfo`.
    Cxx(u64),
}

/// Lists the guarded regions of a 32-bit function.
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `analysis` - Discovery results.
/// * `f` - The function.
///
/// # Returns
///
/// The guards, empty when the function registers no handler or its index
/// cannot be followed.
pub(super) fn guards(program: &Program, analysis: &Analysis, f: &Function) -> Vec<Guard> {
    let Some(frame) = frame(program, analysis, f) else {
        return Vec::new();
    };
    let outermost = match &frame {
        Frame::Seh(_, level) => *level,
        Frame::Cxx(_) => -1,
    };
    let Some(level) = Level::of(program, analysis, f) else {
        return Vec::new();
    };
    let Some(spans) = spans(program, f, level, outermost) else {
        return Vec::new();
    };
    let has = |va: u64| f.blocks.iter().any(|b| b.start == va);
    match frame {
        Frame::Seh(records, outer) => records
            .iter()
            .enumerate()
            .filter_map(|(k, r)| {
                let k = i64::try_from(k).ok()?;
                let levels = enclosed(&records, k, outer);
                let ranges = in_levels(&spans, &levels);
                let handler = u64::from(r.handler);
                let clause = if r.filter == 0 {
                    Clause {
                        kind: ClauseKind::Finally,
                        funclet: Some(handler),
                        resume: None,
                        selector: None,
                    }
                } else {
                    Clause {
                        kind: ClauseKind::Except(Some(u64::from(r.filter))),
                        funclet: (!has(handler)).then_some(handler),
                        resume: has(handler).then_some(handler),
                        selector: None,
                    }
                };
                (!ranges.is_empty()).then(|| Guard {
                    dialect: Dialect::Seh,
                    ranges,
                    clauses: vec![clause],
                })
            })
            .collect(),
        Frame::Cxx(info) => cxx(program, info, &spans).unwrap_or_default(),
    }
}

/// Finds the handler a function's prologue registers.
///
/// The prologue pushes the scope table's address (and, inline, the
/// handler's), or loads a C++ handler thunk's; it is read in the entry
/// block and, when that ends calling a frame helper, the block after it.
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `analysis` - Discovery results, for the handler's name.
/// * `f` - The function.
///
/// # Returns
///
/// The frame, or `None` when the prologue registers no handler this
/// reads.
fn frame(program: &Program, analysis: &Analysis, f: &Function) -> Option<Frame> {
    let mut values = Vec::new();
    let entry = f.blocks.iter().position(|b| b.start == f.entry)?;
    for b in f.blocks.iter().skip(entry).take(2) {
        for i in decode(program, b.start, b.end) {
            let pushed = i.mnemonic() == Mnemonic::Push && i.op0_kind() == OpKind::Immediate32;
            let loaded = i.mnemonic() == Mnemonic::Mov
                && i.op0_kind() == OpKind::Register
                && i.op1_kind() == OpKind::Immediate32;
            if pushed || loaded {
                values.push(u64::from(i.immediate32()));
            }
        }
    }
    let eh3 = values.iter().any(|&v| {
        analysis
            .function(v)
            .and_then(|h| h.name.as_deref())
            .is_some_and(|n| n.contains("except_handler3"))
    });
    for &v in &values {
        if let Some(info) = super::eh::handler_thunk(program, analysis, 32, v) {
            return Some(Frame::Cxx(info));
        }
        let records = super::functions::seh_scope_records(program, v, f.entry, !eh3);
        if !records.is_empty() {
            return Some(Frame::Seh(records, if eh3 { -1 } else { -2 }));
        }
    }
    None
}

/// Decodes the instructions of `start..end`.
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `start` - First address.
/// * `end` - One past the last.
///
/// # Returns
///
/// The instructions; none when the bytes are not mapped.
fn decode(program: &Program, start: u64, end: u64) -> Vec<Instruction> {
    usize::try_from(end.saturating_sub(start))
        .ok()
        .and_then(|n| program.read_va(start, n))
        .map_or_default(|bytes| {
            Decoder::with_ip(32, bytes, start, DecoderOptions::NONE)
                .into_iter()
                .collect()
        })
}

/// Returns the registration's index after an instruction.
///
/// A byte store, which the compiler moves between small states with,
/// replaces the low byte and keeps the rest, and a byte `and` with 0 clears
/// it.
///
/// # Arguments
///
/// * `i` - The instruction.
/// * `kept` - Where the index is kept.
/// * `level` - The index before it.
///
/// # Returns
///
/// The index, or `None` when the instruction writes something other than a
/// constant.
fn level_after(i: &Instruction, kept: Level, level: i64) -> Option<i64> {
    if !(i.op0_kind() == OpKind::Memory
        && kept.named_by(i)
        && matches!(i.mnemonic(), Mnemonic::Mov | Mnemonic::And | Mnemonic::Or))
    {
        return Some(level);
    }
    let after = match i.op1_kind() {
        OpKind::Immediate8 => (level & !0xff) | i64::from(i.immediate8()),
        OpKind::Immediate32 | OpKind::Immediate8to32 => {
            i64::from(immediate_dword(i, 1).cast_signed())
        }
        _ => return None,
    };
    keeps_index(i).then_some(after)
}

/// Follows the registration's index through the function.
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `f` - The function.
/// * `kept` - Where the index is kept.
/// * `outermost` - The index before any region is entered.
///
/// # Returns
///
/// `(start, end, index)` for each instruction run from the entry, or
/// `None` when a block is reached with two indexes or an index that is
/// not a constant.
fn spans(
    program: &Program,
    f: &Function,
    kept: Level,
    outermost: i64,
) -> Option<Vec<(u64, u64, i64)>> {
    let index: BTreeMap<u64, usize> = f
        .blocks
        .iter()
        .enumerate()
        .map(|(i, b)| (b.start, i))
        .collect();
    let code: Vec<Vec<Instruction>> = f
        .blocks
        .iter()
        .map(|b| decode(program, b.start, b.end))
        .collect();
    let mut at_entry: Vec<Option<i64>> = vec![None; f.blocks.len()];
    let entry = *index.get(&f.entry)?;
    at_entry[entry] = Some(outermost);
    let mut work = vec![entry];
    let mut steps = 0;
    while let Some(b) = work.pop() {
        steps += 1;
        if steps > PASSES_MAX * f.blocks.len().max(1) {
            return None;
        }
        let mut level = at_entry[b]?;
        for i in &code[b] {
            level = level_after(i, kept, level)?;
        }
        for s in &f.blocks[b].successors {
            let Some(&t) = index.get(s) else {
                continue;
            };
            match at_entry[t] {
                None => {
                    at_entry[t] = Some(level);
                    work.push(t);
                }
                Some(l) if l == level => {}
                Some(_) => return None,
            }
        }
    }
    let mut out = Vec::new();
    for (b, instrs) in code.iter().enumerate() {
        let Some(mut level) = at_entry[b] else {
            continue;
        };
        for i in instrs {
            out.push((i.ip(), i.next_ip(), level));
            level = level_after(i, kept, level)?;
        }
    }
    Some(out)
}

/// The index at `[ebp-4]` of a frame that `push ebp; mov ebp, esp` opens.
#[cfg(test)]
const FRAMED: Level = Level {
    slot: -8,
    frame: Some(-4),
    builder: Builder::Inline,
};

/// Finds the index's slot in the function at 0x1000 of a raw image.
///
/// # Arguments
///
/// * `code` - The image, mapped at 0x1000.
#[cfg(test)]
fn slot_of(code: Vec<u8>) -> Option<i64> {
    let len = u64::try_from(code.len()).unwrap_or(0);
    let text = crate::program::Section::mapped(".text", 0x1000, 0, len, false, true);
    let p = Program::raw(code, crate::program::Arch::X86, 0, Some(0x1000), vec![text]);
    let analysis = Analysis::compute(&p);
    let f = analysis.function(0x1000)?;
    Level::of(&p, &analysis, f).map(|level| level.slot)
}

/// Checks that a record a callee builds for itself and takes down again is
/// not its caller's.
///
/// # Panics
///
/// When the callee's record is taken for the caller's.
#[test]
fn a_record_gone_at_the_ret_of_a_callee_is_not_the_callers() {
    let caller = [
        0x55, // ASM: push ebp
        0x8b, 0xec, // ASM: mov ebp, esp
        0x83, 0xec, 0x08, // ASM: sub esp, 8
        0xe8, 0x15, 0, 0, 0, // ASM: call 0x1020
        0x89, 0x45, 0xfc, // ASM: mov [ebp-4], eax
        0x8b, 0x45, 0xfc, // ASM: mov eax, [ebp-4]
        0xc9, // ASM: leave
        0xc3, // ASM: ret
    ];
    let record = [
        0x55, // ASM: push ebp
        0x8b, 0xec, // ASM: mov ebp, esp
        0x6a, 0xff, // ASM: push -1
        0x68, 0x00, 0x20, 0, 0, // ASM: push 0x2000
        0x64, 0xa1, 0, 0, 0, 0,    // ASM: mov eax, fs:[0]
        0x50, // ASM: push eax
        0x64, 0x89, 0x25, 0, 0, 0, 0, // ASM: mov fs:[0], esp
    ];
    let unlink = [
        0x8b, 0x4d, 0xf4, // ASM: mov ecx, [ebp-0xc]
        0x64, 0x89, 0x0d, 0, 0, 0, 0, // ASM: mov fs:[0], ecx
        0x8b, 0xe5, // ASM: mov esp, ebp
        0x5d, // ASM: pop ebp
        0xc3, // ASM: ret
    ];
    let mut code = caller.to_vec();
    code.resize(0x20, 0xcc);
    code.extend_from_slice(&record);
    code.extend_from_slice(&unlink);
    assert_eq!(slot_of(code), None);
    assert_eq!(slot_of([&record[..], &unlink].concat()), Some(-8));
}

/// Checks that a record a callee pops again is not its caller's, though a
/// word the caller passes it stands where the index would.
///
/// # Panics
///
/// When the argument is taken for the index.
#[test]
fn a_record_popped_below_an_argument_is_not_the_callers() {
    let caller = [
        0x83, 0xec, 0x18, // ASM: sub esp, 0x18
        0xc7, 0x04, 0x24, 0xff, 0xff, 0xff, 0xff, // ASM: mov dword [esp], -1
        0xe8, 0x11, 0, 0, 0, // ASM: call 0x1020
        0x83, 0xc4, 0x18, // ASM: add esp, 0x18
        0xc3, // ASM: ret
    ];
    let linked = [
        0x68, 0x00, 0x20, 0, 0, // ASM: push 0x2000
        0x64, 0xff, 0x35, 0, 0, 0, 0, // ASM: push dword fs:[0]
        0x64, 0x89, 0x25, 0, 0, 0, 0, // ASM: mov fs:[0], esp
    ];
    let popped = [
        0x64, 0x8f, 0x05, 0, 0, 0, 0, // ASM: pop dword fs:[0]
        0x83, 0xc4, 0x04, // ASM: add esp, 4
        0xc3, // ASM: ret
    ];
    let mut code = caller.to_vec();
    code.resize(0x20, 0xcc);
    code.extend_from_slice(&linked);
    code.extend_from_slice(&popped);
    assert_eq!(slot_of(code), None);
}

/// The probe of a large frame moves the stack pointer by `eax`, so the record
/// pushed after it lies that much lower.
///
/// # Panics
///
/// When the record is missed or placed as if nothing moved.
#[test]
fn a_stack_probe_before_the_record_is_stepped_over() {
    let mut code = vec![
        0x55, // ASM: push ebp
        0x8d, 0xac, 0x24, 0x00, 0xf0, 0xff, 0xff, // ASM: lea ebp, [esp-0x1000]
        0xb8, 0x00, 0x10, 0, 0, // ASM: mov eax, 0x1000
        0xe8, 0x2e, 0, 0, 0, // ASM: call 0x1040
    ];
    code.extend_from_slice(&[
        0x6a, 0xff, // ASM: push -1
        0x68, 0x00, 0x20, 0, 0, // ASM: push 0x2000
        0x64, 0xff, 0x35, 0, 0, 0, 0, // ASM: push dword fs:[0]
        0x64, 0x89, 0x25, 0, 0, 0, 0, // ASM: mov fs:[0], esp
    ]);
    code.extend_from_slice(&[0xc9, 0xc3]); // ASM: leave; ret
    code.resize(0x40, 0xcc);
    code.extend_from_slice(&[
        0x51, // ASM: push ecx
        0x8d, 0x4c, 0x24, 0x04, // ASM: lea ecx, [esp+4]
        0x2b, 0xc8, // ASM: sub ecx, eax
        0x8b, 0xc4, // ASM: mov eax, esp
        0x8b, 0xe1, // ASM: mov esp, ecx
        0x8b, 0x08, // ASM: mov ecx, [eax]
        0x8b, 0x40, 0x04, // ASM: mov eax, [eax+4]
        0x50, // ASM: push eax
        0xc3, // ASM: ret
    ]);
    assert_eq!(slot_of(code), Some(-0x1008));
}

/// Checks which operands count as reads of the index.
///
/// # Panics
///
/// When a read is missed, or a store or another address is taken for one.
#[test]
fn a_load_or_the_address_of_the_index_reads_it() {
    let mut info = InstructionInfoFactory::new();
    let mut reads = |code: &[u8]| {
        let i = Decoder::with_ip(32, code, 0x1000, DecoderOptions::NONE).decode();
        FRAMED.read_by(&mut info, &i, Some(-0x10))
    };
    assert!(reads(&[0x8b, 0x45, 0xfc])); // ASM: mov eax, [ebp-4]
    assert!(reads(&[0x8a, 0x45, 0xff])); // ASM: mov al, [ebp-1]
    assert!(reads(&[0x8b, 0x44, 0x24, 0x08])); // ASM: mov eax, [esp+8]
    assert!(reads(&[0x8b, 0x44, 0x8d, 0xfc])); // ASM: mov eax, [ebp+ecx*4-4]
    assert!(reads(&[0x8d, 0x45, 0xfc])); // ASM: lea eax, [ebp-4]
    assert!(!reads(&[0x8d, 0x45, 0xf4])); // ASM: lea eax, [ebp-0xc]
    assert!(!reads(&[0x8b, 0x45, 0xf8])); // ASM: mov eax, [ebp-8]
    assert!(!reads(&[0x89, 0x45, 0xfc])); // ASM: mov [ebp-4], eax
    assert!(!reads(&[0x83, 0x4d, 0xfc, 0xff])); // ASM: or dword [ebp-4], -1
}

/// Checks that a funclet's read of the index counts as its parent's.
///
/// # Panics
///
/// When the parent's index is taken for unread.
#[test]
fn a_funclet_that_reads_the_index_reads_its_parents() {
    let mut code = vec![
        0x55, // ASM: push ebp
        0x8b, 0xec, // ASM: mov ebp, esp
        0x6a, 0xff, // ASM: push -1
        0x68, 0x00, 0x20, 0, 0, // ASM: push 0x2000
        0x64, 0xa1, 0, 0, 0, 0,    // ASM: mov eax, fs:[0]
        0x50, // ASM: push eax
        0x64, 0x89, 0x25, 0, 0, 0, 0, // ASM: mov fs:[0], esp
        0xe8, 0x13, 0, 0, 0,    // ASM: call 0x1030
        0xc9, // ASM: leave
        0xc3, // ASM: ret
    ];
    code.resize(0x30, 0xcc);
    code.extend_from_slice(&[0x8b, 0x45, 0xfc, 0xc3]); // ASM: mov eax, [ebp-4]; ret
    let text = crate::program::Section::mapped(".text", 0x1000, 0, 0x34, false, true);
    let p = Program::raw(code, crate::program::Arch::X86, 0, Some(0x1000), vec![text]);
    let mut analysis = Analysis::compute(&p);
    let slot = |analysis: &Analysis| {
        let f = analysis.function(0x1000)?;
        Level::unread(&p, analysis, f).map(|level| level.slot)
    };
    assert_eq!(slot(&analysis.clone()), Some(-8));
    for f in &mut analysis.functions {
        f.funclet = (f.entry == 0x1030).then_some(super::Funclet {
            parent: 0x1000,
            role: super::FuncletRole::Catch(0, 0),
        });
    }
    assert_eq!(slot(&analysis), None);
}

/// Checks that a store after the link completes no record: a compiler gives
/// the index its outermost value first.
///
/// # Panics
///
/// When a local is taken for the index.
#[test]
fn a_local_set_after_the_link_is_no_index() {
    let opened = [
        0x55, // ASM: push ebp
        0x8b, 0xec, // ASM: mov ebp, esp
        0x83, 0xec, 0x08, // ASM: sub esp, 8
        0x68, 0x00, 0x20, 0, 0, // ASM: push 0x2000
        0x64, 0xff, 0x35, 0, 0, 0, 0, // ASM: push dword fs:[0]
    ];
    let link = [0x64, 0x89, 0x25, 0, 0, 0, 0]; // ASM: mov fs:[0], esp
    let set = [0xc7, 0x45, 0xfc, 0xff, 0xff, 0xff, 0xff]; // ASM: mov dword [ebp-4], -1
    let closed = [0xc9, 0xc3]; // ASM: leave; ret
    assert_eq!(slot_of([&opened[..], &link, &set, &closed].concat()), None);
    assert_eq!(
        slot_of([&opened[..], &set, &link, &closed].concat()),
        Some(-8)
    );
}

/// Checks that a try index store takes effect at the following instruction.
///
/// # Panics
///
/// When the guard spans include the entering store or miss the leaving store.
#[test]
fn try_level_changes_after_the_store() {
    let code = vec![
        0xc7, 0x45, 0xfc, 0, 0, 0, 0,    // ASM: mov dword [ebp-4],0
        0x90, // ASM: nop
        0xc7, 0x45, 0xfc, 0xff, 0xff, 0xff, 0xff, // ASM: mov dword [ebp-4],-1
        0xc3, // ASM: ret
    ];
    let text = crate::program::Section::mapped(".text", 0x1000, 0, 16, false, true);
    let p = Program::raw(code, crate::program::Arch::X86, 0, Some(0x1000), vec![text]);
    let analysis = Analysis::compute(&p);
    let f = analysis.function(0x1000).expect("entry");
    let levels = spans(&p, f, FRAMED, -1).expect("constant stores");
    assert_eq!(in_levels(&levels, &BTreeSet::from([0])), [(0x1007, 0x100f)]);
}

/// Checks that a byte store replaces the low byte of the index, after an
/// `and` that clears it or a store of the whole.
///
/// # Panics
///
/// When a call is not in the state stored before it.
#[test]
fn a_byte_store_replaces_the_low_byte_of_the_try_level() {
    let whole: [u8; 7] = [0xc7, 0x45, 0xfc, 0, 0, 0, 0]; // ASM: mov dword [ebp-4],0
    let cleared: [u8; 7] = [
        0x83, 0x65, 0xfc, 0x00, // ASM: and dword [ebp-4],0
        0x0f, 0x1f, 0x00, // ASM: nop dword [eax]
    ];
    let rest = [
        0xe8, 0x14, 0, 0, 0, // ASM: call 0x1020
        0xc6, 0x45, 0xfc, 0x01, // ASM: mov byte [ebp-4],1
        0xe8, 0x0b, 0, 0, 0, // ASM: call 0x1020
        0xc7, 0x45, 0xfc, 0xff, 0xff, 0xff, 0xff, // ASM: mov dword [ebp-4],-1
        0xc3, // ASM: ret
        0xcc, 0xcc, 0xcc, // ASM: int3; int3; int3
        0xc3, // ASM: ret
    ];
    for (enter, first) in [(whole, 0x1007), (cleared, 0x1004)] {
        let code = [&enter[..], &rest].concat();
        let text = crate::program::Section::mapped(".text", 0x1000, 0, 0x21, false, true);
        let p = Program::raw(code, crate::program::Arch::X86, 0, Some(0x1000), vec![text]);
        let analysis = Analysis::compute(&p);
        let f = analysis.function(0x1000).expect("entry");
        let levels = spans(&p, f, FRAMED, -1).expect("constant stores");
        let of = |level| in_levels(&levels, &BTreeSet::from([level]));
        assert_eq!(of(0), [(first, 0x1010)]);
        assert_eq!(of(1), [(0x1010, 0x101c)]);
    }
}

/// Checks that a byte store into the outermost level gives no state of its
/// own: the bytes above it stay set.
///
/// # Panics
///
/// When the store is taken for the whole index.
#[test]
fn a_byte_store_keeps_the_bytes_above_it() {
    let one = [0xc6, 0x45, 0xfc, 0x01]; // ASM: mov byte [ebp-4],1
    let cleared = [0x80, 0x65, 0xfc, 0x00]; // ASM: and byte [ebp-4],0
    let masked = [0x80, 0x65, 0xfc, 0x01]; // ASM: and byte [ebp-4],1
    for (code, past_outermost, past_a_wide_one) in [
        (one, Some(-0xff), Some(0x101)),
        (cleared, Some(-0x100), Some(0x100)),
        (masked, None, None),
    ] {
        let store = Decoder::with_ip(32, &code, 0x1000, DecoderOptions::NONE).decode();
        assert_eq!(level_after(&store, FRAMED, -1), past_outermost);
        assert_eq!(level_after(&store, FRAMED, 0x102), past_a_wide_one);
    }
}

/// Lists a region's own index and those of every region it encloses.
///
/// # Arguments
///
/// * `records` - The scope table's records.
/// * `k` - The region.
/// * `outer` - The outermost level, where every chain ends.
///
/// # Returns
///
/// The indexes.
fn enclosed(records: &[super::functions::ScopeRecord], k: i64, outer: i64) -> BTreeSet<i64> {
    let mut out = BTreeSet::from([k]);
    for (j, _) in records.iter().enumerate() {
        let Ok(mut at) = i64::try_from(j) else {
            continue;
        };
        for _ in 0..records.len() {
            if at == k {
                out.extend(i64::try_from(j));
                break;
            }
            let Some(r) = usize::try_from(at).ok().and_then(|a| records.get(a)) else {
                break;
            };
            let up = i64::from(r.enclosing.cast_signed());
            if up == outer || up < 0 {
                break;
            }
            at = up;
        }
    }
    out
}

/// Checks that a try block over every state there is costs no more than the
/// states the function is in.
///
/// # Panics
///
/// When the block does not guard the one instruction.
#[test]
fn a_try_block_over_every_state_guards_the_states_in_use() {
    let words: [u32; 15] = [
        0xc3, // ASM: ret
        1,
        0x100c,
        0x8000_0000,
        0x7fff_ffff,
        0,
        1,
        0x1020,
        0,
        0,
        0,
        0x1000,
        0,
        0,
        0,
    ];
    let bytes = words.iter().flat_map(|w| w.to_le_bytes()).collect();
    let text = crate::program::Section::mapped(".text", 0x1000, 0, 60, false, true);
    let p = Program::raw(
        bytes,
        crate::program::Arch::X86,
        0,
        Some(0x1000),
        vec![text],
    );
    let guards = cxx(&p, 0x0ff8, &[(0x1000, 0x1001, 3)]).expect("one try block");
    let ranges: Vec<_> = guards.iter().map(|g| g.ranges.clone()).collect();
    assert_eq!(ranges, [vec![(0x1000, 0x1001)]]);
}

/// Collects the instructions whose index is one of `levels` into ranges.
///
/// # Arguments
///
/// * `spans` - Each instruction's index ([`spans`]).
/// * `levels` - The indexes.
///
/// # Returns
///
/// Sorted, disjoint ranges.
fn in_levels(spans: &[(u64, u64, i64)], levels: &BTreeSet<i64>) -> Vec<(u64, u64)> {
    merged(
        spans
            .iter()
            .filter(|s| levels.contains(&s.2))
            .map(|s| (s.0, s.1))
            .collect(),
    )
}

/// Reads the try blocks of a 32-bit `FuncInfo`.
///
/// Each try block spans the states `low..=high`; its handler array holds
/// sixteen-byte entries, each the catch's adjectives, its type
/// descriptor's address, the caught object's frame offset and the catch
/// funclet's address.
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `info` - The `FuncInfo` address.
/// * `spans` - Each instruction's state ([`spans`]).
///
/// # Returns
///
/// The guards, or `None` when the maps do not hold together.
fn cxx(program: &Program, info: u64, spans: &[(u64, u64, i64)]) -> Option<Vec<Guard>> {
    let blocks = read_u32(program, info.checked_add(12)?)?;
    if blocks > TRY_BLOCKS_MAX {
        return None;
    }
    let map = u64::from(read_u32(program, info.checked_add(16)?)?);
    let mut out = Vec::new();
    for block in 0..u64::from(blocks) {
        let entry = map.checked_add(block * 20)?;
        let low = i64::from(read_u32(program, entry)?.cast_signed());
        let high = i64::from(read_u32(program, entry + 4)?.cast_signed());
        let catches = read_u32(program, entry + 12)?.min(CATCHES_MAX);
        let handlers = u64::from(read_u32(program, entry + 16)?);
        let mut clauses = Vec::new();
        for clause in 0..u64::from(catches) {
            let h = handlers.checked_add(clause * 16)?;
            let adjectives = read_u32(program, h)?;
            let ty = Some(u64::from(read_u32(program, h + 4)?)).filter(|&t| t != 0);
            let funclet = u64::from(read_u32(program, h + 12)?);
            if !super::is_executable_va(program, funclet) {
                return None;
            }
            clauses.push(Clause {
                kind: ClauseKind::Catch(crate::unwind::catch_decl(program, adjectives, ty)),
                funclet: Some(funclet),
                resume: None,
                selector: None,
            });
        }
        let states = spans.iter().map(|s| s.2);
        let held = states.filter(|l| (low..=high).contains(l)).collect();
        let ranges = in_levels(spans, &held);
        if !ranges.is_empty() && !clauses.is_empty() {
            out.push(Guard {
                dialect: Dialect::Cxx,
                ranges,
                clauses,
            });
        }
    }
    Some(out)
}
