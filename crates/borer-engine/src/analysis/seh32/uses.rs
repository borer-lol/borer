//! What a function's code does with the slot of its try level besides keeping
//! the level there: reading it, and using it again once the handler is gone.

use std::collections::btree_map::Entry;
use std::collections::{BTreeMap, BTreeSet};

use super::{Level, WORD, at_chain_head, frame_offset, keeps_index, writes, written};
use crate::isa::x86::{
    FlowControl, Instruction, InstructionInfoFactory, Mnemonic, OpAccess, OpKind, Register,
    immediate_dword,
};

/// The registers a 32-bit callee may change.
const VOLATILE: [Register; 3] = [Register::EAX, Register::ECX, Register::EDX];

/// What a register holds where every path from the entry agrees.
///
/// A pointer that steps through the frame in a loop is none, so a read of the
/// index at the end of its walk is missed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Held {
    /// An address in the frame, by its offset from the entry stack pointer; a
    /// copy of the stack pointer may have none known.
    Frame(Option<i64>),
    /// A constant.
    Const(u32),
}

/// Finds the instructions that read the index of a registration.
struct Reader {
    /// Where the index is.
    level: Level,
    /// What the registers hold before the instruction looked at.
    held: BTreeMap<Register, Held>,
    /// The decoder's register tables.
    info: InstructionInfoFactory,
}

/// Tells whether a function loads the index or takes its address.
///
/// # Arguments
///
/// * `level` - Where the index is.
/// * `code` - Each block's instructions.
/// * `succs` - Successor block indices per block.
/// * `entry` - The entry block's index.
/// * `esp` - Gives the stack pointer's offset before an instruction, where
///   known.
pub(in crate::analysis) fn index_read(
    level: Level,
    code: &[Vec<Instruction>],
    succs: &[Vec<usize>],
    entry: usize,
    esp: impl Fn(&Instruction) -> Option<i64>,
) -> bool {
    let mut reader = Reader {
        level,
        held: BTreeMap::new(),
        info: InstructionInfoFactory::new(),
    };
    let at_start = reader.at_starts(code, succs, entry, &esp);
    code.iter().enumerate().any(|(b, block)| {
        reader.held = at_start.get(&b).cloned().unwrap_or_default();
        block.iter().any(|i| {
            let esp = esp(i);
            let read = reader.copies_frame(i) || reader.reads(i, esp);
            reader.follow(i, esp);
            read || reader.moved_to(i)
        })
    })
}

impl Reader {
    /// Returns what the registers hold at the start of each block the entry
    /// reaches.
    ///
    /// A block is followed again only when a path into it leaves one register
    /// fewer known. `ebp` is left out, for which [`Level`] speaks.
    ///
    /// # Arguments
    ///
    /// * `code` - Each block's instructions.
    /// * `succs` - Successor block indices per block.
    /// * `entry` - The entry block's index.
    /// * `esp` - Gives the stack pointer's offset before an instruction.
    fn at_starts(
        &mut self,
        code: &[Vec<Instruction>],
        succs: &[Vec<usize>],
        entry: usize,
        esp: impl Fn(&Instruction) -> Option<i64>,
    ) -> BTreeMap<usize, BTreeMap<Register, Held>> {
        let mut at_start = BTreeMap::from([(entry, BTreeMap::new())]);
        let mut work = vec![entry];
        while let Some(b) = work.pop() {
            self.held = at_start.get(&b).cloned().unwrap_or_default();
            for i in code.get(b).into_iter().flatten() {
                self.follow(i, esp(i));
            }
            self.held.remove(&Register::EBP);
            for &s in succs.get(b).into_iter().flatten() {
                match at_start.entry(s) {
                    Entry::Vacant(new) => {
                        new.insert(self.held.clone());
                    }
                    Entry::Occupied(mut met) => {
                        let known = met.get().len();
                        met.get_mut().retain(|r, v| self.held.get(r) == Some(v));
                        if met.get().len() == known {
                            continue;
                        }
                    }
                }
                work.push(s);
            }
        }
        at_start
    }

    /// Tells whether an instruction past the prologue copies the frame pointer,
    /// through which the index may then be read unseen.
    ///
    /// # Arguments
    ///
    /// * `i` - The instruction.
    fn copies_frame(&self, i: &Instruction) -> bool {
        let (start, past) = self.level.built;
        let copied = match i.mnemonic() {
            Mnemonic::Push => 0,
            Mnemonic::Mov if i.op0_register() != Register::ESP => 1,
            _ => return false,
        };
        self.level.frame.is_some()
            && !(start..past).contains(&i.ip())
            && i.op_kind(copied) == OpKind::Register
            && i.op_register(copied) == Register::EBP
    }

    /// Tells whether an instruction's memory operand loads the index or takes
    /// its address.
    ///
    /// The forms that store it (`and` with 0, `or` with -1) are no loads. An
    /// `lea` or an indexed load counts only for the exact address, any index
    /// left out. Where `ebp` holds no frame, an operand through it, `esp` or a
    /// copy of `esp` at an unknown offset counts.
    ///
    /// # Arguments
    ///
    /// * `i` - The instruction.
    /// * `esp` - The stack pointer's offset before it, where known.
    fn reads(&mut self, i: &Instruction, esp: Option<i64>) -> bool {
        let Some(n) = (0..i.op_count()).find(|&n| i.op_kind(n) == OpKind::Memory) else {
            return false;
        };
        let taken = i.mnemonic() == Mnemonic::Lea;
        let loaded = matches!(
            self.info.info(i).op_access(n),
            OpAccess::Read | OpAccess::CondRead | OpAccess::ReadWrite | OpAccess::ReadCondWrite
        );
        let zero = || {
            let mask = i.op1_register().full_register32();
            self.held.get(&mask) == Some(&Held::Const(0))
        };
        let stores = n == 0 && keeps_index(i) && (!masks_by_register(i) || zero());
        if !(taken || loaded) || stores {
            return false;
        }
        let based = taken || i.memory_index() != Register::None;
        let bytes = i64::try_from(i.memory_size().size()).unwrap_or(i64::MAX);
        match self.address(i, esp) {
            Some(at) if based => at == self.level.slot,
            Some(at) => at < self.level.slot + WORD && self.level.slot < at.saturating_add(bytes),
            None => {
                let base = i.memory_base();
                self.level.frame.is_none()
                    && (matches!(base, Register::EBP | Register::ESP)
                        || matches!(self.held.get(&base), Some(Held::Frame(_))))
            }
        }
    }

    /// Tells whether an instruction just followed added its way to the address
    /// of the index, which any later use may read through.
    ///
    /// # Arguments
    ///
    /// * `i` - The instruction.
    fn moved_to(&self, i: &Instruction) -> bool {
        let slot = Held::Frame(Some(self.level.slot));
        matches!(i.mnemonic(), Mnemonic::Add | Mnemonic::Sub)
            && self.held.get(&i.op0_register()) == Some(&slot)
    }

    /// Returns the frame offset a memory operand addresses, through `ebp`,
    /// `esp` or a copy, any index left out.
    ///
    /// # Arguments
    ///
    /// * `i` - The instruction.
    /// * `esp` - The stack pointer's offset before it, where known.
    fn address(&self, i: &Instruction, esp: Option<i64>) -> Option<i64> {
        self.level.address(i, esp).or_else(|| {
            let Some(Held::Frame(base)) = self.held.get(&i.memory_base()) else {
                return None;
            };
            frame_offset(i, (*base)?)
        })
    }

    /// Notes what an instruction leaves in the registers.
    ///
    /// # Arguments
    ///
    /// * `i` - The instruction.
    /// * `esp` - The stack pointer's offset before it, where known.
    fn follow(&mut self, i: &Instruction, esp: Option<i64>) {
        if calls(i) {
            self.held.retain(|r, _| !VOLATILE.contains(r));
            return;
        }
        let left = self.value(i, esp).map(|v| (i.op0_register(), v));
        for r in written(&mut self.info, i) {
            self.held.remove(&r);
        }
        self.held.extend(left);
    }

    /// Returns what an instruction leaves in the register it writes.
    ///
    /// # Arguments
    ///
    /// * `i` - The instruction.
    /// * `esp` - The stack pointer's offset before it, where known.
    ///
    /// # Returns
    ///
    /// `None` where that is unknown, and for one that writes no whole register
    /// or the stack pointer.
    fn value(&self, i: &Instruction, esp: Option<i64>) -> Option<Held> {
        let to = i.op0_register();
        if i.op0_kind() != OpKind::Register || to != to.full_register32() || to == Register::ESP {
            return None;
        }
        let from = match i.op1_kind() {
            OpKind::Register if i.op1_register() == Register::ESP => Some(Held::Frame(esp)),
            OpKind::Register => self.held.get(&i.op1_register()).copied(),
            OpKind::Immediate32 | OpKind::Immediate8to32 => {
                Some(Held::Const(immediate_dword(i, 1)))
            }
            _ => None,
        };
        match i.mnemonic() {
            Mnemonic::Mov => from,
            Mnemonic::Lea if i.memory_index() == Register::None => {
                self.address(i, esp).map(|at| Held::Frame(Some(at)))
            }
            Mnemonic::Xor | Mnemonic::Sub if i.op1_register() == to => Some(Held::Const(0)),
            Mnemonic::And => from.filter(|v| *v == Held::Const(0)),
            Mnemonic::Add | Mnemonic::Sub => {
                let (Some(Held::Frame(at)), Some(Held::Const(by))) = (self.held.get(&to), from)
                else {
                    return None;
                };
                let by = i64::from(by.cast_signed());
                let by = if i.mnemonic() == Mnemonic::Add {
                    by
                } else {
                    -by
                };
                Some(Held::Frame(at.and_then(|at| at.checked_add(by))))
            }
            _ => None,
        }
    }
}

/// Tells whether an instruction is a call.
///
/// # Arguments
///
/// * `i` - The instruction.
fn calls(i: &Instruction) -> bool {
    matches!(
        i.flow_control(),
        FlowControl::Call | FlowControl::IndirectCall
    )
}

/// Tells whether an instruction masks memory by a register.
///
/// # Arguments
///
/// * `i` - The instruction.
fn masks_by_register(i: &Instruction) -> bool {
    i.mnemonic() == Mnemonic::And
        && i.op0_kind() == OpKind::Memory
        && i.op1_kind() == OpKind::Register
}

/// Returns the position of the instruction of a block that puts the previous
/// head of the handler chain back: any write to `fs:[0]` but a link.
///
/// A link stores the record's address: `esp`, or a register the block set to an
/// address in the frame. Where such a register was set in an earlier block, the
/// link counts as an unlink, and the stores after it stay in the text.
///
/// # Arguments
///
/// * `info` - The decoder's register tables.
/// * `level` - Where the index is, for what `ebp` holds.
/// * `block` - The block's instructions.
fn unlink(info: &mut InstructionInfoFactory, level: Level, block: &[Instruction]) -> Option<usize> {
    if !block.iter().any(at_chain_head) {
        return None;
    }
    let mut frames = BTreeSet::from([Register::ESP]);
    if level.frame.is_some() {
        frames.insert(Register::EBP);
    }
    block.iter().position(|i| {
        let copied = i.op1_kind() == OpKind::Register && frames.contains(&i.op1_register());
        if writes_chain_head(info, i) {
            return !copied;
        }
        let base = i.memory_base();
        let framed = match i.mnemonic() {
            Mnemonic::Mov => copied,
            Mnemonic::Lea => base == Register::EBP || frames.contains(&base),
            _ => false,
        };
        if calls(i) {
            frames.retain(|r| !VOLATILE.contains(r));
        }
        for r in written(info, i) {
            if framed || r == Register::ESP {
                frames.insert(r);
            } else {
                frames.remove(&r);
            }
        }
        false
    })
}

/// Tells whether an instruction writes the head of the handler chain.
///
/// # Arguments
///
/// * `info` - The decoder's register tables.
/// * `i` - The instruction.
fn writes_chain_head(info: &mut InstructionInfoFactory, i: &Instruction) -> bool {
    at_chain_head(i)
        && (0..i.op_count())
            .any(|n| i.op_kind(n) == OpKind::Memory && writes(info.info(i).op_access(n)))
}

/// Finds the stores that have the form of one of the index but run after the
/// handler was unlinked, where the slot is an ordinary word again.
///
/// # Arguments
///
/// * `level` - Where the index is.
/// * `code` - Each block's instructions.
/// * `succs` - Successor block indices per block.
///
/// # Returns
///
/// Their addresses.
pub(in crate::analysis) fn kept_past_unlink(
    level: Level,
    code: &[Vec<Instruction>],
    succs: &[Vec<usize>],
) -> BTreeSet<u64> {
    let stores = |block: &[Instruction]| -> Vec<u64> {
        (block.iter())
            .filter(|i| i.op_count() > 0 && i.op0_kind() == OpKind::Memory && keeps_index(i))
            .map(Instruction::ip)
            .collect()
    };
    let mut info = InstructionInfoFactory::new();
    let mut out = BTreeSet::new();
    let mut work: Vec<usize> = Vec::new();
    for (block, next) in code.iter().zip(succs) {
        if let Some(n) = unlink(&mut info, level, block) {
            out.extend(stores(&block[n + 1..]));
            work.extend(next);
        }
    }
    let mut past = BTreeSet::new();
    while let Some(b) = work.pop() {
        if past.insert(b) {
            out.extend(code.get(b).map_or_else(Vec::new, |block| stores(block)));
            work.extend(succs.get(b).into_iter().flatten());
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::super::{FRAMED, slot_by};
    use super::{Level, index_read};
    use crate::isa::x86::{Decoder, DecoderOptions};

    /// Opens a C++ frame whose index is at `[ebp-4]`.
    const OPENED: [u8; 24] = [
        0x55, // ASM: push ebp
        0x8b, 0xec, // ASM: mov ebp, esp
        0x6a, 0xff, // ASM: push -1
        0x68, 0x00, 0x20, 0, 0, // ASM: push 0x2000
        0x64, 0xff, 0x35, 0, 0, 0, 0, // ASM: push dword fs:[0]
        0x64, 0x89, 0x25, 0, 0, 0, 0, // ASM: mov fs:[0], esp
    ];

    /// Finds the index's slot of such a function where nothing reads it.
    ///
    /// # Arguments
    ///
    /// * `body` - The code after [`OPENED`], without its return.
    fn unread(body: &[u8]) -> Option<i64> {
        let end = [0xc9, 0xc3]; // ASM: leave; ret
        slot_by([&OPENED[..], body, &end].concat(), Level::unread)
    }

    /// Checks which operands count as reads of the index.
    ///
    /// # Panics
    ///
    /// When a read is missed, or a store or another address is taken for one.
    #[test]
    fn a_load_or_the_address_of_the_index_reads_it() {
        let reads = |code: &[u8]| {
            let i = Decoder::with_ip(32, code, 0x1000, DecoderOptions::NONE).decode();
            let block = vec![i];
            index_read(FRAMED, &[block], &[Vec::new()], 0, |_| Some(-0x10))
        };
        assert!(reads(&[0x8b, 0x45, 0xfc])); // ASM: mov eax, [ebp-4]
        assert!(reads(&[0x8a, 0x45, 0xff])); // ASM: mov al, [ebp-1]
        assert!(reads(&[0x8b, 0x44, 0x24, 0x08])); // ASM: mov eax, [esp+8]
        assert!(reads(&[0x8b, 0x44, 0x8d, 0xfc])); // ASM: mov eax, [ebp+ecx*4-4]
        assert!(reads(&[0x8d, 0x45, 0xfc])); // ASM: lea eax, [ebp-4]
        assert!(reads(&[0x21, 0x5d, 0xfc])); // ASM: and [ebp-4], ebx
        assert!(!reads(&[0x8d, 0x45, 0xf4])); // ASM: lea eax, [ebp-0xc]
        assert!(!reads(&[0x8b, 0x45, 0xf8])); // ASM: mov eax, [ebp-8]
        assert!(!reads(&[0x89, 0x45, 0xfc])); // ASM: mov [ebp-4], eax
        assert!(!reads(&[0x83, 0x4d, 0xfc, 0xff])); // ASM: or dword [ebp-4], -1
    }

    /// An `and` with a register that holds 0 on every path stores the index, and
    /// one with any other reads it.
    ///
    /// # Panics
    ///
    /// When a store of 0 is taken for a read, or a mask for a store.
    #[test]
    fn a_mask_by_a_cleared_register_is_a_store_of_the_index() {
        let clear = [0x33, 0xdb]; // ASM: xor ebx, ebx
        let past = [
            0x85, 0xc9, // ASM: test ecx, ecx
            0x74, 0x02, // ASM: je over the next one
        ];
        let set = [0x8b, 0xd9]; // ASM: mov ebx, ecx
        let mask = [0x21, 0x5d, 0xfc]; // ASM: and [ebp-4], ebx
        assert_eq!(unread(&[&clear[..], &mask].concat()), Some(-8));
        assert_eq!(
            unread(&[&clear[..], &past, &clear, &mask].concat()),
            Some(-8)
        );
        assert_eq!(unread(&[&clear[..], &past, &set, &mask].concat()), None);
        assert_eq!(unread(&mask), None);
    }

    /// The index may be read through a copy of the frame pointer, and through one
    /// of the stack pointer where it is that word.
    ///
    /// # Panics
    ///
    /// When such a read is missed, or a copy that reads another word counts.
    #[test]
    fn a_copy_of_a_frame_address_may_read_the_index() {
        let copied = [
            0x8b, 0xc5, // ASM: mov eax, ebp
            0x8b, 0x40, 0xfc, // ASM: mov eax, [eax-4]
        ];
        assert_eq!(unread(&copied), None);
        let through = |at: u8| {
            [
                0x8d, 0x4d, 0xf4, // ASM: lea ecx, [ebp-0xc]
                0x8b, 0x41, at, // ASM: mov eax, [ecx+at]
            ]
        };
        assert_eq!(unread(&through(8)), None);
        assert_eq!(unread(&through(4)), Some(-8));
    }

    /// A copy is followed past a constant added to it and into the next blocks,
    /// as long as every path into one leaves the same.
    ///
    /// The last two are known misses: two paths leave different addresses, and a
    /// loop's third pass reads the index. Counting them would keep the stores of
    /// every function that walks a local array.
    ///
    /// # Panics
    ///
    /// When such a read is missed, or one of another word counts.
    #[test]
    fn a_moved_copy_of_a_frame_address_may_read_the_index() {
        let copy = [0x8d, 0x4d, 0xf4]; // ASM: lea ecx, [ebp-0xc]
        let load = [0x8b, 0x01]; // ASM: mov eax, [ecx]
        for (by, slot) in [(8, None), (4, Some(-8))] {
            let add = [0x83, 0xc1, by]; // ASM: add ecx, by
            assert_eq!(unread(&[&copy[..], &add, &load].concat()), slot);
            let sub = [0x83, 0xe9, by.wrapping_neg()]; // ASM: sub ecx, -by
            assert_eq!(unread(&[&copy[..], &sub, &load].concat()), slot);
        }
        let past = [
            0xeb, 0x00, // ASM: jmp to the next one
            0x8b, 0x41, 0x08, // ASM: mov eax, [ecx+8]
        ];
        assert_eq!(unread(&[&copy[..], &past].concat()), None);
        let passed = [
            0x83, 0xc1, 0x08, // ASM: add ecx, 8
            0x51, // ASM: push ecx
            0xff, 0xd0, // ASM: call eax
        ];
        assert_eq!(unread(&[&copy[..], &passed].concat()), None);
        let other = [
            0x85, 0xd2, // ASM: test edx, edx
            0x74, 0x03, // ASM: je over the next one
            0x8d, 0x4d, 0xf0, // ASM: lea ecx, [ebp-0x10]
            0x8b, 0x41, 0x08, // ASM: mov eax, [ecx+8]
        ];
        assert_eq!(unread(&[&copy[..], &other].concat()), Some(-8));
        let walk = [
            0xba, 0x03, 0, 0, 0, // ASM: mov edx, 3
            0x8b, 0x01, // ASM: mov eax, [ecx]
            0x83, 0xc1, 0x04, // ASM: add ecx, 4
            0x4a, // ASM: dec edx
            0x75, 0xf8, // ASM: jne the load
        ];
        assert_eq!(unread(&[&copy[..], &walk].concat()), Some(-8));
    }

    /// A segment that starts at 0 leaves the address as it is, and `fs` and `gs`
    /// do not.
    ///
    /// # Panics
    ///
    /// When a prefix hides a read, or thread storage is taken for the frame.
    #[test]
    fn a_flat_segment_prefix_hides_no_read_of_the_index() {
        for (prefix, slot) in [
            (0x26, None),
            (0x2e, None),
            (0x36, None),
            (0x3e, None),
            (0x64, Some(-8)),
            (0x65, Some(-8)),
        ] {
            let load = [prefix, 0x8b, 0x45, 0xfc]; // ASM: mov eax, prefix:[ebp-4]
            assert_eq!(unread(&load), slot, "{prefix:#x}");
        }
    }
}
