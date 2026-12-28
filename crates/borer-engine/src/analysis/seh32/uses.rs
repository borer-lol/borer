//! What a function's code does with the slot of its try level besides keeping
//! the level there: reading it, and using it again once the handler is gone.

use std::collections::{BTreeMap, BTreeSet};

use super::{Level, WORD, at_chain_head, frame_offset, keeps_index, writes, written};
use crate::isa::x86::{
    FlowControl, Instruction, InstructionInfoFactory, Mnemonic, OpAccess, OpKind, Register,
    immediate_dword,
};

/// The registers a 32-bit callee may change.
const VOLATILE: [Register; 3] = [Register::EAX, Register::ECX, Register::EDX];

/// Finds the instructions that read the index of a registration.
pub(in crate::analysis) struct Reader {
    /// Where the index is.
    level: Level,
    /// The addresses of the `and`s whose register holds 0 ([`zeroed`]).
    zeroed: BTreeSet<u64>,
    /// The registers of the block so far that hold a copy of the stack pointer
    /// or a frame address, each with its offset where known.
    copies: BTreeMap<Register, Option<i64>>,
    /// The decoder's register tables.
    info: InstructionInfoFactory,
}

impl Reader {
    /// Prepares to read a function.
    ///
    /// # Arguments
    ///
    /// * `level` - Where the index is.
    /// * `code` - Each block's instructions.
    /// * `succs` - Successor block indices per block.
    /// * `entry` - The entry block's index.
    pub(in crate::analysis) fn new(
        level: Level,
        code: &[Vec<Instruction>],
        succs: &[Vec<usize>],
        entry: usize,
    ) -> Reader {
        Reader {
            level,
            zeroed: zeroed(code, succs, entry),
            copies: BTreeMap::new(),
            info: InstructionInfoFactory::new(),
        }
    }

    /// Tells whether a block loads the index or takes its address.
    ///
    /// # Arguments
    ///
    /// * `block` - Its instructions.
    /// * `esp` - Gives the stack pointer's offset before each, where known.
    pub(in crate::analysis) fn any_read(
        &mut self,
        block: &[Instruction],
        mut esp: impl FnMut(&Instruction) -> Option<i64>,
    ) -> bool {
        self.copies.clear();
        block.iter().any(|i| {
            let esp = esp(i);
            let read = self.copies_frame(i) || self.reads(i, esp);
            self.follow(i, esp);
            read
        })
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
        let stores =
            n == 0 && keeps_index(i) && (!masks_by_register(i) || self.zeroed.contains(&i.ip()));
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
                        || self.copies.contains_key(&base))
            }
        }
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
            let base = self.copies.get(&i.memory_base()).copied().flatten()?;
            frame_offset(i, base)
        })
    }

    /// Notes what an instruction leaves of the copies.
    ///
    /// # Arguments
    ///
    /// * `i` - The instruction.
    /// * `esp` - The stack pointer's offset before it, where known.
    fn follow(&mut self, i: &Instruction, esp: Option<i64>) {
        if calls(i) {
            for r in VOLATILE {
                self.copies.remove(&r);
            }
            return;
        }
        let to_register = i.op_count() == 2 && i.op0_kind() == OpKind::Register;
        let copy = match i.mnemonic() {
            Mnemonic::Mov if to_register && i.op1_kind() == OpKind::Register => {
                match i.op1_register() {
                    Register::ESP => Some(esp),
                    from => self.copies.get(&from).copied(),
                }
            }
            Mnemonic::Lea if to_register && i.memory_index() == Register::None => {
                self.address(i, esp).map(Some)
            }
            _ => None,
        };
        for r in written(&mut self.info, i) {
            self.copies.remove(&r);
        }
        if let Some(at) = copy.filter(|_| i.op0_register() != Register::ESP) {
            self.copies.insert(i.op0_register(), at);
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

/// Returns the register an instruction sets to 0 whatever it held.
///
/// # Arguments
///
/// * `i` - The instruction.
fn clears(i: &Instruction) -> Option<Register> {
    if i.op_count() != 2 || i.op0_kind() != OpKind::Register {
        return None;
    }
    let r = i.op0_register();
    let clear = match (i.mnemonic(), i.op1_kind()) {
        (Mnemonic::Xor | Mnemonic::Sub, OpKind::Register) => i.op1_register() == r,
        (Mnemonic::Mov | Mnemonic::And, OpKind::Immediate32 | OpKind::Immediate8to32) => {
            immediate_dword(i, 1) == 0
        }
        _ => false,
    };
    (clear && r == r.full_register32()).then_some(r)
}

/// Finds the instructions that mask memory by a register that holds 0 on every
/// path from the entry.
///
/// A function without such a mask costs one look at each instruction. A block
/// is followed again only when a path into it leaves one register fewer at 0.
///
/// # Arguments
///
/// * `code` - Each block's instructions.
/// * `succs` - Successor block indices per block.
/// * `entry` - The entry block's index.
///
/// # Returns
///
/// Their addresses.
fn zeroed(code: &[Vec<Instruction>], succs: &[Vec<usize>], entry: usize) -> BTreeSet<u64> {
    let mut out = BTreeSet::new();
    if !code.iter().flatten().any(masks_by_register) {
        return out;
    }
    let mut info = InstructionInfoFactory::new();
    let mut at_entry: BTreeMap<usize, BTreeSet<Register>> =
        BTreeMap::from([(entry, BTreeSet::new())]);
    let mut work = vec![entry];
    while let Some(b) = work.pop() {
        let mut zero = at_entry.get(&b).cloned().unwrap_or_default();
        for i in code.get(b).into_iter().flatten() {
            if masks_by_register(i) {
                if zero.contains(&i.op1_register().full_register32()) {
                    out.insert(i.ip());
                } else {
                    out.remove(&i.ip());
                }
            }
            if let Some(r) = clears(i) {
                zero.insert(r);
                continue;
            }
            let lost = if calls(i) {
                VOLATILE.to_vec()
            } else {
                written(&mut info, i)
            };
            zero.retain(|r| !lost.contains(r));
        }
        for &s in succs.get(b).into_iter().flatten() {
            let held = at_entry.get(&s);
            let met = held.map_or_else(|| zero.clone(), |held| held & &zero);
            if held != Some(&met) {
                at_entry.insert(s, met);
                work.push(s);
            }
        }
    }
    out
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
    use super::{Level, Reader};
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
            Reader::new(FRAMED, std::slice::from_ref(&block), &[Vec::new()], 0)
                .any_read(&block, |_| Some(-0x10))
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
}
