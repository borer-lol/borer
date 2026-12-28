//! What a block's instructions say, asked once for every state the block is
//! tried from and for its proof.

use std::collections::BTreeSet;
use std::ops::Range;

use super::super::expr::{Key, Ty};
use super::super::lift::{Callee, EffectKind};
use super::{End, Function, Replay};
use crate::fxmap::FxHashMap;
use crate::isa::x86::{
    Instruction, InstructionInfoFactory, InstructionInfoOptions, OpAccess, Register, UsedRegister,
};

/// The registers each instruction of a block uses, as the decoder lists
/// them.
///
/// It takes two bytes per register used and eight per instruction. It is
/// empty for an instruction set whose blocks no one asks this of.
#[derive(Debug, Default)]
pub(in crate::analysis::decompile) struct Registers {
    /// The registers of every instruction, in order.
    used: Vec<UsedRegister>,
    /// Where each instruction's registers begin in `used`, and last where
    /// they end.
    starts: Vec<usize>,
}

impl Registers {
    /// Asks the decoder which registers each instruction uses.
    ///
    /// # Arguments
    ///
    /// * `code` - The block's instructions.
    pub(super) fn of(code: &[Instruction]) -> Self {
        let mut info = InstructionInfoFactory::new();
        let mut used = Vec::new();
        let mut starts = Vec::with_capacity(code.len() + 1);
        starts.push(0);
        for i in code {
            let listed = info.info_options(i, InstructionInfoOptions::NO_MEMORY_USAGE);
            used.extend_from_slice(listed.used_registers());
            starts.push(used.len());
        }
        Self { used, starts }
    }

    /// Returns the registers some instructions of the block use, one
    /// instruction's after another's.
    ///
    /// # Arguments
    ///
    /// * `instrs` - The instructions, by their place in the block.
    pub(super) fn among(&self, instrs: Range<usize>) -> &[UsedRegister] {
        let at = |n: usize| self.starts.get(n).copied().unwrap_or(self.used.len());
        self.used
            .get(at(instrs.start)..at(instrs.end))
            .unwrap_or_default()
    }
}

/// A block the replay can check, with what its states and its proof ask of
/// it.
///
/// It is held while the one block is checked.
pub(super) struct Facts<'f, I> {
    /// The block's instructions.
    pub(super) code: &'f [I],
    /// The stack pointer at its start, from the function's entry.
    pub(super) sp: i64,
    /// How it ends.
    pub(super) end: End<I>,
    /// The registers its instructions use.
    pub(super) registers: Registers,
    /// The instructions that set the flags, each as its address and whether
    /// it was a float compare ([`super::subset::flag_setters`]).
    pub(super) setters: Vec<(u64, bool)>,
    /// The addresses of the instructions that read the flags.
    pub(super) readers: Vec<u64>,
    /// Whether it reads whole vector lanes.
    pub(super) whole_lanes: bool,
    /// Whether it scans for a bit.
    pub(super) scans: bool,
    /// The float width each register holds at its start because a call left
    /// it there ([`Function::entry_result_ty`]).
    pub(super) result_ty: FxHashMap<Key, Ty>,
}

impl<L: Replay> Function<'_, '_, L> {
    /// The float width each register holds at a block's start because a
    /// call left it there.
    ///
    /// A call ends its block, so the value it returns reaches the next
    /// block as that register's incoming value, typed by the callee: a
    /// direct call to a function whose float result has a known width
    /// ([`crate::analysis::Function::ret_float`]). Every predecessor must
    /// end with such a call into the same register at the same width; any
    /// other way in leaves the register to its declaration.
    ///
    /// # Arguments
    ///
    /// * `b` - The block's index.
    pub(super) fn entry_result_ty(&self, b: usize) -> FxHashMap<Key, Ty> {
        let mut found: Option<(Key, Ty)> = None;
        let mut preds = 0usize;
        for &p in self.preds.get(b).map_or(&[][..], Vec::as_slice) {
            preds += 1;
            let last = self.effects.get(p).and_then(|e| e.last());
            let left = last.and_then(|e| match &e.kind {
                EffectKind::Call(c) => {
                    let k = c.result?;
                    let Callee::Direct(to) = c.callee else {
                        return None;
                    };
                    let ty = match self.analysis.function(to)?.ret_float? {
                        32 => Ty::F32,
                        _ => Ty::F64,
                    };
                    Some((k, ty))
                }
                _ => None,
            });
            match (left, found) {
                (None, _) => return FxHashMap::default(),
                (Some(l), Some(f)) if l != f => return FxHashMap::default(),
                (Some(l), _) => found = Some(l),
            }
        }
        match found {
            Some((k, ty)) if preds > 0 => [(k, ty)].into_iter().collect(),
            Some(_) | None => FxHashMap::default(),
        }
    }
}

/// What some instructions write to the registers ([`Written::of`]).
pub(super) struct Written {
    /// The whole register each write is to, in order.
    pub(super) registers: Vec<Register>,
    /// Those of them a write narrower than 32 bits reaches.
    pub(super) partial: BTreeSet<Register>,
    /// The vector registers written, at their full width.
    pub(super) vectors: BTreeSet<Register>,
}

impl Written {
    /// Picks out the registers written.
    ///
    /// # Arguments
    ///
    /// * `used` - The registers the instructions use ([`Registers::among`]).
    /// * `width` - The register width, 32 or 64.
    pub(super) fn of(used: &[UsedRegister], width: u8) -> Self {
        let (mut registers, mut partial, mut vectors) =
            (Vec::new(), BTreeSet::new(), BTreeSet::new());
        for u in used {
            if matches!(
                u.access(),
                OpAccess::Read | OpAccess::CondRead | OpAccess::None | OpAccess::NoMemAccess
            ) {
                continue;
            }
            let r = u.register();
            let root = if width == 32 {
                r.full_register32()
            } else {
                r.full_register()
            };
            registers.push(root);
            if r.is_xmm() || r.is_ymm() || r.is_zmm() {
                vectors.insert(r.full_register());
            }
            if r.is_gpr() && r.size() < 4 {
                partial.insert(root);
            }
        }
        Self {
            registers,
            partial,
            vectors,
        }
    }
}

/// The registers held for a block are the ones the decoder lists for each
/// instruction asked by itself, and a range's are its instructions' in
/// order.
///
/// # Panics
///
/// When a register or its access differs.
#[test]
fn the_registers_held_are_what_the_decoder_lists() {
    use crate::isa::x86::{Decoder, DecoderOptions};
    let bytes = [
        &[0xb4, 0x01][..],                                       // ASM: mov ah, 1
        &[0x90],                                                 // ASM: nop
        &[0x83, 0x44, 0x24, 0x08, 0x01],                         // ASM: add dword [rsp+8], 1
        &[0x50],                                                 // ASM: push rax
        &[0xf3, 0xa4],                                           // ASM: rep movsb
        &[0xf3, 0x0f, 0x10, 0xc1],                               // ASM: movss xmm0, xmm1
        &[0xc5, 0xf4, 0x58, 0xc2],                               // ASM: vaddps ymm0, ymm1, ymm2
        &[0x65, 0x48, 0x8b, 0x04, 0x25, 0x30, 0x00, 0x00, 0x00], // ASM: mov rax, gs:[0x30]
        &[0xff, 0x51, 0x08],                                     // ASM: call [rcx+8]
    ];
    let code: Vec<Instruction> =
        Decoder::with_ip(64, &bytes.concat(), 0x1000, DecoderOptions::NONE)
            .into_iter()
            .collect();
    assert_eq!(code.len(), bytes.len());
    let held = Registers::of(&code);
    let mut info = InstructionInfoFactory::new();
    let listed: Vec<Vec<UsedRegister>> = code
        .iter()
        .map(|i| info.info(i).used_registers().to_vec())
        .collect();
    assert!(listed[1].is_empty());
    for (n, listed) in listed.iter().enumerate() {
        assert_eq!(held.among(n..n + 1), listed, "{:?}", code[n]);
    }
    assert_eq!(held.among(0..code.len()), listed.concat());
    assert_eq!(held.among(0..code.len() - 1), listed[..8].concat());
    assert!(held.among(code.len()..code.len() + 1).is_empty());
    assert!(Registers::default().among(0..1).is_empty());
}
