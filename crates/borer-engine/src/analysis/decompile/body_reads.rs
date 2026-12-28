//! What a body proves about how it reads its arguments.
//!
//! A caller hands a word on as bits, and C converts a number to the type the
//! parameter is declared. Only a body whose every access is seen tells that
//! type: one that takes the address of its frame, follows it through another
//! register, writes the word or jumps to another function may read it any way.

use super::*;

/// How a function's body reads its arguments, empty where nothing proves it.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(super) struct BodyReads {
    /// A bit per integer argument register whose upper half it never reads
    /// ([`low_reads::low_only`]).
    pub(super) low_only: u8,
    /// The type it reads each stack word at, by the word's index past the first
    /// one passed on the stack; a word not listed is unknown.
    pub(super) stack: BTreeMap<i64, Ty>,
}

impl BodyReads {
    /// Reads a function's body.
    ///
    /// # Arguments
    ///
    /// * `ctx` - The function's context, after its shape chose its convention.
    /// * `f` - The function.
    /// * `code` - Decoded instructions per block.
    /// * `succs` - Successor block indices per block.
    /// * `entry` - Index of the entry block.
    pub(super) fn of(
        ctx: &Ctx<'_>,
        f: &Function,
        code: &[Vec<Instruction>],
        succs: &[Vec<usize>],
        entry: usize,
    ) -> BodyReads {
        BodyReads {
            low_only: low_reads::low_only(ctx, f, code, succs),
            stack: stack_reads(ctx, f, code, succs, entry),
        }
    }
}

/// Returns the type each stack word is read at, where every read agrees.
///
/// # Arguments
///
/// * `ctx` - The function's context, after its shape chose its convention.
/// * `f` - The function.
/// * `code` - Decoded instructions per block.
/// * `succs` - Successor block indices per block.
/// * `entry` - Index of the entry block.
///
/// # Returns
///
/// The types by the word's index past the first one passed on the stack, a
/// word that is not listed being unknown. None where a declaration states the
/// parameters.
fn stack_reads(
    ctx: &Ctx<'_>,
    f: &Function,
    code: &[Vec<Instruction>],
    succs: &[Vec<usize>],
    entry: usize,
) -> BTreeMap<i64, Ty> {
    if ctx.stated.is_some() || f.signature.is_some() {
        return BTreeMap::new();
    }
    word_reads(ctx, code, succs, entry).unwrap_or_default()
}

/// Reads the accesses of a body to its stack parameters.
///
/// # Arguments
///
/// * `ctx` - The function's context.
/// * `code` - Decoded instructions per block.
/// * `succs` - Successor block indices per block.
/// * `entry` - Index of the entry block.
///
/// # Returns
///
/// The types by word, or `None` where an access may be out of sight.
fn word_reads(
    ctx: &Ctx<'_>,
    code: &[Vec<Instruction>],
    succs: &[Vec<usize>],
    entry: usize,
) -> Option<BTreeMap<i64, Ty>> {
    let word = ctx.conv.word;
    let first = word + ctx.conv.shadow;
    let starts: BTreeSet<u64> = code
        .iter()
        .filter_map(|b| b.first())
        .map(Instruction::ip)
        .collect();
    let depths = block_depths(ctx, code, succs, entry);
    let mut factory = InstructionInfoFactory::new();
    let mut seen: BTreeMap<i64, Option<Ty>> = BTreeMap::new();
    for ((instrs, depth), next) in code.iter().zip(&depths).zip(succs) {
        let mut sp = *depth;
        for i in instrs {
            if leaks_frame(i) || leaves(i, &starts, next) {
                return None;
            }
            for used in factory.info(i).used_memory() {
                if used.base().full_register() != Register::RSP || i.mnemonic() == Mnemonic::Nop {
                    continue;
                }
                let size = i64::try_from(used.memory_size().size()).ok()?;
                if used.index() != Register::None || size == 0 {
                    return None;
                }
                let at = sp?
                    .checked_add(used.displacement().cast_signed())?
                    .checked_sub(first)?;
                let ty = read_type(used.memory_size(), size, word)
                    .filter(|_| used.access() == OpAccess::Read && at % word == 0);
                for n in at.div_euclid(word).max(0)..=at.checked_add(size - 1)?.div_euclid(word) {
                    let read = seen.entry(n).or_insert(ty);
                    if *read != ty {
                        *read = None;
                    }
                }
            }
            sp = sp
                .zip(sp_move(ctx, &mut factory, i))
                .and_then(|(at, by)| at.checked_add(by));
        }
    }
    let known = seen.into_iter().filter_map(|(n, ty)| Some((n, ty?)));
    Some(known.collect())
}

/// Returns the type a parameter word read once is, or `None` for a read that
/// takes more than the word.
///
/// # Arguments
///
/// * `memory` - What the instruction reads.
/// * `size` - Its size in bytes.
/// * `word` - The size of a stack word in bytes.
fn read_type(memory: crate::isa::x86::MemorySize, size: i64, word: i64) -> Option<Ty> {
    let ty = match memory {
        crate::isa::x86::MemorySize::Float32 => Ty::F32,
        crate::isa::x86::MemorySize::Float64 => Ty::F64,
        _ if word == 4 => Ty::U32,
        _ => Ty::U64,
    };
    (size <= word).then_some(ty)
}

/// Tells whether an instruction hands the address of the frame to another
/// register or to memory.
///
/// # Arguments
///
/// * `i` - The instruction.
fn leaks_frame(i: &Instruction) -> bool {
    let is_sp = |r: Register| r.full_register() == Register::RSP;
    let first = u32::from(i.mnemonic() != Mnemonic::Push);
    let copied = (first..i.op_count())
        .any(|op| i.op_kind(op) == OpKind::Register && is_sp(i.op_register(op)));
    let taken = i.mnemonic() == Mnemonic::Lea
        && !is_sp(i.op0_register())
        && (is_sp(i.memory_base()) || is_sp(i.memory_index()));
    copied || taken
}

/// Tells whether an instruction may jump out of the function, which hands the
/// stack words on.
///
/// # Arguments
///
/// * `i` - The instruction.
/// * `starts` - Where the function's blocks start.
/// * `next` - The blocks its own block goes on to.
fn leaves(i: &Instruction, starts: &BTreeSet<u64>, next: &[usize]) -> bool {
    match i.flow_control() {
        FlowControl::UnconditionalBranch | FlowControl::ConditionalBranch => {
            lift::near_target(i).is_none_or(|to| !starts.contains(&to))
        }
        FlowControl::IndirectBranch => next.is_empty(),
        FlowControl::Next
        | FlowControl::Return
        | FlowControl::Call
        | FlowControl::IndirectCall
        | FlowControl::Interrupt
        | FlowControl::XbeginXabortXend
        | FlowControl::Exception => false,
    }
}
