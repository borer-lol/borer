//! Arguments a 32-bit function pushes ahead of a call that does not take
//! them, for a later call that does.

use super::*;

/// Returns the argument registers a function pushes as its caller left them
/// for an import, whatever it calls in between.
///
/// `push ecx; call get_module; push eax; call [GetProcAddress]; ret` hands
/// its own `ecx` to the import, though the first call clobbers the register.
/// The walk for parameters ([`detect_params`]) ends at the first call, and so
/// does [`lift::leading_reads`].
///
/// The words pushed are followed from the entry of a 32-bit function for as
/// long as each is known: up to a block that goes on two ways, a call that does
/// not state for certain what it takes and pops, or an instruction that writes
/// the stack, takes its address or moves the pointer by an unknown amount. Only an
/// import's prototype proves the callee takes the word: a function of the image
/// may pop a word it never reads, which a caller fills with any register.
///
/// # Arguments
///
/// * `ctx` - The program, its analysis and the decoder.
/// * `info` - Reused instruction-info factory.
/// * `entry` - The function's entry address.
///
/// # Returns
///
/// The registers in register order, none on a 64-bit target.
pub(super) fn pushed_ahead(
    ctx: &Ctx<'_>,
    info: &mut InstructionInfoFactory,
    entry: u64,
) -> BTreeSet<Register> {
    /// Most instructions followed.
    const INSTRS_MAX: usize = 64;
    let mut taken = BTreeSet::new();
    let (mut words, mut written) = (Words::default(), BTreeSet::new());
    let f = ctx.analysis.function(entry).filter(|_| ctx.bitness == 32);
    let block = |at: u64| {
        let blocks = &f?.blocks;
        blocks.get(blocks.binary_search_by_key(&at, |b| b.start).ok()?)
    };
    let (mut va, mut within) = (entry, block(entry));
    for _ in 0..INSTRS_MAX {
        if let Some(b) = within
            && va >= b.end
            && let [next] = *b.successors.as_slice()
        {
            (va, within) = (next, block(next));
        }
        let Some(i) = within.filter(|b| va < b.end).and_then(|_| ctx.decode(va)) else {
            break;
        };
        va = i.next_ip();
        if matches!(
            i.flow_control(),
            FlowControl::Call | FlowControl::IndirectCall
        ) {
            let import = lift::import_prototype(ctx, lift::static_target(&i));
            let Some(takes) = call_stack_arity(ctx, &i).filter(|_| import.is_none_or(|p| p.sized))
            else {
                break;
            };
            let passed = words.pass(takes);
            if import.is_some() {
                taken.extend(passed);
            }
            written.extend(abi::FASTCALL_X86.args);
        } else if !leaves_words(info, &i, words.0.is_empty()) {
            break;
        }
        let moved = sp_move(ctx, info, &i).and_then(|by| words.moved(by));
        if moved.is_none() {
            break;
        }
        if i.mnemonic() == Mnemonic::Push
            && i.op0_kind() == OpKind::Register
            && abi::FASTCALL_X86.args.contains(&i.op0_register())
            && !written.contains(&i.op0_register())
            && let Some(top) = words.0.last_mut()
        {
            *top = Some(i.op0_register());
        }
        let used = info.info(&i).used_registers().iter();
        written.extend(
            used.filter(|u| lift::access_writes(u.access()))
                .map(|u| u.register().full_register32()),
        );
    }
    taken
}

/// Counts the stack arguments a call's callee reads, when known.
///
/// An import's prototype says; a function in the image says through the
/// slots its body reads; a callee the call reaches through a register or
/// an unknown thunk says nothing.
///
/// # Arguments
///
/// * `ctx` - The program and its analysis.
/// * `instr` - The call.
pub(super) fn call_stack_arity(ctx: &Ctx<'_>, instr: &Instruction) -> Option<usize> {
    let target = lift::static_target(instr)?;
    if let Some(p) = lift::import_prototype(ctx, Some(target)) {
        return Some(usize::from(p.stack_params()));
    }
    let f = ctx.analysis.function(target)?;
    (f.instr_count > 1).then(|| usize::try_from(f.stack_args).unwrap_or(0))
}

/// The words on the stack since the entry, the last pushed last, each with the
/// argument register whose entry value it holds.
#[derive(Default)]
struct Words(Vec<Option<Register>>);

impl Words {
    /// Takes the entry values out of the words a call passes, which are the
    /// callee's from then on, and returns them.
    ///
    /// # Arguments
    ///
    /// * `count` - How many words the callee takes, from the last pushed.
    fn pass(&mut self, count: usize) -> Vec<Register> {
        let last = self.0.iter_mut().rev().take(count);
        last.filter_map(Option::take).collect()
    }

    /// Follows a move of the stack pointer.
    ///
    /// # Arguments
    ///
    /// * `by` - The bytes added to it.
    ///
    /// # Returns
    ///
    /// `None` when it lands above the entry, between two words or past the
    /// most words followed.
    fn moved(&mut self, by: i64) -> Option<()> {
        /// Most words followed, a page of them.
        const WORDS_MAX: usize = 1024;
        const WORD: i64 = 4;
        let held = i64::try_from(self.0.len()).ok()?;
        let left = held.checked_sub(by / WORD).filter(|_| by % WORD == 0)?;
        let left = usize::try_from(left).ok().filter(|n| *n <= WORDS_MAX)?;
        self.0.resize(left, None);
        Some(())
    }
}

/// Tells whether an instruction leaves the words on the stack as they are and
/// their address known to no other register than `ebp`.
///
/// It may read them, push, pop, or move the stack pointer by a constant. A
/// frame set up by `push ebp; mov ebp, esp` counts, and any other use of either
/// register as a value does not, so `ebp` is only pushed with nothing below it.
///
/// # Arguments
///
/// * `info` - Reused instruction-info factory.
/// * `i` - The instruction.
/// * `empty` - Whether nothing was pushed since the entry.
fn leaves_words(info: &mut InstructionInfoFactory, i: &Instruction, empty: bool) -> bool {
    let stack = |r: Register| matches!(r.full_register32(), Register::ESP | Register::EBP);
    let register = |k| i.op_kind(k) == OpKind::Register;
    let known = match i.mnemonic() {
        Mnemonic::Push => empty && i.op0_register() == Register::EBP,
        Mnemonic::Mov => {
            i.op0_register() == Register::EBP && register(1) && i.op1_register() == Register::ESP
        }
        Mnemonic::Add | Mnemonic::Sub => i.op0_register() == Register::ESP && !register(1),
        _ => false,
    };
    let used = info.info(i);
    known
        || (0..i.op_count()).all(|k| match i.op_kind(k) {
            OpKind::Register => !stack(i.op_register(k)),
            OpKind::Memory => {
                !(stack(i.memory_base()) || stack(i.memory_index()))
                    || matches!(used.op_access(k), OpAccess::Read | OpAccess::CondRead)
            }
            _ => true,
        })
}
