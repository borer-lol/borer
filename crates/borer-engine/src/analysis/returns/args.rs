//! Incoming argument reads and block order used by call-site classification.

use super::uses::blocks_ordered;
use super::*;

/// What one function's body says without asking about another function,
/// each fact as [`EntryFacts`] lists it.
struct EntryFact {
    /// It reads `rdx` as an argument.
    rdx_arg: bool,
    /// Its blocks are in order.
    ordered: bool,
    /// It hands rax back untouched.
    rax_kept: bool,
    /// It hands rdx back untouched.
    rdx_kept: bool,
    /// It hands xmm0 back untouched.
    xmm0_kept: bool,
}

/// What every function's body says without asking about another function,
/// one flag per function in each list, in order.
pub(super) struct EntryFacts {
    /// Whether it reads `rdx` as an argument ([`reads_rdx_arg`]).
    pub(super) rdx_args: Vec<bool>,
    /// Whether its blocks are in order ([`blocks_ordered`]).
    pub(super) ordered: Vec<bool>,
    /// Whether it hands rax back untouched ([`preserves`]).
    pub(super) rax_kept: Vec<bool>,
    /// Whether it hands rdx back untouched, so a caller reading it after
    /// the call reads its own value, not a second result.
    pub(super) rdx_kept: Vec<bool>,
    /// Whether it hands xmm0 back untouched.
    pub(super) xmm0_kept: Vec<bool>,
}

/// Collects the facts the call sites and the exits of other functions are
/// read with.
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `bitness` - Decoder bitness.
/// * `functions` - Bodies to inspect.
pub(super) fn entry_facts(program: &Program, bitness: u32, functions: &[Function]) -> EntryFacts {
    let facts: Vec<EntryFact> = striped_with(
        functions,
        CLASSIFY_MIN,
        || RefCell::new(InstructionInfoFactory::new()),
        |factory, f| {
            let factory = &mut *factory.borrow_mut();
            let ordered = blocks_ordered(&f.blocks);
            let body = Body::new(program, bitness, f);
            EntryFact {
                rdx_arg: bitness == 64 && reads_rdx_arg(program, factory, bitness, f, ordered),
                ordered,
                rax_kept: preserves(&body, factory, ResultReg::Rax),
                rdx_kept: preserves(&body, factory, ResultReg::Rdx),
                xmm0_kept: preserves(&body, factory, ResultReg::Xmm0),
            }
        },
    );
    let each = |fact: fn(&EntryFact) -> bool| facts.iter().map(fact).collect();
    EntryFacts {
        rdx_args: each(|f| f.rdx_arg),
        ordered: each(|f| f.ordered),
        rax_kept: each(|f| f.rax_kept),
        rdx_kept: each(|f| f.rdx_kept),
        xmm0_kept: each(|f| f.xmm0_kept),
    }
}

/// Tells whether a function reads the argument the x64 convention passes in
/// `rdx`: something reads the register before anything writes it in full.
///
/// A callee that never reads its second argument was not handed the value
/// the lane carried to its boundary, so a call to it is no read of the
/// caller's `rdx`; one that does read it was, whether the read names a
/// value the caller set or one an earlier callee left there. A variadic
/// function's store of `rdx` with its other variable arguments
/// ([`rdx_variable`]) is no such read: a caller passes the register only
/// when it sets it.
///
/// # Arguments
///
/// * `program` - The image the body is decoded from.
/// * `factory` - Reused instruction-info factory.
/// * `bitness` - Decoder bitness.
/// * `f` - The function whose body is walked.
/// * `ordered` - Whether block starts can be found by binary search.
fn reads_rdx_arg(
    program: &Program,
    factory: &mut InstructionInfoFactory,
    bitness: u32,
    f: &Function,
    ordered: bool,
) -> bool {
    /// Most instructions walked in one body, so one huge function cannot
    /// make the pass slow.
    const BODY_MAX: usize = 256;
    let mut walked = 0;
    let mut queue = smallvec::SmallVec::<[u64; 8]>::new();
    queue.push(f.entry);
    let mut next = 0;
    'paths: while let Some(&start) = queue.get(next) {
        next += 1;
        let Some(b) = block_starting(&f.blocks, start, ordered) else {
            continue;
        };
        let mut va = b.start;
        while va < b.end {
            if walked == BODY_MAX {
                return false;
            }
            let Some(instr) = decode_at(program, bitness, va) else {
                continue 'paths;
            };
            walked += 1;
            va = instr.next_ip();
            let mut read = false;
            let mut wrote = false;
            for ur in factory.info(&instr).used_registers() {
                if ur.register().full_register() != Register::RDX {
                    continue;
                }
                match ur.access() {
                    OpAccess::Read
                    | OpAccess::CondRead
                    | OpAccess::ReadWrite
                    | OpAccess::ReadCondWrite => read = true,
                    OpAccess::Write | OpAccess::CondWrite => {
                        wrote |= full_names(Register::RDX).contains(&ur.register());
                    }
                    OpAccess::None | OpAccess::NoMemAccess => {}
                }
            }
            if read {
                return !rdx_variable(program, bitness, f);
            }
            if wrote || is_call(&instr) {
                continue 'paths;
            }
        }
        for &succ in b.successors.iter().take(BODY_MAX) {
            if queue.len() == BODY_MAX {
                break;
            }
            if !queue.contains(&succ) {
                queue.push(succ);
            }
        }
    }
    false
}

/// The same register read is only an x64 argument in the 64-bit pass.
///
/// # Panics
///
/// When the pass reads a 32-bit argument as a 64-bit return lane.
#[test]
fn the_rdx_call_site_check_is_specific_to_x64() {
    // ASM: mov eax,edx; ret
    let p = Program::raw_x64(&[0x89, 0xd0, 0xc3]);
    let a = Analysis::compute(&p);
    let f = std::slice::from_ref(a.function(0x1000).expect("entry"));
    assert_eq!(entry_facts(&p, 32, f).rdx_args, [false]);
    assert_eq!(entry_facts(&p, 64, f).rdx_args, [true]);
}

/// Checks that overwriting `rdx` on one path leaves it live on the other.
///
/// # Panics
///
/// If the sibling read is lost in either block order.
#[test]
fn an_argument_read_survives_a_sibling_write() {
    let p = Program::raw_x64(&[
        0x85, 0xc9, // ASM: test ecx,ecx
        0x74, 0x06, // ASM: je 0x100a
        0xba, 1, 0, 0, 0, 0xc3, // ASM: mov edx,1; ret
        0x89, 0xd0, 0xc3, // ASM: mov eax,edx; ret
    ]);
    let mut a = Analysis::compute(&p);
    let f = a
        .functions
        .iter_mut()
        .find(|f| f.entry == 0x1000)
        .expect("entry");
    let mut factory = InstructionInfoFactory::new();
    for _ in 0..2 {
        assert!(reads_rdx_arg(
            &p,
            &mut factory,
            64,
            f,
            blocks_ordered(&f.blocks)
        ));
        f.blocks.reverse();
    }
}

/// Tells whether `rdx` is one of a variadic function's variable arguments.
///
/// Its prologue keeps the argument registers from a fixed count on for
/// `va_arg` ([`vararg_fixed`](crate::analysis::decompile::lift::vararg_fixed)), and
/// that count does not reach the slot `rdx` passes.
///
/// # Arguments
///
/// * `program` - The image the body is decoded from.
/// * `bitness` - Decoder bitness.
/// * `f` - The function.
fn rdx_variable(program: &Program, bitness: u32, f: &Function) -> bool {
    use crate::analysis::decompile::{abi, lift};
    /// Most instructions of a prologue read before its first call.
    const PROLOGUE_MAX: usize = 64;
    let mut prologue = Vec::new();
    'blocks: for b in &f.blocks {
        let mut va = b.start;
        while va < b.end && prologue.len() < PROLOGUE_MAX {
            let Some(i) = decode_at(program, bitness, va).filter(|i| !is_call(i)) else {
                break 'blocks;
            };
            va = i.next_ip();
            prologue.push(i);
        }
    }
    let conv = abi::conv_at(program, f.entry, bitness);
    lift::vararg_fixed(bitness, conv, &prologue)
        .zip(conv.slot(Register::RDX))
        .is_some_and(|(fixed, rdx)| fixed <= rdx)
}
