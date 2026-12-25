//! What the code after each call of a function does with its result
//! registers, read off its call sites.

use super::uses::{Decoded, FloatUse, Sites, float_use};
use super::{InstructionInfoFactory, RefCell, RefKind, Register, Site, classify};
use crate::analysis::{call_returns, striped_groups};

/// What the calls of one function, and the jumps into it, say about its
/// result.
#[derive(Debug, Default, PartialEq, Eq)]
pub(super) struct Called {
    /// What each site does with rax, a tail jump into the function
    /// included, in the order of the references.
    pub(super) rax: Vec<Site>,
    /// Some caller reads `rdx` after the call before writing it: it wants
    /// the callee's own value, a second result.
    pub(super) rdx: bool,
    /// What each site does with xmm0, in the order of the references; empty
    /// on a 32-bit target.
    pub(super) xmm0: Vec<FloatUse>,
}

impl Called {
    /// Adds what the function's next references say.
    ///
    /// # Arguments
    ///
    /// * `next` - What they say.
    fn join(&mut self, next: Self) {
        self.rax.extend(next.rax);
        self.rdx |= next.rdx;
        self.xmm0.extend(next.xmm0);
    }
}

/// Reads every function's call sites and the jumps into it.
///
/// Each call site is scanned for rax, for rdx and, on a 64-bit target,
/// for xmm0 ([`classify`], [`float_use`]), the three scans sharing what
/// they decode. The sites of one function are spread over the cores
/// ([`striped_groups`]): a stack-cookie check takes up to a fifth of a
/// program's calls, and one worker reading them all held up the pass.
///
/// # Arguments
///
/// * `callers` - The image and the callers' blocks.
/// * `rdx_args` - Per function, in order, whether it reads `rdx` as an
///   argument ([`super::args::entry_facts`]).
/// * `preserving` - Per function, in order, whether it hands xmm0 back
///   untouched.
///
/// # Returns
///
/// What the sites say, one per function, in order.
pub(super) fn read(callers: &Sites<'_>, rdx_args: &[bool], preserving: &[bool]) -> Vec<Called> {
    let functions = &callers.analysis.functions;
    striped_groups(
        &call_returns::references(callers.analysis),
        || RefCell::new((InstructionInfoFactory::new(), Decoded::default())),
        |state, at, run| {
            let (factory, code) = &mut *state.borrow_mut();
            let own = functions.get(at).map(|f| f.entry);
            let mut out = Called::default();
            for site in run {
                match (site.kind, site.from_entry) {
                    (RefKind::Call, _) => {
                        code.clear();
                        read_call(
                            callers, factory, code, site.va, rdx_args, preserving, &mut out,
                        );
                    }
                    (RefKind::Jmp, from) if from.is_some() && from == own => {}
                    (RefKind::Jmp, Some(from)) => {
                        out.rax.push(Site::Tail(from));
                        if callers.bitness == 64 {
                            out.xmm0.push(FloatUse::Tail(from));
                        }
                    }
                    (RefKind::Jmp, None) => out.rax.push(Site::Unknown),
                    (RefKind::Data | RefKind::Index | RefKind::Table | RefKind::Ptr, _) => {}
                }
            }
            out
        },
        Called::join,
    )
}

/// Reads one call site ([`read`]).
///
/// # Arguments
///
/// * `callers` - The image and the callers' blocks.
/// * `factory` - Reused instruction-info factory.
/// * `code` - Where the site's scans keep what they decode, empty.
/// * `va` - Address of the call instruction.
/// * `rdx_args` - Per function, whether it reads `rdx` as an argument.
/// * `preserving` - Per function, whether it hands xmm0 back untouched.
/// * `out` - What the callee's sites say, this one added.
fn read_call(
    callers: &Sites<'_>,
    factory: &mut InstructionInfoFactory,
    code: &mut Decoded,
    va: u64,
    rdx_args: &[bool],
    preserving: &[bool],
    out: &mut Called,
) {
    let wide = callers.bitness == 64;
    let Some(call) = callers.call(code, va) else {
        out.rax.push(Site::Unknown);
        if wide {
            out.xmm0.push(FloatUse::Dropped);
        }
        return;
    };
    let mut after = |reg| classify(callers, factory, code, &call, reg, rdx_args);
    out.rax.push(after(Register::RAX));
    out.rdx = out.rdx || matches!(after(Register::RDX), Site::Used(_));
    if wide {
        out.xmm0
            .push(float_use(callers, factory, code, &call, preserving));
    }
}

/// A function called from a hundred and fifty others, its sites read in several
/// runs, keeps every site's answer in the order of its references, and the
/// one read of `rdx`, at the last site, is seen.
///
/// # Panics
///
/// When a site's answer is lost, moved or wrong.
#[test]
fn a_busy_function_keeps_every_site_in_order() {
    use crate::analysis::Analysis;
    use crate::analysis::tests::{Busy, CALLERS};
    use crate::program::Arch;
    let Busy {
        program,
        entry,
        callers: from,
    } = Busy::new(
        Arch::X86_64,
        |by| {
            let mut call = [0xe8; 5]; // ASM: call the function `by` bytes on
            call[1..].copy_from_slice(&crate::num::lo32(by.wrapping_sub(5)).to_le_bytes());
            call
        },
        &[0xc3],             // ASM: ret
        &[0xb8, 1, 0, 0, 0], // ASM: mov eax, 1
        |k| match k {
            _ if k == CALLERS - 1 => &[0x89, 0xd0], // ASM: mov eax, edx
            _ if k % 3 == 0 => &[0x89, 0x01, 0x31, 0xc0], // ASM: mov [rcx], eax; xor eax, eax
            _ if k % 3 == 1 => &[0x31, 0xc0],       // ASM: xor eax, eax
            _ => &[],
        },
    );
    let analysis = Analysis::compute(&program);
    let (rdx_args, ordered) = super::args::entry_facts(&program, 64, &analysis.functions);
    let callers = Sites {
        ordered: &ordered,
        ..Sites::unordered(&program, &analysis, 64)
    };
    let called = read(&callers, &rdx_args, &vec![false; ordered.len()]);
    let want = Called {
        rax: (0..CALLERS)
            .map(|k| match k {
                _ if k == CALLERS - 1 => Site::Dead,
                _ if k % 3 == 0 => Site::Used(32),
                _ if k % 3 == 1 => Site::Dead,
                _ => Site::Tail(from[k]),
            })
            .collect(),
        rdx: true,
        xmm0: from.iter().map(|&caller| FloatUse::Tail(caller)).collect(),
    };
    let at = analysis.entry_index[&entry];
    assert_eq!(called[at], want);
    assert!(!called.iter().enumerate().any(|(i, c)| i != at && c.rdx));
}
