//! The calls a function's text makes, read back from the effects the lifter
//! recorded beside its lines ([`Effect`](super::lift::Effect)), each argument in the
//! position its callee reads it from.
//!
//! Nothing is lifted again: the memoized decompilation already holds every
//! call as a value, so asking for a function's call sites costs what its
//! decompilation cost, once.

use std::sync::Arc;

use super::abi;
use super::expr::{Expr, Key, Names, negative_magnitude};
use super::lift::{
    ArgAt, Call, Callee, Declared, EffectKind, ImportsStated, Shown, arg_value, declared_at,
    import_tables, param_positions,
};
use super::literal::spelled_guid;
use super::{Analysis, Overlay, decompiled_cached, name_of};
use crate::analysis::prototypes::Positions;
use crate::program::Program;
use crate::strings::{cstr_text_at, wstr_text_at};

/// Longest string argument read whole, in characters.
const TEXT_MAX: usize = 512;

/// Most arguments listed for a call.
const ARGS_MAX: usize = 32;

/// One argument a call passes, as the decompiler resolves it at the site.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct CallArg {
    /// The argument as the pseudo-C writes it, constants in hex; `?` where
    /// the lifter recorded no value for the position.
    pub(crate) text: String,
    /// Its value, when it is a constant.
    pub(crate) value: Option<u64>,
    /// The text of the string literal it points at, when it points at one.
    pub(crate) string: Option<String>,
}

impl CallArg {
    /// An argument the lifter knows no value of.
    fn unseen() -> CallArg {
        CallArg {
            text: "?".to_owned(),
            value: None,
            string: None,
        }
    }
}

/// One call a function's text makes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct CallSite {
    /// The call (or tail jump) instruction.
    pub(crate) at: u64,
    /// What it reaches: the callee's entry when the call is direct, or the
    /// constant address it reads its target from (an import slot, a
    /// function pointer in data).
    pub(crate) target: u64,
    /// The call is a tail call, `return f(...)`.
    pub(crate) tail: bool,
    /// The text passes fewer stack words than the callee is stated to read.
    pub(crate) short: bool,
    /// The arguments by position, the first one `a1`.
    pub(crate) args: Vec<CallArg>,
}

/// Builds a standalone [`Names`] resolver for `caller` outside the lifter.
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `analysis` - Discovery results.
/// * `overlay` - Names in force.
/// * `caller` - Entry address of the function being read.
pub(super) fn standalone_names<'a>(
    program: &'a Program,
    analysis: &'a Analysis,
    overlay: &'a Overlay,
    caller: u64,
) -> Names<'a> {
    let (bitness, first_stack) = match program.arch.isa() {
        Some(crate::isa::Isa::X86 { bits }) => {
            let conv = abi::conv_at(program, caller, bits);
            (bits, conv.word + conv.shadow)
        }
        Some(isa @ (crate::isa::Isa::A64 | crate::isa::Isa::A32 | crate::isa::Isa::Rv(_))) => {
            (isa.bits(), 0)
        }
        None => (if program.is_64 { 64 } else { 32 }, 0),
    };
    let conv = abi::conv_at(program, caller, bitness);
    Names {
        program,
        analysis,
        overlay,
        this_param: false,
        result_param: None,
        own_name: Arc::from(super::expr_render::bare(&name_of(
            analysis, overlay, caller,
        ))),
        vars: Arc::default(),
        first_stack,
        stack_params: 0,
        held: Positions::up_to(conv.args.len()),
        word: conv.word,
        slot_types: Arc::default(),
        global_types: Arc::default(),
        float_params: Arc::default(),
    }
}

/// Lists the calls a function's text makes, with their arguments.
///
/// The calls come from the effects the emission recorded
/// ([`EffectKind::Call`]), so they are exactly the calls the pseudo-C
/// shows, and each argument is the value the text passes, in its order. One
/// the lifter knows no value of (a register an earlier call left unknown,
/// which the text names by itself) reads `?`. Library
/// routines the text names for a
/// string instruction (`memset` for `rep stos`) are not calls to anything
/// and are left out.
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `analysis` - Discovery results, holding the memoized decompilations.
/// * `overlay` - Names in force.
/// * `caller` - The function's entry.
/// * `wanted` - Which targets to list; a call to any other, or to a target
///   computed at run time, is left out before its arguments are rendered.
///
/// # Returns
///
/// The calls in block order, or `None` when the function does not
/// decompile or the architecture has no calling convention.
pub(crate) fn call_sites(
    program: &Program,
    analysis: &Analysis,
    overlay: &Overlay,
    caller: u64,
    wanted: impl Fn(u64) -> bool,
) -> Option<Vec<CallSite>> {
    let bitness = match program.arch.isa()? {
        crate::isa::Isa::X86 { bits } => bits,
        isa @ (crate::isa::Isa::A64 | crate::isa::Isa::A32 | crate::isa::Isa::Rv(_)) => isa.bits(),
    };
    let f = analysis.function(caller)?;
    let memo = decompiled_cached(program, analysis, overlay, overlay.fingerprint(), caller);
    let d = memo.as_ref().as_ref()?;
    let names = standalone_names(program, analysis, overlay, caller);
    let imports = import_tables(program, analysis);
    let stated = ImportsStated::default();
    let mut out = Vec::new();
    for (i, b) in f.blocks.iter().enumerate() {
        for e in d.effects.block(i, b.start).unwrap_or_default() {
            let EffectKind::Call(c) = e.kind else {
                continue;
            };
            let target = match &c.callee {
                Callee::Direct(t) | Callee::Through(Expr::Const(t)) => Some(*t),
                Callee::Through(Expr::Var(Key::Global(slot, _))) => Some(*slot),
                Callee::Through(Expr::Deref(at, _)) => match **at {
                    Expr::Const(slot) => Some(slot),
                    _ => None,
                },
                Callee::Through(_) => None,
                Callee::Builtin(..) => continue,
            };
            let Some(target) = target.filter(|&t| wanted(t)) else {
                continue;
            };
            let mut args = listed(&c, &names);
            let decl = declared_at(program, analysis, overlay, &imports, &stated, target);
            spell_guids(program, analysis, overlay, (decl, bitness), &mut args);
            out.push(CallSite {
                at: e.at,
                target,
                tail: c.shown == Shown::Tail,
                short: c.short,
                args,
            });
        }
    }
    Some(out)
}

/// Renders a call's recorded arguments, in the order its text lists them: `?`
/// for one the text passes by name without knowing what it holds and for a
/// stack word the caller only made room in.
///
/// # Arguments
///
/// * `c` - The recorded call.
/// * `n` - Names for rendering the values.
fn listed(c: &Call, n: &Names<'_>) -> Vec<CallArg> {
    (c.args.iter().take(ARGS_MAX))
        .map(|(at, e)| match at {
            ArgAt::Room(_) | ArgAt::Unset => CallArg::unseen(),
            ArgAt::Reg(_)
            | ArgAt::Stack(..)
            | ArgAt::Operand
            | ArgAt::A64(_)
            | ArgAt::A32(_)
            | ArgAt::Rv(_) => argument(e, n),
        })
        .collect()
}

/// Spells the GUID beside each bare address a call passes for a GUID
/// parameter ([`crate::analysis::sdk::guid_pointer`]) of its declaration,
/// as the text does ([`spelled_guid`]).
///
/// # Arguments
///
/// * `program` - The loaded image, whose architecture lays the parameters
///   out ([`param_positions`]).
/// * `analysis` - Its analysis, for the IID homes.
/// * `overlay` - The overlay, whose user types a stated parameter may name.
/// * `(decl, bitness)` - What declares the import the call reaches, if
///   anything ([`declared_at`]), and the code's word in bits, which its
///   parameters pass at.
/// * `args` - The arguments by position.
fn spell_guids(
    program: &Program,
    analysis: &Analysis,
    overlay: &Overlay,
    (decl, bitness): (Option<Declared<'_>>, u32),
    args: &mut [CallArg],
) {
    let Some(decl) = decl else {
        return;
    };
    let word = u8::try_from(bitness).unwrap_or(64);
    let passes = decl.passes(overlay, word, program.format);
    let types = decl.param_types();
    for (at, i) in param_positions(&passes, program.arch, program.format) {
        if let Some(arg) = args.get_mut(at)
            && let Some(v) = arg_value(&arg.text)
            && types
                .get(i)
                .is_some_and(|t| crate::analysis::sdk::guid_pointer(t))
            && let Some(text) = spelled_guid(program, analysis, v)
        {
            arg.text = text;
        }
    }
}

/// Renders one recorded argument.
///
/// A constant that names nothing reads in hex (negative when it is a small
/// negative number of the word), so a filter written `a3=0x40` reads the
/// way the row does; anything else reads as the pseudo-C writes it.
///
/// # Arguments
///
/// * `e` - The value.
/// * `n` - Names for rendering it.
fn argument(e: &Expr, n: &Names<'_>) -> CallArg {
    match e {
        Expr::Const(v) => {
            let named = n.const_name(*v, true);
            let string = named.as_deref().and_then(|shown| {
                if shown.starts_with("L\"") {
                    wstr_text_at(n.program, *v, 1, TEXT_MAX).map(|(_, t)| t)
                } else if shown.starts_with('"') {
                    cstr_text_at(n.program, *v, 1, TEXT_MAX).map(|(_, t)| t)
                } else {
                    None
                }
            });
            let text = named.unwrap_or_else(|| match negative_magnitude(*v, n.word) {
                Some(m) => format!("-{m}"),
                None if *v < 10 => v.to_string(),
                None => format!("{v:#x}"),
            });
            CallArg {
                text,
                value: Some(*v),
                string,
            }
        }
        Expr::Str(s) => CallArg {
            text: s.clone(),
            value: None,
            string: Some(
                s.trim_start_matches('L')
                    .trim_start_matches('"')
                    .trim_end_matches('"')
                    .to_owned(),
            ),
        },
        other => CallArg {
            text: other.render(n),
            value: None,
            string: None,
        },
    }
}
