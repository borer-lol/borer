//! The signature a decompiled function's text opens with: its name, its
//! result type and its parameters, as the `// signature:` line prints them.

use super::*;
use crate::analysis::Signature;
use crate::analysis::protos::CType;
use crate::analysis::typelib::{self, Decl};
use crate::program::{BinaryFormat, SymbolKind};

/// The function's signature as the header prints it.
pub(super) struct Head {
    /// The function's name.
    pub(super) name: String,
    /// The result type, as a declaration spells it.
    pub(super) ret_ty: String,
    /// The parameters in the order printed, each as `type name`, `...` last
    /// for a variadic function.
    pub(super) params: Vec<String>,
    /// The places the code shows a whole word ([`wide_params`]).
    pub(super) wide: BTreeSet<usize>,
}

/// The parameters as the header types them, decided once before the body
/// renders, so the header and the text's reads of float parameters
/// ([`Names::float_params`]) cannot disagree.
pub(super) struct Params {
    /// Each parameter's declaration in position order, the hidden result
    /// pointer's left empty for [`head`] to fill ([`param_list`]).
    list: Vec<String>,
    /// The types the code shows, by position ([`Lifter::param_types`]).
    typed: BTreeMap<usize, String>,
    /// The type of each parameter declared `float` or `double`, by
    /// position; empty where [`Pass::FloatParamBits`] is skipped.
    pub(super) floats: std::sync::Arc<BTreeMap<u8, Ty>>,
}

/// Returns the signature the header prints for a function.
///
/// The result type is the one the body returns at the width it returns
/// it, unless a stated, library or debug prototype says otherwise; the
/// parameters are the ones [`params()`] typed.
///
/// # Arguments
///
/// * `ctx` - The function's state: its program, analysis, names in force,
///   convention and debug facts.
/// * `f` - The function.
/// * `params` - Its parameters ([`params()`]).
/// * `value_return` - The body returns a value.
///
/// # Returns
///
/// The name, the result type, the parameters and the wide places.
pub(super) fn head(ctx: &Ctx<'_>, f: &Function, params: &Params, value_return: bool) -> Head {
    let name = name_of(ctx.analysis, ctx.overlay, f.entry);
    let ret_ty = result_type(ctx, f, value_return);
    let mut list = params.list.clone();
    let result_at = ctx.result_param.map(usize::from);
    if let Some(slot) = result_at.and_then(|r| list.get_mut(r)) {
        *slot = format!("{ret_ty} *result");
    }
    let wide = wide_params(&params.typed, &list, ctx.bitness);
    if let Some(r) = result_at.filter(|r| *r < list.len()) {
        let at = abi::indirect_result_position(lists_this(ctx.overlay, f.entry, ctx.this_param));
        let result = list.remove(r);
        list.insert(at.min(list.len()), result);
    }
    if ctx.variadic {
        list.push("...".to_owned());
    }
    Head {
        name,
        ret_ty,
        params: list,
        wide,
    }
}

/// Types a function's parameters once, after its first lift and before
/// its body renders.
///
/// The lift has run once, so the precision each vector register is read
/// at is known ([`Lifter::param_types`]), and so is the library
/// prototype the function follows ([`Ctx::library`]).
///
/// # Arguments
///
/// * `ctx` - The function's state, lifted once.
/// * `f` - The function.
/// * `shape` - What it takes ([`Shape`]).
/// * `code` - Its instructions, by block.
/// * `succs` - Successor block indices per block.
pub(super) fn params<L: Lifter>(
    ctx: &Ctx<'_>,
    f: &Function,
    shape: &Shape,
    code: &[Vec<L::Insn>],
    succs: &[Vec<usize>],
) -> Params {
    let typed = L::param_types(ctx, code, succs, ctx.entry_block);
    let (list, floats, _) = param_list(ctx, f, shape, &typed);
    let floats = if ctx.overlay.passes.runs(Pass::FloatParamBits) {
        floats
    } else {
        BTreeMap::new()
    };
    Params {
        list,
        typed,
        floats: std::sync::Arc::new(floats),
    }
}

/// Returns the width in bits of the float an x86 callee takes in a vector
/// register, where its own declaration or its code shows one
/// ([`vector_widths`]), remembered per callee.
///
/// # Arguments
///
/// * `ctx` - The calling function's context.
/// * `target` - The callee's entry.
/// * `r` - The vector register.
///
/// # Returns
///
/// The width, or `None` where nothing shows one: the header's `float` is a
/// guess there, which says nothing of what a call hands over.
pub(super) fn callee_width(ctx: &Ctx<'_>, target: u64, r: Register) -> Option<u8> {
    if let Some(known) = ctx.memo.vector_widths.borrow().get(&target) {
        return known.get(&r).copied();
    }
    let widths = vector_widths(ctx, target).unwrap_or_default();
    let width = widths.get(&r).copied();
    ctx.memo.vector_widths.borrow_mut().insert(target, widths);
    width
}

/// Reads the width of the float in each vector register an x86 callee takes:
/// the type stated for the parameter, a typedef followed, else the precision
/// its code reads it at ([`param_types`]).
///
/// # Arguments
///
/// * `ctx` - The calling function's context.
/// * `target` - The callee's entry.
///
/// # Returns
///
/// The widths shown, or `None` for no function to read.
fn vector_widths(ctx: &Ctx<'_>, target: u64) -> Option<BTreeMap<Register, u8>> {
    let shape = callee_shape(ctx, target)?;
    let f = ctx.analysis.function(target)?;
    let (mut own, code, succs) =
        decoded_alone(ctx.program, ctx.analysis, ctx.overlay, f, ctx.bitness);
    own.take_shape(&shape);
    own.library = library(&own, f, &shape);
    let mut held = vector_params(&own);
    if held.is_empty() {
        let vectors = own.params.iter().filter(|r| r.is_vector_register());
        held.extend(vectors.filter_map(|&r| Some((r, own.conv.param_pos(r, &own.params)?))));
    }
    let typed = param_types(&own, &code, &succs, own.entry_block);
    let (declared, by_user) = (declared(&own, f, &shape), user_typed(&own, f));
    let (lead, word) = (lead(&own), u8::try_from(ctx.bitness).ok()?);
    let stated = |at: usize| {
        let variable = own.vars.params.get(at).and_then(|p| p.type_name.as_ref());
        let listed = at.checked_sub(lead).and_then(|j| declared.get(&j));
        let spelled = if by_user.contains(&at) {
            variable.or(listed)
        } else {
            listed.or(variable)
        };
        let ty = CType::parse(spelled?).ok()?;
        match ty.pass(&ctx.overlay.types, word, ctx.program.format)? {
            typelib::Pass::Float(bits) => Some(bits),
            typelib::Pass::Void | typelib::Pass::Int { .. } | typelib::Pass::Pointer => None,
        }
    };
    let shown = |at: usize| match typed.get(&at)?.as_str() {
        "float" => Some(32),
        "double" => Some(64),
        _ => None,
    };
    let widths = held.into_iter();
    Some(
        widths
            .filter_map(|(r, at)| Some((r, stated(at).or_else(|| shown(at))?)))
            .collect(),
    )
}

/// Returns the positions of the parameters a user stated the type of.
///
/// # Arguments
///
/// * `ctx` - The function's state.
/// * `f` - The function.
fn user_typed(ctx: &Ctx<'_>, f: &Function) -> BTreeSet<usize> {
    ctx.overlay
        .vars
        .get(&f.entry)
        .into_iter()
        .flatten()
        .filter_map(|(k, v)| match (k, &v.ty) {
            (VarKey::Param(i), Some(_)) => Some(usize::from(*i)),
            (VarKey::Param(_), None) | (VarKey::Slot(_), _) => None,
        })
        .collect()
}

/// Returns each parameter's declaration in position order, as [`head`]
/// types it, the type of each one declared `float` or `double`, and a bit per
/// position declared `float` only because nothing tells its width.
///
/// # Arguments
///
/// * `ctx` - The function's state.
/// * `f` - The function.
/// * `shape` - What it takes ([`Shape`]).
/// * `typed` - The types the code shows, by position ([`param_types`]).
fn param_list(
    ctx: &Ctx<'_>,
    f: &Function,
    shape: &Shape,
    typed: &BTreeMap<usize, String>,
) -> (Vec<String>, BTreeMap<u8, Ty>, u16) {
    let names = ctx.names();
    let name = name_of(ctx.analysis, ctx.overlay, f.entry);
    let declared = declared(ctx, f, shape);
    let var_typed = user_typed(ctx, f);
    let class = classes::class_of(crate::analysis::bare_name(&name)).unwrap_or("");
    let result_at = ctx.result_param.map(usize::from);
    let lead = lead(ctx);
    let floats = shape.header_floats();
    let mut guessed = 0u16;
    let (params, floated): (Vec<String>, Vec<Option<(u8, Ty)>>) = (0..shape.count)
        .map(|i| {
            let key = names.param(i);
            if ctx.this_param && i == 0 {
                let this_class = if class.is_empty() {
                    f.param_hints.get(&0).map_or("void", String::as_str)
                } else {
                    class
                };
                return (format!("{this_class} *this"), None);
            }
            if result_at == Some(i) {
                return (String::new(), None);
            }
            let hint = u8::try_from(i).ok().and_then(|p| f.param_hints.get(&p));
            let float_only = float_at(floats, i);
            let plain = if float_only {
                "float"
            } else {
                word_type(ctx.bitness)
            };
            let hint = hint.filter(|_| !float_only);
            let recorded = ctx
                .vars
                .params
                .get(i)
                .and_then(|p| p.type_name.clone())
                .or_else(|| typed.get(&i).cloned());
            let stated_ty = recorded.clone().filter(|_| var_typed.contains(&i));
            let ty = match (
                stated_ty
                    .as_ref()
                    .or_else(|| i.checked_sub(lead).and_then(|j| declared.get(&j))),
                hint,
                recorded,
            ) {
                (Some(ty), _, _) => ty.clone(),
                (None, Some(c), _) => format!("{c} *"),
                (None, None, Some(ty)) => ty,
                (None, None, None) => {
                    if float_only {
                        guessed |= 1 << i;
                    }
                    plain.to_owned()
                }
            };
            let float = float_named(ctx, &ty);
            let sep = if ty.ends_with(['*', '&']) { "" } else { " " };
            (format!("{ty}{sep}{key}"), u8::try_from(i).ok().zip(float))
        })
        .unzip();
    (params, floated.into_iter().flatten().collect(), guessed)
}

/// The types a function's header prints for what it is passed.
#[derive(Debug, Clone, Default)]
pub(super) struct PassedTypes {
    /// The type at each position where one is known.
    pub(super) by_position: BTreeMap<usize, Ty>,
    /// A bit per position printed `float` though nothing tells its width.
    guessed: u16,
}

impl PassedTypes {
    /// Returns the width in bits of the float at a position, or `None` where
    /// there is none and where the header only guesses the width.
    ///
    /// # Arguments
    ///
    /// * `at` - The position.
    pub(super) fn float_bits(&self, at: usize) -> Option<u8> {
        let ty = self.by_position.get(&at).filter(|ty| ty.is_float())?;
        (!float_at(self.guessed, at)).then(|| ty.bits())
    }
}

/// Returns the type an x86 function's header prints for each float it is passed
/// in a register and each word on the stack: C converts a call's argument to it.
///
/// Only the Microsoft x64 convention places a declared parameter by its
/// position alone, so any other one's types are known only where nothing
/// declares the function.
///
/// # Arguments
///
/// * `ctx` - The function's state, which takes its shape and its library
///   prototype.
/// * `f` - The function.
/// * `shape` - What it takes ([`Shape`]).
/// * `code` - Its instructions, by block.
/// * `succs` - Successor block indices per block.
///
/// # Returns
///
/// The float each position is declared, or the integer of a stack word's width. An
/// integer register is left out, and so are the two words of a `double` on a
/// 32-bit stack. Where System V gives a stack word and a vector register one
/// position, the type is the register's.
pub(super) fn passed_types(
    ctx: &mut Ctx<'_>,
    f: &Function,
    shape: &Shape,
    code: &[Vec<Instruction>],
    succs: &[Vec<usize>],
) -> PassedTypes {
    if shape.stack == 0 && shape.header_floats() == 0 {
        return PassedTypes::default();
    }
    ctx.take_shape(shape);
    ctx.library = library(ctx, f, shape);
    let placed = ctx.conv.lone_params
        || ctx.stated.is_none()
            && f.signature.is_none()
            && ctx.library.is_none()
            && ctx.program.debug_function(f.entry).is_none();
    if !placed {
        return PassedTypes::default();
    }
    let (floats, guessed) = declared_floats(ctx, f, shape, code, succs);
    let word = if ctx.conv.word == 4 { Ty::U32 } else { Ty::U64 };
    let float = |p: usize| floats.get(&u8::try_from(p).ok()?).copied();
    let wide = |p: usize| float(p).is_some_and(|ty| ty.bits() > word.bits());
    let registers = ctx.conv.args.len();
    let words = usize::try_from(shape.stack).unwrap_or(usize::MAX);
    let by_position = (0..shape.count.min(registers.saturating_add(words)))
        .filter(|&p| !wide(p) && !p.checked_sub(1).is_some_and(wide))
        .filter_map(|p| {
            let ty = float(p).or_else(|| (p >= registers).then_some(word))?;
            Some((p, ty))
        })
        .collect();
    PassedTypes {
        by_position,
        guessed,
    }
}

/// Returns the type of each parameter [`param_list`] declares `float` or `double`,
/// and the positions whose width it guesses.
///
/// The body is walked for its parameters' types only where it handles a float,
/// and the list is made only where a type may come out one: most functions with
/// a stack parameter hold no float and have nothing that states one. An agent's
/// own meaning for a word the code's integers are declared with may make any of
/// them a float.
///
/// A build with debug assertions checks the answer against the whole walk, which
/// notes no read: a read only the walk makes is one a release build misses too.
///
/// # Arguments
///
/// * `ctx` - The function's state, its shape and library prototype applied.
/// * `f` - The function.
/// * `shape` - What it takes ([`Shape`]).
/// * `code` - Its instructions, by block.
/// * `succs` - Successor block indices per block.
fn declared_floats(
    ctx: &Ctx<'_>,
    f: &Function,
    shape: &Shape,
    code: &[Vec<Instruction>],
    succs: &[Vec<usize>],
) -> (BTreeMap<u8, Ty>, u16) {
    let listed = |typed: &BTreeMap<usize, String>| {
        let (_, floats, guessed) = param_list(ctx, f, shape, typed);
        (floats, guessed)
    };
    let walked = || param_types(ctx, code, succs, ctx.entry_block);
    let shown = shape.header_floats() != 0
        || may_type_a_float(ctx, code)
        || [32, 64]
            .into_iter()
            .any(|bits| ctx.overlay.types.contains_key(word_type(bits)));
    let stated = ctx.library.is_some()
        || f.signature.is_some()
        || ctx.vars.params.iter().any(|p| p.type_name.is_some());
    let floats = match (shown, stated) {
        (true, _) => listed(&walked()),
        (false, true) => listed(&BTreeMap::new()),
        (false, false) => (BTreeMap::new(), 0),
    };
    debug_assert_eq!(
        floats,
        crate::analysis::reads::unnoted(|| listed(&walked())),
        "{:#x}",
        f.entry
    );
    floats
}

/// Returns the float a parameter's type is, whatever name spells it: `FLOAT`
/// is a `float`, and so is an agent's typedef of one, which wins over an SDK name.
///
/// A pointer is none, and neither is the word an untyped parameter is declared
/// with ([`word_type`]) where no typedef takes its name: most parameters are one
/// of the two, and need no parse and no read of every type.
///
/// # Arguments
///
/// * `ctx` - The function's state.
/// * `ty` - The type as the header spells it.
///
/// # Returns
///
/// [`Ty::F32`] or [`Ty::F64`], or `None` for a type that is no such float.
fn float_named(ctx: &Ctx<'_>, ty: &str) -> Option<Ty> {
    let plain = || ty == word_type(ctx.bitness) && !ctx.overlay.types.contains_key(ty);
    if ty.ends_with(['*', '&']) || plain() {
        return None;
    }
    let word = u8::try_from(ctx.bitness).unwrap_or(64);
    let format = ctx.program.format;
    let stated = || {
        CType::parse(ty)
            .ok()?
            .pass(&ctx.overlay.types, word, format)
    };
    match stated().or_else(|| typelib::pass_of(ty, word, format))? {
        typelib::Pass::Float(bits) => Some(Ty::from_size(usize::from(bits / 8), true)),
        typelib::Pass::Void | typelib::Pass::Int { .. } | typelib::Pass::Pointer => None,
    }
}

/// The library prototype a function follows ([`library`]).
#[derive(Debug, Clone)]
pub(super) struct Library {
    /// Its result type, as the library spells it.
    pub(super) ret: &'static str,
    /// What the result comes back as.
    pub(super) returns: lift::Returns,
    /// Its parameter types, by header position.
    pub(super) params: Vec<&'static str>,
}

impl Ctx<'_> {
    /// Tells whether a callee hands back the address of a class
    /// ([`abi::returns_address`]).
    ///
    /// # Arguments
    ///
    /// * `callee` - The callee.
    pub(super) fn returns_address(&self, callee: &Function) -> bool {
        abi::returns_address(
            self.program,
            self.analysis,
            self.overlay,
            self.overlay_key,
            callee,
        )
    }

    /// Tells whether the library prototype the function follows returns
    /// nothing ([`Ctx::library`]).
    pub(super) fn library_void(&self) -> bool {
        self.library
            .as_ref()
            .is_some_and(|l| l.returns == lift::Returns::Nothing)
    }
}

/// Returns the C name a function's name spells, with the bytes a
/// `__stdcall` decoration says it pops.
///
/// The name is the agent's, else the raw symbol's, else the one discovery
/// found. A mangled C++ or MSVC name (`_Z5closei`, `?close@@YAXH@Z`)
/// spells no C function. On a 32-bit PE a symbol of the program's own
/// table carries the compiler's decoration: `_name` for `__cdecl` and
/// `_name@N` for `__stdcall` popping `N` bytes. An export, an import and
/// an agent's name are spelled as they are.
///
/// # Arguments
///
/// * `ctx` - The program, its analysis and the overlay.
/// * `f` - The function.
pub(super) fn c_name(ctx: &Ctx<'_>, f: &Function) -> Option<(String, Option<u32>)> {
    let symbol = if ctx.overlay.names.contains_key(&f.entry) {
        None
    } else {
        let at = |va| ctx.analysis.symbol_at(ctx.program, va);
        at(f.entry).or_else(|| at(f.thunk?))
    };
    let raw = symbol.map_or_else(
        || name_of(ctx.analysis, ctx.overlay, f.entry),
        |s| s.name.clone(),
    );
    let bare = crate::analysis::bare_name(&raw);
    if bare.starts_with('?') || crate::search::demangled_name(bare) != bare {
        return None;
    }
    let decorated = ctx.bitness == 32
        && ctx.program.format == BinaryFormat::Pe
        && symbol.is_some_and(|s| match s.kind {
            SymbolKind::Local => true,
            SymbolKind::Import | SymbolKind::Export | SymbolKind::Forwarder | SymbolKind::Data => {
                false
            }
        });
    let (name, pops) = match bare.strip_prefix('_').filter(|_| decorated) {
        Some(c) => match c.rsplit_once('@') {
            Some((n, bytes)) => (n, Some(bytes.parse().ok()?)),
            None => (c, None),
        },
        None => (bare, None),
    };
    Some((name.to_owned(), pops))
}

/// Returns the type library's declaration of the C function a function's
/// name spells ([`c_name`]), with the bytes its decoration says it pops.
///
/// # Arguments
///
/// * `ctx` - The program, its analysis and the overlay.
/// * `f` - The function.
pub(super) fn c_decl(ctx: &Ctx<'_>, f: &Function) -> Option<(&'static Decl, Option<u32>)> {
    let (name, pops) = c_name(ctx, f)?;
    Some((typelib::declared(&name, ctx.program.format)?, pops))
}

/// Returns the type library's prototype of the C function a function is,
/// when nothing states a prototype of its own and the code agrees with it.
///
/// A debug entry that describes the function, a stated prototype or
/// a signature rules the library out, `void f(void)` included. The code
/// agrees when:
///
/// * it takes as many positions as the declaration: registers, or on a
///   32-bit target the stack words, which a `__stdcall` decoration's
///   byte count matches too ([`c_decl`]);
/// * it reads a variable list exactly when the declaration has one;
/// * each position's register class is the declaration's: in C order on
///   Microsoft x64, each class in its own sequence on System V and arm64
///   ([`by_class`]), whose reads the shape checks ([`Shape`]);
/// * no caller reads a result the declaration says is `void`.
///
/// A 32-bit declaration with a two-word parameter is not followed, since
/// the header lists a position per stack word. The prototype is then what
/// the function is, its result type included.
///
/// # Arguments
///
/// * `ctx` - The function's state, its convention and shape known.
/// * `f` - The function.
/// * `shape` - What it takes ([`Shape`]).
pub(super) fn library(ctx: &Ctx<'_>, f: &Function, shape: &Shape) -> Option<Library> {
    if ctx.stated.is_some() || f.signature.is_some() || ctx.program.debug_describes(f.entry) {
        return None;
    }
    let (decl, pops) = c_decl(ctx, f)?;
    let word = u8::try_from(ctx.bitness).unwrap_or(64);
    let pass = |ty| typelib::pass_of(ty, word, ctx.program.format);
    let returns = lift::Returns::of(pass(decl.ret), word);
    let proto = lift::library_prototype(decl, ctx.bitness, ctx.program.format);
    let words = usize::from(proto.params);
    let agrees = words == shape.count
        && words == decl.params.len()
        && proto.variadic == ctx.variadic
        && pops.is_none_or(|n| usize::try_from(n).ok() == words.checked_mul(4))
        && !(returns == lift::Returns::Nothing && f.returns_value == Some(true));
    let classed: Vec<_> = decl
        .params
        .iter()
        .map(|p| (p.ty, matches!(pass(p.ty), Some(typelib::Pass::Float(_)))))
        .collect();
    let lead = lead(ctx);
    let params = match (agrees, ctx.bitness, ctx.conv.float_seq) {
        (false, _, _) => None,
        (true, 32, _) => Some(classed.iter().map(|(ty, _)| *ty).collect()),
        (true, _, true) => by_class(&classed, shape.header_floats(), lead),
        (true, _, false) => (proto.floats.checked_shl(u32::try_from(lead).ok()?)
            == Some(shape.floats()))
        .then(|| classed.iter().map(|(ty, _)| *ty).collect()),
    }?;
    Some(Library {
        ret: decl.ret,
        returns,
        params,
    })
}

/// Decides what a declaration says the function returns, and so whether
/// a value left in the result register is a result.
///
/// The stated prototype says it, else the library prototype the function
/// follows ([`library`], kept in [`Ctx::library`]); with neither, the
/// signature's `void` or the callers' verdict decides alone.
///
/// # Arguments
///
/// * `ctx` - The function's state, its convention and shape known.
/// * `f` - The function.
/// * `shape` - What it takes ([`Shape`]).
///
/// # Returns
///
/// What the stated prototype returns, and what the stated or the library
/// prototype returns.
pub(super) fn returns(
    ctx: &mut Ctx<'_>,
    f: &Function,
    shape: &Shape,
) -> (Option<lift::Returns>, Option<lift::Returns>) {
    ctx.library = library(ctx, f, shape);
    let word = u8::try_from(ctx.bitness).unwrap_or(64);
    let stated = ctx.stated.map(|p| match &p.ret {
        None => lift::Returns::Nothing,
        Some(ty) => lift::Returns::of(ty.pass(&ctx.overlay.types, word, ctx.program.format), word),
    });
    let declared = stated.or(ctx.library.as_ref().map(|l| l.returns));
    ctx.unused_result = match (declared, &f.signature) {
        (Some(r), _) => r == lift::Returns::Nothing,
        (None, Some(s)) => s.ret == "void",
        (None, None) => f.returns_value == Some(false),
    };
    (stated, declared)
}

/// Returns the declared parameter types a function's header prints.
///
/// They come from the debug information when a prototype is stated, else
/// from the function's signature or the type library's prototype of its
/// name ([`Ctx::library`]).
///
/// # Arguments
///
/// * `ctx` - The function's state.
/// * `f` - The function.
/// * `shape` - What it takes ([`Shape`]).
///
/// # Returns
///
/// The declared types by position, counted from the first parameter after
/// `this` and the hidden result pointer, the ones whose place is open
/// ([`abi::Placement`]) left out.
fn declared(ctx: &Ctx<'_>, f: &Function, shape: &Shape) -> BTreeMap<usize, String> {
    let owned = |(slot, ty): (usize, &str)| (slot, ty.to_owned());
    match (ctx.stated, &f.signature, &ctx.library) {
        (Some(_), _, _) => ctx
            .vars
            .params
            .iter()
            .map(|p| p.type_name.clone().unwrap_or_default())
            .enumerate()
            .collect(),
        (None, Some(s), _) => shape.placement.types(s).map(owned).collect(),
        (None, None, Some(l)) => l.params.iter().copied().enumerate().map(owned).collect(),
        (None, None, None) => BTreeMap::new(),
    }
}

/// Returns how many header positions come before the first declared
/// parameter: `this`, and the hidden result pointer when it comes first.
///
/// # Arguments
///
/// * `ctx` - The function's state.
fn lead(ctx: &Ctx<'_>) -> usize {
    usize::from(ctx.this_param)
        + usize::from(
            ctx.result_param
                .is_some_and(|r| r <= u8::from(ctx.this_param)),
        )
}

/// Returns how many positions a stated prototype lists before the parameters
/// the function's signature declares, when its first one is named `this`.
///
/// No static member has a parameter of that name, and a class layout writes
/// it with the prototype it applies, as it does the hidden `result` after it.
/// Where the address of the result takes no argument place, a `result` there
/// is a declared parameter of that name.
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `overlay` - The stated prototypes.
/// * `f` - The function.
/// * `in_x8` - Its code reads that address in arm64's `x8`.
///
/// # Returns
///
/// The count, or `None` without a signature or such a prototype.
pub(super) fn stated_lead(
    program: &Program,
    overlay: &Overlay,
    f: &Function,
    in_x8: bool,
) -> Option<usize> {
    let sig = f.signature.as_ref()?;
    let proto = overlay.prototypes.get(&f.entry)?;
    let result = proto.params.get(1).is_some_and(|q| q.name == "result");
    let placed = sig.by_pointer && !in_x8 && abi::result_at(program).may_take_place();
    lists_this(overlay, f.entry, false).then(|| 1 + usize::from(placed && result))
}

/// Tells whether a function lists its object before anything else, the
/// address of its result included.
///
/// Its own header says `this`, or a stated prototype names its first
/// parameter so.
///
/// # Arguments
///
/// * `overlay` - The stated prototypes.
/// * `entry` - The function's entry.
/// * `this` - The function's own first parameter is `this`.
pub(super) fn lists_this(overlay: &Overlay, entry: u64, this: bool) -> bool {
    let stated = overlay.prototypes.get(&entry);
    this || stated.is_some_and(|p| p.params.first().is_some_and(|q| q.name == "this"))
}

/// Tells whether the hidden pointer to a class a function returns by value
/// stands among its positions, before the declared parameters.
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `sig` - The function's signature.
pub(super) fn lists_result(program: &Program, sig: &Signature) -> bool {
    sig.by_pointer && abi::result_at(program).takes_place()
}

/// Returns the objects a function's signature declares, each the name its
/// text gives the pointer and the class.
///
/// They are the hidden `result` and the parameters that stand at a position
/// of their own ([`abi::Placement::types`]).
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `analysis` - Discovery results.
/// * `overlay` - The stated prototypes.
/// * `f` - The function.
/// * `this` - Its first parameter is `this`.
pub(super) fn declared_objects(
    program: &Program,
    analysis: &Analysis,
    overlay: &Overlay,
    f: &Function,
    this: bool,
) -> Vec<(String, String)> {
    let Some(sig) = &f.signature else {
        return Vec::new();
    };
    let shape = abi::own_shape(program, analysis, overlay, f);
    let listed = shape.placement.lists_result();
    let lead = stated_lead(program, overlay, f, shape.result_param.is_some())
        .unwrap_or(usize::from(this) + usize::from(listed));
    let params = shape.placement.types(sig).filter_map(|(j, ty)| {
        let class = pointee_class(ty)?;
        Some((format!("a{}", lead + j + 1), class.to_owned()))
    });
    let stated = overlay.prototypes.get(&f.entry);
    let named = shape.result_param.is_some()
        || stated.is_some_and(|proto| proto.params.iter().any(|q| q.name == "result"));
    let result = (named
        && abi::returns_address(program, analysis, overlay, overlay.fingerprint(), f))
    .then(|| ("result".to_owned(), sig.ret.clone()));
    result.into_iter().chain(params).collect()
}

/// Returns a declaration's parameter types in the order of the header
/// positions a convention that counts float arguments apart fills.
///
/// System V passes the floats in `xmm0` on and the rest in `rdi` on,
/// each class in C order, and the header lists the integer registers
/// first: `frexp(double, int *)` arrives as `rdi` then `xmm0`.
///
/// # Arguments
///
/// * `params` - The declared types in C order, each with whether it
///   passes as a float.
/// * `floats` - The header positions a float arrives in, a bit each.
/// * `lead` - The header positions before the first declared one.
///
/// # Returns
///
/// The types by header position, or `None` when the declaration has a
/// float where the code has none or the other way round.
fn by_class(
    params: &[(&'static str, bool)],
    floats: u16,
    lead: usize,
) -> Option<Vec<&'static str>> {
    let mut sse = params.iter().filter(|p| p.1).map(|p| p.0);
    let mut int = params.iter().filter(|p| !p.1).map(|p| p.0);
    let ordered = (0..params.len())
        .map(|j| {
            if float_at(floats, j.saturating_add(lead)) {
                sse.next()
            } else {
                int.next()
            }
        })
        .collect::<Option<Vec<_>>>()?;
    (sse.next().is_none() && int.next().is_none()).then_some(ordered)
}

/// Whether the header's floating register mask covers this position.
pub(super) fn float_at(mask: u16, i: usize) -> bool {
    i < 16 && mask & (1 << i) != 0
}

/// Returns the result type a function's header prints.
///
/// It is the width the body returns, unless a stated, debug, signature,
/// library ([`Ctx::library`]) or class-hint prototype says otherwise.
///
/// # Arguments
///
/// * `ctx` - The function's state.
/// * `f` - The function.
/// * `value_return` - The body returns a value.
fn result_type(ctx: &Ctx<'_>, f: &Function, value_return: bool) -> String {
    let inferred = match (value_return, ctx.ret_bits) {
        (false, _) => "void",
        (true, _) if f.ret_float == Some(32) || ctx.x87_ret == 32 => "float",
        (true, _) if f.ret_float.is_some() => "double",
        (true, 32) if ctx.ret_sse => "float",
        (true, _) if ctx.ret_sse => "double",
        (true, 8) => "uint8_t",
        (true, 16) => "uint16_t",
        (true, 32) => "uint32_t",
        (true, _) => word_type(ctx.bitness),
    };
    let ret_ty = ctx.debug_ret.as_deref().unwrap_or(inferred);
    let ret_ty = f.signature.as_ref().map_or_else(
        || match &ctx.library {
            Some(l) => l.ret.to_owned(),
            None => f
                .ret_hint
                .as_ref()
                .filter(|_| f.ret_float.is_none())
                .map_or(ret_ty.to_owned(), |c| format!("{c} *")),
        },
        |s| s.ret.clone(),
    );
    match ctx.stated {
        Some(_) => ctx.debug_ret.clone().unwrap_or_else(|| "void".to_owned()),
        None => ret_ty,
    }
}
