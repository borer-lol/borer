//! What a declaration states of a callee.
//!
//! The prototype an agent stated for a function of the program
//! ([`Overlay::prototypes`](crate::analysis::Overlay::prototypes)), at its
//! entry or at the thunk or slot of an import, else the type library's
//! declaration of an import ([`crate::analysis::typelib`]), say what the
//! call hands back and, for an import, what its constant arguments name.
//!
//! An import has one stated prototype: the project's at its slot, else at
//! its thunks when they agree, else a pack's row for it
//! ([`crate::analysis::packimports`]); thunks that disagree state nothing.
//! Two resolvers read it, both keyed by the address the call reaches:
//! [`declared_at`], which the lifter's result, argument naming and GUID
//! spelling, the call sites read back from a text (`sites`) and the
//! unit's `extern` line ask, and
//! [`prototype_at`], which the lifters of every target (x86, ARM32,
//! ARM64, RISC-V), the signature discovery (`params`) and the
//! `borer://calls` rows ask for the arity, who pops and a variable list.
//! A pack row that states no convention keeps the library's pops, and one
//! no library knows leaves who pops to the code after each call.
//!
//! Other readers still read an import's declaration by its bare name from
//! the built-in library, and so see neither a project's nor a pack's
//! prototype: the types inferred from a callee's parameters
//! (`types::infer`), field names (`fields`), the callee rewrites of the
//! finishing passes (`finish::callee`), the evidence lines (`evidence`),
//! the view's hover (`view::peek`) and the emulator's import stubs.
//!
//! A call's shape is otherwise read from the code: the registers set before
//! it, the registers read after it. A declaration is a claim about the
//! callee instead, so where it rules out a result the code goes on to read,
//! the call says so ([`Call::contradicted`]) and the block it sits in makes
//! no claim of agreement with the binary.

use std::borrow::Cow;

use super::*;
use crate::analysis::decompile::lanes::{self, Taken};
use crate::analysis::decompile::literal::spelled_guid;
use crate::analysis::decompile::unit::implementation_named;
use crate::analysis::protos::{CType, CallConv, Proto, VarKey};
use crate::analysis::prototypes::{Pops, Prototype, fastcall_registers};
use crate::analysis::sdk;
use crate::analysis::typelib::{self, Decl, Pass};
use crate::analysis::utypes::UserType;
use crate::program::Arch;

/// What a declared parameter makes of the value it is given.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Take {
    /// It keeps this many low bits.
    Bits(u8),
    /// It is a `bool`, which any bit set makes true.
    Truth,
}

/// What of an argument's value the callee may read.
#[derive(Debug, Clone, PartialEq)]
pub(super) enum Passed {
    /// All of it.
    Whole,
    /// The value cut to the 32 bits a write of that width left, or to the
    /// lowest lane of a vector, which stands for it.
    Cut(Expr),
    /// At most its low 32 bits.
    Low,
}

impl Passed {
    /// Returns the value the call records for the argument.
    ///
    /// # Arguments
    ///
    /// * `held` - The value held.
    pub(super) fn value(self, held: Expr) -> Expr {
        match self {
            Self::Cut(cut) => cut,
            Self::Whole | Self::Low => held,
        }
    }
}

/// What a declaration states a callee hands back.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::analysis::decompile) enum Returns {
    /// Nothing: a `void` function.
    Nothing,
    /// An integer or a pointer in the return register, of this many bits.
    Int(u8),
    /// A float in the float return register (`xmm0`, or `st0` on a 32-bit
    /// target), of this many bits.
    Float(u8),
}

impl Returns {
    /// Reads what a return type passes as.
    ///
    /// # Arguments
    ///
    /// * `pass` - The type's pass; `None` (a name the library does not
    ///   know) is a word in the return register.
    /// * `word` - The machine word in bits.
    pub(in crate::analysis::decompile) fn of(pass: Option<Pass>, word: u8) -> Self {
        match pass {
            Some(Pass::Void) => Self::Nothing,
            Some(Pass::Float(bits)) => Self::Float(bits),
            Some(p @ (Pass::Int { .. } | Pass::Pointer)) => Self::Int(p.bits(word)),
            None => Self::Int(word),
        }
    }

    /// Narrows what the code after a call reads to what the declaration
    /// lets it read.
    ///
    /// # Arguments
    ///
    /// * `rax` - The code reads the integer return register.
    /// * `float` - The code reads the float return register (and not the
    ///   integer one).
    ///
    /// # Returns
    ///
    /// `(rax is a result, the float register is a result, the code reads a
    /// register the declaration says holds no result)`.
    pub(in crate::analysis::decompile) fn filter(
        self,
        rax: bool,
        float: bool,
    ) -> (bool, bool, bool) {
        match self {
            Self::Nothing => (false, false, rax || float),
            Self::Int(_) => (rax, false, float),
            Self::Float(_) => (false, float, rax),
        }
    }
}

/// What declares the callee a call reaches through an import, strongest
/// first ([`declared_at`]).
#[derive(Debug, Clone, Copy)]
pub(crate) enum Declared<'a> {
    /// A prototype the project states for it, at the thunk or the slot the
    /// call reaches. It replaces the library's row whole: its constant
    /// groups and parameter types go with it.
    Stated(&'a Proto),
    /// The type library's row for the import's name.
    Library(&'static Decl),
}

impl<'a> Declared<'a> {
    /// Returns how each fixed parameter passes, in order, `None` for one of
    /// no certain width.
    ///
    /// Only a stated prototype reads the overlay's user types, so a
    /// library row's caller is not let go of by an edit of a type.
    ///
    /// # Arguments
    ///
    /// * `overlay` - The overlay, whose user types a stated type may name.
    /// * `word` - The machine word in bits.
    /// * `format` - The calling binary's format.
    pub(crate) fn passes(
        &self,
        overlay: &crate::analysis::Overlay,
        word: u8,
        format: BinaryFormat,
    ) -> Vec<Option<Pass>> {
        match self {
            Self::Stated(p) => {
                let types: &BTreeMap<String, UserType> = &overlay.types;
                p.params
                    .iter()
                    .map(|q| q.ty.pass(types, word, format))
                    .collect()
            }
            Self::Library(d) => library_passes(d, word, format),
        }
    }

    /// Returns what each fixed parameter takes, in order
    /// ([`crate::analysis::protos::CType::place`]):
    /// what [`param_positions`] places them by.
    ///
    /// # Arguments
    ///
    /// * `overlay` - The overlay, whose user types a stated type may name;
    ///   read only for a stated prototype.
    /// * `word` - The machine word in bits.
    /// * `format` - The calling binary's format.
    pub(crate) fn places(
        &self,
        overlay: &crate::analysis::Overlay,
        word: u8,
        format: BinaryFormat,
    ) -> Vec<Option<Pass>> {
        match self {
            Self::Stated(p) => stated_places(p, &overlay.types, word, format),
            Self::Library(d) => library_passes(d, word, format),
        }
    }

    /// Returns how the result passes, [`Pass::Void`] for none.
    ///
    /// # Arguments
    ///
    /// * `overlay` - The overlay, whose user types a stated type may name;
    ///   read only for a stated prototype ([`Declared::passes`]).
    /// * `word` - The machine word in bits.
    /// * `format` - The calling binary's format.
    pub(crate) fn ret_pass(
        &self,
        overlay: &crate::analysis::Overlay,
        word: u8,
        format: BinaryFormat,
    ) -> Option<Pass> {
        match self {
            Self::Stated(p) => p
                .ret
                .as_ref()
                .map_or(Some(Pass::Void), |t| t.pass(&overlay.types, word, format)),
            Self::Library(d) => typelib::pass_of(d.ret, word, format),
        }
    }

    /// Returns the result type as spelled, `void` for none.
    pub(crate) fn ret_type(&self) -> Cow<'a, str> {
        match self {
            Self::Stated(p) => p
                .ret
                .as_ref()
                .map_or(Cow::Borrowed("void"), |t| Cow::Owned(t.spell())),
            Self::Library(d) => Cow::Borrowed(d.ret),
        }
    }

    /// Returns each fixed parameter's type as spelled, in order.
    pub(crate) fn param_types(&self) -> Vec<Cow<'a, str>> {
        match self {
            Self::Stated(p) => p.params.iter().map(|q| Cow::Owned(q.ty.spell())).collect(),
            Self::Library(d) => d.params.iter().map(|q| Cow::Borrowed(q.ty)).collect(),
        }
    }

    /// Returns the constant group parameter `i` takes its values from; a
    /// stated prototype names none.
    ///
    /// # Arguments
    ///
    /// * `i` - The parameter's index among the fixed ones.
    pub(crate) fn group(&self, i: usize) -> Option<&'static str> {
        match self {
            Self::Stated(_) => None,
            Self::Library(d) => d.params.get(i)?.group,
        }
    }

    /// Returns the constant group a caller compares the result with; a
    /// stated prototype names none.
    pub(crate) fn ret_group(&self) -> Option<&'static str> {
        match self {
            Self::Stated(_) => None,
            Self::Library(d) => d.ret_group,
        }
    }
}

/// Returns what declares the import a call reaches.
///
/// That is a prototype stated for the import ([`stated_import`]), else the
/// type library's row for the import's name.
///
/// # Arguments
///
/// * `program` - The loaded image, for its format and architecture.
/// * `analysis` - The analysis, for a thunk's name and slot.
/// * `overlay` - The overlay, whose prototypes are read by key through
///   [`crate::analysis::reads::Tracked::get`], so an edit of one lets go of
///   the texts that read it.
/// * `names` - The import name tables ([`import_tables`]).
/// * `memo` - What the project states, by slot, as this reader found it.
/// * `reached` - The callee's entry or the import slot the call goes
///   through.
///
/// # Returns
///
/// The declaration, or `None` when `reached` is no import, or one nothing
/// declares for the binary's platform.
pub(crate) fn declared_at<'a>(
    program: &Program,
    analysis: &'a crate::analysis::Analysis,
    overlay: &'a crate::analysis::Overlay,
    names: &ImportNames,
    memo: &ImportsStated<'a>,
    reached: u64,
) -> Option<Declared<'a>> {
    let raw = import_raw(analysis, names, reached)?;
    match stated_import(program, analysis, overlay, names, memo, raw, reached) {
        Some(p) => Some(Declared::Stated(p)),
        None => typelib::declared(crate::analysis::bare_name(raw), program.format)
            .map(Declared::Library),
    }
}

/// Most thunks of one slot whose prototypes [`slot_stated`] reads by key.
///
/// Past it the prototypes are read whole, once, so neither the work nor a
/// text's read-set grows with the thunks a file holds.
const THUNKS_KEYED: usize = 16;

/// What the project states for each import slot one reader has asked
/// about ([`project_stated`]).
///
/// A reader is one text's lift, its call sites or its unit. Every later
/// ask at the slot is one lookup, so the many questions a lift asks at
/// each call do not each walk the slot's thunks.
#[derive(Default, Clone)]
pub(crate) struct ImportsStated<'a>(std::cell::RefCell<BTreeMap<u64, Project<'a>>>);

/// What one lift knows of the imports: the name tables, taken from the
/// memo the first time it reads them, and what the project states for
/// each slot it asked about.
pub(crate) type LiftImports<'a> = (
    std::sync::OnceLock<std::sync::Arc<ImportNames>>,
    ImportsStated<'a>,
);

/// What the project states for one import ([`project_stated`]).
#[derive(Clone, Copy)]
enum Project<'a> {
    /// One prototype, at the slot or at every thunk of it that has one.
    Stated(&'a Proto),
    /// Thunks of the slot carry prototypes that differ: what the user
    /// means is not known, so nothing is stated, a pack's row included.
    Ambiguous,
    /// No prototype at the slot or any thunk of it.
    Unstated,
}

/// Returns what the project states for the import a call reaches, the
/// same whether the call goes through the slot or a thunk of it.
///
/// The prototype at the slot wins, even over thunks that state another:
/// the slot is the import itself, a thunk only a way to it. Else the one
/// the slot's thunks agree on ([`same_shape`]), printed with the names
/// the lowest thunk gives; thunks that differ leave no one of them the
/// user's meaning, so they state nothing. A prototype at the entry of a
/// function of the program's own is
/// that function's, not an import's, so such a function reaches no slot.
/// The answer for a slot is worked out once per `memo` ([`slot_stated`]).
///
/// # Arguments
///
/// * `analysis` - The analysis, for the function at `reached`.
/// * `overlay` - The overlay holding the prototypes.
/// * `names` - The import name tables, with each slot's thunks.
/// * `memo` - The answers this reader has had, by slot.
/// * `reached` - The thunk's entry or the slot.
fn project_stated<'a>(
    analysis: &crate::analysis::Analysis,
    overlay: &'a crate::analysis::Overlay,
    names: &ImportNames,
    memo: &ImportsStated<'a>,
    reached: u64,
) -> Project<'a> {
    let slot = match analysis.function(reached).map(|f| f.thunk) {
        Some(Some(slot)) => slot,
        Some(None) => return Project::Unstated,
        None => reached,
    };
    if let Some(&p) = memo.0.borrow().get(&slot) {
        return p;
    }
    let p = slot_stated(overlay, names, slot);
    memo.0.borrow_mut().insert(slot, p);
    p
}

/// Returns what the project states for the import at `slot`.
///
/// The slot's own prototype is read by key. Of up to [`THUNKS_KEYED`]
/// thunks each prototype is read by key too, so an edit elsewhere lets go
/// of no text that reads these; past it the prototypes are read whole and
/// the smaller of them and the thunks is walked, each looked up in the
/// other, so the work is the smaller count times a logarithm.
///
/// # Arguments
///
/// * `overlay` - The overlay holding the prototypes.
/// * `names` - The import name tables, with each slot's thunks in address
///   order.
/// * `slot` - The import's address-table slot.
fn slot_stated<'a>(
    overlay: &'a crate::analysis::Overlay,
    names: &ImportNames,
    slot: u64,
) -> Project<'a> {
    if let Some(p) = overlay.prototypes.get(&slot) {
        return Project::Stated(p);
    }
    let thunks = names.thunks.get(&slot).map_or(&[][..], Vec::as_slice);
    if thunks.len() <= THUNKS_KEYED {
        return agreed(thunks.iter().filter_map(|t| overlay.prototypes.get(t)));
    }
    let all: &BTreeMap<u64, Proto> = &overlay.prototypes;
    if all.len() < thunks.len() {
        agreed(
            all.iter()
                .filter(|(at, _)| thunks.binary_search(at).is_ok())
                .map(|(_, p)| p),
        )
    } else {
        agreed(thunks.iter().filter_map(|t| all.get(t)))
    }
}

/// Returns what prototypes stated at a slot's thunks, in address order,
/// state together: the first when all agree, nothing when two differ.
///
/// # Arguments
///
/// * `stated` - The prototypes, by their thunks' addresses.
fn agreed<'a>(stated: impl Iterator<Item = &'a Proto>) -> Project<'a> {
    let mut found = None;
    for p in stated {
        match found {
            Some(q) if !same_shape(p, q) => return Project::Ambiguous,
            Some(_) => {}
            None => found = Some(p),
        }
    }
    found.map_or(Project::Unstated, Project::Stated)
}

/// Tells whether two prototypes state the same call.
///
/// The return type, the convention, variadic and each parameter's type
/// decide. Parameter names do not change what a call passes, so they do
/// not; a convention stated against one left out still differs.
///
/// # Arguments
///
/// * `p` - One prototype.
/// * `q` - The other.
fn same_shape(p: &Proto, q: &Proto) -> bool {
    p.ret == q.ret
        && p.conv == q.conv
        && p.variadic == q.variadic
        && p.params.len() == q.params.len()
        && p.params.iter().zip(&q.params).all(|(a, b)| a.ty == b.ty)
}

/// Returns the prototype stated for an import: the project's
/// ([`project_stated`]), else a pack's row for it, when the target can
/// count its parameters ([`counts_on`]).
///
/// # Arguments
///
/// * `program` - The loaded image, for its architecture and format.
/// * `analysis` - The analysis, for the function at `reached` and the
///   packs' rows.
/// * `overlay` - The overlay holding the prototypes and user types.
/// * `names` - The import name tables ([`import_tables`]).
/// * `memo` - What the project states, by slot, as this reader found it.
/// * `raw` - The import's symbol name ([`import_raw`]).
/// * `reached` - The thunk's entry or the slot.
///
/// # Returns
///
/// The prototype, or `None` when nothing is stated, the thunks disagree,
/// or the target cannot count what is stated.
pub(in crate::analysis::decompile) fn stated_import<'a>(
    program: &Program,
    analysis: &'a crate::analysis::Analysis,
    overlay: &'a crate::analysis::Overlay,
    names: &ImportNames,
    memo: &ImportsStated<'a>,
    raw: &str,
    reached: u64,
) -> Option<&'a Proto> {
    let p = match project_stated(analysis, overlay, names, memo, reached) {
        Project::Stated(p) => p,
        Project::Ambiguous => return None,
        Project::Unstated => analysis.pack_imports.proto(raw)?,
    };
    counts_on(p, overlay, program).then_some(p)
}

/// Returns how each fixed parameter of a library declaration passes.
///
/// # Arguments
///
/// * `decl` - The declaration.
/// * `word` - The machine word in bits.
/// * `format` - The calling binary's format.
fn library_passes(decl: &Decl, word: u8, format: BinaryFormat) -> Vec<Option<Pass>> {
    decl.params
        .iter()
        .map(|p| typelib::pass_of(p.ty, word, format))
        .collect()
}

/// Returns what each fixed parameter of a stated prototype takes
/// ([`crate::analysis::protos::CType::place`]).
///
/// # Arguments
///
/// * `proto` - The prototype.
/// * `types` - The overlay's user types.
/// * `word` - The machine word in bits.
/// * `format` - The calling binary's format.
fn stated_places(
    proto: &Proto,
    types: &BTreeMap<String, UserType>,
    word: u8,
    format: BinaryFormat,
) -> Vec<Option<Pass>> {
    proto
        .params
        .iter()
        .map(|p| p.ty.place(types, word, format))
        .collect()
}

/// Tells whether the call positions a stated prototype's parameters take
/// on the target are the stack words [`passed`] counts.
///
/// They are, but on ARM32 and RV32, whose calls read the count as
/// argument registers: there a parameter that is not one integer or
/// pointer word (a 64-bit integer takes an aligned pair, a float a VFP
/// register) would be read from the wrong ones, so such a prototype
/// declares nothing.
///
/// # Arguments
///
/// * `p` - The stated prototype.
/// * `overlay` - The overlay, whose user types a stated type may name.
/// * `program` - The loaded image, for its architecture and format.
fn counts_on(p: &Proto, overlay: &crate::analysis::Overlay, program: &Program) -> bool {
    match program.arch {
        Arch::Arm | Arch::RiscV32 => p.params.iter().all(|q| {
            matches!(
                q.ty.place(&overlay.types, 32, program.format),
                Some(Pass::Pointer | Pass::Int { bits: ..=32, .. })
            )
        }),
        Arch::X86 | Arch::X86_64 | Arch::Arm64 | Arch::RiscV64 | Arch::Unknown => true,
    }
}

/// Returns what declares the import a call in the function being lifted
/// reaches ([`declared_at`]).
///
/// # Arguments
///
/// * `ctx` - The program, its analysis and the overlay.
/// * `reached` - The callee's entry or the import slot the call goes
///   through.
pub(in crate::analysis::decompile) fn callee_declared<'c>(
    ctx: &'c Ctx<'_>,
    reached: Option<u64>,
) -> Option<Declared<'c>> {
    declared_at(
        ctx.program,
        ctx.analysis,
        ctx.overlay,
        import_names(ctx),
        &ctx.imports.1,
        reached?,
    )
}

/// Returns the type library's declaration of the import a call reaches,
/// when nothing stated replaces it.
///
/// # Arguments
///
/// * `ctx` - The program and its analysis.
/// * `reached` - The callee's entry or the import slot the call goes
///   through.
///
/// # Returns
///
/// The declaration, or `None` when the call reaches no import the library
/// declares for the binary's platform, or a prototype is stated for it.
pub(in crate::analysis::decompile) fn library_decl(
    ctx: &Ctx<'_>,
    reached: Option<u64>,
) -> Option<&'static Decl> {
    match callee_declared(ctx, reached)? {
        Declared::Library(d) => Some(d),
        Declared::Stated(_) => None,
    }
}

/// Returns each parameter with the argument position it starts at, up to
/// the first whose slots the target leaves unknown.
///
/// Those are the positions the text and a call site's arguments use: the
/// stack words before it on 32-bit x86, where a 64-bit integer or a
/// `double` takes two ([`typelib::words32`]); its index on 64-bit targets;
/// and on ARM32 one slot per word, a 64-bit integer taking an even pair of
/// slots (AAPCS: `r0:r1` or `r2:r3`, else 8-aligned stack words, the first
/// of which is slot 4). A miss beats a false pairing, so no parameter from
/// the first one of unknown slots on gets a position: a structure passed
/// by value or a type the library does not know (except on Microsoft x64,
/// where every parameter takes one slot, a large one by hidden reference),
/// a float on ARM32 (its VFP register is no position), a 64-bit or float
/// value on RV32, and every parameter of an unknown architecture.
///
/// # Arguments
///
/// * `passes` - How each parameter passes, read at the target's word
///   ([`Declared::passes`]).
/// * `arch` - The calling code's architecture.
/// * `format` - The calling binary's format.
///
/// # Returns
///
/// `(position, parameter index)` per parameter placed, in order.
pub(crate) fn param_positions(
    passes: &[Option<Pass>],
    arch: Arch,
    format: BinaryFormat,
) -> Vec<(usize, usize)> {
    let mut out = Vec::with_capacity(passes.len());
    let mut at = 0usize;
    for (i, pass) in passes.iter().enumerate() {
        let (start, slots) = match arch {
            Arch::X86 => match pass {
                Some(p) => (at, typelib::words32(Some(*p))),
                None => break,
            },
            Arch::X86_64 if crate::analysis::runtime::microsoft(arch, format) => (at, 1),
            Arch::X86_64 | Arch::Arm64 | Arch::RiscV64 => match pass {
                Some(_) => (at, 1),
                None => break,
            },
            Arch::Arm => match pass {
                Some(Pass::Pointer | Pass::Int { bits: ..=32, .. }) => (at, 1),
                Some(Pass::Int { .. }) => (at.next_multiple_of(2), 2),
                Some(Pass::Float(_) | Pass::Void) | None => break,
            },
            Arch::RiscV32 => match pass {
                Some(Pass::Pointer | Pass::Int { bits: ..=32, .. }) => (at, 1),
                Some(Pass::Int { .. } | Pass::Float(_) | Pass::Void) | None => break,
            },
            Arch::Unknown => break,
        };
        out.push((start, i));
        at = start + slots;
    }
    out
}

/// Reads a library declaration as the arity a call passes ([`passed`]).
///
/// The callee pops when the declaration's convention says so (`WINAPI` is
/// `__stdcall`), the caller for a `__cdecl` one: the C library, POSIX and
/// every variadic function. A 32-bit `__fastcall` takes its first two in
/// registers ([`fastcall_registers`]).
///
/// # Arguments
///
/// * `decl` - The declaration.
/// * `bitness` - 32 or 64.
/// * `format` - The calling binary's format.
pub(in crate::analysis::decompile) fn library_prototype(
    decl: &Decl,
    bitness: u32,
    format: BinaryFormat,
) -> Prototype {
    let word = u8::try_from(bitness).unwrap_or(64);
    let passes = library_passes(decl, word, format);
    let pops = match decl.conv {
        typelib::Conv::Stdcall | typelib::Conv::Fastcall if !decl.variadic => Pops::Callee,
        typelib::Conv::Cdecl | typelib::Conv::Stdcall | typelib::Conv::Fastcall => Pops::Caller,
    };
    let fits = |p: &Option<Pass>| match p {
        Some(Pass::Pointer) => true,
        Some(Pass::Int { bits, .. }) => *bits <= 32,
        Some(Pass::Float(_) | Pass::Void) | None => false,
    };
    let registers = if bitness == 32 && decl.conv == typelib::Conv::Fastcall && !decl.variadic {
        fastcall_registers(passes.iter().map(fits), false)
    } else {
        0
    };
    let counted = passed(&passes, bitness, pops, decl.variadic);
    Prototype {
        registers,
        sized: counted.sized && typelib::pass_of(decl.ret, word, format).is_some(),
        ..counted
    }
}

/// Reads a prototype stated for an import as the arity a call passes
/// ([`passed`]), its types read with the overlay's user types.
///
/// Who pops is the stated convention's (the caller for a variadic list),
/// else `base`'s, whose [`Pops::Unstated`] is a callee that pops a class of
/// unknown size, else [`Pops::Unstated`]: a convention nobody states
/// stays unknown. A callee that pops states how much only when every
/// parameter's size is known: one passed by a value borer cannot size (a
/// structure or union, whose pass is `None`) leaves the pop
/// [`Pops::Unstated`], for the code after the call to decide, while the
/// arity still counts it one word. A stated `__thiscall` or `__fastcall`, a
/// `base` taking `this` (a C++ method's mangled name), and a `base` with
/// parameters in `ecx` and `edx` where no convention is stated keep `base`.
///
/// # Arguments
///
/// * `stated` - The stated prototype.
/// * `types` - The overlay's user types.
/// * `bitness` - 32 or 64.
/// * `format` - The calling binary's format.
/// * `base` - What the import's name declares ([`prototype_at`]).
///
/// # Returns
///
/// The prototype, or `base` where the stated one is not counted.
pub(in crate::analysis::decompile) fn stated_prototype(
    stated: &Proto,
    types: &BTreeMap<String, UserType>,
    bitness: u32,
    format: BinaryFormat,
    base: Option<Prototype>,
) -> Option<Prototype> {
    if base.is_some_and(|b| b.this) {
        return base;
    }
    let pops = match stated.conv {
        Some(CallConv::Thiscall | CallConv::Fastcall) => return base,
        Some(CallConv::Cdecl) => Pops::Caller,
        Some(CallConv::Stdcall) if !stated.variadic => Pops::Callee,
        Some(CallConv::Stdcall) => Pops::Caller,
        None if base.is_some_and(|b| b.registers > 0) => return base,
        None if stated.variadic => Pops::Caller,
        None => base.map_or(Pops::Unstated, |b| match b.pops {
            Pops::Callee | Pops::Unstated => Pops::Callee,
            Pops::Caller => Pops::Caller,
        }),
    };
    let word = u8::try_from(bitness).unwrap_or(64);
    let passes = stated_places(stated, types, word, format);
    let pops = match pops {
        Pops::Callee if passes.contains(&None) => Pops::Unstated,
        Pops::Callee | Pops::Caller | Pops::Unstated => pops,
    };
    let counted = passed(&passes, bitness, pops, stated.variadic);
    let result = |ty: &CType| ty.pass(types, word, format).is_some();
    Some(Prototype {
        sized: counted.sized && stated.ret.as_ref().is_none_or(result),
        ..counted
    })
}

/// Counts what a call passes for parameters that pass so.
///
/// On a 64-bit target a parameter is one position, a float one in a vector
/// register; on a 32-bit target it is the stack words it takes (two for a
/// 64-bit integer or a `double`).
///
/// # Arguments
///
/// * `passes` - How each fixed parameter passes.
/// * `bitness` - 32 or 64.
/// * `pops` - Who pops the stack arguments.
/// * `variadic` - A variable argument list follows.
fn passed(passes: &[Option<Pass>], bitness: u32, pops: Pops, variadic: bool) -> Prototype {
    let params = if bitness == 32 {
        passes.iter().map(|p| typelib::words32(*p)).sum()
    } else {
        passes.len()
    };
    let mask = |of: fn(Option<Pass>) -> bool| {
        (0..8)
            .zip(passes)
            .filter(|(_, p)| of(**p))
            .fold(0u8, |m, (i, _)| m | (1 << i))
    };
    Prototype {
        params: u8::try_from(params).unwrap_or(u8::MAX),
        this: false,
        registers: 0,
        sized: !passes.contains(&None),
        pops,
        hidden_return: false,
        variadic,
        floats: mask(|p| matches!(p, Some(Pass::Float(_)))),
        singles: mask(|p| matches!(p, Some(Pass::Float(32)))),
    }
}

/// Returns what a declaration states a callee hands back: the prototype
/// stated for the function the call enters, else what declares the import
/// it reaches ([`callee_declared`]).
///
/// # Arguments
///
/// * `ctx` - The program, its analysis and the overlay.
/// * `target` - The callee's entry when the call names a function.
/// * `reached` - The callee's entry or the import slot the call goes
///   through.
///
/// # Returns
///
/// What it hands back, or `None` when nothing declares the callee; a
/// compiler runtime helper ([`runtime_helper`]) is declared by its
/// prototype.
pub(in crate::analysis::decompile) fn stated_returns(
    ctx: &Ctx<'_>,
    target: Option<u64>,
    reached: Option<u64>,
) -> Option<Returns> {
    let word = u8::try_from(ctx.bitness).unwrap_or(64);
    if let Some(p) = target.and_then(|t| ctx.overlay.prototypes.get(&t)) {
        return Some(p.ret.as_ref().map_or(Returns::Nothing, |ty| {
            Returns::of(ty.pass(&ctx.overlay.types, word, ctx.program.format), word)
        }));
    }
    callee_declared(ctx, reached)
        .map(|d| Returns::of(d.ret_pass(ctx.overlay, word, ctx.program.format), word))
        .or_else(|| {
            let h = runtime_helper(ctx, reached?)?;
            let (bits, float) = crate::analysis::runtime::returns(
                h,
                ctx.bitness,
                crate::analysis::runtime::microsoft(ctx.program.arch, ctx.program.format),
            )?;
            Some(if float {
                Returns::Float(bits)
            } else {
                Returns::Int(bits)
            })
        })
}

/// Reads a constant argument as the text renders it: decimal, `0x` hex, or
/// either negated (the two's complement of the magnitude).
///
/// # Arguments
///
/// * `text` - One rendered argument.
///
/// # Returns
///
/// The value, or `None` when the argument is not a bare number.
pub(in crate::analysis::decompile) fn arg_value(text: &str) -> Option<u64> {
    let (negative, digits) = match text.strip_prefix('-') {
        Some(rest) => (true, rest),
        None => (false, text),
    };
    let v = match digits.strip_prefix("0x") {
        Some(hex) => u64::from_str_radix(hex, 16).ok()?,
        None if digits.bytes().all(|b| b.is_ascii_digit()) => digits.parse::<u64>().ok()?,
        None => return None,
    };
    Some(if negative { v.wrapping_neg() } else { v })
}

/// Spells a value read as a signed integer of `bits` as a negative number,
/// when it is one of small magnitude.
///
/// # Arguments
///
/// * `v` - The value.
/// * `bits` - The integer's width (8 to 64).
///
/// # Returns
///
/// `-N`, or `None` when the value is not negative at that width or its
/// magnitude passes `0xffff`, which reads better as hex.
fn negative(v: u64, bits: u8) -> Option<String> {
    /// The largest magnitude written as a negative number.
    const NEGATIVE_MAX: u64 = 0xffff;
    let mask = if bits >= 64 {
        u64::MAX
    } else {
        (1u64 << bits) - 1
    };
    let top = 1u64 << (bits.clamp(1, 64) - 1);
    let magnitude = v.wrapping_neg() & mask;
    (v & top != 0 && magnitude <= NEGATIVE_MAX).then(|| format!("-{magnitude}"))
}

/// Whether the code after a call shows how many words it popped
/// ([`Exec::stack_after`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::analysis::decompile) enum Popped {
    /// The code shows it: the straight-line code after the call reaches
    /// the `ret` with the stack pointer known, where it must stand at the
    /// return address.
    Shown,
    /// The `ret` is reached as for [`Popped::Shown`], but a later call on
    /// the way pops what its prototype states, not what its own code
    /// proves: the count rests on that claim as much as on this call's.
    Shared,
    /// Nothing after the call shows it; the count is read for want of
    /// evidence.
    Assumed,
}

impl Popped {
    /// Returns how a count the `ret` shows stands.
    ///
    /// # Arguments
    ///
    /// * `shared` - Whether a later call on the way pops a count its own
    ///   code does not prove.
    pub(super) const fn at_ret(shared: bool) -> Self {
        if shared { Self::Shared } else { Self::Shown }
    }
}

/// Returns the bytes of arguments a callee is known to pop on return.
///
/// A function states it with its own `ret imm16`, an import with its
/// prototype, and a C runtime import pops nothing. On a 32-bit target a
/// function with no `ret` of its own (one that ends in a jump to
/// another, `jmp [edx+0x50]` passing its own argument on) states
/// nothing, nor does an import of another library without a prototype
/// or with one stated without a convention ([`Pops::Unstated`]), or a
/// callee the call does not name. A 64-bit callee pops what its
/// `ret` says, nothing when it has none.
///
/// # Arguments
///
/// * `ctx` - The program, its analysis and the target.
/// * `target` - The callee's entry, when the call names it.
/// * `reached` - The callee's entry or the import slot the call goes
///   through.
///
/// # Returns
///
/// The bytes, or `None` when nothing states them.
pub(in crate::analysis::decompile) fn stated_pop(
    ctx: &Ctx<'_>,
    target: Option<u64>,
    reached: Option<u64>,
) -> Option<u32> {
    pop_evidence(ctx, target, reached).bytes
}

/// The count and its evidence from a single callee lookup.
#[derive(Default)]
pub(super) struct PopEvidence {
    /// The bytes the callee pops, when known.
    pub(super) bytes: Option<u32>,
    /// Its own 32-bit code proves the count.
    pub(super) proved: bool,
    /// A stated import declaration supplies a checkable 32-bit count.
    pub(super) claimed: bool,
}

/// Looks up the pop and its source together for call-site checks.
///
/// # Arguments
///
/// * `ctx` - The function being lifted.
/// * `target` - The callee's entry when named directly.
/// * `reached` - The callee's entry or the import slot.
///
/// # Returns
///
/// The stack adjustment and the evidence available for that callee.
pub(super) fn pop_evidence(
    ctx: &Ctx<'_>,
    target: Option<u64>,
    reached: Option<u64>,
) -> PopEvidence {
    let bits32 = ctx.bitness == 32;
    if let Some(f) = target.and_then(|t| ctx.analysis.function(t)) {
        if !bits32 {
            return PopEvidence {
                bytes: Some(f.stack_pop),
                ..PopEvidence::default()
            };
        }
        if let Some(pop) = function_pop(ctx.analysis, f) {
            return PopEvidence {
                bytes: Some(pop),
                proved: true,
                claimed: false,
            };
        }
    }
    let word = u32::try_from(ctx.conv.word).unwrap_or(0);
    let (proto, stated) = reached.map_or((None, false), |at| {
        prototype_source(
            ctx.program,
            ctx.analysis,
            ctx.overlay,
            import_names(ctx),
            &ctx.imports.1,
            ctx.bitness,
            at,
        )
    });
    let bytes = match proto.map(|p| (p.pops, p)) {
        Some((Pops::Callee, p)) if bits32 => Some(u32::from(p.stack_params()) * word),
        Some((Pops::Callee | Pops::Caller, _)) => Some(0),
        Some((Pops::Unstated, _)) | None => (!bits32 || runtime_import(ctx, reached)).then_some(0),
    };
    PopEvidence {
        bytes,
        proved: false,
        claimed: bits32 && bytes.is_some() && stated,
    }
}

impl Exec<'_, '_> {
    /// Returns what a call pops: the bytes its callee is stated to pop
    /// ([`stated_pop`]), else the words the code after it shows
    /// ([`Exec::stack_after`]), whose arguments it records.
    ///
    /// A prototype stated for an import, by the project or a pack, is a
    /// claim the code can contradict. Where the code after the call shows
    /// another count ([`Popped::Shown`]), the code decides the stack and
    /// the call says the declaration is contradicted
    /// ([`Call::contradicted`]), so no block it sits in claims agreement
    /// with the binary. Where the code shows nothing, the stated pop
    /// stands. A library declaration and a function's own `ret` are not
    /// checked. The `ret` blames this call only when its pop is the one
    /// claim the stack there rests on: the call is in the function's entry
    /// block, no call before it in the block and none after it on the way
    /// to the `ret` pops a count its callee's own code does not prove
    /// ([`Popped::Shared`]). Elsewhere the blame cannot be pinned this
    /// cheaply, so the stated pop stands. The calling function's own
    /// signature is still discovered with the stated pop ([`stated_pop`]
    /// in `params`), so where the call is contradicted the signature may
    /// count parameters the text does not read.
    ///
    /// # Arguments
    ///
    /// * `instr` - The call.
    /// * `target` - The callee's entry, when the call names it.
    /// * `reached` - The callee's entry or the import slot the call goes
    ///   through.
    ///
    /// # Returns
    ///
    /// `(stated, read)`: the bytes the callee is stated to pop, or else the
    /// words the code reads it popping.
    pub(super) fn call_pops(
        &mut self,
        instr: &Instruction,
        target: Option<u64>,
        reached: Option<u64>,
    ) -> (Option<u32>, Option<u32>) {
        let PopEvidence {
            bytes: stated,
            proved,
            claimed,
        } = pop_evidence(self.ctx, target, reached);
        let alone = self.entry && !self.pop_unproved;
        self.pop_unproved |= !proved;
        let after = (stated.is_none() || claimed).then(|| self.stack_after(instr));
        let word = u32::try_from(self.ctx.conv.word).unwrap_or(4);
        match (stated, after) {
            (Some(bytes), Some((args, popped, Popped::Shown)))
                if alone && popped.saturating_mul(word) != bytes =>
            {
                self.stated_contradicted = true;
                self.set_args_pushed(args);
                (None, Some(popped))
            }
            (Some(bytes), _) => (Some(bytes), None),
            (None, Some((args, popped, _))) => {
                self.set_args_pushed(args);
                (None, Some(popped))
            }
            (None, None) => (None, None),
        }
    }

    /// Notes the type a declared callee whose result the text binds
    /// returns (its stated prototype's, else what declares the import it
    /// reaches), when the type is as wide as the word and no float: the
    /// variable holding only such results is declared of it
    /// ([`Ctx::result_types`]).
    ///
    /// # Arguments
    ///
    /// * `target` - The callee's entry when the call names a function.
    /// * `reached` - The callee's entry or the import slot the call goes
    ///   through.
    /// * `callee` - The callee as the call renders it.
    pub(in crate::analysis::decompile) fn note_result_type(
        &mut self,
        target: Option<u64>,
        reached: Option<u64>,
        callee: &str,
    ) {
        let word = u8::try_from(self.ctx.bitness).unwrap_or(64);
        let format = self.ctx.program.format;
        let Some((pass, group, spelled)) = target
            .and_then(|t| self.ctx.overlay.prototypes.get(&t))
            .map(Declared::Stated)
            .or_else(|| callee_declared(self.ctx, reached))
            .map(|d| {
                let pass = d.ret_pass(self.ctx.overlay, word, format);
                let typed =
                    pass.is_some_and(|p| p.bits(word) == word && !matches!(p, Pass::Float(_)));
                (
                    pass,
                    d.ret_group(),
                    typed.then(|| d.ret_type().into_owned()),
                )
            })
        else {
            return;
        };
        if let Some(group) = group {
            let bits = pass.map_or(word, |p| p.bits(word));
            let noted = (group, bits.max(8));
            let was = self.ctx.result_groups.insert(callee.to_owned(), noted);
            self.ctx.memo.results_replaced += usize::from(was.is_some_and(|w| w != noted));
        }
        if let Some(spelled) = spelled {
            let was = self
                .ctx
                .result_types
                .insert(callee.to_owned(), spelled.clone());
            self.ctx.memo.results_replaced += usize::from(was.is_some_and(|w| w != spelled));
        }
    }

    /// Renders one argument of a call; empty in the dataflow, which prints
    /// none.
    ///
    /// The text is the value the callee may read ([`Exec::cut_argument`]),
    /// `(x - y) & 0xffffffff` where a 32-bit write left what C computes in
    /// 64 bits. What C computes in `unsigned int` wraps as the write does
    /// and needs no cut. A fixed parameter converts it to its own type,
    /// which zero-extends. A variable argument keeps the type it is written
    /// in while `%llu` or `va_arg` may read 64 bits, so there it is widened:
    /// `(uint64_t)(x - y)`. A constant passed in 32 bits is those bits,
    /// `0xffffffff` for a `-1` a 32-bit move copied: `-1` is one with 64 set.
    ///
    /// # Arguments
    ///
    /// * `target` - The callee's entry when the call is direct, or the
    ///   import slot it calls through.
    /// * `at` - The argument's position from zero.
    /// * `e` - Its value.
    /// * `passed` - What of it the callee may read.
    /// * `held` - The register it is passed in, `None` for a stack word or a
    ///   32-bit register.
    pub(super) fn argument_text(
        &self,
        target: Option<u64>,
        at: usize,
        e: &Expr,
        passed: &Passed,
        held: Option<Key>,
    ) -> String {
        printed(self.emit, || {
            let names = self.names();
            let narrow = held.and_then(|k| self.env.narrow.get(&k));
            let wraps = narrow == Some(&32) && e.computes_uint32(&names);
            let bits = match passed {
                Passed::Cut(cut) if !wraps => return cut.render_argument(&names, 64),
                Passed::Low if matches!(e, Expr::Const(_)) => {
                    return mask(e.clone(), 0xffff_ffff).render_argument(&names, 64);
                }
                Passed::Whole if !wraps => 64,
                Passed::Whole | Passed::Cut(_) | Passed::Low => 32,
            };
            let text = e.render_argument(&names, bits);
            if !wraps || at < self.fixed_args(target) || text == e.render_argument(&names, 64) {
                text
            } else {
                format!("(uint64_t)({text})")
            }
        })
    }

    /// Returns how a call names an argument register no value is known for,
    /// and the value the call records.
    ///
    /// One the text declares as a whole vector hands over its lowest lane
    /// ([`Exec::handed_lane`]).
    ///
    /// # Arguments
    ///
    /// * `target` - The callee's entry when the call is direct, or the
    ///   import slot it calls through.
    /// * `r` - The register.
    pub(super) fn named_argument(&self, target: Option<u64>, r: Register) -> (String, Expr) {
        let (key, names) = (Key::Reg(r), self.names());
        match self.handed_lane(target, &Expr::Var(key), r) {
            Some(lane) => (
                printed(self.emit, || lane.render_argument(&names, 64)),
                lane,
            ),
            None => (printed(self.emit, || names.key(key)), Expr::Var(key)),
        }
    }

    /// Returns the lane a call hands over of a whole vector, which C would
    /// convert to the parameter's float: a register the text declares as one,
    /// or a scalar move into one not written out yet, `movsd(v, x)`.
    ///
    /// # Arguments
    ///
    /// * `target` - The callee's entry when the call is direct, or the
    ///   import slot it calls through.
    /// * `e` - The value held.
    /// * `r` - The register.
    ///
    /// # Returns
    ///
    /// The lane, as wide as the callee's declaration takes or, where that leaves
    /// the parameter open, its code certainly does ([`Exec::taken_width`]).
    /// Where nothing says, a register's is as wide as the scalar moved into it
    /// ([`Ctx::moved_ty`]). `None` for any other value, and for a pending move
    /// whose callee may read more: it is handed the whole vector.
    fn handed_lane(&self, target: Option<u64>, e: &Expr, r: Register) -> Option<Expr> {
        let named = match e {
            _ if !r.is_vector_register() => return None,
            Expr::Var(held) if self.declared_whole(e) => {
                Some(self.ctx.moved_ty.get(held).map_or(64, |ty| ty.bits()))
            }
            _ if float::moved_into(e).is_some() => None,
            _ => return None,
        };
        let bits = match self.declared_take(target, r) {
            Some(Take::Bits(bits @ ..=32)) => bits,
            Some(Take::Bits(_)) => 64,
            Some(Take::Truth) | None => {
                let taken = self.taken_width(target, r);
                let taken = taken.filter(|t| named.is_some() || !t.more);
                taken.map(|t| t.bits).or(named)?
            }
        };
        let held = match float::moved_into(e) {
            Some((lane, width)) if bits <= width && self.declared_whole(lane) => lane,
            _ => e,
        };
        let lane = float::moved_lane(held, bits);
        Some(lane.unwrap_or_else(|| float::first_lane(held.clone(), bits)))
    }

    /// Returns the width of the scalar a callee certainly takes in a vector
    /// register: the type a user gave the parameter says so, or without one that
    /// is known the code does ([`lanes::taken_width`]).
    ///
    /// # Arguments
    ///
    /// * `target` - The callee's entry when the call is direct.
    /// * `r` - The register.
    ///
    /// # Returns
    ///
    /// The scalar, or `None` where neither says.
    fn taken_width(&self, target: Option<u64>, r: Register) -> Option<Taken> {
        let ctx = &*self.ctx;
        let f = target.and_then(|t| ctx.analysis.function(t).filter(|f| f.entry == t))?;
        let typed = ctx.overlay.vars.get(&f.entry).filter(|_| ctx.bitness == 64);
        let given = typed.and_then(|vars| {
            let shape = callee_shape(ctx, f.entry)?;
            let at = shape.conv.param_pos(r, &shape.params)?;
            let var = vars.get(&VarKey::Param(u8::try_from(at).ok()?))?;
            let ty = var.ty.as_ref()?;
            ty.pass(&ctx.overlay.types, 64, ctx.program.format)
        });
        let bits = match given {
            Some(Pass::Float(bits)) => bits,
            Some(Pass::Int { .. } | Pass::Pointer | Pass::Void) => 64,
            None => {
                return lanes::taken_width(&f.blocks, f.entry, |va| ctx.decode(va), r, ctx.conv);
            }
        };
        Some(Taken { bits, more: false })
    }

    /// Returns what a call hands over of the value a register holds: a
    /// vector's lowest lane ([`Exec::handed_lane`]), or an integer cut to the
    /// 32 bits a write of that width left there.
    ///
    /// The register's upper half is clear while the value may borrow or
    /// carry into it.
    ///
    /// # Arguments
    ///
    /// * `target` - The callee's entry when the call is direct, or the
    ///   import slot it calls through.
    /// * `at` - The argument's position from zero.
    /// * `e` - The value held.
    /// * `held` - The register.
    ///
    /// # Returns
    ///
    /// [`Passed::Whole`] where the value fits 32 bits or this is the
    /// dataflow, which prints nothing. [`Passed::Low`] where the callee's
    /// declaration cuts it ([`Exec::declared_take`]), its body never reads
    /// more
    /// ([`Shape::reads_low_only`](crate::analysis::decompile::params::Shape::reads_low_only)),
    /// or it is a fixed argument read from a slot of 32 bits or fewer. A
    /// virtual call may run an override of the function it resolves to, so
    /// there no body proves anything.
    pub(super) fn cut_argument(
        &self,
        target: Option<u64>,
        at: usize,
        e: &Expr,
        held: Key,
    ) -> Passed {
        let Key::Reg(register) = held else {
            return Passed::Whole;
        };
        if self.emit
            && let Some(lane) = self.handed_lane(target, e, register)
        {
            return Passed::Cut(lane);
        }
        let low = self.emit
            && register.is_gpr()
            && self.kept_bits(held) == 32
            && known_bits(e) > 0xffff_ffff;
        if !low {
            return Passed::Whole;
        }
        let slot = matches!(e, Expr::Var(Key::Slot(o))
            if self.env.slot_bits.get(o).is_some_and(|b| *b <= 32));
        if slot && at < self.fixed_args(target) {
            return Passed::Low;
        }
        let body_reads_low = || {
            let direct = target.filter(|_| !self.indirect);
            let shape = direct.and_then(|t| callee_shape(self.ctx, t));
            shape.is_some_and(|s| s.reads_low_only(register))
        };
        let fits = match self.declared_take(target, register) {
            Some(Take::Truth) => false,
            Some(Take::Bits(..=32)) => true,
            Some(Take::Bits(_)) | None => body_reads_low(),
        };
        if fits {
            Passed::Low
        } else {
            Passed::Cut(mask(e.clone(), 0xffff_ffff))
        }
    }

    /// Returns what a call hands over of a stack word: the low 32 bits where
    /// a store of at most that width wrote it, for its upper half holds
    /// nothing a callee may rely on.
    ///
    /// # Arguments
    ///
    /// * `first` - The first argument's offset from the stack pointer.
    /// * `i` - The word's position from the first.
    pub(super) fn on_stack(&self, first: i64, i: i64) -> Passed {
        let place = self.env.sp.map(|sp| sp + first + i * self.ctx.conv.word);
        let stored = place.and_then(|at| self.env.slot_bits.get(&at));
        if self.ctx.bitness == 64 && stored.is_some_and(|bits| *bits <= 32) {
            Passed::Low
        } else {
            Passed::Whole
        }
    }

    /// Returns what declares a callee: an import's declaration
    /// ([`callee_declared`]), or the prototype stated for a function of the
    /// program's own.
    ///
    /// # Arguments
    ///
    /// * `reached` - The callee's entry or the import slot the call goes
    ///   through.
    fn declaration(&self, reached: Option<u64>) -> Option<Declared<'_>> {
        callee_declared(self.ctx, reached).or_else(|| {
            let stated = self.ctx.overlay.prototypes.get(&reached?)?;
            Some(Declared::Stated(stated))
        })
    }

    /// Returns what a callee's declaration makes of the argument in a
    /// register.
    ///
    /// # Arguments
    ///
    /// * `reached` - The callee's entry or the import slot the call goes
    ///   through.
    /// * `held` - The argument register.
    ///
    /// # Returns
    ///
    /// What the parameter takes, or `None` where nothing declares it or
    /// which one the register holds is not certain. A declaration that is
    /// not certain but lists a `bool`, or the signature the program's
    /// strings carry when it does, may mean this one.
    fn declared_take(&self, reached: Option<u64>, held: Register) -> Option<Take> {
        let t = reached?;
        let truth = |ty: &str| {
            let (base, stars) = typelib::base_of(ty);
            stars == 0 && matches!(base.as_str(), "bool" | "_Bool")
        };
        let Some(decl) = self.declaration(reached) else {
            let sig = self.ctx.analysis.function(t)?.signature.as_ref()?;
            return sig.params.iter().any(|ty| truth(ty)).then_some(Take::Truth);
        };
        let word = u8::try_from(self.ctx.bitness).ok()?;
        let types = decl.param_types();
        let (overlay, format) = (self.ctx.overlay, self.ctx.program.format);
        let Some(i) = self.declared_parameter(t, &decl, held) else {
            return types.iter().any(|ty| truth(ty)).then_some(Take::Truth);
        };
        if truth(types.get(i)?) {
            return Some(Take::Truth);
        }
        let passes = decl.passes(overlay, word, format);
        let pass = passes.get(i).copied().flatten()?;
        Some(Take::Bits(pass.bits(word)))
    }

    /// Returns the index of the declared parameter a register holds.
    ///
    /// The convention says which one it is ([`Conv::arg_reg`]): on System V
    /// a float before one leaves it the next integer register.
    ///
    /// # Arguments
    ///
    /// * `t` - The callee's entry or the import slot.
    /// * `decl` - What declares it.
    /// * `held` - The argument register.
    ///
    /// # Returns
    ///
    /// The index, or `None` where it is not certain: the declaration may
    /// leave out `this` or the address of the result, or the parameter is
    /// past those a float mask covers.
    fn declared_parameter(&self, t: u64, decl: &Declared<'_>, held: Register) -> Option<usize> {
        let program = self.ctx.program;
        let word = u8::try_from(self.ctx.bitness).ok()?;
        let (overlay, format) = (self.ctx.overlay, program.format);
        let sized = match decl {
            Declared::Stated(p) => {
                let ret = p.ret.as_ref();
                ret.is_none_or(|t| t.place(&overlay.types, word, format).is_some())
            }
            Declared::Library(_) => decl.ret_pass(overlay, word, format).is_some(),
        };
        if !sized {
            return None;
        }
        if self.may_omit_position(t, decl) {
            return None;
        }
        let places = decl.places(overlay, word, format);
        let masked = places.iter().zip(0..u8::BITS);
        let floats = masked
            .filter(|(pass, _)| matches!(pass, Some(Pass::Float(_))))
            .fold(0u8, |mask, (_, i)| mask | (1 << i));
        param_positions(&places, program.arch, format)
            .into_iter()
            .zip(0..u8::BITS)
            .map(|(placed, _)| placed)
            .find(|&(at, _)| self.ctx.conv.arg_reg(at, floats) == Some(held))
            .map(|(_, i)| i)
    }

    /// Tells whether a declaration may leave out a position the call fills.
    ///
    /// A prototype stated for what a qualified name says may be a method
    /// does, unless it lists `this` first, and so does one whose function
    /// reads more positions than it lists.
    ///
    /// # Arguments
    ///
    /// * `t` - The callee's entry or the import slot.
    /// * `decl` - What declares it.
    fn may_omit_position(&self, t: u64, decl: &Declared<'_>) -> bool {
        let Declared::Stated(proto) = decl else {
            return false;
        };
        let analysis = self.ctx.analysis;
        let known = import_raw(analysis, import_names(self.ctx), t)
            .map(crate::analysis::bare_name)
            .or_else(|| analysis.function(t)?.name.as_deref());
        let given = self.ctx.overlay.names.get(&t).map(String::as_str);
        let qualified = [known, given]
            .into_iter()
            .flatten()
            .any(|n| n.starts_with('?') || n.starts_with("_ZN") || n.contains("::"));
        let lists_this = proto.params.first().is_some_and(|p| p.name == "this");
        qualified && !lists_this
            || callee_shape(self.ctx, t).is_some_and(|s| s.stated_short.is_some())
    }

    /// Returns how many arguments a call passes before the variable ones,
    /// `usize::MAX` when the callee is not known to take any of those.
    ///
    /// A `printf` whose format is a literal counts as variadic here, though
    /// [`Exec::callee_prototype`] states what that format takes.
    ///
    /// # Arguments
    ///
    /// * `target` - The callee's entry when the call is direct, or the
    ///   import slot it calls through.
    fn fixed_args(&self, target: Option<u64>) -> usize {
        let fixed = match import_prototype(self.ctx, target) {
            Some(p) => p
                .variadic
                .then(|| usize::from(p.params) + usize::from(p.this)),
            None => target
                .and_then(|t| self.ctx.memo.arity(t))
                .and_then(|(count, _, variadic)| variadic.then_some(count)),
        };
        fixed.unwrap_or(usize::MAX)
    }

    /// Renders a call's constant arguments by what the callee's declaration
    /// says they are ([`Exec::declaration`]).
    ///
    /// A parameter that takes a constant group names its value by the group
    /// ([`typelib::render`]), at the width the parameter's type passes; a
    /// pointer parameter passed zero is `NULL`, a `REFIID` or `GUID *`
    /// passed an address in a read-only section keeps the address and
    /// names the IID or spells the GUID in a comment ([`spelled_guid`]; an
    /// SDK IID at its one home is already `&IID_<Name>`), and a signed one
    /// passed a
    /// small negative value at its width is that negative number (`-1` for
    /// an `int` set as `0xffffffff`). Only bare numbers change:
    /// an expression, a string or a named global stays as it was. The value
    /// the call is recorded with is the number, which is what the check
    /// against the binary compares; the name is its spelling.
    ///
    /// Of a function of the program's own only the negative number is spelled,
    /// and none where the text leaves it undeclared ([`implementation_named`])
    /// or a position may be left out of its prototype.
    ///
    /// # Arguments
    ///
    /// * `reached` - The callee's entry or the import slot the call goes
    ///   through.
    /// * `args` - The rendered arguments, in order.
    pub(in crate::analysis::decompile) fn name_arguments(
        &self,
        reached: Option<u64>,
        args: &mut [String],
    ) {
        let Some(decl) = self.declaration(reached) else {
            return;
        };
        let (analysis, overlay) = (self.ctx.analysis, self.ctx.overlay);
        let own = reached.filter(|&t| import_raw(analysis, import_names(self.ctx), t).is_none());
        if own.is_some_and(|t| {
            implementation_named(&name_of(analysis, overlay, t), self.ctx.program.format)
                || self.may_omit_position(t, &decl)
        }) {
            return;
        }
        let word = u8::try_from(self.ctx.bitness).unwrap_or(64);
        let format = self.ctx.program.format;
        let passes = decl.passes(self.ctx.overlay, word, format);
        let places = decl.places(self.ctx.overlay, word, format);
        let types = decl.param_types();
        for (at, i) in param_positions(&places, self.ctx.program.arch, format) {
            let Some(arg) = args.get_mut(at) else {
                continue;
            };
            let Some(v) = arg_value(arg) else {
                continue;
            };
            let pass = passes.get(i).copied().flatten();
            let guid = types.get(i).is_some_and(|t| sdk::guid_pointer(t));
            if own.is_none()
                && types.get(i).is_some_and(|ty| ty == "NTSTATUS")
                && let Some(status) = crate::winconst::name(v).filter(|s| s.starts_with("STATUS_"))
            {
                *arg = status.to_owned();
                continue;
            }
            let named = match (decl.group(i).and_then(typelib::group), pass) {
                (Some(g), _) => typelib::render(g, v, pass.map_or(word, |p| p.bits(word)).max(8)),
                (None, Some(Pass::Pointer)) if own.is_some() => None,
                (None, Some(Pass::Pointer)) if v == 0 => Some("NULL".to_owned()),
                (None, Some(Pass::Pointer)) if guid => {
                    spelled_guid(self.ctx.program, self.ctx.analysis, v)
                }
                (None, Some(Pass::Int { bits, signed: true })) => negative(v, bits),
                (None, _) => None,
            };
            if let Some(text) = named {
                *arg = text;
            }
        }
    }
}

#[cfg(test)]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
mod many_thunks;

#[cfg(test)]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
mod tests {
    use std::collections::BTreeMap;

    use super::{Returns, arg_value, negative, param_positions, stated_prototype};
    use crate::analysis::protos::Proto;
    use crate::analysis::prototypes::{Pops, msvc_prototype};
    use crate::analysis::typelib::{self, Pass};
    use crate::program::{Arch, BinaryFormat};

    /// Returns the positions `param_positions` gives parameters typed
    /// `types` on `arch` in `format`.
    ///
    /// # Arguments
    ///
    /// * `types` - The parameter types, in order.
    /// * `arch` - The calling code's architecture.
    /// * `format` - The calling binary's format.
    fn positions(types: &[&'static str], arch: Arch, format: BinaryFormat) -> Vec<usize> {
        let word = if matches!(arch, Arch::X86 | Arch::Arm | Arch::RiscV32) {
            32
        } else {
            64
        };
        let passes: Vec<Option<Pass>> = types
            .iter()
            .map(|ty| typelib::pass_of(ty, word, format))
            .collect();
        param_positions(&passes, arch, format)
            .into_iter()
            .map(|(at, _)| at)
            .collect()
    }

    /// The sizes stated for a class passed by value say what a callee whose
    /// mangled name pops it pops.
    #[test]
    fn a_stated_class_by_value_says_how_much_the_callee_pops() {
        let base = msvc_prototype("?bar@@YGXUtag@@@Z", 32);
        assert_eq!(base.map(|p| p.pops), Some(Pops::Unstated));
        let stated = Proto::parse("void bar(int lo, int hi)").expect("a prototype");
        let p = stated_prototype(&stated, &BTreeMap::new(), 32, BinaryFormat::Pe, base);
        assert_eq!(
            p.map(|p| (p.pops, p.stack_params())),
            Some((Pops::Callee, 2))
        );
    }

    /// On Microsoft x64 a structure by value takes one slot like any other
    /// parameter; System V may split one over two, so pairing stops there.
    #[test]
    fn a_structure_by_value_takes_one_slot_only_on_microsoft_x64() {
        let types = ["CLSID", "REFIID", "void **"];
        assert_eq!(positions(&types, Arch::X86_64, BinaryFormat::Pe), [0, 1, 2]);
        assert_eq!(
            positions(&types, Arch::X86_64, BinaryFormat::Raw),
            [0, 1, 2]
        );
        assert_eq!(
            positions(&types, Arch::X86_64, BinaryFormat::Elf),
            [0usize; 0]
        );
    }

    /// On ARM32 a 64-bit integer starts at an even slot and takes two.
    ///
    /// AAPCS pairs registers and aligns the stack; 32-bit x86 counts the
    /// same declaration in plain stack words. A float there stops the
    /// pairing, as RV32 does at the 64-bit integer.
    #[test]
    fn a_64_bit_integer_takes_an_even_pair_on_arm32() {
        let types = ["int", "ULONGLONG", "const GUID *"];
        assert_eq!(positions(&types, Arch::Arm, BinaryFormat::Pe), [0, 2, 4]);
        assert_eq!(positions(&types, Arch::X86, BinaryFormat::Pe), [0, 1, 3]);
        assert_eq!(positions(&types, Arch::RiscV32, BinaryFormat::Elf), [0]);
        let floats = ["int", "double", "int"];
        assert_eq!(positions(&floats, Arch::Arm, BinaryFormat::Pe), [0]);
    }

    /// A name an ELF's system does not have takes its place as the narrow
    /// integer it is elsewhere, so the parameters after it keep theirs and a
    /// callee that pops says how much. Its width stays unknown.
    #[test]
    fn a_name_of_another_system_keeps_its_place() {
        use super::{Declared, Pops, counts_on, stated_prototype};
        use crate::analysis::Overlay;
        use crate::analysis::protos::Proto;
        let (o, elf) = (Overlay::default(), BinaryFormat::Elf);
        let narrow = |arch| {
            let mut p = crate::program::Program::raw(vec![0; 4], arch, 0, None, Vec::new());
            p.format = elf;
            p
        };
        for ty in ["BYTE", "WORD", "wchar_t"] {
            let stated = format!("int __stdcall Foo({ty} b, char *s)");
            let proto = Proto::parse(&stated).expect("a prototype");
            for arch in [Arch::Arm, Arch::RiscV32] {
                assert!(counts_on(&proto, &o, &narrow(arch)), "{ty} {arch:?}");
            }
            let popped = stated_prototype(&proto, &o.types, 32, elf, None).expect("counted");
            assert_eq!((popped.params, popped.pops), (2, Pops::Callee), "{ty}");
            let declared = Declared::Stated(&proto);
            assert_eq!(declared.passes(&o, 32, elf), [None, Some(Pass::Pointer)]);
            let places = declared.places(&o, 32, elf);
            assert_eq!(param_positions(&places, Arch::X86, elf), [(0, 0), (1, 1)]);
        }
        let wide = Proto::parse("int Foo(uint64_t b)").expect("a prototype");
        assert!(!counts_on(&wide, &o, &narrow(Arch::Arm)));
        let unknown = Proto::parse("int __stdcall Foo(Mystery b)").expect("a prototype");
        let popped = stated_prototype(&unknown, &o.types, 32, elf, None).expect("counted");
        assert_eq!(popped.pops, Pops::Unstated);
    }

    /// Arguments read back as the renderer writes numbers; anything else
    /// is no constant.
    #[test]
    fn arguments_read_back_as_numbers() {
        assert_eq!(arg_value("3"), Some(3));
        assert_eq!(arg_value("0x80000000"), Some(0x8000_0000));
        assert_eq!(arg_value("-1"), Some(u64::MAX));
        assert_eq!(arg_value("-0x10"), Some(0u64.wrapping_sub(0x10)));
        assert_eq!(arg_value("rax"), None);
        assert_eq!(arg_value("L\"x\""), None);
        assert_eq!(arg_value("0x"), None);
    }

    /// A signed parameter's small negative value reads as negative at its
    /// width; a positive one, or a large magnitude, does not.
    #[test]
    fn signed_values_read_as_negative_at_their_width() {
        assert_eq!(negative(0xffff_ffff, 32).as_deref(), Some("-1"));
        assert_eq!(negative(u64::MAX, 32).as_deref(), Some("-1"));
        assert_eq!(negative(0xffff_fff6, 32).as_deref(), Some("-10"));
        assert_eq!(negative(0x7fff_ffff, 32), None);
        assert_eq!(negative(0x8000_0000, 32), None);
        assert_eq!(negative(u64::MAX, 64).as_deref(), Some("-1"));
        assert_eq!(negative(0xff, 8).as_deref(), Some("-1"));
    }

    /// A declared result narrows what the code reads, and says when the
    /// code reads a register the declaration rules out.
    #[test]
    fn a_declared_result_narrows_the_reads() {
        assert_eq!(Returns::of(Some(Pass::Void), 64), Returns::Nothing);
        assert_eq!(Returns::of(Some(Pass::Pointer), 32), Returns::Int(32));
        assert_eq!(Returns::of(None, 64), Returns::Int(64));
        assert_eq!(Returns::Nothing.filter(false, true), (false, false, true));
        assert_eq!(Returns::Nothing.filter(false, false), (false, false, false));
        assert_eq!(Returns::Int(32).filter(true, false), (true, false, false));
        assert_eq!(Returns::Int(32).filter(false, true), (false, false, true));
        assert_eq!(Returns::Float(64).filter(false, true), (false, true, false));
        assert_eq!(Returns::Float(64).filter(true, false), (false, false, true));
    }

    /// Returns an x86-64 PE image of `bytes`, its code at 0x401000 and its
    /// data page at `slot`, importing `import` at `slot`.
    ///
    /// # Arguments
    ///
    /// * `bytes` - The image: 0x1000 bytes of code, then the data page.
    /// * `slot` - The data page's address and the import's slot.
    /// * `import` - The import's symbol name, `<module>!<name>`.
    fn importing(bytes: Vec<u8>, slot: u64, import: &str) -> crate::program::Program {
        use crate::program::{Program, Section, Symbol, SymbolKind};
        let mut p = Program::raw(
            bytes,
            Arch::X86_64,
            0x40_0000,
            Some(0x40_1000),
            vec![
                Section::mapped(".text", 0x40_1000, 0, 0x1000, false, true),
                Section::mapped(".rdata", slot, 0x1000, 0x1000, false, false),
            ],
        );
        p.format = BinaryFormat::Pe;
        p.symbols = vec![Symbol {
            name: import.to_owned(),
            addr: slot,
            kind: SymbolKind::Import,
        }];
        p
    }

    /// An import's declaration reads the prototype stated at its slot by
    /// key, so an edit of that prototype lets go of exactly the results
    /// that read it.
    #[test]
    fn a_stated_import_prototype_is_read_by_key() {
        use crate::analysis::protos::Proto;
        use crate::analysis::reads::{Field, recording};
        use crate::analysis::{Analysis, Overlay};
        let slot = 0x40_2000;
        let p = importing(vec![0xc3; 0x2000], slot, "fake.dll!Foo");
        let a = Analysis::compute(&p);
        let names = super::import_tables(&p, &a);
        let mut o = Overlay::default();
        o.prototypes
            .insert(slot, Proto::parse("int Foo(int a)").expect("a prototype"));
        let (stated, read) = recording(|| {
            matches!(
                super::declared_at(&p, &a, &o, &names, &super::ImportsStated::default(), slot),
                Some(super::Declared::Stated(_))
            )
        });
        assert!(stated);
        assert_eq!(read.keys().collect::<Vec<_>>(), [(Field::Prototypes, slot)]);
        assert!(!read.whole(Field::Prototypes));
    }

    /// A call to an import the type library declares, with nothing stated,
    /// reads none of the user types: an edit of a type lets go of no text
    /// that only calls the SDK.
    #[test]
    fn a_library_call_reads_no_user_types() {
        use crate::analysis::reads::{Field, recording};
        use crate::analysis::{Analysis, Overlay};
        let slot = 0x40_2000;
        let mut bytes = vec![0u8; 0x2000];
        let code = [
            0x48, 0x83, 0xec, 0x28, // ASM: sub rsp,0x28
            0xb9, 0x64, 0x00, 0x00, 0x00, // ASM: mov ecx,100
            0xff, 0x15, 0xf1, 0x0f, 0x00, 0x00, // ASM: call [rip+0xff1]
            0x48, 0x83, 0xc4, 0x28, // ASM: add rsp,0x28
            0xc3, // ASM: ret
        ];
        bytes[..code.len()].copy_from_slice(&code);
        let p = importing(bytes, slot, "KERNEL32.dll!Sleep");
        let a = Analysis::compute(&p);
        let o = Overlay::default();
        let (text, read) = recording(|| {
            crate::analysis::decompile::decompile(&p, &a, &o, 0x40_1000).expect("decompiles")
        });
        assert!(text.contains("Sleep(100);"), "{text}");
        assert!(!read.whole(Field::Types), "{text}");
    }
}
