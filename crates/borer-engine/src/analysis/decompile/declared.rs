//! What an agent's stated prototypes and variables
//! ([`Overlay::prototypes`], [`Overlay::vars`]) give a decompilation.
//!
//! They feed the path debug information feeds, ahead of it: the parameter
//! names and types the signature and the body render, the names of stack
//! locals, the fields read through a typed pointer, and the declared type
//! of a local. A stated prototype is a claim the binary may contradict, and
//! where it does the header says how ([`contradictions`]).

use std::borrow::Cow;

use super::places::Parts;
use super::*;
use crate::analysis::protos::{CType, Proto, Var, VarKey, frame_base, slot_words, unnamed_param};
use crate::dwarf::Parameter;
use crate::program::Arch;

/// What a function's code shows that its text alone does not say, which
/// the finishing passes read.
#[derive(Debug, Default, Clone)]
pub(crate) struct Shown {
    /// The signature's parameters, by place, the code shows to be a whole
    /// machine word ([`wide_params`]), which no narrow use makes narrower.
    pub(crate) wide: BTreeSet<usize>,
    /// The names a reader the text does not show sees.
    pub(crate) seen: Seen,
    /// How the body reads the fields it names.
    pub(crate) fields: FieldReads,
    /// The stack slots other variables of the text hold, by where they are.
    pub(crate) parts: Parts,
}

impl Shown {
    /// Returns the heap bytes it holds.
    pub(crate) fn bytes(&self) -> usize {
        self.wide.len() * size_of::<usize>()
            + name_bytes(self.seen.all.iter().chain(&self.seen.returned))
            + self.fields.bytes()
            + self.parts.bytes()
    }
}

/// The names a reader the text does not show sees.
#[derive(Debug, Default, Clone)]
pub(crate) struct Seen {
    /// Every one: [`Self::returned`], and what an instruction left as
    /// `/* asm */` reads.
    pub(crate) all: BTreeSet<String>,
    /// Those read once the function returned: each global's the text reads or
    /// writes, and the register a second result comes back in.
    pub(crate) returned: BTreeSet<String>,
}

/// Returns what a reader outside the function sees of its registers and
/// globals.
///
/// The register a second result comes back in is first, where the cleanup
/// keeps it live at a `return`. The names are [`Shown::seen`]: each global
/// the lift read or wrote, whatever its spelling, an import's and a TLS
/// slot's included, the second result's register whenever the function
/// hands one back, though its `return` lines do not name it, and each
/// variable an assembly line reads, though the line need not name it.
///
/// # Arguments
///
/// * `ctx` - The lift's context, for the globals and their names.
/// * `f` - The function, for whether it hands a second result back.
/// * `bitness` - The image's word in bits.
/// * `second` - The register a second result comes back in.
pub(super) fn outside<'s>(
    ctx: &Ctx<'_>,
    f: &Function,
    bitness: u32,
    second: &'s str,
) -> (Option<&'s str>, Seen) {
    let live = ctx.ret_rdx || (bitness == 32 && f.hands_back_rdx);
    let names = ctx.names();
    let returned: BTreeSet<String> = ctx
        .globals
        .iter()
        .map(|(a, ty)| names.key(Key::Global(*a, *ty)))
        .chain(f.hands_back_rdx.then(|| second.to_owned()))
        .collect();
    let mut all = returned.clone();
    all.extend(ctx.memo.asm_reads.iter().map(|k| names.key(*k)));
    (live.then_some(second), Seen { all, returned })
}

/// What a function's text names its parameters and stack locals by.
#[derive(Debug, Default, Clone)]
pub(super) struct Variables {
    /// The parameters, in order ([`params()`]), each name as the text prints
    /// it.
    pub(super) params: Vec<Parameter>,
    /// The stack locals, as slot offset to the name the text prints
    /// ([`locals`]).
    pub(super) locals: BTreeMap<i64, String>,
    /// What tells them from the function's globals.
    beside: std::sync::Arc<Beside>,
}

impl Variables {
    /// Reads the names stated and recorded for a function's variables, as the
    /// text prints them ([`variable_name`]) where
    /// it calls no parameter `result` ([`Self::beside_result`]).
    ///
    /// # Arguments
    ///
    /// * `program` - The loaded image.
    /// * `entry` - The function.
    /// * `proto` - The prototype stated for the function, if any.
    /// * `debug` - What the debug information records for it, if anything.
    /// * `vars` - The variables stated in it, if any.
    /// * `beside` - What tells them from the function's globals.
    pub(super) fn of(
        program: &Program,
        entry: u64,
        proto: Option<&Proto>,
        debug: Option<&crate::dwarf::Subprogram>,
        vars: Option<&BTreeMap<VarKey, Var>>,
        beside: std::sync::Arc<Beside>,
    ) -> Self {
        let mut params = params(proto, debug, vars);
        let mut locals = locals(proto, debug, vars);
        let print = |name: &mut String, own: &str| {
            *name = variable_name(program.arch, name, own, &beside, || false).into_owned();
        };
        for (i, p) in params.iter_mut().enumerate() {
            print(&mut p.name, &unnamed_param(i));
        }
        let (word, shadow, frame) = slot_words(program, entry);
        for (off, name) in &mut locals {
            print(name, &VarKey::Slot(*off).spell(word, shadow, frame));
        }
        Self {
            params,
            locals,
            beside,
        }
    }

    /// Tells a variable called `result` apart from the address of the
    /// function's result, which the text calls so.
    ///
    /// # Arguments
    ///
    /// * `arch` - What the code runs on.
    pub(super) fn beside_result(&mut self, arch: Arch) {
        let params = self.params.iter_mut().map(|p| &mut p.name);
        for name in params.chain(self.locals.values_mut()) {
            if name == "result" {
                *name = self.beside.clear(apart(arch, "result".into())).into_owned();
            }
        }
    }
}

/// How many `_` tell a function's variables from the globals it refers to,
/// for each word one of each is printed by.
///
/// The variables make way, since a global goes by one name in every function
/// and is looked up by it. `void set(int count)` that stores to a global
/// `count` prints `void set(int count_)` and `count = count_;`.
#[derive(Debug, Default)]
pub(crate) struct Beside {
    /// The `_` to add, by the printed name without the ones it ends in.
    ///
    /// They are one more than any of the function's globals of that word ends
    /// in, and every variable of the word takes them, so none meets a global
    /// and no two that differ become one.
    added: BTreeMap<String, usize>,
}

impl Beside {
    /// Works out what tells the variables of a function from its globals,
    /// once for the names in force.
    ///
    /// The globals are the ones an instruction of the function is known to
    /// refer to ([`Analysis::refs_from`]). They are looked at only where
    /// something names a variable.
    ///
    /// # Arguments
    ///
    /// * `program` - The loaded image.
    /// * `analysis` - Its analysis.
    /// * `overlay` - Names in force.
    /// * `entry` - The function.
    /// * `debug` - What the debug information records for it, if anything.
    pub(crate) fn of(
        program: &Program,
        analysis: &Analysis,
        overlay: &Overlay,
        entry: u64,
        debug: Option<&crate::dwarf::Subprogram>,
    ) -> std::sync::Arc<Self> {
        let stated = overlay.prototypes.get(&entry);
        let vars = overlay.vars.get(&entry);
        let unnamed = stated.is_none() && vars.is_none() && debug.is_none();
        if unnamed || !analysis.refs_by_function.contains_key(&entry) {
            return std::sync::Arc::default();
        }
        let build = || {
            let mut plain = Variables::of(
                program,
                entry,
                stated,
                debug,
                vars,
                std::sync::Arc::default(),
            );
            plain.beside_result(program.arch);
            let params = plain.params.iter().map(|p| p.name.as_str());
            let variables: BTreeSet<&str> = params
                .chain(plain.locals.values().map(String::as_str))
                .filter(|n| !n.is_empty())
                .collect();
            if variables.is_empty() {
                return Self::default();
            }
            let refs = analysis.refs_from(entry).into_iter();
            let targets: BTreeSet<u64> = refs
                .map(|(target, _)| target)
                .filter(|target| analysis.function(*target).is_none())
                .collect();
            let names = sites::standalone_names(program, analysis, overlay, entry);
            let globals = targets.iter().flat_map(|at| names.global_spellings(*at));
            Self::between(&variables, &globals.collect())
        };
        let weigh = |made: &Self| -> usize { made.added.keys().map(String::capacity).sum() };
        analysis.derived.get_or_build_item(
            "beside_globals",
            overlay.fingerprint(),
            entry,
            build,
            weigh,
        )
    }

    /// Works out what tells variables from globals, both as printed.
    ///
    /// # Arguments
    ///
    /// * `variables` - The variables' names.
    /// * `globals` - The globals' names.
    fn between(variables: &BTreeSet<&str>, globals: &BTreeSet<String>) -> Self {
        let mut added: BTreeMap<String, usize> = globals
            .iter()
            .filter(|n| variables.contains(n.as_str()))
            .map(|n| (n.trim_end_matches('_').to_owned(), 0))
            .collect();
        for name in globals {
            let word = name.trim_end_matches('_');
            if let Some(most) = added.get_mut(word) {
                *most = (*most).max(name.len() - word.len() + 1);
            }
        }
        Self { added }
    }

    /// Tells whether a variable of this name makes way for a global.
    ///
    /// # Arguments
    ///
    /// * `name` - The name.
    pub(crate) fn moves(&self, name: &str) -> bool {
        !name.is_empty() && self.added.contains_key(name.trim_end_matches('_'))
    }

    /// Returns a variable's name as the text prints it, told from the
    /// function's globals.
    ///
    /// # Arguments
    ///
    /// * `name` - The name, clear of every other variable's.
    pub(super) fn clear<'n>(&self, name: Cow<'n, str>) -> Cow<'n, str> {
        match self.added.get(name.trim_end_matches('_')) {
            Some(&more) if !name.is_empty() => Cow::Owned(format!("{name}{}", "_".repeat(more))),
            Some(_) | None => name,
        }
    }
}

/// The parameters a function's text names, in order: a stated prototype's,
/// else the debug information's, each stated variable's name and type over
/// its position.
///
/// # Arguments
///
/// * `proto` - The prototype stated for the function, if any.
/// * `debug` - What the debug information records for it, if anything.
/// * `vars` - The variables stated in it, if any.
fn params(
    proto: Option<&Proto>,
    debug: Option<&crate::dwarf::Subprogram>,
    vars: Option<&BTreeMap<VarKey, Var>>,
) -> Vec<Parameter> {
    let mut out: Vec<Parameter> = match proto {
        Some(p) => p
            .params
            .iter()
            .map(|q| Parameter {
                name: q.name.clone(),
                type_name: Some(q.ty.spell()),
            })
            .collect(),
        None => debug.map_or_default(|d| d.parameters.clone()),
    };
    for (key, var) in vars.into_iter().flatten() {
        let VarKey::Param(i) = *key else {
            continue;
        };
        let i = usize::from(i);
        if out.len() <= i {
            out.resize(
                i + 1,
                Parameter {
                    name: String::new(),
                    type_name: None,
                },
            );
        }
        if let Some(slot) = out.get_mut(i) {
            slot.name.clone_from(&var.name);
            if let Some(ty) = &var.ty {
                slot.type_name = Some(ty.spell());
            }
        }
    }
    out
}

/// Returns the variables of a function a statement or its stated prototype
/// names, each with that name.
///
/// A parameter both name goes by the statement's name alone.
///
/// # Arguments
///
/// * `proto` - The prototype stated for the function, if any.
/// * `vars` - The variables stated in it, if any.
pub(crate) fn stated_names<'a>(
    proto: Option<&'a Proto>,
    vars: Option<&'a BTreeMap<VarKey, Var>>,
) -> Vec<(VarKey, &'a str)> {
    let listed = (0..=u8::MAX)
        .zip(proto.into_iter().flat_map(|q| &q.params))
        .map(|(i, q)| (VarKey::Param(i), q.name.as_str()))
        .filter(|(key, _)| !vars.is_some_and(|vs| vs.contains_key(key)));
    let named = vars.into_iter().flatten();
    named
        .map(|(key, var)| (*key, var.name.as_str()))
        .chain(listed)
        .filter(|(_, name)| !name.is_empty())
        .collect()
}

/// The stack locals a function's text names, by slot offset: the debug
/// information's, each stated variable's name over its slot.
///
/// A name the debug information gives a local makes way for the variable
/// stated by it ([`stated_names`]), and the local goes by its slot.
///
/// # Arguments
///
/// * `proto` - The prototype stated for the function, if any.
/// * `debug` - What the debug information records for the function.
/// * `vars` - The variables stated in it.
fn locals(
    proto: Option<&Proto>,
    debug: Option<&crate::dwarf::Subprogram>,
    vars: Option<&BTreeMap<VarKey, Var>>,
) -> BTreeMap<i64, String> {
    let mut out = debug.map_or_default(|d| d.locals.clone());
    if !out.is_empty() {
        let stated: BTreeSet<&str> = stated_names(proto, vars)
            .into_iter()
            .map(|(_, name)| name)
            .collect();
        out.retain(|_, n| !stated.contains(n.as_str()));
    }
    for (key, var) in vars.into_iter().flatten() {
        if let VarKey::Slot(off) = *key {
            out.retain(|_, n| *n != var.name);
            out.insert(off, var.name.clone());
        }
    }
    out
}

/// The type each stack slot stated with one is declared as.
///
/// Only where the type is as wide as the slot's declaration: a narrower or
/// wider type would state a width the code does not read, so it is left
/// to the lifting's own.
///
/// # Arguments
///
/// * `overlay` - The overlay, for its user types and the function's
///   variables.
/// * `entry` - The function.
/// * `declared` - The slots the lifting declares, with their types.
/// * `word` - The machine word in bits.
/// * `format` - The binary's format.
pub(super) fn slot_types(
    overlay: &Overlay,
    entry: u64,
    declared: &BTreeMap<Key, Ty>,
    word: u8,
    format: crate::program::BinaryFormat,
) -> BTreeMap<i64, String> {
    overlay
        .vars
        .get(&entry)
        .into_iter()
        .flatten()
        .filter_map(|(key, var)| {
            let VarKey::Slot(off) = *key else {
                return None;
            };
            let ty = var.ty.as_ref()?;
            let bits = ty.pass(&overlay.types, word, format)?.bits(word);
            (declared.get(&Key::Slot(off)).map(|t| t.bits()) == Some(bits))
                .then(|| (off, ty.spell()))
        })
        .collect()
}

/// Returns the declared stack slots with their types, by frame offset.
///
/// # Arguments
///
/// * `declared` - The variables the lifting declares, with their types.
pub(super) fn declared_slots(declared: &BTreeMap<Key, Ty>) -> impl Iterator<Item = (i64, Ty)> {
    declared.iter().filter_map(|(k, ty)| match k {
        Key::Slot(off) => Some((*off, *ty)),
        Key::Reg(_)
        | Key::Global(..)
        | Key::Tmp(_)
        | Key::Param(_)
        | Key::A64(_)
        | Key::A32(_)
        | Key::Rv(_) => None,
    })
}

/// A stack slot: its frame offset, its type and its name.
pub(super) type NamedSlot = (i64, Ty, String);

/// Returns the slot at an offset no access declares.
///
/// Nothing says how long a slot is that the text only takes the address of:
/// it is the byte there.
///
/// # Arguments
///
/// * `off` - The frame offset.
/// * `declared` - The variables the lifting declares, with their types.
/// * `names` - The name resolver.
///
/// # Returns
///
/// The slot, or `None` when it is declared or a parameter.
fn undeclared(off: i64, declared: &BTreeMap<Key, Ty>, names: &Names<'_>) -> Option<NamedSlot> {
    (!declared.contains_key(&Key::Slot(off)) && names.stack_param(off).is_none())
        .then(|| (off, Ty::U8, names.slot(off)))
}

/// Returns the stack slots a body may name: the declared ones, and those the
/// user or the debug information named.
///
/// # Arguments
///
/// * `declared` - The variables the lifting declares, with their types.
/// * `names` - The name resolver.
pub(super) fn known_slots(declared: &BTreeMap<Key, Ty>, names: &Names<'_>) -> Vec<NamedSlot> {
    let named = names.vars.locals.keys();
    declared_slots(declared)
        .map(|(off, ty)| (off, ty, names.slot(off)))
        .chain(named.filter_map(|off| undeclared(*off, declared, names)))
        .collect()
}

/// Adds the slots a body names by their offset alone to those known, and
/// puts them in order.
///
/// # Arguments
///
/// * `slots` - The slots known ([`known_slots`]).
/// * `words` - The words of the body.
/// * `declared` - The variables the lifting declares, with their types.
/// * `names` - The name resolver.
pub(super) fn with_unnamed<'w>(
    mut slots: Vec<NamedSlot>,
    words: impl Iterator<Item = &'w str>,
    declared: &BTreeMap<Key, Ty>,
    names: &Names<'_>,
) -> Vec<NamedSlot> {
    let known: BTreeSet<i64> = slots.iter().map(|(off, ..)| *off).collect();
    let word = if names.first_stack == 0 {
        0
    } else {
        names.word
    };
    let frame = frame_base(names.program);
    let unnamed = words.filter(|word| is_scratch_slot(word));
    slots.extend(unnamed.filter_map(|spelled| {
        let Ok(VarKey::Slot(off)) = VarKey::parse(spelled, word, frame) else {
            return None;
        };
        undeclared(off, declared, names)
            .filter(|(.., name)| name == spelled && !known.contains(&off))
    }));
    slots.sort_unstable_by_key(|(off, ..)| *off);
    slots
}

/// Returns the stack slots a body names, by frame offset.
///
/// # Arguments
///
/// * `slots` - The slots known ([`known_slots`]).
/// * `used` - The words of the body, the names of those slots among them.
/// * `declared` - The variables the lifting declares, with their types.
/// * `names` - The name resolver.
pub(super) fn named_slots(
    mut slots: Vec<NamedSlot>,
    used: &BTreeSet<&str>,
    declared: &BTreeMap<Key, Ty>,
    names: &Names<'_>,
) -> Vec<NamedSlot> {
    slots.retain(|(.., name)| used.contains(name.as_str()));
    with_unnamed(slots, used.iter().copied(), declared, names)
}

/// The typed pointers among a function's parameters and locals, with the
/// fields of the user struct each points at: what the text names the
/// fields read through them by (`p->hp`).
///
/// A stated variable's type comes first, then the stated prototype's. A
/// `u8[16]` field is named here too ([`sixteen_byte_fields`]), and only
/// here: a global, or a pointer a debug type types, reads it as it did.
///
/// # Arguments
///
/// * `overlay` - The overlay, for its user types, prototypes and variables.
/// * `entry` - The function.
/// * `names` - The name resolver, for each variable's rendered name.
/// * `word` - The image's pointer width in bytes (4 or 8).
pub(super) fn typed_pointers(
    overlay: &Overlay,
    entry: u64,
    names: &Names<'_>,
    word: u64,
) -> Vec<(String, TypedFields)> {
    let mut out: Vec<(String, TypedFields)> = Vec::new();
    let mut add = |var: String, ty: &CType| {
        let Some(s) = ty.pointee(&overlay.types) else {
            return;
        };
        let mut fields = struct_fields(&overlay.types, s, word);
        fields.extend(sixteen_byte_fields(s));
        if !fields.is_empty() && !out.iter().any(|(v, _)| *v == var) {
            out.push((var, fields));
        }
    };
    for (key, var) in overlay.vars.get(&entry).into_iter().flatten() {
        let Some(ty) = &var.ty else {
            continue;
        };
        match *key {
            VarKey::Param(i) => add(names.key(Key::Param(i)), ty),
            VarKey::Slot(off) => add(names.slot(off), ty),
        }
    }
    if let Some(p) = overlay.prototypes.get(&entry) {
        for (i, q) in p.params.iter().enumerate() {
            if let Ok(i) = u8::try_from(i) {
                add(names.key(Key::Param(i)), &q.ty);
            }
        }
    }
    out
}

/// Returns the parameters the debug information types as pointers to its
/// structures, with their fields.
///
/// A parameter declared as one pointer to a structure the debug
/// information also states ([`crate::program::Program::debug_types`])
/// names the fields read through it (`p->x`).
///
/// # Arguments
///
/// * `types` - The structures the debug information states, by name.
/// * `params` - The function's parameters as its text names them.
/// * `names` - The name resolver, for each parameter's rendered name.
/// * `word` - The image's pointer width in bytes (4 or 8).
///
/// # Returns
///
/// `(parameter, fields)` per typed pointer parameter, in order.
pub(super) fn debug_pointers(
    types: &BTreeMap<String, crate::analysis::utypes::UserType>,
    params: &[Parameter],
    names: &Names<'_>,
    word: u64,
) -> Vec<(String, TypedFields)> {
    params
        .iter()
        .enumerate()
        .filter_map(|(i, p)| {
            let (base, stars) = crate::analysis::typelib::base_of(p.type_name.as_deref()?);
            if stars != 1 {
                return None;
            }
            let s = crate::analysis::utypes::pointee_struct(
                types,
                &crate::analysis::utypes::TypeExpr::Named(base),
            )?;
            let fields = struct_fields(types, s, word);
            let key = Key::Param(u8::try_from(i).ok()?);
            (!fields.is_empty()).then(|| (names.key(key), fields))
        })
        .collect()
}

/// What the binary says against a stated prototype, one phrase each.
///
/// The machine's facts about the function are read from the code and its
/// callers, independently of the prototype: how many parameters the body
/// reads, whether a caller reads the result, a second result in `rdx` or
/// a float. A prototype that states less than those is honest about
/// nothing the text then leaves out, so the header names each.
///
/// # Arguments
///
/// * `f` - The function.
/// * `shape` - Its shape under the prototype.
/// * `returns` - What the prototype says the function hands back.
/// * `bitness` - 32 or 64.
pub(super) fn contradictions(
    f: &Function,
    shape: &Shape,
    returns: lift::Returns,
    bitness: u32,
) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    if let Some(read) = shape.stated_short {
        out.push(format!(
            "the body reads {read} parameter position(s), the prototype states {}",
            shape.count
        ));
    }
    let float = matches!(returns, lift::Returns::Float(_));
    if returns == lift::Returns::Nothing && f.returns_value == Some(true) {
        out.push("a caller reads a result".to_owned());
    }
    if f.ret_float.is_some() && !float {
        out.push("every exit leaves a float in the float return register".to_owned());
    }
    if f.hands_back_rdx && bitness == 64 {
        out.push("a caller reads rdx after the call".to_owned());
    }
    out
}

/// The source file and line a Go function's own table states it starts
/// at, where the debug information said nothing.
///
/// Go's `pclntab` names the file and line runs beside the function names
/// it already gave, read straight from the section the load found the
/// table in. One function's lookup is two short varint runs, so unlike
/// [`super::pdb_sources`] no walk is worth memoizing.
///
/// # Arguments
///
/// * `program` - The loaded image, holding the table.
/// * `entry` - The function's entry.
///
/// # Returns
///
/// The `(file, line)` the table states, or `None` when no table was
/// kept, it does not list `entry`, or it predates the file tables.
pub(super) fn go_source(program: &Program, entry: u64) -> Option<(String, u32)> {
    let go = program.go.as_ref()?;
    let bytes = program.section_bytes(program.section_at(go.at)?)?;
    go.source_of(bytes, entry)
}

#[cfg(test)]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
mod tests {
    use super::Beside;
    use crate::analysis::utypes::{TypeExpr, UserField, UserStruct, UserType};
    use crate::analysis::{Analysis, Overlay};
    use crate::program::Program;
    use std::collections::BTreeSet;

    /// A parameter the debug information declares as a pointer to a
    /// structure it states reads its fields by name.
    #[test]
    fn a_debug_typed_pointer_parameter_names_its_fields() {
        let code = [
            0x8b, 0x41, 0x08, // ASM: mov eax, [rcx+8]
            0xc3, // ASM: ret
        ];
        let mut p = Program::raw_x64(&code);
        let field = |name: &str| UserField {
            name: name.to_owned(),
            ty: TypeExpr::U32,
        };
        p.debug_types.insert(
            "Point".to_owned(),
            UserType::Struct(UserStruct {
                size: 16,
                fields: [(0, field("x")), (8, field("y"))].into_iter().collect(),
            }),
        );
        p.debug_functions.push(crate::dwarf::Subprogram {
            low_pc: 0x1000,
            name: "get_y".to_owned(),
            extent: crate::dwarf::Extent::Whole,
            parameters: vec![crate::dwarf::Parameter {
                name: "pt".to_owned(),
                type_name: Some("struct Point *".to_owned()),
            }],
            return_type: Some("unsigned int".to_owned()),
            locals: std::collections::BTreeMap::new(),
        });
        let a = Analysis::compute(&p);
        let text = super::super::decompile(&p, &a, &Overlay::default(), 0x1000).unwrap_or_default();
        assert!(text.contains("pt->y"), "{text}");
    }

    /// Every variable of a word a global shares moves past all the globals of
    /// that word, so two variables stay two. One no global is printed like
    /// stays, whatever `_` it ends in.
    #[test]
    fn variables_of_a_shared_word_move_past_its_globals() {
        let told = |variables: &[&str], globals: &[&str]| -> Vec<String> {
            let globals: BTreeSet<String> = globals.iter().map(|n| (*n).to_owned()).collect();
            let beside = Beside::between(&variables.iter().copied().collect(), &globals);
            let clear = |n: &&str| beside.clear((*n).into()).into_owned();
            variables.iter().map(clear).collect()
        };
        assert_eq!(told(&["count", "n"], &["count"]), ["count_", "n"]);
        assert_eq!(
            told(&["count", "count_"], &["count"]),
            ["count_", "count__"]
        );
        assert_eq!(told(&["count"], &["count", "count_"]), ["count__"]);
        assert_eq!(told(&["count_"], &["count"]), ["count_"]);
        assert_eq!(told(&["", "_"], &["_"]), ["", "___"]);
        assert_eq!(told(&["counts"], &["count"]), ["counts"]);
    }
}
