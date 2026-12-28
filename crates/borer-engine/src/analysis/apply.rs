//! A recovered layout applied: the struct a pointer's accesses or a
//! class's methods show, defined as a user type, and the parameter it was
//! recovered through typed with it by a stated prototype.
//!
//! A proposal the agent has to transcribe into `set_type` calls is a
//! proposal it gets wrong; this turns one into the overlay entries that
//! make the decompiler name the fields (`a1->f_10`). Each field takes the
//! widest access seen at its offset that can be a field (`u8`, `u16`,
//! `u32` or `u64`; a class field read as floating point is `f32` or `f64`;
//! a width no scalar has is that many bytes, `u8[N]`), named `f_<offset>`
//! or by the member name the class's asserts give it. A pointer's layout
//! reads the machine's widths, so its `u8[N]` is any width (10 for x87, 16
//! for SSE, 32 for AVX); a class's layout reads the decompiled text, whose
//! widest access is 16 bytes, so its only `u8[N]` is `u8[16]`. The text
//! names only a `u8[16]` field, read as one `uint128_t`. A copy that runs
//! over the next offset accessed is passed over for the widest access that
//! does not, and a note says so. An offset that overlaps the field before
//! it, one whose every access would run over the next offset, one below
//! the pointer and one only handed to calls is left out, and the plan says
//! so. The prototype is the one stated for the function, else the one its
//! decompiled signature prints, with the parameter's type replaced, so the
//! arity, the return and the other parameters stay what the text shows. A
//! pointer or a reference to a type no prototype spells (a template class,
//! a function, an array) is stated as `void *`, which is weaker and true.

use std::collections::BTreeMap;
use std::ops::Bound::{Excluded, Unbounded};

use super::classes::{ClassLayout, FieldLabel};
use super::decompile::abi::{self, ResultAt};
use super::decompile::expr_render;
use super::edit::{Change, VarNames, to};
use super::naming::split_params;
use super::protos::{CType, PROTOTYPES_MAX, Param, Proto, VarKey, is_type_word};
use super::schema::{signature_line, signature_params};
use super::utypes::{self, TypeExpr, UserType, build_struct};
use super::{Analysis, Overlay, name_of};
use crate::program::Program;

/// A struct to define and the prototypes that type a pointer with it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Plan {
    /// The struct's name.
    pub name: String,
    /// The struct.
    pub ty: UserType,
    /// The prototypes to state, by function entry, in address order.
    pub prototypes: Vec<(u64, Proto)>,
    /// One line per offset or function left out, and why.
    pub notes: Vec<String>,
}

impl Plan {
    /// Describes the plan, one line per entry: the struct with its fields,
    /// then each prototype, then the notes.
    ///
    /// # Arguments
    ///
    /// * `a` - The analysis, to name the functions.
    /// * `o` - User names.
    ///
    /// # Returns
    ///
    /// The lines, at most 40 prototypes and 20 notes named before the
    /// rest are counted.
    #[must_use]
    pub fn describe(&self, a: &Analysis, o: &Overlay) -> Vec<String> {
        /// Prototypes named before the rest are counted.
        const PROTOS_SHOWN: usize = 40;
        /// Notes named before the rest are counted.
        const NOTES_SHOWN: usize = 20;
        let mut out = Vec::new();
        if let UserType::Struct(s) = &self.ty {
            let fields = s
                .fields
                .iter()
                .map(|(off, f)| format!("{off:#x} {} {}", f.name, f.ty.spell()))
                .collect::<Vec<_>>()
                .join(", ");
            out.push(format!(
                "struct {} ({:#x} bytes): {fields}",
                self.name, s.size
            ));
        }
        for (entry, proto) in self.prototypes.iter().take(PROTOS_SHOWN) {
            out.push(format!(
                "prototype {} ({entry:#x}): {}",
                name_of(a, o, *entry),
                proto.spell()
            ));
        }
        if self.prototypes.len() > PROTOS_SHOWN {
            out.push(format!(
                "# {} more prototypes",
                self.prototypes.len() - PROTOS_SHOWN
            ));
        }
        for note in self.notes.iter().take(NOTES_SHOWN) {
            out.push(format!("# {note}"));
        }
        if self.notes.len() > NOTES_SHOWN {
            out.push(format!("# {} more notes", self.notes.len() - NOTES_SHOWN));
        }
        out
    }

    /// Returns the changes the plan writes, their old sides read as they
    /// are written: the struct, then each prototype in place of any stated
    /// before.
    pub(crate) fn changes(self) -> Vec<Change> {
        let protos = self.prototypes.into_iter();
        std::iter::once(Change::Type(self.name, to(Some(self.ty))))
            .chain(protos.map(|(at, p)| Change::Proto(at, to(Some(p)))))
            .collect()
    }
}

/// Plans the struct a function's accesses through one pointer show, and the
/// prototype that types the parameter the pointer arrives in.
///
/// # Arguments
///
/// * `p` - The loaded image.
/// * `a` - The analysis.
/// * `o` - User names, types and prototypes.
/// * `spec` - `<address>[,<register>]`, as `borer://layout` reads it; the
///   address must be the function's entry, where the register is a
///   parameter.
/// * `name` - The struct's name.
///
/// # Returns
///
/// The plan.
///
/// # Errors
///
/// When the name is a class borer recovered and no user struct, whose
/// fields the `set_type` call a plan names would state instead of
/// defining the struct ([`super::stated::plan`]); when the spec is refused,
/// the register is no parameter at the entry, no field has a width, the
/// struct does not build or takes the place of a type whose stated fields
/// would no longer stand ([`super::stated::standing`]), or the prototype
/// cannot be read, holds no such parameter, or passes
/// [`utypes::SPELLING_MAX`] as spelled.
pub fn from_pointer(
    p: &Program,
    a: &Analysis,
    o: &Overlay,
    spec: &str,
    name: &str,
) -> Result<Plan, String> {
    if !o.types.contains_key(name) && !super::classes::methods_of(a, o, name).is_empty() {
        return Err(format!(
            "{name} is a class borer recovered: set_type states that class's fields under its name, so give the struct another name (apply=<Other>)"
        ));
    }
    let found = super::render::propose(p, a, o, spec)?;
    let fname = name_of(a, o, found.entry);
    let param = found.param.ok_or_else(|| {
        format!(
            "{} carries no parameter of {fname} at its entry {:#x}; apply types a parameter, so give the entry and an argument register",
            found.register, found.entry
        )
    })?;
    let mut notes: Vec<String> = Vec::new();
    let mut stated: Vec<(u64, String, TypeExpr)> = Vec::new();
    let mut end = 0u64;
    for (i, field) in found.fields.iter().enumerate() {
        let Some(&width) = field.widths.last() else {
            continue;
        };
        let Ok(off) = u64::try_from(field.offset) else {
            notes.push(format!(
                "-{:#x} is below the pointer: a container's field, left out",
                field.offset.unsigned_abs()
            ));
            continue;
        };
        let next = found.fields.get(i + 1);
        let next = next.and_then(|n| u64::try_from(n.offset).ok());
        let widths = field.widths.iter().rev().map(|&w| (w, false));
        let Some((kept, ty)) = widest_field(widths, off, next) else {
            notes.push(match next {
                Some(next) if width > 0 => format!(
                    "{off:#x} is accessed {width} bytes wide, over the offset {next:#x} accessed; left out"
                ),
                _ => {
                    format!("{off:#x} is accessed {width} bytes wide, which no scalar is; left out")
                }
            });
            continue;
        };
        if off < end {
            notes.push(format!("{off:#x} overlaps the field before it; left out"));
            continue;
        }
        if let Some(next) = next.filter(|_| kept < width) {
            notes.push(format!(
                "{off:#x} is accessed {width} bytes wide, over the offset {next:#x} accessed; kept {kept} bytes wide"
            ));
        }
        end = off.saturating_add(u64::from(kept));
        stated.push((off, format!("f_{off:x}"), ty));
    }
    for at in found.fields.iter().filter(|f| f.widths.is_empty()) {
        let at = at.offset;
        let sign = if at < 0 { "-" } else { "" };
        notes.push(format!(
            "{sign}{:#x} is only handed to calls, so it states no width; left out",
            at.unsigned_abs()
        ));
    }
    if stated.is_empty() {
        return Err(format!(
            "{fname} reads and writes nothing through {} at a width a field takes; no struct to apply",
            found.register
        ));
    }
    let word: u64 = if p.is_64 { 8 } else { 4 };
    let ty = build_struct(name, None, &stated, &o.types, word).map_err(|e| e.to_string())?;
    super::stated::retyped(p, a, o, Some((name, &ty)))?;
    let proto = typed(p, a, o, found.entry, Typed::At(param), name)?;
    check_room(o, 1)?;
    Ok(Plan {
        name: name.to_owned(),
        ty,
        prototypes: vec![(found.entry, proto)],
        notes,
    })
}

/// Returns the layout of the class of that name, as its methods show it
/// ([`super::classes::class_layout`]).
///
/// # Arguments
///
/// * `p` - The loaded image.
/// * `a` - The analysis.
/// * `o` - User names, types and prototypes.
/// * `name` - The class.
///
/// # Errors
///
/// When no function belongs to the class.
pub fn class_named(
    p: &Program,
    a: &Analysis,
    o: &Overlay,
    name: &str,
) -> Result<ClassLayout, String> {
    super::classes::class_layout(p, a, o, name)
        .ok_or_else(|| format!("no function belongs to class {}", crate::text::quoted(name)))
}

/// Plans the struct a class's methods show, and the prototypes that type
/// each method's first parameter, its object, with it.
///
/// A method whose prototype cannot be read, that takes no parameter, or
/// whose first one is not the object ([`not_the_object`]) is left out with a
/// note; the struct is still defined. Only an x86 and an arm64 header tell
/// `this`: on another target the type a signature declares first stands where
/// the object does, so it is no evidence against it.
///
/// # Arguments
///
/// * `p` - The loaded image.
/// * `a` - The analysis.
/// * `o` - User names, types and prototypes.
/// * `layout` - The class's recovered layout.
/// * `name` - The struct's name.
///
/// # Returns
///
/// The plan.
///
/// # Errors
///
/// When no field has a width, or the struct does not build or takes the
/// place of a type whose stated fields would no longer stand
/// ([`super::stated::standing`]).
pub fn from_class(
    p: &Program,
    a: &Analysis,
    o: &Overlay,
    layout: &ClassLayout,
    name: &str,
) -> Result<Plan, String> {
    let (stated, mut notes) = stated_fields(layout);
    if stated.is_empty() {
        return Err(format!(
            "class {}'s methods access no field at a width a field takes; no struct to apply",
            layout.name
        ));
    }
    let word: u64 = if p.is_64 { 8 } else { 4 };
    let ty = build_struct(name, None, &stated, &o.types, word).map_err(|e| e.to_string())?;
    super::stated::retyped(p, a, o, Some((name, &ty)))?;
    let mut prototypes: Vec<(u64, Proto)> = Vec::new();
    for &entry in layout.methods.iter().take(super::classes::METHODS_MAX) {
        match typed(p, a, o, entry, Typed::Object(&layout.name), name) {
            Ok(proto) => prototypes.push((entry, proto)),
            Err(why) => {
                let kept = if o.prototypes.contains_key(&entry) {
                    "keeps its stated prototype"
                } else {
                    "left untyped"
                };
                notes.push(format!("{} {kept}: {why}", name_of(a, o, entry)));
            }
        }
    }
    check_room(o, prototypes.len())?;
    Ok(Plan {
        name: name.to_owned(),
        ty,
        prototypes,
        notes,
    })
}

/// Returns the fields a class layout states, in offset order, and a note
/// for each offset left out.
///
/// Each field takes the widest access seen at its offset that can be a field
/// ([`widest_field`]), a wider one passed over named in a note, and the
/// member name the class's asserts give it or `f_<offset>`; an offset of no
/// width, one only addressed, one whose every access would run over the next
/// offset, and one overlapping the field before it are left out.
///
/// # Arguments
///
/// * `layout` - The class's recovered layout.
///
/// # Returns
///
/// The `(offset, name, type)` fields and the notes.
pub(crate) fn stated_fields(layout: &ClassLayout) -> (Vec<(u64, String, TypeExpr)>, Vec<String>) {
    let mut notes: Vec<String> = Vec::new();
    let mut stated: Vec<(u64, String, TypeExpr)> = Vec::new();
    let mut taken: BTreeMap<String, u64> = BTreeMap::new();
    let mut end = 0u64;
    for (&off, f) in &layout.fields {
        let bits = f.widths.iter().copied().max().unwrap_or(0);
        let after = layout.fields.range((Excluded(off), Unbounded)).next();
        let next = after.map(|(&n, _)| n);
        let widths = f.widths.iter().rev();
        let widths = widths.map(|w| (u32::from(w / 8), f.float_widths.contains(w)));
        let Some((kept, ty)) = widest_field(widths, off, next) else {
            if f.address_taken > 0 && bits == 0 {
                notes.push(format!(
                    "{off:#x} is only addressed (an embedded object), so it states no width; left out"
                ));
            } else if let Some(next) = next.filter(|_| bits > 0) {
                notes.push(format!(
                    "{off:#x} is accessed {bits} bits wide, over the offset {next:#x} accessed; left out"
                ));
            } else {
                notes.push(format!(
                    "{off:#x} is accessed {bits} bits wide, which no scalar is; left out"
                ));
            }
            continue;
        };
        if off < end {
            notes.push(format!("{off:#x} overlaps the field before it; left out"));
            continue;
        }
        let label = match layout.labels.get(&off) {
            Some(FieldLabel::Member(m)) if utypes::is_ident(m) && !taken.contains_key(m) => {
                m.clone()
            }
            Some(FieldLabel::Member(_) | FieldLabel::ReadBy(_)) | None => format!("f_{off:x}"),
        };
        if let Some(next) = next.filter(|_| kept < u32::from(bits / 8)) {
            notes.push(format!(
                "{off:#x} is accessed {bits} bits wide, over the offset {next:#x} accessed; kept {} bits wide",
                kept.saturating_mul(8)
            ));
        }
        taken.insert(label.clone(), off);
        end = off.saturating_add(u64::from(kept));
        stated.push((off, label, ty));
    }
    (stated, notes)
}

/// Returns the type of the field accessed at an offset, with its width in
/// bytes.
///
/// The widest access is kept when a scalar has its width. A wider one is a
/// copy that says nothing of what it covers, so the field takes the widest
/// access that ends by the next offset: the scalar of that width, else that
/// many bytes, `u8[N]` (16 for an SSE access, 32 for AVX, 10 for x87), which
/// states no more than the width, so a float vector is not called an
/// integer. Where none does, the offset states no field, so the next one
/// keeps its own.
///
/// # Arguments
///
/// * `widths` - Each width seen there in bytes, widest first, with whether
///   it is read as floating point.
/// * `off` - The offset.
/// * `next` - The next offset accessed.
///
/// # Returns
///
/// The width and the type, or `None` when no access can be a field.
fn widest_field(
    widths: impl Iterator<Item = (u32, bool)>,
    off: u64,
    next: Option<u64>,
) -> Option<(u32, TypeExpr)> {
    let mut widths = widths.peekable();
    let as_scalar = |(bytes, float)| Some((bytes, scalar(bytes, float)?));
    let as_bytes = |bytes: u32| TypeExpr::Array(Box::new(TypeExpr::U8), u64::from(bytes));
    let fits = |&(bytes, _): &(u32, bool)| {
        let end = off.checked_add(u64::from(bytes));
        bytes > 0 && end.is_some_and(|end| next.is_none_or(|n| end <= n))
    };
    let widest = *widths.peek()?;
    as_scalar(widest).or_else(|| {
        let kept = widths.find(fits)?;
        as_scalar(kept).or_else(|| Some((kept.0, as_bytes(kept.0))))
    })
}

/// The scalar of a field's width.
///
/// # Arguments
///
/// * `bytes` - The width in bytes.
/// * `float` - The field is read as floating point.
///
/// # Returns
///
/// The type, or `None` for a width no scalar of the language has.
fn scalar(bytes: u32, float: bool) -> Option<TypeExpr> {
    Some(match (bytes, float) {
        (4, true) => TypeExpr::F32,
        (8, true) => TypeExpr::F64,
        (1, _) => TypeExpr::U8,
        (2, _) => TypeExpr::U16,
        (4, false) => TypeExpr::U32,
        (8, false) => TypeExpr::U64,
        _ => return None,
    })
}

/// Refuses a plan that would state more prototypes than an overlay holds.
///
/// # Arguments
///
/// * `o` - The overlay.
/// * `more` - Prototypes the plan adds, at most.
///
/// # Errors
///
/// When the overlay would pass [`PROTOTYPES_MAX`].
fn check_room(o: &Overlay, more: usize) -> Result<(), String> {
    if o.prototypes.len().saturating_add(more) > PROTOTYPES_MAX {
        return Err(format!(
            "the overlay states {} prototypes; {more} more would pass the {PROTOTYPES_MAX} it holds",
            o.prototypes.len()
        ));
    }
    Ok(())
}

/// The parameter a prototype is to type with a struct.
#[derive(Debug, Clone, Copy)]
enum Typed<'a> {
    /// The one at this position from zero, which an access goes through.
    At(usize),
    /// The first, when it can be the object of a method of this class.
    Object(&'a str),
}

/// The prototype that types one parameter of a function as a pointer to a
/// struct: the stated one, else the decompiled signature's, with that
/// parameter's type replaced.
///
/// # Arguments
///
/// * `p` - The loaded image.
/// * `a` - The analysis.
/// * `o` - User names, types and prototypes.
/// * `entry` - The function.
/// * `which` - The parameter.
/// * `name` - The struct.
///
/// # Errors
///
/// When the function does not decompile, its signature does not read as a
/// prototype, it has no parameter at that position, the first parameter is
/// not the object asked for ([`not_the_object`]), or the prototype as
/// spelled passes [`utypes::SPELLING_MAX`].
fn typed(
    p: &Program,
    a: &Analysis,
    o: &Overlay,
    entry: u64,
    which: Typed<'_>,
    name: &str,
) -> Result<Proto, String> {
    let (mut proto, first) = match o.prototypes.get(&entry) {
        Some(stated) => (stated.clone(), stated.params.first().map(Param::spell)),
        None => {
            let text = super::decompile::decompile_plain(p, a, o, entry)
                .ok_or_else(|| format!("{entry:#x} does not decompile"))?;
            let own = name_of(a, o, entry);
            let printed = signature_line(&text).and_then(signature_params);
            let first = printed.and_then(|params| params.into_iter().next());
            let own = expr_render::bare(p.arch, &own);
            let mut proto = signature_proto(&text, &own)?;
            state_own(p, a, o, entry, &mut proto);
            (proto, first)
        }
    };
    let param = match which {
        Typed::At(param) => param,
        Typed::Object(class) => {
            let f = a.function(entry);
            let sig = f.and_then(|f| f.signature.as_ref());
            let returns_address =
                f.is_some_and(|f| abi::returns_address(p, a, o, o.fingerprint(), f));
            match abi::result_at(p) {
                ResultAt::BeforeObject if returns_address => {
                    return Err("its hidden result may come before its object".to_owned());
                }
                ResultAt::BeforeObject
                | ResultAt::AfterObject
                | ResultAt::OwnRegister
                | ResultAt::OwnRegisterOrPlace => {}
            }
            let stated = o.prototypes.contains_key(&entry);
            let declared = sig.is_some() && !stated;
            let tells_this = abi::tells_this(p);
            let other = |first: &String| {
                if declared && !tells_this {
                    first.get(name_start(first)..) == Some("result")
                } else {
                    not_the_object(first, declared, class, name)
                }
            };
            if let Some(first) = first.filter(other) {
                let first = crate::text::quoted(&first);
                return Err(if stated {
                    format!("its first parameter is stated as {first}")
                } else {
                    format!("its first parameter, {first}, is not the object")
                });
            }
            0
        }
    };
    let count = proto.params.len();
    let slot = proto.params.get_mut(param).ok_or_else(|| {
        format!(
            "its prototype lists {count} parameter(s), none at position {}",
            param + 1
        )
    })?;
    slot.ty = CType {
        base: name.to_owned(),
        stars: 1,
    };
    utypes::short_enough("a prototype as spelled", &proto.spell()).map_err(|e| e.to_string())?;
    Ok(proto)
}

/// Makes a prototype read off a function's header the one to state, so that
/// the header prints the same again.
///
/// The hidden `result` goes ([`hidden_result`]): a prototype states argument
/// places, and `x8` on arm64 is none. Left in, it would take the place of the
/// parameter after it. Each parameter is then stated as it was given
/// ([`VarNames::restate`]). One the file calls `a2` is stated as the `a2_`
/// printed, and prints as `a2__` once it is.
///
/// # Arguments
///
/// * `p` - The loaded image.
/// * `a` - The analysis.
/// * `o` - User names, types and prototypes.
/// * `entry` - The function.
/// * `proto` - The prototype.
///
/// # Returns
///
/// What to add to the reply when the function takes the address of its result
/// in `x8`: whether a `result` was taken out, and whether one is stated.
pub(super) fn state_own(
    p: &Program,
    a: &Analysis,
    o: &Overlay,
    entry: u64,
    proto: &mut Proto,
) -> &'static str {
    let names = VarNames::of(p, a, o, entry);
    let listed = (!abi::result_at(p).takes_place())
        .then(|| abi::of(p, a, o, entry))
        .flatten()
        .filter(|f| f.indirect_result.is_some());
    let hidden = listed
        .as_ref()
        .and_then(|f| hidden_result(proto, f.this, &names));
    if let Some(at) = hidden {
        proto.params.remove(at);
    }
    names.restate(&mut proto.params);
    let kept = listed.is_some() && proto.params.iter().any(|q| q.name == "result");
    match (hidden.is_some(), kept) {
        (true, true) => "; the address in x8 is left out, `result` is a parameter of its own",
        (true, false) => "; `result` is left out, the address in x8 is no parameter",
        (false, true) => "; `result` is kept as a parameter, the address in x8 is none",
        (false, false) => "",
    }
}

/// Finds the parameter of a prototype that is the hidden address of the
/// function's result, not one of the function's own called `result`.
///
/// A header that prints both calls the own one `result_`, with more `_` beside
/// a global of that name. A parameter the function has by such a name at that
/// very place tells of no other. Where there is one alone, it is the
/// function's own when the function has a parameter of that name there, or
/// when its type says so. A header types the hidden one as a pointer to what
/// the function returns, and `void *` or a `void` return says nothing against
/// that.
///
/// # Arguments
///
/// * `proto` - The prototype, of a function that takes such an address.
/// * `this` - Whether the function takes `this`.
/// * `names` - The names of the function's variables.
///
/// # Returns
///
/// Its position, or `None` when the prototype lists none.
fn hidden_result(proto: &Proto, this: bool, names: &VarNames<'_>) -> Option<usize> {
    let this = this || proto.params.first().is_some_and(|q| q.name == "this");
    let at = abi::indirect_result_position(this);
    let listed = proto.params.get(at).filter(|q| q.name == "result")?;
    let own_word = |name: &str| name != "result" && name.trim_end_matches('_') == "result";
    let both = (0..=u8::MAX)
        .zip(&proto.params)
        .any(|(i, q)| own_word(&q.name) && names.given(VarKey::Param(i)) != Some(q.name.as_str()));
    let own = || names.given(VarKey::Param(u8::from(this))) == Some("result");
    let (base, stars) = proto
        .ret
        .as_ref()
        .map_or(("void", 0), |ret| (ret.base.as_str(), ret.stars));
    let ty = (listed.ty.base.as_str(), listed.ty.stars);
    let untold = (base, stars) == ("void", 0) || ty == ("void", 1);
    let returned = untold || ty == (base, stars.saturating_add(1));
    (both || (returned && !own())).then_some(at)
}

/// Tells whether a method's first parameter shows something other than its
/// object.
///
/// That is the hidden `result`, or a type that is neither the class, the
/// struct nor one the code alone shows, as a static member's first
/// parameter is.
///
/// `this` is the object whatever its type. A parameter of a plain type
/// (`uint64_t a1`, `void *a1`) is one nothing has typed, unless the
/// function's own signature declares it.
///
/// # Arguments
///
/// * `first` - The parameter as the prototype or the signature spells it.
/// * `declared` - The function's own signature declares its type.
/// * `class` - The class.
/// * `name` - The struct its object is typed with.
fn not_the_object(first: &str, declared: bool, class: &str, name: &str) -> bool {
    let (ty, word) = first.split_at(name_start(first));
    let (ty, word) = if ty.is_empty() || ty.ends_with("::") {
        (first, "")
    } else {
        (ty, word)
    };
    let ty = ty.trim().trim_end_matches(['*', '&', ' ']);
    let ty = ty.strip_prefix("const ").unwrap_or(ty);
    word == "result"
        || (word != "this"
            && ty != class
            && ty != name
            && (declared || !ty.split_whitespace().all(is_type_word)))
}

/// Reads the signature a decompiled text prints as a prototype
/// ([`line_proto`]).
///
/// # Arguments
///
/// * `text` - The decompiled text, whose `// signature:` line is read.
/// * `name` - The function's name as the signature prints it.
///
/// # Errors
///
/// When the text has no signature line, or the line does not read.
fn signature_proto(text: &str, name: &str) -> Result<Proto, String> {
    let line = signature_line(text).ok_or_else(|| "its text states no signature".to_owned())?;
    line_proto(line, name)
}

/// Reads a signature line as a prototype.
///
/// The names it makes up for parameters (`a1`) are dropped so the prototype
/// keeps rendering them so, and a pointer to a type no prototype spells is
/// read as `void *` ([`unspelled_pointer`]).
///
/// # Arguments
///
/// * `line` - The signature as the text's line spells it.
/// * `name` - The function's name as the line prints it.
///
/// # Errors
///
/// When the line does not hold the name, or what it states does not parse
/// as a prototype.
pub(super) fn line_proto(line: &str, name: &str) -> Result<Proto, String> {
    let open = format!("{name}(");
    let at = line.find(&open).ok_or_else(|| {
        format!(
            "its signature {} does not name it",
            crate::text::quoted(line)
        )
    })?;
    let ret = line.get(..at).unwrap_or("").trim_end();
    let rest = line.get(at + open.len()..).unwrap_or("");
    let rest = rest.strip_suffix(" const").unwrap_or(rest);
    let inner = rest.strip_suffix(')').ok_or_else(|| {
        format!(
            "its signature {} does not end with `)`",
            crate::text::quoted(line)
        )
    })?;
    let ret = if unspelled_pointer(ret) {
        "void *"
    } else {
        ret
    };
    let pieces = split_params(inner).into_iter();
    let params: Vec<String> = pieces.map(stated_param).collect();
    Proto::parse(&format!("{ret} ({})", params.join(", "))).map_err(|e| e.to_string())
}

/// A parameter as a prototype states it: without a made-up name, and
/// `void *` with the name it had when it is an [`unspelled_pointer`].
///
/// # Arguments
///
/// * `piece` - The parameter as a signature spells it.
fn stated_param(piece: &str) -> String {
    let piece = unnamed(piece);
    let (ty, name) = piece.split_at(name_start(piece));
    if unspelled_pointer(ty.trim_end()) {
        format!("void *{name}")
    } else {
        piece.to_owned()
    }
}

/// Tells whether a type is passed as a pointer that no prototype spells.
///
/// That is a pointer or a reference to a template class
/// (`const std::vector<int> &`), to a function (`void (*)(int, int)`) or to
/// an array (`const char (&)[16]`).
///
/// A pointer to a member (`int Foo::*`) is an offset or wider, so it is
/// none.
///
/// # Arguments
///
/// * `ty` - The type as a signature spells it.
fn unspelled_pointer(ty: &str) -> bool {
    let points = |t: &str| t.ends_with(['*', '&']) && !t.ends_with("::*");
    let mut depth = 0i32;
    let open = ty.find(|c: char| {
        match c {
            '<' => depth += 1,
            '>' => depth -= 1,
            _ => {}
        }
        c == '(' && depth == 0
    });
    let declarator = open
        .and_then(|at| ty.get(at..)?.split_once(')'))
        .map(|(inside, _)| inside);
    CType::parse(ty).is_err() && (points(ty) || declarator.is_some_and(points))
}

/// Returns where the word a parameter ends in starts, its length when it
/// ends in none.
///
/// # Arguments
///
/// * `piece` - The parameter as a signature spells it.
fn name_start(piece: &str) -> usize {
    piece
        .char_indices()
        .rev()
        .take_while(|(_, c)| c.is_ascii_alphanumeric() || *c == '_')
        .last()
        .map_or(piece.len(), |(i, _)| i)
}

/// A parameter as a signature spells it, without a made-up `aN` name.
///
/// # Arguments
///
/// * `piece` - `uint64_t a1`, `Player *a2`, `Foo *this`.
fn unnamed(piece: &str) -> &str {
    let start = name_start(piece);
    let made_up = piece
        .get(start..)
        .and_then(|n| n.strip_prefix('a'))
        .is_some_and(|d| !d.is_empty() && d.bytes().all(|b| b.is_ascii_digit()));
    if made_up && start > 0 {
        piece.get(..start).unwrap_or(piece).trim_end()
    } else {
        piece
    }
}

#[cfg(test)]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
mod tests {
    use std::collections::BTreeMap;

    use crate::analysis::classes::ClassLayout;
    use crate::analysis::naming::parse_signature;
    use crate::analysis::{Analysis, Overlay};
    use crate::num::from_usize;
    use crate::program::{Arch, Program, Section};

    use super::{TypeExpr, from_class, signature_proto, unnamed, widest_field};

    /// Spells the prototypes a class layout with one field, at offset 8,
    /// states for a method of `ns::Grid`.
    ///
    /// # Arguments
    ///
    /// * `arch` - The instruction set.
    /// * `code` - The method's instructions.
    /// * `name` - Its qualified name.
    /// * `signature` - Its signature string.
    ///
    /// # Errors
    ///
    /// When no function starts at the code or [`from_class`] makes no plan.
    fn typed_method(
        arch: Arch,
        code: &[u32],
        name: &str,
        signature: &str,
    ) -> Result<Vec<String>, String> {
        let code: Vec<u8> = code.iter().flat_map(|w| w.to_le_bytes()).collect();
        let size = from_usize(code.len());
        let text = Section::mapped(".text", 0x1000, 0, size, false, true);
        let p = Program::raw(code, arch, 0, Some(0x1000), vec![text]);
        let mut a = Analysis::compute(&p);
        let f = a.function_mut(0x1000).ok_or("no function")?;
        f.name = Some(name.to_owned());
        f.signature = parse_signature(signature);
        assert!(f.signature.is_some());
        let mut layout = ClassLayout {
            name: "ns::Grid".to_owned(),
            methods: vec![0x1000],
            fields: BTreeMap::new(),
            labels: BTreeMap::new(),
            sampled: false,
        };
        let field = layout.fields.entry(8).or_default();
        field.widths.insert(32);
        let plan = from_class(&p, &a, &Overlay::default(), &layout, "GridS")?;
        Ok(plan
            .prototypes
            .iter()
            .map(|(_, proto)| proto.spell())
            .collect())
    }

    /// Spells the prototypes [`typed_method`] does for `ns::Grid::Set(int)`.
    ///
    /// # Arguments
    ///
    /// * `arch` - The instruction set.
    /// * `code` - The method's instructions.
    ///
    /// # Errors
    ///
    /// As [`typed_method`].
    fn typed_setter(arch: Arch, code: &[u32]) -> Result<Vec<String>, String> {
        let signature = "void __cdecl ns::Grid::Set(int)";
        typed_method(arch, code, "ns::Grid::Set", signature)
    }

    /// An A32 header prints a method's object as its first declared
    /// parameter, so a class layout types it all the same.
    #[test]
    fn a_header_that_tells_no_this_has_its_object_typed() {
        let code = [
            0xe580_1008, // ASM: str r1, [r0, #0x8]
            0xe12f_ff1e, // ASM: bx lr
        ];
        let typed = typed_setter(Arch::Arm, &code).expect("a plan");
        assert_eq!(typed, ["void (GridS *)"]);
    }

    /// An arm64 header tells `this`, so a class layout types it and leaves
    /// the declared parameter after it as it is.
    #[test]
    fn an_arm64_method_has_its_this_typed() {
        let code = [
            0xb900_0801, // ASM: str w1, [x0, #0x8]
            0xd65f_03c0, // ASM: ret
        ];
        let typed = typed_setter(Arch::Arm64, &code).expect("a plan");
        assert_eq!(typed, ["void (GridS *this, int)"]);
    }

    /// An arm64 method's result pointer travels in `x8`, so the prototype a
    /// class layout states lists none, which would stand for `x1`.
    #[test]
    fn an_arm64_result_pointer_is_no_stated_parameter() {
        let code = [
            0xb940_0809, // ASM: ldr w9, [x0, #0x8]
            0xb900_0109, // ASM: str w9, [x8]
            0xd65f_03c0, // ASM: ret
        ];
        let signature = "ns::Rect ns::Grid::Bounds() const";
        let typed = typed_method(Arch::Arm64, &code, "ns::Grid::Bounds", signature);
        assert_eq!(typed, Ok(vec!["ns::Rect (GridS *this)".to_owned()]));
    }

    /// A copy too wide for a scalar gives way to the widest access that ends
    /// by the next offset, and states no field when none does; a scalar that
    /// is itself the widest is kept.
    #[test]
    fn a_copy_gives_way_to_the_widest_access_that_fits() {
        let bytes = |n| TypeExpr::Array(Box::new(TypeExpr::U8), n);
        for (widths, next, kept) in [
            (&[16, 8, 4][..], Some(0x84), Some((4, TypeExpr::U32))),
            (&[16, 8, 4][..], Some(0x88), Some((8, TypeExpr::U64))),
            (&[16, 8][..], Some(0x84), None),
            (&[16, 8, 4][..], Some(0x90), Some((16, bytes(16)))),
            (&[16][..], Some(0x84), None),
            (&[4, 1][..], Some(0x82), Some((4, TypeExpr::U32))),
            (&[0][..], None, None),
        ] {
            let seen = widths.iter().map(|&w| (w, false));
            assert_eq!(widest_field(seen, 0x80, next), kept, "{widths:?} {next:?}");
        }
    }

    /// A decompiled signature reads back as the prototype it prints, its
    /// made-up names dropped and its own names kept.
    #[test]
    fn a_signature_reads_back_as_a_prototype() {
        assert_eq!(unnamed("uint64_t a1"), "uint64_t");
        assert_eq!(unnamed("Player *a12"), "Player *");
        assert_eq!(unnamed("Foo *this"), "Foo *this");
        assert_eq!(unnamed("..."), "...");
        let text = "// sub_1 @ 0x1000: 3 instructions, 1 blocks\n// signature: uint32_t sub_1(uint64_t a1, char *name, ...)\n";
        let read = |text: &str, name: &str| signature_proto(text, name);
        let proto = read(text, "sub_1").unwrap_or_else(|e| panic!("{e}"));
        assert_eq!(proto.spell(), "uint32_t (uint64_t, char *name, ...)");
        let none = read("// signature: void f()\n", "f").unwrap_or_else(|e| panic!("{e}"));
        assert_eq!(none.spell(), "void (void)");
        assert!(read("no header\n", "f").is_err());
    }

    /// A pointer to a type no prototype spells reads as `void *`, in a
    /// parameter, the object and the return; a value of such a type and a
    /// pointer to a member, whose passing is not known, are refused.
    #[test]
    fn a_pointer_no_prototype_spells_reads_as_void() {
        let read = |sig: &str, name: &str| {
            let text = format!("// signature: {sig}\n");
            signature_proto(&text, name)
        };
        for (sig, name, spelled) in [
            (
                "void ns::A::Each(ns::A *this, void (*)(int, int) a2, const char (&)[16] a3, int a4)",
                "ns::A::Each",
                "void (ns::A *this, void *, void *, int)",
            ),
            (
                "const std::vector<int> &ns::B<int, 2>::Get(ns::B<int, 2> *this, void (__cdecl *)(int) a2)",
                "ns::B<int, 2>::Get",
                "void * (void *this, void *)",
            ),
        ] {
            let proto = read(sig, name).unwrap_or_else(|e| panic!("{sig}: {e}"));
            assert_eq!(proto.spell(), spelled);
        }
        for by_value in [
            "std::pair<int, int> a1",
            "std::function<void (*)(int)> a1",
            "int Foo::* a1",
            "void (Foo::*)(int) a1",
        ] {
            assert!(
                read(&format!("void f({by_value})"), "f").is_err(),
                "{by_value}"
            );
        }
    }
}
