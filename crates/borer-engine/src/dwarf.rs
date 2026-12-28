//! DWARF debug information: the function names a compiler left behind.
//!
//! A binary built with debug information carries the name, and often the
//! parameter names, of every function the compiler saw. Reading them turns
//! `sub_1400b9150` into `_pei386_runtime_relocator` with no signature
//! database, heuristic or guess involved, because the compiler wrote it down.
//!
//! This reads the subset that answers "what is this function called, and
//! what did it name": the abbreviation tables, the unit headers, the
//! `DW_TAG_subprogram` entries carrying a name and an address, the
//! frame-relative `DW_TAG_variable` entries under them, placed by the
//! subprogram's own frame base, and the struct layouts and enum constants
//! the types state. Every other attribute is skipped by its form, which is
//! what makes a partial reader safe: a form this does not interpret still
//! has a known length.
//!
//! DWARF 2 through 5 are read. On a stripped image the section names are
//! gone, so the sections are found by the shape of their bytes
//! ([`crate::headers::sniff_section`]) rather than by name.

mod budget;

use crate::analysis::utypes::{
    ARRAY_LEN_MAX, CONTROL_WORDS, ENUM_VALUES_MAX, FIELDS_MAX, TypeExpr, UserField, UserStruct,
    UserType, build_enum, check_type_name, is_ident,
};
use crate::isa::Isa;
use crate::num::from_usize;
use crate::program::{Arch, Section};
use crate::text::OUTSIDE_MAX;
use budget::{
    ABBREVIATION_HEAP, CLOSED_MEMBER_HEAP, COUNT_HEAP, MEMBER_HEAP, Missed, NODE_HEAP,
    PARAMETER_HEAP, STATED_HEAP, SUBPROGRAM_HEAP, TABLE_HEAP, TABLES_HEAP_MIN, TYPEDEF_HEAP, Text,
    UNPARSED_HEAP, boxes_heap, keep,
};
use std::borrow::Cow;
use std::collections::BTreeMap;
use std::sync::Arc;

/// Longest string a name is read from, in bytes. A longer one names
/// nothing: no compiler writes a name that long, and every entry that
/// referred to one copied it whole.
const STRING_MAX: usize = 4096;

/// Most units one file's walk reads; past it the rest name nothing.
const UNITS_MAX: usize = 1 << 20;

/// Entries a list of a unit or of the file grows by beside a quarter.
const LIST_STEP: usize = 32;

/// Deepest DIE child chain one unit walks before refusing deeper nesting.
const DIE_DEPTH_MAX: usize = 1024;

/// Bytes of `.debug_abbrev` one walk may parse past the section's size.
///
/// Tables are read once per offset ([`Abbrevs`]), so a real file parses
/// each byte once; units pointing into the middle of one table read
/// overlapping tails, and this is what bounds them.
const ABBREV_SLACK: usize = 1 << 16;

/// Most bytes of names and type text one file's walk copies into its answer.
///
/// Function, parameter and local names and the type text built for them
/// count. Past it the walk stops where it is and keeps what it read, so a
/// file whose entries all name one long string costs this much, not
/// entries times length.
const TEXT_MAX: usize = 1 << 28;

/// `DW_TAG_subprogram`: a function.
const TAG_SUBPROGRAM: u64 = 0x2e;
/// `DW_TAG_formal_parameter`: one declared parameter.
const TAG_FORMAL_PARAMETER: u64 = 0x05;
/// `DW_AT_name`.
const AT_NAME: u64 = 0x03;
/// `DW_AT_low_pc`: the entry address.
const AT_LOW_PC: u64 = 0x11;
/// `DW_AT_abstract_origin`: this entry is a copy of another, which holds the
/// name. Inlined and cloned bodies are emitted this way.
const AT_ABSTRACT_ORIGIN: u64 = 0x31;
/// `DW_AT_specification`: the declaration an out-of-line definition completes.
const AT_SPECIFICATION: u64 = 0x47;
/// `DW_FORM_implicit_const`, whose value lives in the abbreviation.
const FORM_IMPLICIT_CONST: u64 = 0x21;
/// `DW_AT_type`: the entry describing this one's type.
const AT_TYPE: u64 = 0x49;
/// `DW_FORM_ref_addr`: a reference that counts from the section's start.
const FORM_REF_ADDR: u64 = 0x10;
/// `DW_FORM_ref1`: a one-byte reference that counts from its own unit, as
/// `DW_FORM_ref2` to `DW_FORM_ref_udata` do.
const FORM_REF1: u64 = 0x11;
/// `DW_FORM_ref_udata`: the last of the references that count from their unit.
const FORM_REF_UDATA: u64 = 0x15;
/// A section offset no entry sits at, since every unit opens with a header:
/// where a reference in a form this does not follow goes.
const NOWHERE: u64 = 0;
/// `DW_TAG_pointer_type`.
const TAG_POINTER: u64 = 0x0f;
/// `DW_TAG_reference_type`.
const TAG_REFERENCE: u64 = 0x10;
/// `DW_TAG_rvalue_reference_type`.
const TAG_RVALUE_REFERENCE: u64 = 0x42;
/// `DW_TAG_const_type`.
const TAG_CONST: u64 = 0x26;
/// `DW_TAG_volatile_type`.
const TAG_VOLATILE: u64 = 0x35;
/// `DW_TAG_array_type`.
const TAG_ARRAY: u64 = 0x01;
/// `DW_TAG_structure_type`.
const TAG_STRUCTURE: u64 = 0x13;
/// `DW_TAG_union_type`.
const TAG_UNION: u64 = 0x17;
/// `DW_TAG_class_type`.
const TAG_CLASS: u64 = 0x02;
/// `DW_TAG_enumeration_type`.
const TAG_ENUMERATION: u64 = 0x04;
/// `DW_TAG_base_type`: a type the language has built in.
const TAG_BASE: u64 = 0x24;
/// `DW_TAG_subroutine_type`: a function type, reached through a pointer.
const TAG_SUBROUTINE: u64 = 0x15;
/// How far a type chain is followed before it is called circular.
const TYPE_DEPTH: u32 = 16;
/// Bytes one link of a type chain adds to the type's spelling at most
/// (`volatile`, a space).
const LINK_TEXT: usize = 16;
/// `DW_TAG_variable`: a local or global variable's own entry.
const TAG_VARIABLE: u64 = 0x34;
/// `DW_TAG_member`: one field of a struct, class or union.
const TAG_MEMBER: u64 = 0x0d;
/// `DW_TAG_enumerator`: one named value of an enumeration.
const TAG_ENUMERATOR: u64 = 0x28;
/// `DW_TAG_typedef`: a name standing for another type.
const TAG_TYPEDEF: u64 = 0x16;
/// `DW_TAG_subrange_type`: the index range of an array, a child of it.
const TAG_SUBRANGE: u64 = 0x21;
/// `DW_TAG_imported_declaration`: a C++ `using` of one name.
const TAG_IMPORTED_DECLARATION: u64 = 0x08;
/// `DW_TAG_imported_module`: a C++ `using namespace`.
const TAG_IMPORTED_MODULE: u64 = 0x3a;
/// `DW_TAG_template_type_parameter`: a type a template was given.
const TAG_TEMPLATE_TYPE: u64 = 0x2f;
/// `DW_TAG_template_value_parameter`: a value a template was given.
const TAG_TEMPLATE_VALUE: u64 = 0x30;
/// `DW_TAG_call_site`: a call in a function's body.
const TAG_CALL_SITE: u64 = 0x48;
/// `DW_TAG_call_site_parameter`: what one call passes.
const TAG_CALL_SITE_PARAMETER: u64 = 0x49;
/// `DW_TAG_GNU_call_site`: [`TAG_CALL_SITE`] as GCC wrote it before DWARF 5.
const TAG_GNU_CALL_SITE: u64 = 0x4109;
/// `DW_TAG_GNU_call_site_parameter`: [`TAG_CALL_SITE_PARAMETER`] as GCC wrote
/// it before DWARF 5.
const TAG_GNU_CALL_SITE_PARAMETER: u64 = 0x410a;
/// `DW_AT_upper_bound`: a subrange's last index.
const AT_UPPER_BOUND: u64 = 0x2f;
/// `DW_AT_count`: a subrange's element count.
const AT_COUNT: u64 = 0x37;
/// `DW_OP_addr`: the one location opcode that places a variable at a
/// fixed address, followed by that address.
const OP_ADDR: u8 = 0x03;
/// Most globals one program's debug information states.
///
/// Past this the reader stops taking them, as it does for types.
const GLOBALS_MAX: usize = 1 << 15;
/// `DW_AT_location`: where a variable lives at run time.
const AT_LOCATION: u64 = 0x02;
/// `DW_AT_byte_size`: a type's width in bytes.
const AT_BYTE_SIZE: u64 = 0x0b;
/// `DW_AT_const_value`: an enumerator's value.
const AT_CONST_VALUE: u64 = 0x1c;
/// `DW_AT_data_member_location`: a member's offset in its struct.
const AT_MEMBER_LOCATION: u64 = 0x38;
/// `DW_AT_encoding`: how a base type's bits are read.
const AT_ENCODING: u64 = 0x3e;
/// `DW_UT_type`: a unit of one type, whose header adds the type's signature and
/// its offset.
const UT_TYPE: u8 = 0x02;
/// `DW_UT_skeleton`: what a split unit leaves in the program, whose header adds
/// the other's identifier.
const UT_SKELETON: u8 = 0x04;
/// `DW_UT_split_compile`: that other unit, with the same identifier.
const UT_SPLIT_COMPILE: u8 = 0x05;
/// `DW_UT_split_type`: a split unit of one type, whose header is [`UT_TYPE`]'s.
const UT_SPLIT_TYPE: u8 = 0x06;
/// Bytes of a type's signature or a split unit's identifier.
const SIGNATURE_LEN: usize = 8;
/// `DW_AT_prototyped`: the declaration is a C prototype.
const AT_PROTOTYPED: u64 = 0x27;
/// `DW_AT_frame_base`: the base a subprogram's `DW_OP_fbreg` offsets
/// count from.
const AT_FRAME_BASE: u64 = 0x40;
/// `DW_OP_fbreg`, the one location opcode that places a variable in its
/// function's frame: a signed offset from the frame base.
const OP_FBREG: u8 = 0x91;
/// `DW_OP_call_frame_cfa`, naming the caller's stack pointer just above
/// the pushed return address as the frame base.
const OP_CALL_FRAME_CFA: u8 = 0x9c;
/// `DW_OP_reg0`: `DW_OP_regN` is `OP_REG0 + N`, naming register `N` alone.
const OP_REG0: u8 = 0x50;
/// `DW_OP_reg31`, the last of the one-byte register opcodes.
const OP_REG_LAST: u8 = 0x6f;
/// `DW_OP_regx`, naming a register by a `ULEB128` that follows it.
const OP_REGX: u8 = 0x90;
/// Most locals one function states, whatever its debug information.
///
/// No real function declares more than a few dozen named locals; past this
/// the reader stops taking them, the same discipline every capped walk
/// keeps against debug information that states more than a frame can hold.
pub(crate) const LOCALS_MAX: usize = 64;
/// Most types one program's debug information states.
///
/// No real program declares more; past this the reader stops taking them,
/// the same discipline every capped walk keeps against debug information
/// larger than any type table holds.
const TYPES_MAX: usize = 1 << 13;
/// Distance from the entry stack pointer, in bytes, a local's slot stays
/// under; one at or past it is refused.
///
/// A frame larger than this holds no local a compiler lays out for a
/// function a decompiler reads; debug information stating one further out
/// is a shifted or hostile stream and is refused rather than named onto a
/// slot the text may declare far from where the record means.
pub(crate) const FRAME_SPAN: i64 = 0x1_0000;

/// One declared parameter.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Parameter {
    /// The name the compiler recorded, empty for a parameter without one.
    pub name: String,
    /// Its type as C source, when the type chain resolved.
    pub type_name: Option<String>,
}

/// One variable of static storage the debug information states: a global,
/// a static local, or the declaration of one another module defines.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Global {
    /// The name the compiler recorded.
    pub name: String,
    /// Where it lives, as linked; `None` for a declaration of a variable
    /// another module defines (`extern FILE *stdout`), found by its name.
    pub addr: Option<u64>,
    /// Its type as C source, an array's as `T[]`, when the chain resolved.
    pub type_name: Option<String>,
    /// Its type in the language the user types spell, an array's as
    /// [`TypeExpr::Array`] of its stated length (1 when the unit leaves
    /// the length open), when the chain resolves into that language.
    pub ty: Option<TypeExpr>,
}

/// How much of a function's debug entry was read.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Extent {
    /// The entry and its children, so what they do not list, such as a
    /// parameter, the compiler states is not there.
    Whole,
    /// The same, but for the type it returns: the entry states one that did not
    /// resolve.
    ReturnUnread,
    /// Not its parameters: the entry only refers to the one with the name, its
    /// unit states no signatures, or they did not fit the walk's heap.
    /// Nothing listed says nothing about the function.
    NameOnly,
}

/// One function the debug information names.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Subprogram {
    /// Entry address, as linked.
    pub low_pc: u64,
    /// The name the compiler recorded.
    pub name: String,
    /// How much of its entry the rest comes from.
    pub extent: Extent,
    /// Declared parameters in order; empty when none were recorded.
    pub parameters: Vec<Parameter>,
    /// The return type as C source, `None` for `void` and, where
    /// [`Subprogram::extent`] says so, for one that is not read.
    pub return_type: Option<String>,
    /// The frame-relative locals the debug information states for the
    /// function, by their slot offset: bytes from the stack pointer at
    /// entry, negative for a local of the frame. Empty where none were
    /// stated; every reader inserts through [`take_local`], which keeps
    /// one slot and one name for one local.
    pub locals: BTreeMap<i64, String>,
}

/// Where the walk stands on the name of a subprogram's entry.
enum Naming {
    /// The entry's own name, or the one its origin has.
    Is(Arc<str>),
    /// The name of the entry at this section offset, not looked up yet.
    Of(u64),
}

/// Where the walk stands on what a subprogram returns.
enum Returning {
    /// The type at this section offset, `None` for an entry that states none,
    /// not spelled yet or at all.
    At(Option<u64>),
    /// What [`Subprogram::return_type`] says.
    Is(Option<String>),
}

/// What a function's children state. Most entries of a file built for line
/// tables have none, so it is allocated on the first.
#[derive(Default)]
struct Children {
    /// [`Subprogram::parameters`].
    parameters: Vec<Parameter>,
    /// Whether the parameters are left out because one did not fit:
    /// a list missing one would state the rest at the wrong places.
    cut: bool,
    /// [`Subprogram::locals`].
    locals: BTreeMap<i64, String>,
}

/// A subprogram's entry as the walk holds it, smaller than a [`Subprogram`]
/// so that growing the list stays inside [`SUBPROGRAM_HEAP`].
struct Walked {
    /// The entry's section offset, which grows along the list.
    at: u64,
    /// `DW_AT_low_pc`, 0 for a declaration.
    low_pc: u64,
    /// The name.
    name: Naming,
    /// What it returns.
    returns: Returning,
    /// Its parameters and locals.
    children: Option<Box<Children>>,
    /// The base its locals count from.
    frame_base: Option<FrameBase>,
    /// How much of the entry is read.
    extent: Extent,
    /// Whether the entry has an address. One without is a declaration, kept
    /// until its unit ends for the definitions that take its name.
    defined: bool,
}

impl Walked {
    /// Returns a subprogram's entry as the walk first holds it, its children
    /// unread.
    ///
    /// # Arguments
    ///
    /// * `at` - The entry's section offset.
    /// * `name` - Its name, or where it is.
    /// * `entry` - Its attributes.
    /// * `pushed` - Bytes a call pushes.
    fn read(at: u64, name: Naming, entry: &Entry<'_>, pushed: i64) -> Self {
        Self {
            at,
            low_pc: entry.low_pc.unwrap_or(0),
            extent: match name {
                Naming::Is(_) => Extent::Whole,
                Naming::Of(_) => Extent::NameOnly,
            },
            name,
            returns: Returning::At(entry.type_ref),
            children: None,
            frame_base: entry.frame_base.and_then(|expr| frame_base(expr, pushed)),
            defined: entry.low_pc.is_some(),
        }
    }

    /// Returns the name, or `None` while it is another entry's.
    fn name(&self) -> Option<&Arc<str>> {
        match &self.name {
            Naming::Is(name) => Some(name),
            Naming::Of(_) => None,
        }
    }

    /// Returns the function as the file states it.
    fn finish(self) -> Subprogram {
        let children = self.children.map_or_default(|c| *c);
        Subprogram {
            low_pc: self.low_pc,
            name: match &self.name {
                Naming::Is(name) => name.to_string(),
                Naming::Of(_) => String::new(),
            },
            extent: self.extent,
            parameters: children.parameters,
            return_type: match self.returns {
                Returning::Is(ty) => ty,
                Returning::At(_) => None,
            },
            locals: children.locals,
        }
    }
}

/// Adds a parameter to a function, or drops all of them when the walk's heap
/// or the name budget has no room for it ([`Children::cut`]).
///
/// The heap of the dropped ones comes back when the unit ends, with the list
/// of types they wait on.
///
/// # Arguments
///
/// * `f` - The function.
/// * `name` - The parameter's name, empty for one without.
/// * `text` - The walk's budgets.
/// * `floor` - Bytes of the name budget left for the types.
///
/// # Returns
///
/// Its position, or `None` when it or one before it did not fit.
fn take_parameter(f: &mut Walked, name: &str, text: &mut Text, floor: usize) -> Option<usize> {
    let children = f.children.get_or_insert_default();
    let named = !children.cut && text.takes(name.len(), floor);
    text.skipped = text.skipped.saturating_add(usize::from(!named));
    if !(named && text.holds(PARAMETER_HEAP)) {
        cut_parameters(children, text);
        return None;
    }
    let parameter = Parameter {
        name: name.to_owned(),
        type_name: None,
    };
    keep(&mut children.parameters, parameter, 1);
    Some(children.parameters.len() - 1)
}

/// Drops a function's parameters, since some of them are not read.
///
/// # Arguments
///
/// * `children` - What the function's children state.
/// * `text` - The walk's budgets, which get their heap back at the unit's end.
fn cut_parameters(children: &mut Children, text: &mut Text) {
    text.unit_heap += parameters_heap(children);
    children.parameters = Vec::new();
    children.cut = true;
}

/// Returns the heap bytes charged for the parameters a function holds.
///
/// # Arguments
///
/// * `children` - What the function's children state.
fn parameters_heap(children: &Children) -> usize {
    children.parameters.len() * PARAMETER_HEAP
}

/// Returns the entry of a unit at a section offset, when it states its own
/// name.
///
/// # Arguments
///
/// * `unit` - The unit's entries, by offset.
/// * `at` - The section offset.
fn stated_at(unit: &[Walked], at: u64) -> Option<&Walked> {
    let k = unit.binary_search_by_key(&at, |f| f.at).ok()?;
    unit.get(k).filter(|f| f.extent == Extent::Whole)
}

/// Gives a unit's definitions the names their origins state and the types
/// their own entries do, then marks the ones whose parameters are unread.
///
/// A compiler told to write line tables only (`-g1`), an assembler and Go
/// name a function and leave its signature out. None of them states a type or
/// a prototype on any subprogram, so in such a unit a function that lists no
/// parameters may still take some.
///
/// # Arguments
///
/// * `unit` - The unit's entries, by offset.
/// * `nodes` - The unit's type entries, by section offset, which receive those a
///   function needs ([`fetch_type`]).
/// * `read` - Reads an entry of the unit again ([`fetch_type`]).
/// * `signed` - Some subprogram of the unit states a type or a prototype.
/// * `text` - Budget charged for the names and the types' spelling.
fn resolve_unit(
    unit: &mut [Walked],
    nodes: &mut BTreeMap<u64, TypeNode>,
    read: Option<&Reread<'_, '_>>,
    signed: bool,
    text: &mut Text,
) {
    for k in 0..unit.len() {
        if let Some(Naming::Of(origin)) = unit.get(k).map(|f| &f.name)
            && let Some(name) = stated_at(unit, *origin).and_then(Walked::name).cloned()
            && text.copy(name.len())
            && let Some(f) = unit.get_mut(k)
        {
            f.name = Naming::Is(name);
        }
    }
    for f in unit.iter_mut() {
        if let Returning::At(ty) = f.returns {
            if ty.is_none() {
                f.returns = Returning::Is(None);
                continue;
            }
            let stated = f.defined && f.extent == Extent::Whole && text.has_copy();
            if stated {
                fetch_type(nodes, ty, read, Need::Signature, text);
            }
            let spelled = stated.then(|| spell(nodes, ty, text)).flatten();
            if let Some(spelled) = spelled.filter(|t| t == "void" || text.copy(t.len())) {
                f.returns = Returning::Is(Some(spelled).filter(|t| t != "void"));
            }
        }
    }
    for f in unit {
        let whole = f
            .children
            .as_deref()
            .map_or(signed, |c| !c.cut && (signed || !c.parameters.is_empty()));
        if !whole {
            f.extent = Extent::NameOnly;
        } else if f.extent == Extent::Whole && matches!(f.returns, Returning::At(_)) {
            f.extent = Extent::ReturnUnread;
        }
    }
}

/// Drops a unit's declarations and the definitions nothing named, keeping
/// the order of the rest.
///
/// # Arguments
///
/// * `list` - The file's entries so far.
/// * `first` - Where the unit's begin.
///
/// # Returns
///
/// The heap bytes charged for the dropped ones.
fn drop_undefined(list: &mut Vec<Walked>, first: usize) -> usize {
    let mut end = first;
    for k in first..list.len() {
        if list.get(k).is_some_and(|f| f.defined && f.name().is_some()) {
            list.swap(end, k);
            end += 1;
        }
    }
    list.drain(end..)
        .map(|f| SUBPROGRAM_HEAP + f.children.as_deref().map_or(0, parameters_heap))
        .sum()
}

/// Whether the text reads a word as control flow or a built-in value.
///
/// # Arguments
///
/// * `name` - The debug entry's name.
///
/// # Returns
///
/// Whether the word has a reserved meaning in the emitted language.
fn reserved_word(name: &str) -> bool {
    CONTROL_WORDS.contains(&name) || matches!(name, "retaddr" | "true" | "false" | "sizeof")
}

/// Whether a member or enumerator name can be printed as given.
///
/// Enumerators appear as bare constants, so a keyword there changes
/// the meaning of the expression.
///
/// # Arguments
///
/// * `name` - The debug entry's name.
/// * `tag` - The member or enumerator tag.
///
/// # Returns
///
/// Whether the identifier is valid in this particular declaration.
fn member_name_ok(name: &str, tag: u64) -> bool {
    is_ident(name)
        && (tag == TAG_MEMBER
            || (!reserved_word(name) && !crate::analysis::utypes::KEYWORDS.contains(&name)))
}

/// Whether a local's name can stand as a variable in the decompiled text.
///
/// The name renders verbatim where `local_N` otherwise would, so one that
/// is not a bare identifier ([`is_ident`]), that spells a word the text's own grammar
/// reads ([`CONTROL_WORDS`], `sizeof`, `true`, `false`, `retaddr`), or
/// that collides with a name the text synthesizes for a slot, a
/// temporary, a parameter or a global (`local_8`, `tmp_1`, `a3`,
/// `g64_...`) would make the text say or mean something else than the
/// variable it names. Both debug readers hold their names to this.
///
/// # Arguments
///
/// * `name` - The name the debug information states.
pub(crate) fn local_name_ok(name: &str) -> bool {
    let digits = |s: &str| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit());
    is_ident(name)
        && !reserved_word(name)
        && !name.starts_with("local_")
        && !name.starts_with("home_")
        && !name.starts_with("arg_")
        && !name.starts_with("tmp_")
        && !name.strip_prefix('a').is_some_and(digits)
        && !name
            .strip_prefix('g')
            .is_some_and(|rest| rest.split_once('_').is_some_and(|(bits, _)| digits(bits)))
}

/// Converts a debug-stated frame offset to the slot the decompiler's text
/// names it by, with the frame-pointer-relative form both readers state.
///
/// The decompiler numbers slots from the stack pointer at entry, the
/// return address at zero. A record relative to the frame pointer names an
/// address a word under it, the pushed register itself; one relative to
/// the stack pointer - the frame-pointer-less frame a modern build lays
/// out - names an address the prologue's whole frame below entry, which
/// the PDB's procedure frame record states. Callee-saved pushes that
/// record leaves out of its size shift a stack-relative offset by their
/// bytes: such a local lands past the slot the text declares and is left
/// unused, never named onto the wrong slot by a guess.
///
/// # Arguments
///
/// * `off` - The offset the debug information states, from its base.
/// * `base_bp` - Whether the base is the frame pointer register; `false`
///   for the stack pointer one, a form only the PDB reader states.
/// * `word` - The stack word in bytes.
/// * `frame` - The frame's size in bytes as the PDB's frame record states
///   it, the bottom for a stack-pointer-relative offset.
///
/// # Returns
///
/// The slot offset, or `None` when the offset states no local a frame
/// holds: outside [`FRAME_SPAN`], or the return address's own slot.
pub(crate) fn frame_slot(off: i32, base_bp: bool, word: i64, frame: i64) -> Option<i64> {
    let slot = if base_bp {
        i64::from(off) - word
    } else {
        i64::from(off) - frame
    };
    slot_held(slot)
}

/// Whether a converted slot is one a frame holds: not the return
/// address's own slot, and within [`FRAME_SPAN`] of the entry stack
/// pointer.
///
/// # Arguments
///
/// * `slot` - The converted slot offset.
///
/// # Returns
///
/// The slot, or `None` when no frame holds it.
fn slot_held(slot: i64) -> Option<i64> {
    (slot != 0 && slot.unsigned_abs() < FRAME_SPAN.unsigned_abs()).then_some(slot)
}

/// Takes one frame-relative local for a function the debug information
/// names, into its [`Subprogram::locals`] map.
///
/// The name joins the map unless another local already holds its slot or
/// its name: two locals of one frame never share either, so a record that
/// does is a shifted or hostile stream and is left out rather than split
/// across two slots, which would name the wrong one in the text. The cap
/// counts locals as both readers' walks count them, but silently. Both
/// debug readers insert through this, so one contract governs the map.
///
/// # Arguments
///
/// * `map` - The function's locals map, by slot offset.
/// * `slot` - The converted slot offset; `None` refuses the record.
/// * `name` - The local's name, already checked by [`local_name_ok`].
pub(crate) fn take_local(map: &mut BTreeMap<i64, String>, slot: Option<i64>, name: &str) {
    let Some(slot) = slot else {
        return;
    };
    if map.len() >= LOCALS_MAX || map.contains_key(&slot) || map.values().any(|n| n == name) {
        return;
    }
    map.insert(slot, name.to_owned());
}

/// One read position in one section.
struct Cursor<'a> {
    /// The bytes being read.
    bytes: &'a [u8],
    /// The next byte to read.
    at: usize,
}

impl<'a> Cursor<'a> {
    /// Starts a cursor at `at`.
    ///
    /// # Arguments
    ///
    /// * `bytes` - The section.
    /// * `at` - Where to start.
    fn new(bytes: &'a [u8], at: usize) -> Self {
        Self { bytes, at }
    }

    /// Whether the cursor has reached `end` or the end of the section.
    ///
    /// # Arguments
    ///
    /// * `end` - The unit's end offset.
    fn done(&self, end: usize) -> bool {
        self.at >= end || self.at >= self.bytes.len()
    }

    /// Reads one byte.
    fn u8(&mut self) -> Option<u8> {
        let b = *self.bytes.get(self.at)?;
        self.at += 1;
        Some(b)
    }

    /// Reads `n` little-endian bytes as an unsigned value.
    ///
    /// # Arguments
    ///
    /// * `n` - Byte count, at most eight.
    fn uint(&mut self, n: usize) -> Option<u64> {
        let end = self.at.checked_add(n)?;
        let slice = self.bytes.get(self.at..end)?;
        self.at = end;
        let mut v = 0u64;
        for (k, b) in slice.iter().enumerate().take(8) {
            v |= u64::from(*b) << (k * 8);
        }
        Some(v)
    }

    /// Skips `n` bytes, failing when they are not there.
    ///
    /// # Arguments
    ///
    /// * `n` - How many bytes to pass over.
    fn skip(&mut self, n: usize) -> Option<()> {
        let end = self.at.checked_add(n)?;
        if end > self.bytes.len() {
            return None;
        }
        self.at = end;
        Some(())
    }

    /// Reads an unsigned LEB128.
    fn uleb(&mut self) -> Option<u64> {
        let mut v = 0u64;
        let mut shift = 0u32;
        loop {
            let b = self.u8()?;
            if shift < 64 {
                v |= u64::from(b & 0x7f) << shift;
            }
            shift += 7;
            if b & 0x80 == 0 {
                return Some(v);
            }
            if shift > 128 {
                return None;
            }
        }
    }

    /// Reads a signed LEB128.
    fn sleb(&mut self) -> Option<i64> {
        let mut v = 0i64;
        let mut shift = 0u32;
        loop {
            let b = self.u8()?;
            if shift < 64 {
                v |= i64::from(b & 0x7f) << shift;
            }
            shift += 7;
            if b & 0x80 == 0 {
                if shift < 64 && b & 0x40 != 0 {
                    v -= 1i64 << shift;
                }
                return Some(v);
            }
            if shift > 128 {
                return None;
            }
        }
    }

    /// Reads a NUL-terminated string, moving past it whatever its length.
    ///
    /// # Returns
    ///
    /// Its bytes without the NUL, or `None` when no NUL ends it, which leaves
    /// the cursor at the end: every byte was searched.
    fn cstr(&mut self) -> Option<&'a [u8]> {
        let rest = self.bytes.get(self.at..)?;
        let len = rest.iter().position(|b| *b == 0);
        self.at += len.map_or(rest.len(), |len| len + 1);
        rest.get(..len?)
    }
}

/// Reads a NUL-terminated string at `at` in a string section.
///
/// Only the first [`STRING_MAX`] bytes are searched for its end, so a
/// section with no NUL costs each reference that much, not the section.
///
/// # Arguments
///
/// * `section` - The string section.
/// * `at` - Offset of the string.
///
/// # Returns
///
/// The string, or `None` when the offset is outside the section or the
/// string is longer than [`STRING_MAX`].
fn string_at(section: &[u8], at: usize) -> Option<Cow<'_, str>> {
    let rest = section.get(at..)?;
    let rest = rest.get(..=STRING_MAX).unwrap_or(rest);
    let len = rest.iter().position(|b| *b == 0)?;
    Some(String::from_utf8_lossy(rest.get(..len)?))
}

/// One attribute of an abbreviation: what it is and how it is encoded.
#[derive(Clone, Copy)]
struct Attribute {
    /// `DW_AT_*`.
    at: u64,
    /// `DW_FORM_*`.
    form: u64,
    /// The value itself, for `DW_FORM_implicit_const`.
    implicit: i64,
}

impl Attribute {
    /// Reads one attribute of an abbreviation.
    ///
    /// # Arguments
    ///
    /// * `c` - A cursor at the attribute, left at the next.
    ///
    /// # Returns
    ///
    /// The attribute, or `None` when the bytes run out.
    fn read(c: &mut Cursor<'_>) -> Option<Self> {
        let at = c.uleb()?;
        let form = c.uleb()?;
        let implicit = if form == FORM_IMPLICIT_CONST {
            c.sleb()?
        } else {
            0
        };
        Some(Attribute { at, form, implicit })
    }
}

/// One abbreviation: the shape shared by every entry declaring its code.
struct Abbreviation<'a> {
    /// `DW_TAG_*`.
    tag: u64,
    /// Whether entries of this shape are followed by their children.
    children: bool,
    /// The attributes as the section states them, in the order an entry
    /// carries them ([`Attribute::read`]). A list of them would take 24 bytes
    /// for each two of the file.
    attributes: &'a [u8],
}

/// One abbreviation table, by code.
type Table<'a> = BTreeMap<u64, Abbreviation<'a>>;

/// The abbreviation tables one file's walk has read, by offset.
///
/// Units of one file commonly share a table, and a hostile file points
/// every unit at one large one; each offset is parsed once, and all the
/// parsing together reads at most twice the section's size plus
/// [`ABBREV_SLACK`] bytes. The tables stay until the walk ends, so their heap
/// is the walk's ([`Text::holds`]) past the first [`TABLES_HEAP_MIN`].
struct Abbrevs<'a> {
    /// The `.debug_abbrev` section.
    section: &'a [u8],
    /// Tables read, `None` for an offset that did not parse.
    tables: BTreeMap<usize, Option<std::rc::Rc<Table<'a>>>>,
    /// Bytes the parsing may still read.
    left: usize,
    /// Heap bytes the tables may still take before the walk's.
    heap_free: usize,
}

impl<'a> Abbrevs<'a> {
    /// Starts with nothing read.
    ///
    /// # Arguments
    ///
    /// * `section` - The `.debug_abbrev` section.
    fn new(section: &'a [u8]) -> Self {
        Abbrevs {
            section,
            tables: BTreeMap::new(),
            left: section.len().saturating_add(ABBREV_SLACK),
            heap_free: TABLES_HEAP_MIN,
        }
    }

    /// The table at an offset, read the first time it is asked for.
    ///
    /// # Arguments
    ///
    /// * `offset` - The unit's abbreviation offset.
    /// * `text` - The walk's budgets, which bound the tables' heap.
    ///
    /// # Returns
    ///
    /// The table, or `None` when it does not parse, does not end within the
    /// bytes the parse budget has left, or takes more heap than is left.
    fn at(&mut self, offset: usize, text: &mut Text) -> Option<std::rc::Rc<Table<'a>>> {
        if let Some(table) = self.tables.get(&offset) {
            return table.clone();
        }
        let end = offset.saturating_add(self.left).min(self.section.len());
        let section = self.section.get(..end).unwrap_or_default();
        let mut c = Cursor::new(section, offset);
        let mut count = 0usize;
        let parsed = abbreviations(&mut c, |_, _| count += 1);
        if parsed.is_none() {
            text.leave_unit();
        }
        let table = parsed.and_then(|()| {
            let heap = count
                .saturating_mul(ABBREVIATION_HEAP)
                .saturating_add(TABLE_HEAP);
            let free = self.heap_free.min(heap);
            if !text.holds(heap - free) {
                return None;
            }
            self.heap_free -= free;
            let mut table = Table::new();
            abbreviations(&mut Cursor::new(section, offset), |code, abbreviation| {
                table.insert(code, abbreviation);
            })?;
            Some(std::rc::Rc::new(table))
        });
        self.left = self.left.saturating_sub(c.at.saturating_sub(offset).max(1));
        if table.is_some() || text.holds(UNPARSED_HEAP) {
            self.tables.insert(offset, table.clone());
        }
        table
    }
}

/// Reads one abbreviation table.
///
/// # Arguments
///
/// * `c` - A cursor at the table, left where the parse stopped.
/// * `each` - Takes every abbreviation with its code.
///
/// # Returns
///
/// `None` when the table does not parse to its end.
fn abbreviations<'a>(
    c: &mut Cursor<'a>,
    mut each: impl FnMut(u64, Abbreviation<'a>),
) -> Option<()> {
    loop {
        let code = c.uleb()?;
        if code == 0 {
            return Some(());
        }
        let tag = c.uleb()?;
        let children = c.u8()? != 0;
        let start = c.at;
        let mut end = start;
        while !matches!(Attribute::read(c)?, Attribute { at: 0, form: 0, .. }) {
            end = c.at;
        }
        let attributes = c.bytes.get(start..end)?;
        each(
            code,
            Abbreviation {
                tag,
                children,
                attributes,
            },
        );
    }
}

/// A value read from an attribute, kept only when it could name or place a
/// function.
enum Value<'a> {
    /// An integer: an address, a constant or a reference.
    Int(u64),
    /// The bytes of a string the entry holds itself.
    Text(&'a [u8]),
    /// Where a string is, read ([`Text::at`]) only for a name: the names a
    /// linker uses and the producer's line are most of a string section.
    Stored {
        /// Whether the offset is into `.debug_line_str`.
        lines: bool,
        /// The offset.
        at: usize,
    },
    /// The bytes of an expression, for the attributes whose opcodes place
    /// a variable.
    Expr(&'a [u8]),
    /// A value whose form was understood well enough to pass over.
    Skipped,
}

/// The string sections a unit resolves its names against.
struct Strings<'a> {
    /// `.debug_str`, for `DW_FORM_strp`.
    text: &'a [u8],
    /// `.debug_line_str`, for `DW_FORM_line_strp`.
    lines: &'a [u8],
}

/// How many bytes the forms a unit's header sizes take.
#[derive(Clone, Copy)]
struct Sizes {
    /// `DW_FORM_addr`: the target's address.
    address: usize,
    /// An offset into another section: four in 32-bit DWARF, eight in 64-bit.
    offset: usize,
    /// `DW_FORM_ref_addr`: an address in DWARF 2, an offset from 3 on.
    ref_addr: usize,
}

/// Reads one attribute's value, or passes over it by form.
///
/// A form this does not interpret still has a known length, which is what
/// lets a reader that understands four attributes walk the whole tree without
/// losing its place. An unknown form is the one case it cannot recover from,
/// and it ends the unit rather than guessing a length.
///
/// # Arguments
///
/// * `c` - The cursor, at the value.
/// * `form` - `DW_FORM_*`.
/// * `implicit` - The value for `DW_FORM_implicit_const`.
/// * `sizes` - How wide the unit's sized forms are.
///
/// # Returns
///
/// The value, or `None` when the form is unknown or the bytes run out.
fn value<'a>(c: &mut Cursor<'a>, form: u64, implicit: i64, sizes: Sizes) -> Option<Value<'a>> {
    Some(match form {
        0x01 => Value::Int(c.uint(sizes.address)?),
        0x09 | 0x18 => {
            let n = usize::try_from(c.uleb()?).ok()?;
            let end = c.at.checked_add(n)?;
            let bytes = c.bytes.get(c.at..end)?;
            c.at = end;
            Value::Expr(bytes)
        }
        0x03 => {
            let n = c.uint(2)?;
            c.skip(usize::try_from(n).ok()?)?;
            Value::Skipped
        }
        0x04 => {
            let n = c.uint(4)?;
            c.skip(usize::try_from(n).ok()?)?;
            Value::Skipped
        }
        0x0a => {
            let n = c.u8()?;
            c.skip(usize::from(n))?;
            Value::Skipped
        }
        0x0b | 0x0c | 0x11 | 0x25 | 0x29 => Value::Int(c.uint(1)?),
        0x05 | 0x12 | 0x26 | 0x2a => Value::Int(c.uint(2)?),
        0x27 | 0x2b => Value::Int(c.uint(3)?),
        0x06 | 0x13 | 0x1c | 0x28 | 0x2c => Value::Int(c.uint(4)?),
        0x07 | 0x14 | 0x20 | 0x24 => Value::Int(c.uint(8)?),
        0x1e => {
            c.skip(16)?;
            Value::Skipped
        }
        FORM_REF_ADDR => Value::Int(c.uint(sizes.ref_addr)?),
        0x17 | 0x1d => Value::Int(c.uint(sizes.offset)?),
        0x0d => Value::Int(c.sleb()?.cast_unsigned()),
        0x0f | 0x15 | 0x1a | 0x1b | 0x22 | 0x23 => Value::Int(c.uleb()?),
        0x08 => Value::Text(c.cstr()?),
        0x0e | 0x1f => Value::Stored {
            lines: form == 0x1f,
            at: usize::try_from(c.uint(sizes.offset)?).ok()?,
        },
        0x19 => Value::Int(1),
        FORM_IMPLICIT_CONST => Value::Int(implicit.cast_unsigned()),
        _ => return None,
    })
}

/// One entry's attributes, as far as naming a function needs them.
#[derive(Default)]
struct Entry<'a> {
    /// `DW_AT_name`.
    name: Option<Arc<str>>,
    /// Whether it states a name that is not read, so it is not one without.
    name_unread: bool,
    /// `DW_AT_low_pc`.
    low_pc: Option<u64>,
    /// `DW_AT_abstract_origin` or `DW_AT_specification`: where the name is,
    /// absolute in the section.
    origin: Option<u64>,
    /// `DW_AT_type`: the entry describing this one's type, absolute in the
    /// section.
    type_ref: Option<u64>,
    /// `DW_AT_frame_base`: where a subprogram's locals count from.
    frame_base: Option<&'a [u8]>,
    /// `DW_AT_location`: where a variable lives.
    location: Option<&'a [u8]>,
    /// `DW_AT_byte_size`: a type's width in bytes.
    byte_size: Option<u64>,
    /// `DW_AT_encoding`: how a base type's bits are read.
    encoding: Option<u64>,
    /// `DW_AT_data_member_location`: a member's offset in its struct.
    member_off: Option<u64>,
    /// `DW_AT_const_value`: an enumerator's value.
    const_value: Option<u64>,
    /// `DW_AT_upper_bound` plus one, or `DW_AT_count`: a subrange's length.
    count: Option<u64>,
    /// `DW_AT_prototyped`.
    prototyped: bool,
}

impl<'a> Entry<'a> {
    /// Takes one attribute's value but a name, when it is one an entry keeps.
    ///
    /// # Arguments
    ///
    /// * `a` - The attribute.
    /// * `v` - Its value.
    /// * `unit_base` - The section offset of the unit's header.
    fn take(&mut self, a: &Attribute, v: Value<'a>, unit_base: u64) {
        match (a.at, v) {
            (AT_LOW_PC, Value::Int(v)) => self.low_pc = Some(v),
            (AT_ABSTRACT_ORIGIN | AT_SPECIFICATION, Value::Int(v)) => {
                self.origin = Some(referred(a.form, v, unit_base));
            }
            (AT_TYPE, Value::Int(v)) => self.type_ref = Some(referred(a.form, v, unit_base)),
            (AT_FRAME_BASE, Value::Expr(b)) => self.frame_base = Some(b),
            (AT_LOCATION, Value::Expr(b)) => self.location = Some(b),
            (AT_BYTE_SIZE, Value::Int(v)) => self.byte_size = Some(v),
            (AT_ENCODING, Value::Int(v)) => self.encoding = Some(v),
            (AT_MEMBER_LOCATION, Value::Int(v)) => self.member_off = Some(v),
            (AT_CONST_VALUE, Value::Int(v)) => self.const_value = Some(v),
            (AT_UPPER_BOUND, Value::Int(v)) => self.count = v.checked_add(1),
            (AT_COUNT, Value::Int(v)) => self.count = Some(v),
            (AT_PROTOTYPED, Value::Int(v)) => self.prototyped = v != 0,
            _ => {}
        }
    }
}

/// Reads one entry's attributes.
///
/// # Arguments
///
/// * `c` - The cursor, after the entry's abbreviation code.
/// * `abbreviation` - The entry's shape.
/// * `sizes` - How wide the unit's sized forms are.
/// * `unit_base` - The section offset of the unit's header.
/// * `strings` - The string sections.
/// * `text` - The walk's budgets, charged for the abbreviation and the name.
///
/// # Returns
///
/// The attributes, or `None` when one does not read or the work budget is
/// spent.
fn read_entry<'a>(
    c: &mut Cursor<'a>,
    abbreviation: &Abbreviation<'_>,
    sizes: Sizes,
    unit_base: u64,
    strings: &Strings<'_>,
    text: &mut Text,
) -> Option<Entry<'a>> {
    if !text.works(abbreviation.attributes.len()) {
        return None;
    }
    let mut entry = Entry::default();
    let mut stated = false;
    let mut shape = Cursor::new(abbreviation.attributes, 0);
    while let Some(a) = Attribute::read(&mut shape) {
        stated |= a.at == AT_NAME;
        match (a.at, value(c, a.form, a.implicit, sizes)?) {
            (AT_NAME, Value::Text(name)) if name.len() <= STRING_MAX => {
                entry.name = text.own(name);
            }
            (AT_NAME, Value::Stored { lines, at }) => {
                entry.name = text.at(strings, lines, at, abbreviation.tag);
            }
            (_, v) => entry.take(&a, v, unit_base),
        }
    }
    entry.name_unread = stated && entry.name.is_none();
    let name = entry.name.as_deref().map_or(0, str::len);
    text.works(name.min(OUTSIDE_MAX)).then_some(entry)
}

/// Returns the section offset a reference names.
///
/// A signature (`DW_FORM_ref_sig8`) and an offset into a supplementary file
/// (`DW_FORM_ref_sup4`, `DW_FORM_ref_sup8`) name no entry of this section, so
/// they go to [`NOWHERE`] and read as unresolved, never as the entry that
/// happens to sit at their value.
///
/// # Arguments
///
/// * `form` - `DW_FORM_*` of the reference.
/// * `v` - The value as stored.
/// * `unit_base` - The section offset of the unit's header.
fn referred(form: u64, v: u64, unit_base: u64) -> u64 {
    match form {
        FORM_REF_ADDR => v,
        FORM_REF1..=FORM_REF_UDATA => unit_base.saturating_add(v),
        _ => NOWHERE,
    }
}

/// What one entry contributes to reading a type: its kind, its name, and
/// the entry it is built from.
struct TypeNode {
    /// `DW_TAG_*`.
    tag: u64,
    /// `DW_AT_name`, for the tags that carry one.
    name: Option<Arc<str>>,
    /// `DW_AT_type`, absolute in the section.
    inner: Option<u64>,
    /// `DW_AT_encoding` with `DW_AT_byte_size`: the base type's own facts,
    /// which name the scalar it is.
    scalar: Option<(u64, u64)>,
}

/// Inserts a type-bearing DIE into `nodes` while skipping non-type tags and
/// holding the unit's type map within [`Text::maps`].
///
/// A type whose name is not read is left out, so what refers to it does not
/// resolve, rather than naming a type without a name.
///
/// # Arguments
///
/// * `nodes` - Unit type graph keyed by DIE offset.
/// * `text` - The walk's budgets, which bound `nodes`.
/// * `here` - Section offset of the current DIE.
/// * `tag` - `DW_TAG_*` of the current DIE.
/// * `entry` - Parsed attributes of the current DIE.
fn record_type_node(
    nodes: &mut BTreeMap<u64, TypeNode>,
    text: &mut Text,
    here: u64,
    tag: u64,
    entry: &Entry<'_>,
) {
    if is_type(tag) && !entry.name_unread && text.maps(NODE_HEAP) {
        nodes.insert(
            here,
            TypeNode {
                tag,
                name: entry.name.clone(),
                inner: entry.type_ref,
                scalar: entry.encoding.zip(entry.byte_size),
            },
        );
    }
}

/// Tells whether an entry is a type, or may be one: any tag but those known to
/// be none.
///
/// # Arguments
///
/// * `tag` - `DW_TAG_*` of the entry.
fn is_type(tag: u64) -> bool {
    !matches!(
        tag,
        0x0b | 0x11
            | 0x1d
            | 0x39
            | 0x3c
            | TAG_IMPORTED_DECLARATION
            | TAG_IMPORTED_MODULE
            | TAG_TEMPLATE_TYPE
            | TAG_TEMPLATE_VALUE
            | TAG_CALL_SITE
            | TAG_CALL_SITE_PARAMETER
            | TAG_GNU_CALL_SITE
            | TAG_GNU_CALL_SITE_PARAMETER
            | TAG_SUBPROGRAM
            | TAG_FORMAL_PARAMETER
            | TAG_VARIABLE
            | TAG_MEMBER
            | TAG_ENUMERATOR
            | TAG_SUBRANGE
    )
}

/// Tells whether [`type_name`] spells a type around the one it is built from,
/// whatever its own name.
///
/// # Arguments
///
/// * `tag` - `DW_TAG_*` of the type.
fn wraps(tag: u64) -> bool {
    matches!(
        tag,
        TAG_POINTER
            | TAG_REFERENCE
            | TAG_RVALUE_REFERENCE
            | TAG_CONST
            | TAG_VOLATILE
            | TAG_ARRAY
            | TAG_SUBROUTINE
    )
}

/// Reads the entry of a unit at a section offset again, with its tag: `None` when
/// none reads there or the work budget is spent.
type ReadAt<'a> = dyn Fn(u64, &mut Text) -> Option<(u64, Entry<'a>)> + 'a;

/// What reads a unit's entries again.
struct Reread<'r, 'a> {
    /// Which of them it reads.
    missed: Missed,
    /// Reads the one at an offset.
    at: &'r ReadAt<'a>,
}

/// What a type is read again for ([`fetch_type`]).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Need {
    /// A function's signature, spelled by [`type_name`].
    ///
    /// A struct kept before gives its heap for one ([`Text::frees_type`]), so a
    /// program's own types, which stand after its headers', still name what its
    /// functions take.
    Signature,
    /// A struct's member, resolved by [`type_expr`], which looks through a
    /// typedef. It takes no heap of another struct.
    Member,
}

/// Adds the types a signature or a member is made of to the unit's map, when
/// the walk had no room for them as it passed ([`Missed`]).
///
/// # Arguments
///
/// * `nodes` - The unit's type entries, by section offset.
/// * `at` - The type, or `None` for `void`.
/// * `read` - Reads an entry of the unit again, `None` for a unit whose entries
///   were all taken: there a reference to no type is the file's own fault.
/// * `need` - What the type is for.
/// * `text` - The walk's budgets.
///
/// # Returns
///
/// Whether none of the unit's own is left out for want of room or unreadable. A
/// type in another unit is never looked up, so it does not count.
fn fetch_type(
    nodes: &mut BTreeMap<u64, TypeNode>,
    at: Option<u64>,
    read: Option<&Reread<'_, '_>>,
    need: Need,
    text: &mut Text,
) -> bool {
    let Some(read) = read else {
        return true;
    };
    let mut next = at;
    for _ in 0..TYPE_DEPTH {
        let Some(at) = next.filter(|&at| read.missed.place(at).is_some()) else {
            return true;
        };
        if !nodes.contains_key(&at) && read.missed.starts_at(at) {
            let room = match need {
                Need::Signature => text.frees_type(),
                Need::Member => text.has_type_room(),
            };
            if let Some((tag, entry)) = room.then(|| (read.at)(at, text)).flatten() {
                record_type_node(nodes, text, at, tag, &entry);
            }
        }
        let Some(node) = nodes.get(&at) else {
            return false;
        };
        let through = need == Need::Member && node.tag == TAG_TYPEDEF;
        next = node
            .inner
            .filter(|_| node.name.is_none() || wraps(node.tag) || through);
    }
    true
}

/// Spells the types of the parameters a unit's functions list.
///
/// # Arguments
///
/// * `out` - The functions.
/// * `unresolved` - The parameters, as (place of the function, place in its
///   list, type reference).
/// * `nodes` - The unit's type entries, by section offset, which receive those
///   read again.
/// * `read` - Reads an entry of the unit again ([`fetch_type`]).
/// * `text` - Budget charged for the spelling.
fn spell_parameters(
    out: &mut [Walked],
    unresolved: Vec<(usize, usize, Option<u64>)>,
    nodes: &mut BTreeMap<u64, TypeNode>,
    read: Option<&Reread<'_, '_>>,
    text: &mut Text,
) {
    for (owner, slot, type_ref) in unresolved {
        if let Some(p) = out
            .get_mut(owner)
            .and_then(|f| f.children.as_mut()?.parameters.get_mut(slot))
            && text.has_copy()
        {
            fetch_type(nodes, type_ref, read, Need::Signature, text);
            p.type_name = spell(nodes, type_ref, text).filter(|t| text.copy(t.len()));
        }
    }
}

/// Spells a type as C source ([`type_name`]) within the walk's work budget.
///
/// Every link of the chain copies the text after it once more, so the name the
/// chain ends in is charged once for each before any of it is built.
///
/// # Arguments
///
/// * `nodes` - Every type entry of the unit, by section offset.
/// * `at` - Where to start, or `None` for `void`.
/// * `text` - The walk's budgets.
///
/// # Returns
///
/// The type, or `None` when the chain does not resolve or the budget is spent.
fn spell(nodes: &BTreeMap<u64, TypeNode>, at: Option<u64>, text: &mut Text) -> Option<String> {
    let mut end = at.and_then(|at| nodes.get(&at));
    let mut links = 1;
    for _ in 1..TYPE_DEPTH {
        let Some(node) = end.filter(|n| n.name.is_none() || wraps(n.tag)) else {
            break;
        };
        end = node.inner.and_then(|at| nodes.get(&at));
        links += 1;
    }
    let name = end.and_then(|node| node.name.as_deref());
    let bytes = links * (LINK_TEXT + name.map_or(0, str::len));
    text.works(bytes)
        .then(|| type_name(nodes, at, TYPE_DEPTH))
        .flatten()
}

/// Renders a type as C source by following the chain from `at`.
///
/// A type is a chain of entries: a parameter points at a `const`, which
/// points at a pointer, which points at a base type. Following it is what
/// turns `uint64_t` into `const char *`. A typedef keeps its own name,
/// because `HANDLE` is what the source said and what a reader recognizes.
///
/// # Arguments
///
/// * `nodes` - Every type entry of the unit, by section offset.
/// * `at` - Where to start, or `None` for `void`.
/// * `depth` - Remaining links to follow, against a circular chain.
///
/// # Returns
///
/// The type as C source, or `None` when the chain does not resolve.
fn type_name(nodes: &BTreeMap<u64, TypeNode>, at: Option<u64>, depth: u32) -> Option<String> {
    let Some(at) = at else {
        return Some(String::from("void"));
    };
    if depth == 0 {
        return None;
    }
    let node = nodes.get(&at)?;
    let inner = || type_name(nodes, node.inner, depth - 1);
    match node.tag {
        TAG_POINTER => {
            let to = inner()?;
            Some(if to.ends_with('*') {
                format!("{to}*")
            } else {
                format!("{to} *")
            })
        }
        TAG_REFERENCE => Some(format!("{} &", inner()?)),
        TAG_RVALUE_REFERENCE => Some(format!("{} &&", inner()?)),
        TAG_CONST => {
            let to = inner()?;
            Some(if to.ends_with('*') {
                format!("{to} const")
            } else {
                format!("const {to}")
            })
        }
        TAG_VOLATILE => Some(format!("volatile {}", inner()?)),
        TAG_ARRAY => Some(format!("{}[]", inner()?)),
        TAG_SUBROUTINE => Some(format!("{} ()", inner()?)),
        TAG_STRUCTURE | TAG_CLASS => node
            .name
            .as_ref()
            .map(|n| format!("struct {n}"))
            .or_else(|| Some(String::from("struct"))),
        TAG_UNION => node
            .name
            .as_ref()
            .map(|n| format!("union {n}"))
            .or_else(|| Some(String::from("union"))),
        TAG_ENUMERATION => node
            .name
            .as_ref()
            .map(|n| format!("enum {n}"))
            .or_else(|| Some(String::from("enum"))),
        _ => match &node.name {
            Some(name) => Some(name.to_string()),
            None => node.inner.and_then(|_| inner()),
        },
    }
}

/// The base a subprogram's `DW_OP_fbreg` offsets count from, when the
/// expression it states names one the decompiler's own slots cross to.
#[derive(Clone, Copy, PartialEq, Eq)]
enum FrameBase {
    /// `DW_OP_call_frame_cfa`: the caller's stack pointer before the call, above
    /// the entry slot zero by what the call pushed
    /// ([`Isa::pushed_by_call`]).
    Caller,
    /// `DW_OP_regN` naming x86's frame pointer: `rbp` or `ebp`, a word below the
    /// entry slot zero once the prologue pushes it. Elsewhere the prologue
    /// alone says where in the frame the register points.
    FramePointer,
}

/// Reads the frame base a subprogram states.
///
/// A compiler states one of two shapes: the canonical frame address, or
/// the frame pointer register a frame that keeps one. Anything else - a
/// register plus an offset, a memory dereference, more than one opcode -
/// names a base this reader cannot place against the entry stack pointer,
/// and the subprogram's locals contribute nothing rather than land on
/// slots guessed at.
///
/// # Arguments
///
/// * `expr` - The expression's bytes.
/// * `pushed` - Bytes a call pushes, which tell x86 and its two widths apart.
///
/// # Returns
///
/// The base, or `None` when the expression names none this reads.
fn frame_base(expr: &[u8], pushed: i64) -> Option<FrameBase> {
    match expr {
        [OP_CALL_FRAME_CFA] => Some(FrameBase::Caller),
        [reg] if matches!(reg, OP_REG0..=OP_REG_LAST) => {
            frame_pointer(u64::from(*reg - OP_REG0), pushed)
        }
        [OP_REGX, reg] => frame_pointer(u64::from(*reg), pushed),
        _ => None,
    }
}

/// Whether a DWARF register number names the frame pointer.
///
/// # Arguments
///
/// * `reg` - The register number the expression states.
/// * `pushed` - Bytes a call pushes, which tell x86 and its two widths apart.
///
/// # Returns
///
/// [`FrameBase::FramePointer`] when the register is `rbp` (6) on x86-64 or
/// `ebp` (5) on x86, else `None`.
fn frame_pointer(reg: u64, pushed: i64) -> Option<FrameBase> {
    let fp = match pushed {
        8 => 6,
        4 => 5,
        _ => return None,
    };
    (reg == fp).then_some(FrameBase::FramePointer)
}

/// Reads the frame offset a variable's location states.
///
/// Only a whole-expression `DW_OP_fbreg` places a variable in its frame;
/// one padded with further opcodes, or built from any other opcode, states
/// a location this reader does not reduce to a slot and contributes
/// nothing.
///
/// # Arguments
///
/// * `expr` - The expression's bytes.
///
/// # Returns
/// The signed offset from the subprogram's frame base, or `None` when the
/// expression states no plain frame-relative location.
fn fbreg(expr: &[u8]) -> Option<i64> {
    let mut c = Cursor::new(expr, 0);
    (c.u8()? == OP_FBREG)
        .then(|| c.sleb())
        .flatten()
        .filter(|_| c.done(expr.len()))
}

/// The scalar a base type states, in the language the user types spell.
///
/// # Arguments
///
/// * `encoding` - `DW_ATE_*`.
/// * `size` - The width in bytes.
///
/// # Returns
///
/// The scalar, or `None` for an encoding or width the language does not
/// spell.
fn scalar(encoding: u64, size: u64) -> Option<TypeExpr> {
    Some(match (encoding, size) {
        (0x05, 1) => TypeExpr::I8,
        (0x05, 2) => TypeExpr::I16,
        (0x05, 4) => TypeExpr::I32,
        (0x05, 8) => TypeExpr::I64,
        (0x07, 1) => TypeExpr::U8,
        (0x07, 2) => TypeExpr::U16,
        (0x07, 4) => TypeExpr::U32,
        (0x07, 8) => TypeExpr::U64,
        (0x04, 4) => TypeExpr::F32,
        (0x04, 8) => TypeExpr::F64,
        (0x06, 1) => TypeExpr::Char,
        (0x02, 1) => TypeExpr::U8,
        _ => return None,
    })
}

/// Renders a type in the language the user types spell, by following the
/// chain from `at`.
///
/// The C source [`type_name`] spells serves a signature; a struct layout
/// proposal must be a type an agent can state back, so the chain resolves
/// to the language's scalars and pointers, a named struct or enum by its
/// name, and a typedef to what it stands for. An array, a function type
/// or an encoding the language does not spell resolves to nothing, and a
/// member it types contributes none of itself.
///
/// # Arguments
///
/// * `nodes` - Every type entry of the unit, by section offset.
/// * `at` - Where to start, or `None` for `void`.
/// * `depth` - Remaining links to follow, against a circular chain.
/// * `text` - Budget charged for each `TypeExpr::Named` allocation.
///
/// # Returns
///
/// The type, or `None` when the chain does not resolve into the language or
/// its named leaf exceeds `text`.
fn type_expr(
    nodes: &BTreeMap<u64, TypeNode>,
    at: Option<u64>,
    depth: u32,
    text: &mut Text,
) -> Option<TypeExpr> {
    let at = at?;
    if depth == 0 {
        return None;
    }
    let node = nodes.get(&at)?;
    match node.tag {
        TAG_POINTER => Some(TypeExpr::Ptr(Box::new(
            type_expr(nodes, node.inner, depth - 1, text).unwrap_or(TypeExpr::U8),
        ))),
        TAG_CONST | TAG_VOLATILE | TAG_TYPEDEF => type_expr(nodes, node.inner, depth - 1, text),
        TAG_STRUCTURE | TAG_CLASS | TAG_UNION | TAG_ENUMERATION => {
            let n = node.name.as_deref().filter(|n| is_ident(n))?;
            (text.has_copy() && text.copy(n.len())).then(|| TypeExpr::Named(n.to_owned()))
        }
        _ => node
            .scalar
            .and_then(|(encoding, size)| scalar(encoding, size)),
    }
}

/// Reads the entry a code opens, noting the unit left when it does not read
/// ([`Text::leave_unit`]).
///
/// # Arguments
///
/// * `c` - The cursor, after the code.
/// * `code` - The code, or `None` when the unit ends inside it.
/// * `table` - The unit's abbreviations.
/// * `sizes` - How wide the unit's sized forms are.
/// * `unit_base` - The section offset of the unit's header.
/// * `strings` - The string sections.
/// * `text` - The walk's budgets.
///
/// # Returns
///
/// The entry with its shape, or `None` when there is no more to read of the
/// unit.
fn next_entry<'t, 'a, 's>(
    c: &mut Cursor<'a>,
    code: Option<u64>,
    table: &'t Table<'s>,
    sizes: Sizes,
    unit_base: u64,
    strings: &Strings<'_>,
    text: &mut Text,
) -> Option<(&'t Abbreviation<'s>, Entry<'a>)> {
    let shape = code.and_then(|code| table.get(&code));
    let entry = shape.and_then(|shape| read_entry(c, shape, sizes, unit_base, strings, text));
    if entry.is_none() {
        text.leave_unit();
    }
    shape.zip(entry)
}

/// One type the unit states, gathered until its members resolve.
struct Stated {
    /// The type's name.
    name: String,
    /// `DW_AT_byte_size`.
    size: u64,
    /// The members, as (name, offset, type reference).
    members: Vec<(String, u64, Option<u64>)>,
    /// The enumerator values, as (value, name).
    values: Vec<(u64, String)>,
    /// Whether this is an enumeration rather than a struct.
    is_enum: bool,
    /// Whether one of its members is not read, so none is kept: a list with a
    /// gap would pass for the whole type.
    cut: bool,
}

impl Stated {
    /// Returns how many members and values there are.
    fn entries(&self) -> usize {
        self.members.len() + self.values.len()
    }
}

/// Reads one unit's header, returning what walking its entries needs.
///
/// DWARF 5 puts the unit's kind before the address size, and after the
/// abbreviation offset what that kind adds; 2 through 4 put the abbreviation
/// offset first and the address size last.
///
/// # Arguments
///
/// * `c` - A cursor at the unit's start; left at the first entry.
///
/// # Returns
///
/// `(end offset, abbreviation offset, sizes)`, or `None` when the header does
/// not parse or the version is not read.
fn unit_header(c: &mut Cursor<'_>) -> Option<(usize, u64, Sizes)> {
    let mut length = c.uint(4)?;
    let mut offset = 4usize;
    if length == 0xffff_ffff {
        offset = 8;
        length = c.uint(8)?;
    }
    if length == 0 {
        return None;
    }
    let end = usize::try_from(length).ok()?.checked_add(c.at)?;
    let version = c.uint(2)?;
    let (address, abbrev_offset) = if version >= 5 {
        let kind = c.u8()?;
        let size = c.u8()?;
        let abbrev_offset = c.uint(offset)?;
        c.skip(match kind {
            UT_TYPE | UT_SPLIT_TYPE => SIGNATURE_LEN + offset,
            UT_SKELETON | UT_SPLIT_COMPILE => SIGNATURE_LEN,
            _ => 0,
        })?;
        (usize::from(size), abbrev_offset)
    } else if version >= 2 {
        let off = c.uint(offset)?;
        (usize::from(c.u8()?), off)
    } else {
        return None;
    };
    let ref_addr = if version == 2 { address } else { offset };
    let sizes = Sizes {
        address,
        offset,
        ref_addr,
    };
    Some((end, abbrev_offset, sizes))
}

/// Reads the named functions out of a program's debug information.
///
/// A function's parameters and locals are the entries under its own: one
/// with no children opens no scope, so the parameters of the entries after
/// it, such as an inlined function's abstract instance, stay theirs.
///
/// A unit that does not parse is skipped and the rest of the file still
/// reads, which matters on a rebuilt image where one section may be damaged.
/// Nothing in a unit is read past its end, whatever length it states, and one
/// without entries is passed over.
/// The names and type text copied out are held to `text`'s copy budget, and
/// what is read again to its work budget: the walk stops at the entry that
/// spends one. A function whose children are not all read, for that or as its
/// unit ends before them, lists no parameters, and such a type is left out.
///
/// # Arguments
///
/// * `info` - `.debug_info`.
/// * `abbrev` - `.debug_abbrev`.
/// * `strings` - The string sections.
/// * `pushed` - Bytes a call pushes, by which a frame's slots are counted.
/// * `text` - The interned-string and copy budgets for this read.
///
/// # Returns
///
/// The named functions, and the stated types by name.
fn read_in(
    info: &[u8],
    abbrev: &[u8],
    strings: &Strings<'_>,
    pushed: i64,
    text: &mut Text,
) -> Debug {
    let mut out: Vec<Walked> = Vec::new();
    let mut typedefs = Typedefs::default();
    let mut globals: Vec<Global> = Vec::new();
    let mut tables = Abbrevs::new(abbrev);
    let mut at = 0usize;
    let mut units = 0usize;
    while !text.spent() && units < UNITS_MAX && at.saturating_add(11) < info.len() {
        units += 1;
        let at_start = at;
        let mut c = Cursor::new(info, at);
        let Some((body_end, abbrev_offset, sizes)) = unit_header(&mut c) else {
            text.unparsed |= info.iter().skip(at).any(|&b| b != 0);
            break;
        };
        at = body_end;
        let end = body_end.min(info.len());
        c.bytes = info.get(..end).unwrap_or_default();
        if c.done(end) {
            continue;
        }
        let offset = usize::try_from(abbrev_offset).ok();
        let Some(table) = offset.and_then(|o| tables.at(o, text)) else {
            typedefs.cut = true;
            continue;
        };
        let first = out.len();
        let mut signed = false;
        let mut depth: Vec<bool> = Vec::new();
        let mut open: Vec<usize> = Vec::new();
        let mut open_level: Vec<usize> = Vec::new();
        let mut type_scopes: Vec<Option<usize>> = Vec::new();
        let (mut missed, unit_bytes) = (Missed::new(c.at..end), c.bytes);
        let mut nodes: BTreeMap<u64, TypeNode> = BTreeMap::new();
        let mut unresolved_params: Vec<(usize, usize, Option<u64>)> = Vec::new();
        let mut unit_globals: Vec<(String, Option<u64>, Option<u64>)> = Vec::new();
        let mut array_scopes: Vec<Option<u64>> = Vec::new();
        let mut counts: BTreeMap<u64, u64> = BTreeMap::new();
        let unit_base = u64::try_from(at_start).unwrap_or(0);
        let reserve = text.copy_left / 4;
        let skipped = text.skipped;
        while !text.spent() && !c.done(end) {
            let here = from_usize(c.at);
            text.paces(info.len() - c.at, info.len());
            let code = c.uleb();
            if code == Some(0) {
                if depth.pop() == Some(true) {
                    open.pop();
                    open_level.pop();
                }
                if let Some(Some(at)) = type_scopes.pop() {
                    text.close(at);
                }
                array_scopes.pop();
                continue;
            }
            let read = next_entry(&mut c, code, &table, sizes, unit_base, strings, text);
            let Some((abbreviation, entry)) = read else {
                break;
            };
            missed.record(&mut nodes, text, here, abbreviation.tag, &entry);
            typedefs.cut |= abbreviation.tag == TAG_TYPEDEF && entry.name_unread;
            if abbreviation.tag == TAG_VARIABLE
                && let Some(name) = entry.name.as_ref().filter(|n| is_ident(n))
                && text.copy_above(name.len(), reserve)
            {
                let word = sizes.address;
                let addr = entry.location.and_then(|e| match e.split_first() {
                    Some((&OP_ADDR, rest)) if rest.len() == word => Cursor::new(rest, 0).uint(word),
                    Some(_) | None => None,
                });
                if (addr.is_some() || (open.is_empty() && entry.location.is_none()))
                    && text.lists(globals.len() + unit_globals.len(), GLOBALS_MAX)
                    && text.takes_global()
                {
                    let global = (name.to_string(), addr, entry.type_ref);
                    keep(&mut unit_globals, global, LIST_STEP);
                }
            }
            if abbreviation.tag == TAG_SUBRANGE
                && let (Some(Some(array)), Some(n)) = (array_scopes.last(), entry.count)
                && text.maps(COUNT_HEAP)
            {
                counts.insert(*array, n);
            }
            let named_function = abbreviation.tag == TAG_SUBPROGRAM
                && entry.low_pc.is_some()
                && entry.name.is_some();
            if abbreviation.tag == TAG_SUBPROGRAM {
                signed |= entry.prototyped || entry.type_ref.is_some();
                let name = match (&entry.name, entry.origin) {
                    (Some(name), _) => Some(Naming::Is(Arc::clone(name))),
                    (None, Some(origin)) if entry.low_pc.is_some() => Some(Naming::Of(origin)),
                    (None, _) => None,
                };
                let name = name.filter(|_| text.holds(SUBPROGRAM_HEAP));
                if named_function {
                    if let Some(Naming::Is(name)) = &name
                        && !text.copy_above(name.len(), reserve)
                    {
                        break;
                    }
                    let owner = if name.is_some() {
                        out.len()
                    } else {
                        usize::MAX
                    };
                    open.extend(abbreviation.children.then_some(owner));
                    open_level.extend(abbreviation.children.then_some(depth.len()));
                }
                if let Some(name) = name {
                    keep(
                        &mut out,
                        Walked::read(here, name, &entry, pushed),
                        LIST_STEP,
                    );
                }
            } else if abbreviation.tag == TAG_FORMAL_PARAMETER
                && open_level.last().is_some_and(|l| l + 1 == depth.len())
                && let Some(owner) = open.last().copied()
                && let Some(f) = out.get_mut(owner)
            {
                let name = entry.name.as_deref().unwrap_or_default();
                if let Some(slot) = take_parameter(f, name, text, reserve) {
                    unresolved_params.push((owner, slot, entry.type_ref));
                }
            } else if abbreviation.tag == TAG_VARIABLE
                && let (Some(name), Some(expr)) = (&entry.name, entry.location)
                && let Some(owner) = open.last().copied()
            {
                let slot = out
                    .get(owner)
                    .and_then(|f| f.frame_base)
                    .zip(fbreg(expr))
                    .and_then(|(base, off)| match base {
                        FrameBase::Caller => slot_held(off.checked_add(pushed)?),
                        FrameBase::FramePointer => {
                            frame_slot(i32::try_from(off).ok()?, true, pushed, 0)
                        }
                    });
                if local_name_ok(name)
                    && text.copy_above(name.len(), reserve)
                    && let (Some(f), Some(slot)) = (out.get_mut(owner), slot)
                {
                    text.keep_local(f, slot, name);
                }
            } else if !text.spent()
                && let Some(owner) = type_scopes.last().copied().flatten()
            {
                take_member(owner, abbreviation.tag, &entry, text, reserve);
            }
            let opened = open_type(abbreviation, &entry, text, reserve);
            if abbreviation.children {
                if depth.len() >= DIE_DEPTH_MAX {
                    text.unread = true;
                    break;
                }
                depth.push(named_function);
                type_scopes.push(opened);
                array_scopes.push((abbreviation.tag == TAG_ARRAY).then_some(here));
            }
        }
        let partial = text.skipped > skipped || !c.done(end);
        end_scopes(&mut out, &open, &type_scopes, text);
        let read = |at: u64, text: &mut Text| {
            let at = usize::try_from(at).ok()?;
            let mut c = Cursor::new(unit_bytes, at);
            let shape = c.uleb().and_then(|code| table.get(&code));
            let entry =
                shape.and_then(|shape| read_entry(&mut c, shape, sizes, unit_base, strings, text));
            let paid = text.works(c.at.saturating_sub(at));
            shape.map(|shape| shape.tag).zip(entry).filter(|_| paid)
        };
        let read = Reread { missed, at: &read };
        let read = partial.then_some(&read);
        resolve_unit(&mut out[first..], &mut nodes, read, signed, text);
        typedefs.cut |= partial;
        collect_typedefs(&nodes, text, &mut typedefs);
        spell_parameters(&mut out, unresolved_params, &mut nodes, read, text);
        resolve_globals(unit_globals, &nodes, &counts, text, &mut globals);
        collect_user_types(&mut nodes, read, text);
        text.end_unit(drop_undefined(&mut out, first));
    }
    let rest = info.get(at..).unwrap_or_default();
    let unread = rest.iter().any(|&b| b != 0);
    typedefs.cut |= unread || text.spent() || text.skipped > 0;
    alias_structs(&typedefs, text);
    out.sort_unstable_by(|l, r| {
        let key = |f: &Walked| (f.extent, f.at);
        l.low_pc
            .cmp(&r.low_pc)
            .then_with(|| l.name().cmp(&r.name()))
            .then_with(|| key(l).cmp(&key(r)))
    });
    out.dedup_by(|l, r| l.low_pc == r.low_pc);
    globals.sort_by(|l, r| l.addr.cmp(&r.addr).then_with(|| l.name.cmp(&r.name)));
    globals.dedup_by(|l, r| l.addr == r.addr && l.name == r.name);
    Debug {
        subprograms: out.into_iter().map(Walked::finish).collect(),
        types: std::mem::take(&mut text.types),
        typedefs,
        globals,
        skipped: text.skipped,
        unread: text.unread || text.spent() || units == UNITS_MAX,
        capped: text.capped,
        unparsed: text.unparsed,
    }
}

/// Leaves out the parameters of the functions, and the types, that a unit ends
/// inside.
///
/// # Arguments
///
/// * `out` - The functions.
/// * `functions` - The places in `out` of those still open.
/// * `types` - The types still open, by their places in [`Text::stated`].
/// * `text` - The walk's budgets.
fn end_scopes(out: &mut [Walked], functions: &[usize], types: &[Option<usize>], text: &mut Text) {
    for &owner in functions {
        text.leave_unit();
        if let Some(f) = out.get_mut(owner) {
            cut_parameters(f.children.get_or_insert_default(), text);
        }
    }
    for &at in types.iter().flatten() {
        text.leave_unit();
        text.cut_type(at);
    }
}

/// Resolves the types of one compilation unit's variables of static storage.
///
/// # Arguments
///
/// * `unit` - The variables, as (name, address, type reference).
/// * `nodes` - Unit type graph keyed by DIE offset.
/// * `counts` - The lengths of the unit's arrays, by DIE offset.
/// * `text` - The walk's budgets, charged for the types.
/// * `globals` - The file's variables so far, which receive them.
fn resolve_globals(
    unit: Vec<(String, Option<u64>, Option<u64>)>,
    nodes: &BTreeMap<u64, TypeNode>,
    counts: &BTreeMap<u64, u64>,
    text: &mut Text,
    globals: &mut Vec<Global>,
) {
    for (name, addr, type_ref) in unit {
        let ty = match type_ref.and_then(|at| nodes.get(&at)) {
            Some(node) if node.tag == TAG_ARRAY => type_expr(nodes, node.inner, TYPE_DEPTH, text)
                .map(|elem| {
                    let len = type_ref
                        .and_then(|at| counts.get(&at))
                        .copied()
                        .filter(|n| (1..=ARRAY_LEN_MAX).contains(n))
                        .unwrap_or(1);
                    TypeExpr::Array(Box::new(elem), len)
                }),
            Some(_) | None => type_expr(nodes, type_ref, TYPE_DEPTH, text),
        }
        .filter(|ty| text.spares(boxes_heap(ty)));
        let type_name = text
            .has_copy()
            .then(|| spell(nodes, type_ref, text))
            .flatten()
            .filter(|t| text.copy(t.len()));
        let global = Global {
            name,
            addr,
            type_name,
            ty,
        };
        keep(globals, global, LIST_STEP);
    }
}

/// Resolves one compilation unit's `DW_TAG_typedef` entries into `typedefs`,
/// and the size its base types give a `long`.
///
/// # Arguments
///
/// * `nodes` - Unit type graph keyed by DIE offset.
/// * `text` - Budgets charged for the spellings kept and repeated.
/// * `typedefs` - Output receiving resolved typedefs.
fn collect_typedefs(nodes: &BTreeMap<u64, TypeNode>, text: &mut Text, typedefs: &mut Typedefs) {
    for node in nodes.values() {
        if node.tag == TAG_BASE {
            if node.name.as_deref().is_some_and(is_long) {
                typedefs.state_long(node.scalar.map(|(_, bytes)| bytes));
            }
            continue;
        }
        if node.tag != TAG_TYPEDEF {
            continue;
        }
        let Some(name) = node.name.as_deref().filter(|n| is_ident(n)) else {
            continue;
        };
        let known = typedefs.types.get(name);
        if matches!(known, Some(None)) {
            continue;
        }
        let repeats = known.is_some();
        if !repeats && !(text.has_copy() && text.lists(typedefs.types.len(), TYPES_MAX)) {
            typedefs.cut = true;
            continue;
        }
        let to = typedef_target(nodes, node.inner, name, text);
        let len = to.as_ref().map_or(0, String::len);
        if repeats || text.copy(name.len().saturating_add(len)) && text.spares(TYPEDEF_HEAP) {
            let base = base_end(nodes, node.inner);
            typedefs.define(name, to.map(|to| Definition { to, base }));
        }
    }
}

/// Adds an alias of a struct for each typedef that names it by its tag, so a
/// pointer to the typedef reaches the struct's fields.
///
/// # Arguments
///
/// * `typedefs` - The file's typedefs.
/// * `text` - The walk's budgets, with the file's structs and enums, which receive
///   the aliases.
fn alias_structs(typedefs: &Typedefs, text: &mut Text) {
    for (name, to) in typedefs.settled() {
        if text.has_copy()
            && let Some(tag) = to.strip_prefix("struct ")
            && tag != name
            && matches!(text.types.get(tag), Some(UserType::Struct(_)))
            && !text.types.contains_key(name)
            && text.copy(name.len().saturating_add(tag.len()))
        {
            let alias = UserType::Alias(TypeExpr::Named(tag.to_owned()));
            text.keep_type(name.clone(), alias);
        }
    }
}

/// Spells the C type one typedef stands for.
///
/// # Arguments
///
/// * `nodes` - Unit type graph keyed by DIE offset.
/// * `at` - The type the typedef refers to, or `None` for `void`.
/// * `name` - The typedef's name, which an unnamed structure takes.
/// * `text` - The walk's budgets, charged for the spelling ([`spell`]).
///
/// # Returns
///
/// The type, or `None` when the chain does not resolve, or ends in a function,
/// an array, a reference or the name itself, or when the budget is spent.
fn typedef_target(
    nodes: &BTreeMap<u64, TypeNode>,
    at: Option<u64>,
    name: &str,
    text: &mut Text,
) -> Option<String> {
    let to = spell(nodes, at, text)?;
    let to = match to.as_str() {
        "struct" | "union" | "enum" => format!("{to} {name}"),
        _ => to,
    };
    let words: Vec<&str> = to.split_whitespace().collect();
    let tagged = words
        .iter()
        .zip(words.iter().skip(1))
        .all(|(kw, next)| !matches!(*kw, "struct" | "union" | "enum") || is_ident(next))
        && !matches!(words.last(), Some(&("struct" | "union" | "enum")));
    (tagged && !to.contains(['(', '[', '&']) && to != name).then_some(to)
}

/// Returns the base type a chain of typedefs and qualifiers ends in, or `None` when it ends in anything else or states none.
///
/// # Arguments
///
/// * `nodes` - Unit type graph keyed by DIE offset.
/// * `at` - Where to start, or `None` for `void`.
fn base_end(nodes: &BTreeMap<u64, TypeNode>, mut at: Option<u64>) -> Option<BaseEnd> {
    for _ in 0..TYPE_DEPTH {
        let node = nodes.get(&at?)?;
        match node.tag {
            TAG_CONST | TAG_VOLATILE | TAG_TYPEDEF => at = node.inner,
            TAG_BASE => {
                return Some(BaseEnd {
                    scalar: node.scalar?,
                    plain_char: node.name.as_deref() == Some("char"),
                });
            }
            _ => return None,
        }
    }
    None
}

/// Tells whether a word is one of those C spells an integer type of.
///
/// # Arguments
///
/// * `word` - One word of a type.
fn is_integer_word(word: &str) -> bool {
    matches!(word, "unsigned" | "signed" | "short" | "long" | "int")
}

/// Tells whether a base type's name is a `long`, signed or not.
///
/// # Arguments
///
/// * `name` - The name (`long unsigned int`).
fn is_long(name: &str) -> bool {
    name.split_whitespace().all(is_integer_word)
        && name.split_whitespace().filter(|w| *w == "long").count() == 1
}

/// Tells whether two spellings are one C type.
///
/// Compilers order the words of an integer type differently (`long unsigned
/// int`, `unsigned long`), and one file may hold units of several.
///
/// # Arguments
///
/// * `a` - One type, as [`type_name`] spells it.
/// * `b` - The other.
fn same_type(a: &str, b: &str) -> bool {
    let read = |spelled| {
        let words = str::split_whitespace(spelled);
        let (mut integer, rest): (Vec<&str>, Vec<&str>) = words.partition(|w| is_integer_word(w));
        if integer.len() > 1 {
            integer.retain(|w| *w != "int");
        }
        integer.sort_unstable();
        (integer, rest)
    };
    a == b || read(a) == read(b)
}

/// Adds a struct or an enum to the types the unit states, when it is one that has
/// children and the budgets have room for it.
///
/// # Arguments
///
/// * `shape` - The entry's shape.
/// * `entry` - The entry.
/// * `text` - The walk's budgets.
/// * `floor` - Bytes of the name budget left for the types.
///
/// # Returns
///
/// Its place in [`Text::stated`], or `None` when it is not added.
fn open_type(
    shape: &Abbreviation<'_>,
    entry: &Entry<'_>,
    text: &mut Text,
    floor: usize,
) -> Option<usize> {
    let laid_out = matches!(
        shape.tag,
        TAG_STRUCTURE | TAG_CLASS | TAG_UNION | TAG_ENUMERATION
    );
    if !laid_out || !shape.children || text.spent() {
        return None;
    }
    let (name, size) = (entry.name.as_deref()?, entry.byte_size?);
    let fresh = !text.types.contains_key(name);
    let fits = check_type_name(name).is_ok()
        && (!fresh || text.lists(text.types.len() + text.fresh, TYPES_MAX))
        && text.copy_above(name.len(), floor)
        && text.maps(STATED_HEAP);
    if !fits {
        return None;
    }
    let stated = Stated {
        name: name.to_owned(),
        size,
        members: Vec::new(),
        values: Vec::new(),
        is_enum: shape.tag == TAG_ENUMERATION,
        cut: false,
    };
    keep(&mut text.stated, stated, LIST_STEP);
    text.fresh += usize::from(fresh);
    Some(text.stated.len() - 1)
}

/// Adds a member or an enumerator to the type it is in, which is left out whole
/// when a budget has no room for one ([`Text::cut_type`]).
///
/// # Arguments
///
/// * `owner` - The type's place in [`Text::stated`].
/// * `tag` - The entry's tag, which may be neither.
/// * `entry` - The entry.
/// * `text` - The walk's budgets.
/// * `floor` - Bytes of the name budget left for the types.
fn take_member(owner: usize, tag: u64, entry: &Entry<'_>, text: &mut Text, floor: usize) {
    let (value, most) = match tag {
        TAG_MEMBER => (entry.member_off, FIELDS_MAX),
        TAG_ENUMERATOR => (entry.const_value, ENUM_VALUES_MAX),
        _ => return,
    };
    if entry.name_unread {
        text.cut_type(owner);
        return;
    }
    let (Some(name), Some(value)) = (&entry.name, value) else {
        return;
    };
    let open = text.stated.get(owner).filter(|s| !s.cut);
    let held = open.map(Stated::entries);
    if !member_name_ok(name, tag) || !held.is_some_and(|held| text.lists(held, most)) {
        return;
    }
    if !(text.copy_above(name.len(), floor) && text.maps(MEMBER_HEAP)) {
        text.cut_type(owner);
        return;
    }
    let Some(s) = text.stated.get_mut(owner) else {
        return;
    };
    if tag == TAG_MEMBER {
        keep(&mut s.members, (name.to_string(), value, entry.type_ref), 1);
    } else {
        keep(&mut s.values, (value, name.to_string()), 1);
    }
}

/// Resolves the structs and enums one compilation unit states
/// ([`Text::stated`]) into [`Text::types`].
///
/// A struct with a member whose type had no room is left out whole.
///
/// # Arguments
///
/// * `nodes` - Unit type graph keyed by DIE offset, which receives the types
///   read again.
/// * `read` - Reads an entry of the unit again ([`fetch_type`]).
/// * `text` - The walk's budgets, charged for named field types and the types
///   kept, which get back what the members gathered took.
fn collect_user_types(
    nodes: &mut BTreeMap<u64, TypeNode>,
    read: Option<&Reread<'_, '_>>,
    text: &mut Text,
) {
    for s in text.end_types() {
        let gathered = STATED_HEAP + s.entries() * CLOSED_MEMBER_HEAP;
        if s.is_enum {
            let built = build_enum(&s.name, s.size, &s.values);
            text.unmaps(gathered);
            if let Ok(ty) = built {
                text.keep_type(s.name, ty);
            }
            continue;
        }
        let mut fields: BTreeMap<u64, UserField> = BTreeMap::new();
        for (name, off, type_ref) in s.members {
            if fields.contains_key(&off) {
                continue;
            }
            if !fetch_type(nodes, type_ref, read, Need::Member, text) {
                text.skipped = text.skipped.saturating_add(1);
                fields.clear();
                break;
            }
            if let Some(ty) = type_expr(nodes, type_ref, TYPE_DEPTH, text) {
                fields.insert(off, UserField { name, ty });
            }
        }
        text.unmaps(gathered);
        if !fields.is_empty() {
            let layout = UserStruct {
                size: s.size,
                fields: fields.into_iter().collect(),
            };
            text.keep_type(s.name, UserType::Struct(layout));
        }
    }
}

/// Finds a debug section by name, or by the shape of its bytes.
///
/// A stripped image loses the long section names, so `.debug_info` arrives as
/// `/19`. The content sniffer names it back, and an exact answer is preferred
/// over one naming two candidates.
///
/// # Arguments
///
/// * `sections` - The image's sections, mapped and file-only alike.
/// * `bytes` - The whole file.
/// * `want` - The section name being looked for.
///
/// # Returns
///
/// The section's bytes, or an empty slice when it is not there.
fn debug_section<'a>(sections: &[&Section], bytes: &'a [u8], want: &str) -> &'a [u8] {
    let body = |s: &Section| -> &'a [u8] {
        let start = usize::try_from(s.file_off.0).unwrap_or(usize::MAX);
        let end = usize::try_from(s.file_off.0.saturating_add(s.file_size)).unwrap_or(usize::MAX);
        bytes.get(start..end.min(bytes.len())).unwrap_or(&[])
    };
    if let Some(s) = sections.iter().find(|s| s.name == want) {
        return body(s);
    }
    let mut fallback: Option<&Section> = None;
    for &s in sections.iter().filter(|s| s.name.starts_with('/')) {
        match crate::headers::sniff_section(body(s)) {
            Some(guess) if guess == want => return body(s),
            Some(guess) if guess.contains(want) && fallback.is_none() => fallback = Some(s),
            _ => {}
        }
    }
    fallback.map_or(&[], body)
}

/// What a type's name stands for by a program's debug information.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Meaning<'a> {
    /// This C type, by every definition of the name.
    Type(&'a str),
    /// Nothing certain: the definitions disagree, or one is a type C spells
    /// around the name (a function, an array) or does not resolve. No other
    /// source may answer for it, the type library neither.
    Unsettled,
    /// Nothing the walk read, which left some definitions out. The name may
    /// have one there, so another source's answer is not certain.
    Unread,
    /// Nothing, as the information does not define it.
    Unstated,
}

/// The bits the base types of a program's debug information give a `long`.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
enum Long {
    /// No base type is a `long`.
    #[default]
    Unstated,
    /// These, by every one that is.
    Bits(u8),
    /// Two widths, or one no system has.
    Unsettled,
}

/// What one definition of a type's name says.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Definition {
    /// The C type the name stands for.
    to: String,
    /// The base type its chain of typedefs ends in ([`base_end`]).
    base: Option<BaseEnd>,
}

/// What tells one base type from another.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct BaseEnd {
    /// `DW_AT_encoding` with `DW_AT_byte_size`.
    scalar: (u64, u64),
    /// Whether it is spelled `char`, which has the encoding of `signed char` or
    /// `unsigned char` by the target, and is neither.
    plain_char: bool,
}

/// The type names a program's debug information defines.
///
/// A name stands for a C type (`uLong` for `unsigned long`, `z_streamp` for
/// `z_stream *`) while every definition of it gives that type, as two scopes
/// may define `value_type` twice. Two types that end in one base type are the
/// same: `off_t` is `__off_t` in one unit and `__off64_t` in the next, and both
/// have 64 bits. The first one's spelling stands then. A typedef of an unnamed
/// structure stands for `struct` under its own name.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Typedefs {
    /// Each typedef's name with its type, `None` where it has no certain one.
    types: BTreeMap<String, Option<Definition>>,
    /// The width of a `long`.
    long: Long,
    /// Whether the walk left entries out, so that a name not here may be
    /// defined after all.
    cut: bool,
}

impl Typedefs {
    /// Takes one definition of a name.
    ///
    /// # Arguments
    ///
    /// * `name` - The typedef's name.
    /// * `to` - The C type it stands for, `None` when that is none C spells
    ///   before a name or it does not resolve.
    pub fn state(&mut self, name: &str, to: Option<String>) {
        self.define(name, to.map(|to| Definition { to, base: None }));
    }

    /// Takes one definition of a name with the base type it ends in
    /// ([`Typedefs::state`]).
    ///
    /// # Arguments
    ///
    /// * `name` - The typedef's name.
    /// * `stated` - The definition, `None` when it gives no type.
    fn define(&mut self, name: &str, stated: Option<Definition>) {
        match self.types.get_mut(name) {
            Some(known) => {
                let same = known.as_ref().zip(stated.as_ref()).is_some_and(|(a, b)| {
                    same_type(&a.to, &b.to) || a.base.is_some() && a.base == b.base
                });
                if !same {
                    *known = None;
                }
            }
            None => {
                self.types.insert(name.to_owned(), stated);
            }
        }
    }

    /// Returns the C type a name stands for, or `None` when it has no certain
    /// one.
    ///
    /// # Arguments
    ///
    /// * `name` - The typedef's name.
    #[must_use]
    pub fn get(&self, name: &str) -> Option<&str> {
        let definition = self.types.get(name)?.as_ref()?;
        Some(&definition.to)
    }

    /// Returns each name with a certain type and that type, in name order.
    pub fn settled(&self) -> impl Iterator<Item = (&String, &String)> {
        (self.types.iter()).filter_map(|(name, to)| Some((name, &to.as_ref()?.to)))
    }

    /// Returns what a name stands for, told apart from one that is not defined.
    ///
    /// # Arguments
    ///
    /// * `name` - The type's name.
    pub(crate) fn meaning(&self, name: &str) -> Meaning<'_> {
        match self.types.get(name) {
            Some(Some(definition)) => Meaning::Type(&definition.to),
            Some(None) => Meaning::Unsettled,
            None if self.cut => Meaning::Unread,
            None => Meaning::Unstated,
        }
    }

    /// Returns the bits of a `long`, or `None` when they are not certain.
    ///
    /// # Arguments
    ///
    /// * `system` - Those the file's system gives it, which hold where the
    ///   information names no `long`.
    pub(crate) fn long(&self, system: u8) -> Option<u8> {
        match self.long {
            Long::Bits(bits) => Some(bits),
            Long::Unstated => (!self.cut).then_some(system),
            Long::Unsettled => None,
        }
    }

    /// Returns each type a name stands for, to be spelled anew.
    pub(crate) fn spellings_mut(&mut self) -> impl Iterator<Item = &mut String> {
        (self.types.values_mut().flatten()).map(|definition| &mut definition.to)
    }

    /// Takes the width one base type gives a `long`.
    ///
    /// # Arguments
    ///
    /// * `bytes` - Its size, `None` when it states none.
    fn state_long(&mut self, bytes: Option<u64>) {
        let stated = match bytes {
            Some(4) => Long::Bits(32),
            Some(8) => Long::Bits(64),
            Some(_) | None => Long::Unsettled,
        };
        if self.long == Long::Unstated {
            self.long = stated;
        } else if self.long != stated {
            self.long = Long::Unsettled;
        }
    }
}

/// What a program's debug information states.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Debug {
    /// The named functions with addresses, by address.
    pub subprograms: Vec<Subprogram>,
    /// The struct layouts and enum constants, by type name, in the shape
    /// the overlay's user types take. Facts the file states, offered as
    /// proposals: nothing applies them, because the overlay is the agent's
    /// own record and a file's fact is not the agent's choice.
    pub types: BTreeMap<String, UserType>,
    /// The type names it defines.
    pub typedefs: Typedefs,
    /// The variables of static storage: the declarations of ones defined
    /// elsewhere first, by name, then the defined ones by address.
    pub globals: Vec<Global>,
    /// Entries left out because the file stated more than its size allows the
    /// walk to hold ([`budget::HEAP_PER_FILE_BYTE`]).
    pub skipped: usize,
    /// Whether the walk stopped before the end of a unit or of the units.
    ///
    /// The rest costs more to read than the file's size allows
    /// ([`budget::WORK_PER_FILE_BYTE`]), states more text than a load copies, or
    /// has more units or levels than are read.
    pub unread: bool,
    /// Whether the rest of a list is left out: the file has more types, typedefs
    /// or variables, or a type more members or values, than are read.
    pub capped: bool,
    /// Whether a unit was left before its end, as its header, its abbreviations
    /// or an entry's form is not one that is read.
    pub unparsed: bool,
}

impl Debug {
    /// Returns the load warning for what is left out.
    ///
    /// # Returns
    ///
    /// The line for `Headers::lenient`, or `None` when nothing was left out.
    #[must_use]
    pub(crate) fn note(&self) -> Option<String> {
        let past = match (self.skipped, self.unread) {
            (0, false) => None,
            (_, true) => {
                Some("debug info past the work, text, units or levels a load may take".to_owned())
            }
            (1, false) => {
                Some("1 debug info entry past the memory a file of this size may take".to_owned())
            }
            (n, false) => Some(format!(
                "{n} debug info entries past the memory a file of this size may take"
            )),
        };
        let unparsed = self
            .unparsed
            .then(|| "debug info in a form not read".to_owned());
        let capped = self
            .capped
            .then(|| "a debug info type or list longer than is read".to_owned());
        let lost = if past.is_none() && unparsed.is_none() {
            "types, members and variables"
        } else {
            "functions, parameters, types, array lengths and inlined names"
        };
        let what: Vec<String> = [past, unparsed, capped].into_iter().flatten().collect();
        let what = (!what.is_empty()).then(|| what.join(" and "))?;
        Some(format!("{what} left out, so some {lost} read as unknown"))
    }
}

/// Reads what a program's debug information states.
///
/// An ELF's `.debug_*` sections occupy no memory (no segment maps them),
/// so the loader keeps them out of the mapped table and hands them over as
/// `unmapped`, whether or not their headers state an address: a `-g`
/// build's DWARF lives there.
///
/// # Arguments
///
/// * `sections` - The image's mapped sections, named or stripped.
/// * `unmapped` - Sections the file holds that no segment maps.
/// * `bytes` - The whole file.
/// * `arch` - The architecture its functions are for.
///
/// # Returns
///
/// The named functions and the stated types. Empty when the program
/// carries no debug information.
#[must_use]
pub fn read(sections: &[Section], unmapped: &[Section], bytes: &[u8], arch: Arch) -> Debug {
    read_budgeted(
        sections,
        unmapped,
        bytes,
        arch,
        &mut crate::text::Names::with_budget(TEXT_MAX),
    )
}

/// Reads what a program's debug information states within `names`'s budget.
///
/// # Arguments
///
/// * `sections` - The image's mapped sections, named or stripped.
/// * `unmapped` - Sections the file holds that no segment maps.
/// * `bytes` - The whole file.
/// * `arch` - The architecture its functions are for.
/// * `names` - The load's remaining name budget, charged with what DWARF copies.
///
/// # Returns
///
/// The named functions and the stated types, or empty when no debug sections exist.
pub(crate) fn read_budgeted(
    sections: &[Section],
    unmapped: &[Section],
    bytes: &[u8],
    arch: Arch,
    names: &mut crate::text::Names,
) -> Debug {
    let all: Vec<&Section> = sections.iter().chain(unmapped).collect();
    let info = debug_section(&all, bytes, ".debug_info");
    let abbrev = debug_section(&all, bytes, ".debug_abbrev");
    if info.is_empty() || abbrev.is_empty() {
        return Debug::default();
    }
    let strings = Strings {
        text: debug_section(&all, bytes, ".debug_str"),
        lines: debug_section(&all, bytes, ".debug_line_str"),
    };
    let mut text = Text::new(&strings, bytes.len());
    let cap = names.left().min(TEXT_MAX);
    text.copy_left = cap;
    text.stopped = cap == 0;
    let pushed = i64::from(arch.isa().map_or(0, Isa::pushed_by_call));
    let out = read_in(info, abbrev, &strings, pushed, &mut text);
    names.spend(cap - text.copy_left);
    out
}

#[cfg(test)]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
mod tests;
