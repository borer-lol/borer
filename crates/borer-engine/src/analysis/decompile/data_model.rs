//! What a C type's name means in one file: the types the user stated, the
//! typedefs and the width of a `long` its debug information states, and the names
//! the type library knows for its system.

use super::callees::Callees;
use super::ctext::{Base, CTy};
use super::expr::{Ty, signed_ty};
use crate::analysis::Overlay;
use crate::analysis::typelib::{
    Pass, base_of, pass_of, settled_pass, stated_pass, type_definition,
};
use crate::analysis::utypes::{TypeExpr, UserType};
use crate::dwarf::{Meaning, Typedefs};
use crate::program::{BinaryFormat, Program};

/// The most typedefs followed from one name to the type it stands for.
const TYPEDEFS_MAX: usize = 16;

/// The rules a file's type names are read by.
#[derive(Debug, Clone, Copy)]
pub(super) struct DataModel<'p> {
    /// The machine word in bits.
    pub(super) word: u8,
    /// The file's format, which gives its system.
    pub(super) format: BinaryFormat,
    /// The type names its debug information defines.
    pub(super) typedefs: Option<&'p Typedefs>,
    /// The user's own types. Each name is looked up by its key, which a memoized
    /// result notes as read whether or not it is there, so an edit of it lets
    /// the text go.
    pub(super) overlay: Option<&'p Overlay>,
    /// The callees of the text whose arguments no declaration converts, once
    /// they are read.
    pub(super) callees: Option<&'p Callees>,
}

impl<'p> DataModel<'p> {
    /// Returns a file's rules.
    ///
    /// # Arguments
    ///
    /// * `program` - The file.
    /// * `overlay` - The user's types.
    pub(super) fn of(program: &'p Program, overlay: &'p Overlay) -> Self {
        Self {
            word: if program.is_64 { 64 } else { 32 },
            format: program.format,
            typedefs: Some(&program.debug_typedefs),
            overlay: Some(overlay),
            callees: None,
        }
    }

    /// Returns the rules of a text whose file is not known.
    ///
    /// # Arguments
    ///
    /// * `word` - The machine word in bits.
    pub(super) fn unknown(word: u8) -> Self {
        Self {
            word,
            format: BinaryFormat::Raw,
            typedefs: None,
            overlay: None,
            callees: None,
        }
    }

    /// Returns the integer a type is, its qualifiers dropped and its typedefs
    /// followed.
    ///
    /// The user's definition of a name comes before the file's and that before
    /// the library's.
    ///
    /// # Arguments
    ///
    /// * `ty` - The type as a declaration spells it.
    ///
    /// # Returns
    ///
    /// The integer, or `None` for a pointer, an enum, a structure, a name
    /// nothing defines, and a type whose width the file does not settle.
    pub(super) fn integer(self, ty: &str) -> Option<CTy> {
        let mut spelled = ty;
        for _ in 0..TYPEDEFS_MAX {
            let (base, stars) = base_of(spelled);
            let mut words = spelled.split_whitespace();
            if stars > 0 || words.any(|w| matches!(w, "struct" | "union" | "enum")) {
                return None;
            }
            if is_builtin(&base) {
                return self.library(&base);
            }
            let user = self.overlay.and_then(|overlay| overlay.types.get(&base));
            let meaning = |typedefs: &'p Typedefs| typedefs.meaning(&base);
            spelled = match (user, self.typedefs.map_or(Meaning::Unstated, meaning)) {
                (Some(UserType::Alias(TypeExpr::Named(to))), _) => to,
                (Some(UserType::Alias(ty)), _) => return scalar(ty),
                (Some(UserType::Struct(_) | UserType::Enum(_)), _) => return None,
                (None, Meaning::Type(to)) => to,
                (None, Meaning::Unsettled | Meaning::Unread) => return None,
                (None, Meaning::Unstated) => return self.library(&base),
            };
        }
        None
    }

    /// Returns the type a run reads a printed value of a type at.
    ///
    /// An integer narrower than the word that the file does not settle is as
    /// wide as the lifting takes it ([`stated_pass`]), and the whole word where
    /// that is not known either. Read at the width of another system, a wrong
    /// upper half would count as agreeing. A name only another system has is
    /// such an integer too, unless the user or the file says what it means.
    ///
    /// # Arguments
    ///
    /// * `ty` - The type as a declaration spells it.
    /// * `printed` - The type the text alone gives it.
    pub(super) fn run_type(self, ty: &str, printed: CTy) -> CTy {
        if let Some(known) = self.integer(ty) {
            return known;
        }
        let signed = match printed.base {
            Base::Int(narrow, signed) if narrow < self.word => Some(signed),
            Base::Opaque => self.foreign_sign(ty),
            Base::Int(..) | Base::Float(_) | Base::Void | Base::Wide => None,
        };
        let Some(signed) = signed.filter(|_| !printed.is_ptr()) else {
            return printed;
        };
        let bits = match stated_pass(ty, self.word, self.format) {
            Some(Pass::Int { bits, .. }) => bits,
            Some(Pass::Void | Pass::Float(_) | Pass::Pointer) | None => self.word,
        };
        CTy::int(bits, signed)
    }

    /// Returns whether an integer some system names so is signed, or `None` for
    /// a name no system has and one the user or the file defines.
    ///
    /// # Arguments
    ///
    /// * `ty` - The type as a declaration spells it.
    fn foreign_sign(self, ty: &str) -> Option<bool> {
        let (base, _) = base_of(ty);
        let user = self.overlay.is_some_and(|o| o.types.contains_key(&base));
        let file = self.typedefs.map(|t| t.meaning(&base));
        if user || matches!(file, Some(Meaning::Type(_) | Meaning::Unsettled)) {
            return None;
        }
        match pass_of(ty, self.word, self.format)? {
            Pass::Int { signed, .. } => Some(signed),
            Pass::Void | Pass::Float(_) | Pass::Pointer => None,
        }
    }

    /// Returns the fixed-width name of an integer type of at most 32 bits, or
    /// `None` for any other type ([`DataModel::integer`]).
    ///
    /// # Arguments
    ///
    /// * `ty` - The type as a declaration spells it.
    pub(super) fn narrow(self, ty: &str) -> Option<&'static str> {
        match self.integer(ty)?.base {
            Base::Int(bits @ ..=32, true) => Some(signed_ty(bits)),
            Base::Int(bits @ ..=32, false) => Some(Ty::from_bits(bits).name()),
            Base::Int(..) | Base::Float(_) | Base::Void | Base::Opaque | Base::Wide => None,
        }
    }

    /// Returns the bits and the sign of the integer the user's own alias makes a
    /// name, or `None` for a name the user gave none.
    ///
    /// # Arguments
    ///
    /// * `name` - The type's name.
    pub(super) fn user_integer(self, name: &str) -> Option<(u8, bool)> {
        let user = self.overlay?.types.get(name)?;
        let alias = matches!(user, UserType::Alias(_)) && !is_builtin(name);
        match self.integer(name).filter(|_| alias)?.base {
            Base::Int(bits, signed) => Some((bits, signed)),
            Base::Float(_) | Base::Void | Base::Opaque | Base::Wide => None,
        }
    }

    /// Returns what the C library's headers define a name as, or `None` when they
    /// do not or the name means another integer in this file.
    ///
    /// A name the walk of the debug information left out is taken to mean what
    /// the headers say, which the file was most likely built with. One it read as
    /// a name it left out is not.
    ///
    /// # Arguments
    ///
    /// * `name` - The type's name.
    pub(super) fn library_definition(self, name: &str) -> Option<&'static str> {
        let system = Self {
            typedefs: None,
            overlay: None,
            ..self
        };
        let unread = self.overlay.is_none_or(|o| !o.types.contains_key(name))
            && (self.typedefs).is_some_and(|t| t.meaning(name) == Meaning::Unread);
        type_definition(name, self.format)
            .filter(|_| unread || self.integer(name) == system.integer(name))
    }

    /// Returns the fixed-width name of the integer of at most 32 bits the text's
    /// own definition ([`DataModel::library_definition`]) makes a type the file
    /// does not settle, or `None` for any other type.
    ///
    /// # Arguments
    ///
    /// * `ty` - The type as a declaration spells it.
    pub(super) fn defined_narrow(self, ty: &str) -> Option<&'static str> {
        let (base, stars) = base_of(ty);
        let open = stars == 0 && self.integer(ty).is_none();
        let definition = self.library_definition(&base).filter(|_| open)?;
        self.narrow(definition)
    }

    /// Returns the integer the type library gives a name.
    ///
    /// A file of no known system has a name only where Windows and the others
    /// give it one width.
    ///
    /// # Arguments
    ///
    /// * `base` - The name, without qualifiers.
    fn library(self, base: &str) -> Option<CTy> {
        let read = |format| {
            let system = if format == BinaryFormat::Pe {
                32
            } else {
                self.word
            };
            let stated = |typedefs: &Typedefs| typedefs.long(system);
            let long = self.typedefs.map_or(Some(system), stated);
            match settled_pass(base, self.word, long, format)? {
                Pass::Int { bits, signed } => Some(CTy::int(bits, signed)),
                Pass::Void | Pass::Float(_) | Pass::Pointer => None,
            }
        };
        let systems = match self.format {
            BinaryFormat::Pe | BinaryFormat::Elf | BinaryFormat::MachO => [self.format; 2],
            BinaryFormat::Archive | BinaryFormat::Raw => [BinaryFormat::Pe, BinaryFormat::Elf],
        };
        let [ty, other] = systems.map(read);
        ty.filter(|_| ty == other)
    }
}

/// Returns the integer a type of the user-type language is.
///
/// Text of one byte has no certain sign.
///
/// # Arguments
///
/// * `ty` - The type.
fn scalar(ty: &TypeExpr) -> Option<CTy> {
    let (bits, signed) = match ty {
        TypeExpr::U8 => (8, false),
        TypeExpr::U16 => (16, false),
        TypeExpr::U32 => (32, false),
        TypeExpr::U64 => (64, false),
        TypeExpr::I8 => (8, true),
        TypeExpr::I16 => (16, true),
        TypeExpr::I32 => (32, true),
        TypeExpr::I64 => (64, true),
        TypeExpr::F32
        | TypeExpr::F64
        | TypeExpr::Char
        | TypeExpr::Ptr(_)
        | TypeExpr::Array(..)
        | TypeExpr::Named(_) => return None,
    };
    Some(CTy::int(bits, signed))
}

/// Tells whether a type is one no definition of the file changes: C's own
/// integer types (`unsigned long`), and the fixed-width ones (`uint64_t`), which
/// the text's own types are spelled with.
///
/// # Arguments
///
/// * `base` - The type, without qualifiers.
fn is_builtin(base: &str) -> bool {
    const WORDS: [&str; 8] = [
        "unsigned", "signed", "char", "short", "int", "long", "bool", "_Bool",
    ];
    if base.split(' ').all(|word| WORDS.contains(&word)) {
        return true;
    }
    [8, 16, 32, 64]
        .iter()
        .any(|&bits| base == signed_ty(bits) || base == Ty::from_bits(bits).name())
}

#[cfg(test)]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
mod tests {
    use super::{DataModel, Typedefs};
    use crate::program::BinaryFormat;

    /// A type is read by the typedefs and the system of its file.
    ///
    /// A typedef is followed through every name to its end, and a fixed-width
    /// name is what it says whatever the file defines it as. A pointer, a tag,
    /// a circle of typedefs and a `long` of no known system are none.
    #[test]
    fn a_type_is_read_by_the_typedefs_and_the_system_of_its_file() {
        let mut typedefs = Typedefs::default();
        for (name, to) in [
            ("uInt", "unsigned int"),
            ("count_t", "const uInt"),
            ("uLong", "unsigned long"),
            ("uint64_t", "unsigned long"),
            ("BYTE", "unsigned long long"),
            ("text_t", "char *"),
            ("color_t", "enum color"),
            ("left", "right"),
            ("right", "left"),
            ("INT", "int"),
            ("INT", "long"),
        ] {
            typedefs.state(name, Some(to.to_owned()));
        }
        let model = |format| DataModel {
            word: 64,
            format,
            typedefs: Some(&typedefs),
            overlay: None,
            callees: None,
        };
        let (pe, elf) = (model(BinaryFormat::Pe), model(BinaryFormat::Elf));
        let raw = model(BinaryFormat::Raw);
        for (ty, on_pe, on_elf, on_raw) in [
            (
                "unsigned int",
                Some("uint32_t"),
                Some("uint32_t"),
                Some("uint32_t"),
            ),
            (
                "const int",
                Some("int32_t"),
                Some("int32_t"),
                Some("int32_t"),
            ),
            (
                "count_t",
                Some("uint32_t"),
                Some("uint32_t"),
                Some("uint32_t"),
            ),
            (
                "signed char",
                Some("int8_t"),
                Some("int8_t"),
                Some("int8_t"),
            ),
            ("long", Some("int32_t"), None, None),
            ("uLong", Some("uint32_t"), None, None),
            ("wchar_t", Some("uint16_t"), None, None),
            ("uint64_t", None, None, None),
            ("BYTE", None, None, None),
            ("INT", None, None, None),
            ("DWORD", Some("uint32_t"), None, None),
            (
                "u_int",
                Some("uint32_t"),
                Some("uint32_t"),
                Some("uint32_t"),
            ),
            ("text_t", None, None, None),
            ("unsigned int *", None, None, None),
            ("color_t", None, None, None),
            ("struct uInt", None, None, None),
            ("left", None, None, None),
            ("unheard_of", None, None, None),
        ] {
            assert_eq!(pe.narrow(ty), on_pe, "{ty} in a PE");
            assert_eq!(elf.narrow(ty), on_elf, "{ty} in an ELF");
            assert_eq!(raw.narrow(ty), on_raw, "{ty} in a raw image");
        }
        assert_eq!(DataModel::unknown(32).narrow("long"), Some("int32_t"));
        assert_eq!(DataModel::unknown(64).narrow("uInt"), None);
    }
}
