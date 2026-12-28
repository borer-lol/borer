//! What a C type's name means in one file: the types the user stated, the
//! typedefs and the width of a `long` its debug information states, and the names
//! the type library knows for its system.

use super::ctext::{Base, CTy};
use super::expr::{Ty, signed_ty};
use crate::analysis::Overlay;
use crate::analysis::typelib::{Pass, base_of, settled_pass, type_definition};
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
}

/// What following a type through a file's names comes to.
enum Reading {
    /// This integer.
    Integer(CTy),
    /// No integer, or none the definitions agree on: a pointer, an enum, a
    /// structure, a name of two meanings or one nothing defines.
    Other,
    /// A name whose definition may be among those the walk of the debug
    /// information left out.
    Unread,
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
        match self.reading(ty) {
            Reading::Integer(ty) => Some(ty),
            Reading::Other | Reading::Unread => None,
        }
    }

    /// Follows a type through its typedefs to its end ([`DataModel::integer`]).
    ///
    /// # Arguments
    ///
    /// * `ty` - The type as a declaration spells it.
    fn reading(self, ty: &str) -> Reading {
        let mut spelled = ty;
        for _ in 0..TYPEDEFS_MAX {
            let (base, stars) = base_of(spelled);
            let mut words = spelled.split_whitespace();
            if stars > 0 || words.any(|w| matches!(w, "struct" | "union" | "enum")) {
                return Reading::Other;
            }
            if is_builtin(&base) {
                return self.library(&base);
            }
            let user = self.overlay.and_then(|overlay| overlay.types.get(&base));
            let meaning = |typedefs: &'p Typedefs| typedefs.meaning(&base);
            spelled = match (user, self.typedefs.map_or(Meaning::Unstated, meaning)) {
                (Some(UserType::Alias(TypeExpr::Named(to))), _) => to,
                (Some(UserType::Alias(ty)), _) => {
                    return scalar(ty).map_or(Reading::Other, Reading::Integer);
                }
                (Some(UserType::Struct(_) | UserType::Enum(_)), _) => return Reading::Other,
                (None, Meaning::Type(to)) => to,
                (None, Meaning::Unsettled) => return Reading::Other,
                (None, Meaning::Unread) => return Reading::Unread,
                (None, Meaning::Unstated) => return self.library(&base),
            };
        }
        Reading::Other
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
    /// do not or this file is read to mean something else by the name.
    ///
    /// A definition the walk of the debug information left out is no such
    /// reading: the headers' one is what the file was most likely built with.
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
        let known = system.integer(name);
        let agrees = match self.reading(name) {
            Reading::Integer(ty) => known == Some(ty),
            Reading::Other => known.is_none(),
            Reading::Unread => true,
        };
        type_definition(name, self.format).filter(|_| agrees)
    }

    /// Returns the integer the type library gives a name.
    ///
    /// A file of no known system has a name only where Windows and the others
    /// give it one width. The library's `wchar_t` is the one of Windows.
    ///
    /// # Arguments
    ///
    /// * `base` - The name, without qualifiers.
    fn library(self, base: &str) -> Reading {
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
        let foreign = base == "wchar_t" && self.format != BinaryFormat::Pe;
        match ty.filter(|_| ty == other && !foreign) {
            Some(ty) => Reading::Integer(ty),
            None if self.typedefs.is_some_and(Typedefs::long_unread) => Reading::Unread,
            None => Reading::Other,
        }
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
