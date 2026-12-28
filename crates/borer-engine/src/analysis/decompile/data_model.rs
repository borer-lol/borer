//! What a C type's name means in one file: the typedefs its debug information
//! states, the width its system gives a `long`, and the names the type library
//! knows.

use super::ctext::{Base, CTy};
use super::expr::{Ty, signed_ty};
use crate::analysis::typelib::{Pass, base_of, pass_of};
use crate::dwarf::Typedefs;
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
    /// The typedefs its debug information states.
    pub(super) typedefs: Option<&'p Typedefs>,
}

impl<'p> DataModel<'p> {
    /// Returns a file's rules.
    ///
    /// # Arguments
    ///
    /// * `program` - The file.
    pub(super) fn of(program: &'p Program) -> Self {
        Self {
            word: if program.is_64 { 64 } else { 32 },
            format: program.format,
            typedefs: Some(&program.debug_typedefs),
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
        }
    }

    /// Returns the integer a type is, its qualifiers dropped and its typedefs
    /// followed.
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
            let typedefs = self.typedefs.filter(|_| !is_fixed(&base));
            match typedefs.and_then(|typedefs| typedefs.get(&base)) {
                Some(to) => spelled = to.as_deref()?,
                None => return self.library(&base),
            }
        }
        None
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

    /// Returns the integer the type library gives a name.
    ///
    /// A file of no known system has a `long` only where every system gives it
    /// one width. The library's `wchar_t` is the one of Windows.
    ///
    /// # Arguments
    ///
    /// * `base` - The name, without qualifiers.
    fn library(self, base: &str) -> Option<CTy> {
        let read = |format| match pass_of(base, self.word, format)? {
            Pass::Int { bits, signed } => Some(CTy::int(bits, signed)),
            Pass::Void | Pass::Float(_) | Pass::Pointer => None,
        };
        let systems = match self.format {
            BinaryFormat::Pe | BinaryFormat::Elf | BinaryFormat::MachO => [self.format; 2],
            BinaryFormat::Archive | BinaryFormat::Raw => [BinaryFormat::Pe, BinaryFormat::Elf],
        };
        let [ty, other] = systems.map(read);
        let foreign = base == "wchar_t" && self.format != BinaryFormat::Pe;
        ty.filter(|_| ty == other && !foreign)
    }
}

/// Tells whether a name is a fixed-width integer's (`uint64_t`), which no
/// typedef of the file changes: the text's own types are spelled with them.
///
/// # Arguments
///
/// * `base` - The name, without qualifiers.
fn is_fixed(base: &str) -> bool {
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
        let mut typedefs: Typedefs = [
            ("uInt", "unsigned int"),
            ("count_t", "const uInt"),
            ("uLong", "unsigned long"),
            ("uint64_t", "unsigned long"),
            ("BYTE", "unsigned long long"),
            ("text_t", "char *"),
            ("color_t", "enum color"),
            ("left", "right"),
            ("right", "left"),
        ]
        .map(|(name, to)| (name.to_owned(), Some(to.to_owned())))
        .into();
        typedefs.extend(["INT", "value_type"].map(|clash| (clash.to_owned(), None)));
        let model = |format| DataModel {
            word: 64,
            format,
            typedefs: Some(&typedefs),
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
            ("value_type", None, None, None),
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
