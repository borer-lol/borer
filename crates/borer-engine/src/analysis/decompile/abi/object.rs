//! What a signature string leaves open about a function's registers:
//! whether its first argument is an object.

use std::collections::BTreeSet;
use std::sync::Arc;

use super::super::{Ctx, name_of};
use super::function::result_at;
use crate::analysis::members::{Receiver::This, asserts_a_member};
use crate::analysis::typelib::{Pass, pass_of};
use crate::analysis::vtables::object_type;
use crate::analysis::{Analysis, Function, ObjectClaim, Signature, bare_name, classes};
use crate::isa::Isa;
use crate::program::{BinaryFormat, Program};

/// The most integer registers any standard here passes arguments in.
const INT_REGS: usize = 8;

/// The most integer registers a class passed by value is split over.
const CLASS_REGS: usize = 2;

/// The argument registers a function's code reads, by how its convention
/// hands them out.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::analysis) enum ArgReads {
    /// Every parameter takes one place, a float and a class too: how many
    /// places.
    Places(usize),
    /// System V x64 splits a small class over two integer registers and
    /// counts floats apart: how many integer registers.
    SysvInts(usize),
    /// arm64 does the same, and starts a 16-byte aligned value at an even
    /// register: how many integer registers, a skipped one included.
    Arm64Ints(usize),
}

impl ArgReads {
    /// Tells whether the reads show an object before the parameters a
    /// signature declares.
    ///
    /// Where every parameter takes a place, one place too many is the
    /// object ([`Signature::takes_object`]). Where a class is split, it is
    /// one register past the most the declared parameters fill; two or more
    /// say the string does not describe the code. Where one of them may have
    /// skipped a register, that one shows nothing.
    ///
    /// # Arguments
    ///
    /// * `sig` - The signature.
    /// * `program` - The loaded image, whose format sizes the C types.
    pub(in crate::analysis) fn show_object(self, sig: &Signature, program: &Program) -> bool {
        let fills = |ty: &String| int_regs_max(ty, program.format);
        let hidden = usize::from(hides_result(sig, program));
        let one_past = hidden + sig.params.iter().map(fills).sum::<usize>() + 1;
        match self {
            Self::Places(places) => sig.takes_object(places),
            Self::SysvInts(ints) => ints == one_past,
            Self::Arm64Ints(ints) => {
                let paired = |at: usize, regs| {
                    let skips = regs == CLASS_REGS && !at.is_multiple_of(CLASS_REGS);
                    at + usize::from(skips) + regs
                };
                ints == one_past && ints > sig.params.iter().map(fills).fold(hidden, paired)
            }
        }
    }
}

/// Tells whether an argument register may hold the address of the class a
/// function returns, as far as its signature and its target say.
///
/// # Arguments
///
/// * `sig` - The signature.
/// * `program` - The loaded image.
fn hides_result(sig: &Signature, program: &Program) -> bool {
    result_at(program).may_take_place() && int_regs_max(&sig.ret, program.format) > 1
}

/// Counts the integer registers a value of a declared type fills at most on
/// System V x64 and arm64.
///
/// A name only the program defines is an enum, which fills one, or a class,
/// which fills up to two; a variable list may fill every one. The C names
/// C++ repeats in `std` are the plain ones.
///
/// # Arguments
///
/// * `ty` - The type as the signature spells it.
/// * `format` - The binary's format, which sizes the C types.
fn int_regs_max(ty: &str, format: BinaryFormat) -> usize {
    if ty == "..." {
        return INT_REGS;
    }
    if ty.ends_with(['*', '&']) {
        return 1;
    }
    if ty.contains('<') {
        return CLASS_REGS;
    }
    let plain = ty.strip_prefix("std::").unwrap_or(ty);
    match pass_of(plain, 64, format) {
        Some(Pass::Void | Pass::Float(_)) => 0,
        Some(Pass::Int { .. } | Pass::Pointer) => 1,
        None => CLASS_REGS,
    }
}

/// Tells whether a function's header lists its object as `this`, apart from
/// the parameters its signature declares.
///
/// An ARM32 or RISC-V header prints the declared parameters from the first
/// place on, where a method's object stands.
///
/// # Arguments
///
/// * `program` - The loaded image.
pub(in crate::analysis) fn tells_this(program: &Program) -> bool {
    match program.arch.isa() {
        Some(Isa::X86 { .. } | Isa::A64) => true,
        Some(Isa::A32 | Isa::Rv(_)) | None => false,
    }
}

/// Returns the names only signatures show to be types, never a mere
/// qualifier, which may be a namespace.
///
/// They are the types the functions' signatures spell and the classes of
/// the functions whose signatures say they are methods. The classes the
/// analysis found by a constructor, a vtable or RTTI
/// ([`Analysis::classes`]) are left out, as they are known without this.
///
/// # Arguments
///
/// * `analysis` - Discovery results.
fn spelled_types(analysis: &Analysis) -> Arc<BTreeSet<String>> {
    analysis.derived.get_or_build("spelled_types", (), || {
        let signatures = analysis
            .functions
            .iter()
            .filter_map(|f| f.signature.as_ref());
        let names: BTreeSet<&str> = signatures
            .flat_map(|sig| {
                let method = match sig.object {
                    ObjectClaim::Virtual | ObjectClaim::Method => sig.class(),
                    ObjectClaim::Static | ObjectClaim::Unsaid => None,
                };
                let spelled = sig.params.iter().chain([&sig.ret]);
                spelled.map(|ty| object_type(ty)).chain(method)
            })
            .filter(|name| !analysis.classes.by_name.contains_key(*name))
            .collect();
        names.into_iter().map(str::to_owned).collect()
    })
}

/// Tells whether a function takes an object before its declared parameters.
///
/// A stated prototype lists every parameter, so there is none beside it.
/// Else the signature's own words decide, then what the code reads
/// ([`ArgReads::show_object`]), then an assert that spells `this->`. GCC and
/// Clang write `static` out, so in an ELF or a Mach-O a qualifier known to
/// be a class, by the analysis or by another signature
/// ([`spelled_types`]), is the object's too. Without that fact the object
/// of a method taking an enum by value, spelled as a class of two words is,
/// is missed, not guessed, and so is one whose parameters fill every
/// register. A function without a signature takes one when its first
/// parameter was found to be of the class that qualifies its name.
///
/// # Arguments
///
/// * `ctx` - The function's context.
/// * `f` - The function.
/// * `reads` - The argument registers its code reads.
pub(in crate::analysis::decompile) fn takes_this(
    ctx: &Ctx<'_>,
    f: &Function,
    reads: ArgReads,
) -> bool {
    let (program, analysis) = (ctx.program, ctx.analysis);
    if ctx.overlay.prototypes.contains_key(&f.entry) {
        return false;
    }
    let Some(sig) = &f.signature else {
        let full = name_of(analysis, ctx.overlay, f.entry);
        let own = classes::class_of(bare_name(&full));
        return own.is_some() && own == f.param_hints.get(&0).map(String::as_str);
    };
    let writes_static = match reads {
        ArgReads::Places(_) => false,
        ArgReads::SysvInts(_) | ArgReads::Arm64Ints(_) => {
            matches!(program.format, BinaryFormat::Elf | BinaryFormat::MachO)
        }
    };
    let known = |class: &str| {
        analysis.classes.by_name.contains_key(class) || spelled_types(analysis).contains(class)
    };
    sig.object_when(|| {
        reads.show_object(sig, program)
            || (writes_static && sig.class().is_some_and(known))
            || asserts_a_member(program, analysis, f.entry, This)
    })
}

#[cfg(test)]
mod tests {
    use super::ArgReads;
    use crate::analysis::naming::parse_signature;
    use crate::program::{Arch, BinaryFormat, Program};

    /// Tells whether reads show an object of a function an ELF declares, or
    /// nothing for a string that is no signature.
    ///
    /// # Arguments
    ///
    /// * `reads` - What its code reads.
    /// * `signature` - Its signature string.
    fn shown(reads: ArgReads, signature: &str) -> Option<bool> {
        let mut p = Program::raw_x64(&[0xc3]); // ASM: ret
        p.format = BinaryFormat::Elf;
        p.arch = match reads {
            ArgReads::Places(_) | ArgReads::SysvInts(_) => Arch::X86_64,
            ArgReads::Arm64Ints(_) => Arch::Arm64,
        };
        Some(reads.show_object(&parse_signature(signature)?, &p))
    }

    /// A type GCC spells with `int` last fills one register, so the one
    /// after it is the object's.
    ///
    /// # Panics
    ///
    /// If an answer is another.
    #[test]
    fn a_gcc_integer_leaves_the_object_its_register() {
        let set = "void ns::Grid::SetId(long unsigned int)";
        assert_eq!(shown(ArgReads::SysvInts(2), set), Some(true));
        assert_eq!(shown(ArgReads::SysvInts(1), set), Some(false));
        assert_eq!(shown(ArgReads::SysvInts(3), set), Some(false));
    }

    /// An integer spelled with `std::` fills one register, and a class of
    /// that namespace two.
    ///
    /// # Panics
    ///
    /// If an answer is another.
    #[test]
    fn a_standard_integer_leaves_the_object_its_register() {
        for ty in ["std::size_t", "std::uint32_t", "std::ptrdiff_t"] {
            let resize = format!("void ns::Grid::Resize({ty})");
            assert_eq!(shown(ArgReads::SysvInts(2), &resize), Some(true), "{ty}");
        }
        let name = "void ns::Grid::Rename(std::string_view)";
        assert_eq!(shown(ArgReads::SysvInts(2), name), Some(false));
        assert_eq!(shown(ArgReads::SysvInts(3), name), Some(true));
    }

    /// The register a 16-byte value skips on arm64 is no object's, and the
    /// address of a result, in `x8` there, takes none of those read.
    ///
    /// # Panics
    ///
    /// If an answer is another.
    #[test]
    fn an_arm64_register_a_pair_skips_is_no_object() {
        let put = "void ns::Put(int, __int128)";
        assert_eq!(shown(ArgReads::Arm64Ints(4), put), Some(false));
        let add = "void ns::Text::Add(ns::Text, int)";
        assert_eq!(shown(ArgReads::Arm64Ints(4), add), Some(true));
        let name = "ns::Text ns::Grid::Name(int)";
        assert_eq!(shown(ArgReads::Arm64Ints(2), name), Some(true));
        assert_eq!(shown(ArgReads::Arm64Ints(3), name), Some(false));
        assert_eq!(shown(ArgReads::SysvInts(2), name), Some(false));
        assert_eq!(shown(ArgReads::SysvInts(3), name), Some(true));
    }
}
