//! Images, writers and checks the test categories share.

#![expect(
    clippy::expect_used,
    clippy::missing_panics_doc,
    reason = "a fixture whose fields do not fit has no useful recovery"
)]

pub(crate) mod a32_image;
pub(crate) mod clock;
pub(crate) mod common;
pub(crate) mod counting;
pub(crate) mod decompiled;
pub(crate) mod drawn;
pub(crate) mod dwarf5_unit;
pub(crate) mod dwarf_unit;
pub(crate) mod elf_image;
pub(crate) mod elfgen;
pub(crate) mod fixture_pack;
pub(crate) mod gotos;
pub(crate) mod lsda_image;
pub(crate) mod macho_image;
pub(crate) mod machogen;
pub(crate) mod pe_image;
pub(crate) mod pegen;
pub(crate) mod raw;
pub(crate) mod rtti;
pub(crate) mod rv_image;
pub(crate) mod shapes;
pub(crate) mod x86_image;
