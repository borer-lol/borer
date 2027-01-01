//! What the loaders read of a file: PE, ELF, Mach-O, dumps, raw bytes and
//! what is packed inside another file.

use support::{
    decompiled, dwarf_unit, dwarf5_unit, elf_image, elfgen, lsda_image, macho_image, machogen,
    pe_image, pegen,
};

#[path = "../support/mod.rs"]
#[expect(dead_code, reason = "each category uses a part of the helpers")]
mod support;

mod carve;
mod elf;
mod go;
mod layout;
mod macho;
mod minidump;
mod pe;
