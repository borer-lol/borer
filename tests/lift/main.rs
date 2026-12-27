//! The decoders, the lifters and the emulators of each architecture, held
//! against each other.

use support::{a32_image, elf_image, elfgen, macho_image, pe_image, raw, rv_image};

#[path = "../support/mod.rs"]
#[expect(dead_code, reason = "each category uses a part of the helpers")]
mod support;

mod a32;
mod a64;
mod emulate_calls;
mod rv;
mod x86_emulate;
