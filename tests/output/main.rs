//! What the engine answers with: views, listings, pages and the next steps.

use support::{common, machogen, raw};

#[path = "../support/mod.rs"]
#[expect(dead_code, reason = "each category uses a part of the helpers")]
mod support;

mod answer;
mod disasm_view;
mod line_blocks;
mod linear;
mod listing;
mod next;
mod offers;
mod renames;
mod view;
mod view_lines;
mod view_peek;
mod view_said;
mod xrefs;
