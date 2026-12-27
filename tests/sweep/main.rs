//! The sweeps over whole binaries, one module each.

use support::{common, drawn, gotos};

#[path = "../support/mod.rs"]
#[expect(dead_code, reason = "each category uses a part of the helpers")]
mod support;

mod dogfood;
mod golden;
mod incremental;
