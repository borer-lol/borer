//! The real binaries a run is given, by path in the environment.

use std::path::{Path, PathBuf};

use borer_engine::program::Program;

/// The environment variable naming the binaries, separated as `PATH` is.
pub(crate) const BINARIES: &str = "BORER_PERF_BIN";

/// Returns the binaries named, in the order given; none when unset.
pub(crate) fn files() -> Vec<PathBuf> {
    std::env::var_os(BINARIES).map_or_else(Vec::new, |v| {
        std::env::split_paths(&v)
            .filter(|p| !p.as_os_str().is_empty())
            .collect()
    })
}

/// Loads a named binary, with the PDB beside it when there is one.
///
/// # Arguments
///
/// * `path` - Its path.
pub(crate) fn load(path: &Path) -> Program {
    Program::load(path).expect("a named binary loads")
}
