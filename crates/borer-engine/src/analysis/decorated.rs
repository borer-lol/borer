//! Where a walk over a symbol table starts to spread over the cores: behind
//! the names whose demangling costs less than starting the threads.

use crate::program::Symbol;
use crate::search::is_decorated;

/// Names a walk demangles on its own thread before it spreads the rest.
///
/// A name takes about a microsecond, so these take about what starting a
/// thread per core does.
pub(super) const DEMANGLED_MIN: usize = 1024;

/// Symbols a worker takes at a time: a quarter of a millisecond of
/// demangling, so taking the next costs nothing beside them.
pub(super) const NAME_BLOCK: usize = 256;

/// Fewest blocks of [`NAME_BLOCK`] worth spreading: [`DEMANGLED_MIN`] names.
pub(super) const NAME_BLOCKS_MIN: usize = DEMANGLED_MIN / NAME_BLOCK;

/// Splits a symbol table behind its first [`DEMANGLED_MIN`] decorated names
/// ([`is_decorated`]).
///
/// # Arguments
///
/// * `symbols` - The table.
///
/// # Returns
///
/// The symbols to walk on the calling thread, then those to spread, none
/// when the table holds no more decorated names than that.
pub(super) fn split_decorated(symbols: &[Symbol]) -> (&[Symbol], &[Symbol]) {
    let mut decorated = symbols
        .iter()
        .enumerate()
        .filter(|(_, s)| is_decorated(&s.name));
    let at = decorated
        .nth(DEMANGLED_MIN)
        .map_or(symbols.len(), |(at, _)| at);
    symbols.split_at(at)
}
