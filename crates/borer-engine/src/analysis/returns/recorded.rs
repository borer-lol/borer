//! What debug information records of a function's result, weighed against
//! what its callers do with it.

use std::collections::BTreeMap;

use super::calls::Called;
use super::{Site, tails};
use crate::analysis::Analysis;
use crate::dwarf::Subprogram;
use crate::program::Program;

/// Tells, per function, whether debug information records that it returns
/// nothing and no use of a result speaks against it.
///
/// A linker folds functions of equal code into one, so the record may be of
/// another function than the one a caller means. A caller that reads the
/// result, one that could not be followed, and one that hands the result on
/// to such a use or is itself recorded to return a value each outweigh it,
/// as does a signature.
///
/// # Arguments
///
/// * `program` - The image, for its debug information.
/// * `analysis` - The functions, in the order of the other arguments.
/// * `called` - What the calls of each say about its result.
/// * `floats` - The float result each hands back, if any.
///
/// # Returns
///
/// One flag per function, in order.
pub(super) fn voids(
    program: &Program,
    analysis: &Analysis,
    called: &[Called],
    floats: &[Option<u8>],
) -> Vec<bool> {
    if program.debug_functions.is_empty() {
        return vec![false; called.len()];
    }
    let mut records: BTreeMap<u64, &Subprogram> = BTreeMap::new();
    for d in &program.debug_functions {
        records.entry(d.low_pc).or_insert(d);
    }
    let mut used: Vec<Option<bool>> = called
        .iter()
        .zip(&analysis.functions)
        .map(|(c, f)| {
            let read = c
                .rax
                .iter()
                .any(|site| matches!(site, Site::Used(_) | Site::Unknown));
            let valued = records
                .get(&f.entry)
                .is_some_and(|d| d.return_type.is_some());
            Some(read || valued)
        })
        .collect();
    let open = vec![false; called.len()];
    tails::hand_on(tails::callers(analysis, called), &open, floats, &mut used);
    analysis
        .functions
        .iter()
        .zip(used)
        .map(|(f, used)| {
            used == Some(false)
                && f.signature.is_none()
                && records.get(&f.entry).is_some_and(|d| d.returns_nothing())
        })
        .collect()
}
