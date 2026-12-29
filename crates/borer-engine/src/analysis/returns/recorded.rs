//! What debug information records of a function's result, weighed against
//! what its callers do with it.

use std::collections::BTreeMap;

use super::calls::Called;
use super::{Handed, Site};
use crate::analysis::Analysis;
use crate::dwarf::{Extent, Subprogram};
use crate::program::Program;

/// Tells, per function, whether debug information records that it returns
/// nothing and no use of a result speaks against it.
///
/// A linker folds functions of equal code into one, so the record may be of
/// another function than the one a caller means. A caller that reads the
/// result, one that could not be followed, and one that hands the result
/// back ([`Handed::calls`]) and has a result itself each outweigh it, as
/// does a signature.
///
/// # Arguments
///
/// * `program` - The image, for its debug information.
/// * `analysis` - The functions, in the order of the other arguments.
/// * `called` - What the calls of each say about its result.
/// * `handed` - What the exits of each hand back in rax.
/// * `floats` - The float result each hands back, if any.
///
/// # Returns
///
/// One flag per function, in order.
pub(super) fn voids(
    program: &Program,
    analysis: &Analysis,
    called: &[Called],
    handed: &[Handed],
    floats: &[Option<u8>],
) -> Vec<bool> {
    if program.debug_functions.is_empty() {
        return vec![false; called.len()];
    }
    let mut records: BTreeMap<u64, &Subprogram> = BTreeMap::new();
    for d in &program.debug_functions {
        records.entry(d.low_pc).or_insert(d);
    }
    let functions = &analysis.functions;
    let stated = |i: usize| {
        let signed = functions[i].signature.as_ref();
        let recorded = records.get(&functions[i].entry);
        floats[i].is_none()
            && (signed.is_some_and(|s| s.ret != "void") || recorded.is_some_and(|d| may_return(d)))
    };
    let taken = |c: &Called| {
        let mut sites = c.rax.iter();
        sites.any(|site| matches!(site, Site::Used(_) | Site::Unknown))
    };
    let mut valued: Vec<bool> = called
        .iter()
        .enumerate()
        .map(|(i, c)| taken(c) || stated(i))
        .collect();
    let mut due: Vec<usize> = (0..valued.len()).filter(|&i| valued[i]).collect();
    while let Some(i) = due.pop() {
        for callee in &handed[i].calls {
            if let Some(&c) = analysis.entry_index.get(callee)
                && !std::mem::replace(&mut valued[c], true)
            {
                due.push(c);
            }
        }
    }
    functions
        .iter()
        .zip(valued)
        .map(|(f, valued)| {
            !valued
                && f.signature.is_none()
                && records.get(&f.entry).is_some_and(|d| d.returns_nothing())
        })
        .collect()
}

/// Tells whether a record speaks for a result: it states a type, or a return
/// type that was not read, as a constructor's, which hands `this` back.
///
/// # Arguments
///
/// * `record` - The function's record.
fn may_return(record: &Subprogram) -> bool {
    match record.extent {
        Extent::ReturnUnread => true,
        Extent::Whole | Extent::NameOnly => record.return_type.is_some(),
    }
}
