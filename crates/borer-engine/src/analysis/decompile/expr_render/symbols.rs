//! The names the text prints the file's data symbols by.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use super::super::line::is_ident_char;
use super::data_name;
use crate::analysis::Analysis;
use crate::dwarf::opens_as_slot;
use crate::program::{Arch, Program, Symbol, SymbolKind};

/// What stands between a symbol's name and the address that tells it apart.
const AT: &str = "_at_";

/// The names of the data symbols that need another than their own.
#[derive(Debug, Default)]
pub(in crate::analysis::decompile) struct Told(
    /// By the spelling several share, then by the symbol's address.
    BTreeMap<String, BTreeMap<u64, String>>,
);

impl Told {
    /// Returns a data symbol's name as the text prints it, one name in
    /// every function.
    ///
    /// It is the symbol's name as C can spell it ([`data_name`]). Where one
    /// function refers to two symbols spelled alike (`foo.0` and `foo_0`, or
    /// the `buf` of two source files), all but one take their address after
    /// it: `foo_0_at_402010`.
    ///
    /// # Arguments
    ///
    /// * `arch` - What the code runs on.
    /// * `symbol` - The symbol.
    pub(in crate::analysis::decompile) fn spelling(&self, arch: Arch, symbol: &Symbol) -> String {
        let plain = data_name(arch, &symbol.name);
        let told = self.0.get(&plain).and_then(|by| by.get(&symbol.addr));
        told.cloned().unwrap_or(plain)
    }
}

/// Returns one data symbol's name as the text prints it
/// ([`Told::spelling`]).
///
/// A loop over symbols takes [`told_apart`] once instead: a build after a
/// raised cancel flag is not kept, and each call would make it again.
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `analysis` - Its analysis, for what refers to the symbols.
/// * `symbol` - The symbol.
pub(in crate::analysis::decompile) fn symbol_spelling(
    program: &Program,
    analysis: &Analysis,
    symbol: &Symbol,
) -> String {
    told_apart(program, analysis).spelling(program.arch, symbol)
}

/// Returns the data symbol the text prints by a name with its address in it,
/// `foo_0_at_402010` ([`Told::spelling`]).
///
/// The names are worked out only for a text that ends in the address of a
/// symbol, so a lookup of any other name costs no more.
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `analysis` - Its analysis, for what refers to the symbols.
/// * `lower` - The name, lowercased.
///
/// # Returns
///
/// The symbol, or `None` when the text prints no symbol so.
pub(crate) fn told_symbol<'p>(
    program: &'p Program,
    analysis: &Analysis,
    lower: &str,
) -> Option<&'p Symbol> {
    let (_, at) = lower.rsplit_once(AT)?;
    let at = u64::from_str_radix(at.trim_end_matches('_'), 16).ok()?;
    let symbol = analysis.symbol_at(program, at)?;
    let printed = symbol_spelling(program, analysis, symbol);
    (printed.to_lowercase() == lower).then_some(symbol)
}

/// Returns the names of the data symbols that need another than their own,
/// worked out once per analysis.
///
/// Of the symbols of one spelling that a function refers to together, the one
/// named so in the file keeps it, else the first by address. A name that ends
/// in no letter, digit or `_` is left as it is, since an address after it
/// would make no name.
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `analysis` - Its analysis, holding the memo.
pub(in crate::analysis::decompile) fn told_apart(
    program: &Program,
    analysis: &Analysis,
) -> Arc<Told> {
    analysis.derived.get_or_build("symbols_told", (), || {
        let mut alike: BTreeMap<String, Vec<u64>> = BTreeMap::new();
        for &at in analysis.xrefs.keys() {
            let symbol = analysis
                .symbol_at(program, at)
                .filter(|s| s.kind != SymbolKind::Import && analysis.function(at).is_none());
            if let Some(symbol) = symbol {
                let name = data_name(program.arch, &symbol.name);
                alike.entry(name).or_default().push(at);
            }
        }
        let spelled: BTreeMap<u64, &str> = alike
            .iter()
            .filter(|(name, at)| at.len() > 1 && name.ends_with(is_ident_char))
            .flat_map(|(name, at)| at.iter().map(move |at| (*at, name.as_str())))
            .collect();
        let mut together: BTreeMap<&str, BTreeSet<u64>> = BTreeMap::new();
        for refs in analysis.refs_by_function.values() {
            let mut here: BTreeMap<&str, BTreeSet<u64>> = BTreeMap::new();
            for (at, _) in refs {
                if let Some(&name) = spelled.get(at) {
                    here.entry(name).or_default().insert(*at);
                }
            }
            for (name, at) in here.into_iter().filter(|(_, at)| at.len() > 1) {
                together.entry(name).or_default().extend(at);
            }
        }
        let own = |name: &str, at: u64| {
            analysis
                .symbol_at(program, at)
                .is_some_and(|s| s.name == name)
        };
        let told = together.into_iter().map(|(name, at)| {
            let kept = at.iter().copied().min_by_key(|&at| (!own(name, at), at));
            let others = at.into_iter().filter(|&at| Some(at) != kept);
            let told = others.map(|at| (at, with_address(name, at, &alike)));
            (name.to_owned(), told.collect())
        });
        Told(told.collect())
    })
}

/// Returns a name with its address after it, spelled like no other data
/// symbol the code refers to and like no name the text makes itself.
///
/// The symbols `local`, `home`, `arg` and `tmp` take `data_` before it
/// ([`opens_as_slot`]).
///
/// # Arguments
///
/// * `name` - The spelling several symbols share.
/// * `at` - The symbol's address.
/// * `taken` - Every spelling a symbol the code refers to has.
fn with_address(name: &str, at: u64, taken: &BTreeMap<String, Vec<u64>>) -> String {
    let lead = format!("{name}{AT}{at:x}");
    let mut told = if opens_as_slot(&lead) {
        format!("data_{lead}")
    } else {
        lead
    };
    while taken.contains_key(&told) {
        told.push('_');
    }
    told
}
