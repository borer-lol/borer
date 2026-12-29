//! Every call site of one function or import, with the arguments the
//! decompiler resolves at each.

use super::coverage::{Caller, Cause, Coverage, Site};
use super::*;
use crate::analysis::decompile::export::BUDGET_BLOCKS;
use crate::analysis::decompile::lift::stated::ImportsStated;
use crate::analysis::decompile::lift::{ImportNames, import_tables, prototype_at};
use crate::analysis::decompile::{CallArg, CallSite, call_sites};
use std::fmt;

/// Most rows one read lists; the rest page with `offset=`.
pub const CALLS_PAGE: usize = 200;

/// Most calling functions decompiled for one read; the rest are counted.
pub const CALLERS_MAX: usize = 500;

/// Most instructions a caller may hold to be decompiled for its calls.
///
/// A straight run of 64,000 instructions decompiles in under half a
/// second, so the bound halves that; blocks are bounded apart
/// ([`BUDGET_BLOCKS`]), since a branchy function costs far more.
pub(super) const CALLER_INSTRUCTIONS_MAX: usize = 32_768;

/// A function's size as discovery measured it, which bounds the cost of
/// decompiling it without timing anything.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Default)]
pub(super) struct Size {
    /// Its instructions.
    pub(super) instructions: usize,
    /// Its basic blocks.
    pub(super) blocks: usize,
}

impl Size {
    /// Returns the size of the function at `entry`, zero when there is none.
    ///
    /// # Arguments
    ///
    /// * `a` - The analysis.
    /// * `entry` - The function's entry.
    pub(super) fn of(a: &Analysis, entry: u64) -> Size {
        a.function(entry).map_or_else(Size::default, |f| Size {
            instructions: f.instr_count,
            blocks: f.blocks.len(),
        })
    }

    /// Tells whether a caller this size is too large to decompile for its
    /// calls: over [`CALLER_INSTRUCTIONS_MAX`] instructions or
    /// [`BUDGET_BLOCKS`] blocks.
    pub(super) fn too_large(self) -> bool {
        self.passes(Size {
            instructions: CALLER_INSTRUCTIONS_MAX,
            blocks: BUDGET_BLOCKS,
        })
    }

    /// Tells whether this size holds more instructions or more blocks than
    /// another.
    ///
    /// # Arguments
    ///
    /// * `most` - The most of each.
    fn passes(self, most: Size) -> bool {
        self.instructions > most.instructions || self.blocks > most.blocks
    }

    /// Returns the two sizes together.
    ///
    /// # Arguments
    ///
    /// * `other` - The size added.
    #[must_use]
    pub(super) fn plus(self, other: Size) -> Size {
        Size {
            instructions: self.instructions.saturating_add(other.instructions),
            blocks: self.blocks.saturating_add(other.blocks),
        }
    }
}

/// The cause a caller [`Size::too_large`] is left under.
pub(super) const TOO_LARGE: Cause = Cause::TooLarge {
    instructions: CALLER_INSTRUCTIONS_MAX,
    blocks: BUDGET_BLOCKS,
};

/// Most callers one bounded read takes ([`within_bounds`]), the lowest
/// addresses first; the rest are counted, so thousands of callers cannot
/// hold the triage that reads them.
pub(super) const BOUNDED_CALLERS_MAX: usize = 256;

/// Most instructions the callers of one bounded read hold together, the
/// lowest addresses first; the callers past it are counted, so many
/// mid-sized callers cannot hold the triage either.
pub(super) const BOUNDED_INSTRUCTIONS_TOTAL: usize = 262_144;

/// Most basic blocks the callers of one bounded read hold together.
///
/// Bounded apart from their instructions, since a branchy caller costs far
/// more: 32 callers at [`BUDGET_BLOCKS`]. shell32's 130 resolver callers
/// hold 37,903 blocks, so the bound has over three times that in hand.
pub(super) const BOUNDED_BLOCKS_TOTAL: usize = 32 * BUDGET_BLOCKS;

/// Most instructions and blocks the callers one read [`gather`]s hold
/// together, over every callee it gathers for.
///
/// A count alone lets 24 decoder candidates of 200 callers each take 4,800
/// callers of [`BUDGET_BLOCKS`] blocks. Larger than the bound of one
/// resolver read, since that many ordinary callers hold a few hundred
/// instructions each.
pub(super) const GATHERED_TOTAL: Size = Size {
    instructions: 8 * BOUNDED_INSTRUCTIONS_TOTAL,
    blocks: 4 * BOUNDED_BLOCKS_TOTAL,
};

/// What one answer read of the callers of its callees: each caller once,
/// for all of them, however many it calls.
///
/// `S` is what is kept of a call: an answer over many callees holds the
/// calls of all of them at once, so it keeps no more than it uses.
#[derive(Debug)]
pub(super) struct Spent<'r, S> {
    /// The callees the answer gathers for.
    wanted: &'r [Reach],
    /// Takes what is kept out of a call.
    keep: fn(CallSite) -> S,
    /// Each caller read, with its calls that reach one of them, in the
    /// order its text records them; `None` when it gave no text.
    sites: BTreeMap<u64, Option<Vec<Kept<S>>>>,
    /// What the callers read hold together.
    size: Size,
}

/// A call an answer read.
#[derive(Debug)]
struct Kept<S> {
    /// The call instruction.
    at: u64,
    /// What it reaches ([`CallSite::target`]).
    target: u64,
    /// What is kept of it.
    site: S,
}

impl<'r, S> Spent<'r, S> {
    /// Returns an answer's reading before its first caller.
    ///
    /// # Arguments
    ///
    /// * `wanted` - Every callee it gathers for.
    /// * `keep` - Takes what is kept out of a call.
    pub(super) fn on(wanted: &'r [Reach], keep: fn(CallSite) -> S) -> Self {
        Spent {
            wanted,
            keep,
            sites: BTreeMap::new(),
            size: Size::default(),
        }
    }
}

/// The callers a bounded read decompiles, and what became of the rest.
struct Picked {
    /// The callers to decompile, in the order offered.
    read: Vec<u64>,
    /// Why each other caller is left.
    left: BTreeMap<u64, Outcome>,
    /// How many were offered, and what each bound left.
    coverage: Coverage<Caller>,
}

/// Picks the callers to decompile: none too large on its own
/// ([`Size::too_large`]), at most `cap`, and together within `most`.
///
/// # Arguments
///
/// * `a` - The analysis, for each caller's size.
/// * `callers` - The callers' entries, in the order the bounds are spent.
/// * `cap` - Most callers picked.
/// * `most` - The most the picked ones and those before them hold together.
/// * `spent` - What the callers read before hold, those picked added.
/// * `known` - Tells whether a caller is one of those read before.
fn pick(
    a: &Analysis,
    callers: &[u64],
    cap: usize,
    most: Size,
    spent: &mut Size,
    known: impl Fn(u64) -> bool,
) -> Picked {
    let mut read = Vec::new();
    let mut left = BTreeMap::new();
    for &caller in callers {
        let size = Size::of(a, caller);
        let after = if known(caller) {
            *spent
        } else {
            spent.plus(size)
        };
        let outcome = if size.too_large() {
            Outcome::TooLarge
        } else if read.len() == cap {
            Outcome::PastCap(cap)
        } else if after.passes(most) {
            Outcome::PastTotal(most)
        } else {
            *spent = after;
            read.push(caller);
            continue;
        };
        left.insert(caller, outcome);
    }
    let mut coverage = Coverage::new(callers.len());
    for outcome in [
        Outcome::TooLarge,
        Outcome::PastCap(cap),
        Outcome::PastTotal(most),
    ] {
        if let Some(cause) = outcome.cause() {
            coverage.cut(cause, left.values().filter(|o| **o == outcome).count());
        }
    }
    Picked {
        read,
        left,
        coverage,
    }
}

/// Picks the callers of a resolver or an input API to read, in address
/// order.
///
/// None is too large on its own ([`Size::too_large`]), at most
/// [`BOUNDED_CALLERS_MAX`] are read, and together they hold no more than
/// [`BOUNDED_INSTRUCTIONS_TOTAL`] instructions and
/// [`BOUNDED_BLOCKS_TOTAL`] blocks.
///
/// # Arguments
///
/// * `a` - The analysis, for each caller's size.
/// * `callers` - The callers' entries, ascending.
///
/// # Returns
///
/// The callers to read, and how many of all were read and each bound left.
pub(super) fn within_bounds(a: &Analysis, callers: &[u64]) -> (Vec<u64>, Coverage<Caller>) {
    let most = Size {
        instructions: BOUNDED_INSTRUCTIONS_TOTAL,
        blocks: BOUNDED_BLOCKS_TOTAL,
    };
    let mut spent = Size::default();
    let picked = pick(a, callers, BOUNDED_CALLERS_MAX, most, &mut spent, |_| false);
    (picked.read, picked.coverage)
}

/// What a callee is reached through.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Reach {
    /// The callee's name, as a row writes its calls.
    pub(super) name: String,
    /// The callee's entry and those of the thunks jumping to it.
    pub(super) entries: BTreeSet<u64>,
    /// The constant addresses a call reads the callee from: its import
    /// slot, a pointer to it stored in data.
    pub(super) slots: BTreeSet<u64>,
    /// The bare import name, when the callee is an import.
    pub(super) import: Option<String>,
}

impl Reach {
    /// The ways to reach an import: its slot, and every thunk jumping
    /// through the slot.
    ///
    /// # Arguments
    ///
    /// * `p` - The loaded image, for the thunks.
    /// * `a` - The analysis, for the thunks.
    /// * `slot` - The import's slot.
    /// * `name` - The import's name as the symbol table spells it.
    pub(super) fn import(p: &Program, a: &Analysis, slot: u64, name: &str) -> Reach {
        let bare = bare_name(name).to_owned();
        Reach {
            import: Some(bare.clone()),
            ..Reach::imports(p, a, [slot], bare)
        }
    }

    /// The ways to reach any of several imports: their slots, and every
    /// thunk jumping through one of them.
    ///
    /// # Arguments
    ///
    /// * `p` - The loaded image, for the thunks.
    /// * `a` - The analysis, for the thunks.
    /// * `slots` - The imports' slots.
    /// * `name` - What the imports are called together, as a row writes
    ///   their calls.
    pub(super) fn imports(
        p: &Program,
        a: &Analysis,
        slots: impl IntoIterator<Item = u64>,
        name: String,
    ) -> Reach {
        let slots: BTreeSet<u64> = slots.into_iter().collect();
        Reach {
            name,
            entries: slots.iter().flat_map(|&slot| thunks(p, a, slot)).collect(),
            slots,
            import: None,
        }
    }

    /// Returns the slot a call reaching `target` goes through: `target`
    /// itself, or the slot of the thunk it enters.
    ///
    /// # Arguments
    ///
    /// * `a` - The analysis, for the thunks.
    /// * `target` - The call's entry or the constant address it reads.
    ///
    /// # Returns
    ///
    /// The slot, or `None` when `target` is neither one of the slots nor a
    /// thunk jumping through one.
    pub(super) fn slot_of(&self, a: &Analysis, target: u64) -> Option<u64> {
        if self.slots.contains(&target) {
            return Some(target);
        }
        self.thunk_slot(a, target)
    }

    /// Returns the reading of an answer that gathers for this callee alone,
    /// each call kept whole.
    pub(super) fn alone(&self) -> Spent<'_, CallSite> {
        Spent::on(std::slice::from_ref(self), std::convert::identity)
    }

    /// Tells whether a call reaching `target` reaches the callee.
    ///
    /// # Arguments
    ///
    /// * `target` - The call's entry or the constant address it reads.
    pub(super) fn reaches(&self, target: u64) -> bool {
        self.entries.contains(&target) || self.slots.contains(&target)
    }

    /// Tells whether a function is one of the thunks the callee is reached
    /// through, whose own jump is no call site.
    ///
    /// # Arguments
    ///
    /// * `a` - The analysis.
    /// * `entry` - The function.
    pub(super) fn is_thunk(&self, a: &Analysis, entry: u64) -> bool {
        self.thunk_slot(a, entry).is_some()
    }

    /// Returns the slot the thunk at `entry` jumps through, when it is one
    /// of the callee's.
    ///
    /// # Arguments
    ///
    /// * `a` - The analysis.
    /// * `entry` - The function.
    fn thunk_slot(&self, a: &Analysis, entry: u64) -> Option<u64> {
        a.function(entry)
            .and_then(|f| f.thunk)
            .filter(|s| self.slots.contains(s))
    }
}

/// Returns what `of` makes of each import, by slot, each value once a slot
/// however many import symbols name it there.
///
/// # Arguments
///
/// * `p` - The loaded image, for its import symbols.
/// * `of` - What a bare import name stands for, `None` for one to skip.
///
/// # Returns
///
/// Each slot's values in symbol order; with a cancel raised, the slots
/// read before it.
pub(super) fn imported_at<T: PartialEq>(
    p: &Program,
    of: impl Fn(&str) -> Option<T>,
) -> BTreeMap<u64, Vec<T>> {
    let mut slots: BTreeMap<u64, Vec<T>> = BTreeMap::new();
    for s in p
        .symbols
        .iter()
        .filter(|s| s.kind == SymbolKind::Import && s.addr != 0)
        .take_while(|_| !crate::cancel::Cancel::raised())
    {
        if let Some(value) = of(bare_name(&s.name)) {
            let at = slots.entry(s.addr).or_default();
            if !at.contains(&value) {
                at.push(value);
            }
        }
    }
    slots
}

/// The entries of the functions that are one jump through `slot`, read
/// from the memoized import tables ([`import_tables`]).
///
/// # Arguments
///
/// * `p` - The loaded image.
/// * `a` - The analysis.
/// * `slot` - The slot.
fn thunks(p: &Program, a: &Analysis, slot: u64) -> BTreeSet<u64> {
    import_tables(p, a)
        .thunks
        .get(&slot)
        .into_iter()
        .flatten()
        .copied()
        .collect()
}

/// Works out what a resolved callee address is reached through.
///
/// # Arguments
///
/// * `p` - The loaded image, for the import table.
/// * `a` - The analysis.
/// * `o` - User names.
/// * `va` - The resolved address.
///
/// # Errors
///
/// When the address lies inside a function but is not its entry.
pub(super) fn reach_of(p: &Program, a: &Analysis, o: &Overlay, va: u64) -> Result<Reach, String> {
    if let Some(s) = p
        .symbols
        .iter()
        .find(|s| s.kind == SymbolKind::Import && s.addr == va && va != 0)
    {
        return Ok(Reach::import(p, a, va, &s.name));
    }
    let mut reach = if let Some(f) = a.function(va) {
        let mut entries = BTreeSet::from([va]);
        let mut slots = BTreeSet::new();
        let mut import = None;
        if let Some(slot) = f.thunk {
            entries.extend(thunks(p, a, slot));
            slots.insert(slot);
            import = p
                .symbols
                .iter()
                .find(|s| s.kind == SymbolKind::Import && s.addr == slot)
                .map(|s| bare_name(&s.name).to_owned());
        }
        Reach {
            name: short_name(a, o, va),
            entries,
            slots,
            import,
        }
    } else if let Some(f) = a.function_at(va) {
        return Err(format!(
            "{va:#x} is inside {} (entry {:#x}), not a function's entry; calls are made to an entry",
            short_name(a, o, f.entry),
            f.entry
        ));
    } else {
        Reach {
            name: format!("*{va:#x}"),
            entries: BTreeSet::new(),
            slots: BTreeSet::from([va]),
            import: None,
        }
    };
    let stored: Vec<u64> = reach
        .entries
        .iter()
        .flat_map(|e| a.xrefs_to(*e))
        .filter(|s| s.kind == RefKind::Table)
        .map(|s| s.va)
        .collect();
    reach.slots.extend(stored);
    Ok(reach)
}

/// One call site found for a callee.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Found<'s, S> {
    /// The calling function's entry.
    pub(super) caller: u64,
    /// The call instruction.
    pub(super) at: u64,
    /// What was kept of the call as the decompiler recorded it, or why a
    /// call the cross-references list is not in the decompiled text.
    pub(super) site: Result<&'s S, Missing>,
}

/// Why a call the cross-references list is not in the decompiled text.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Missing {
    /// Its caller is too large to decompile ([`Size::too_large`]).
    TooLarge,
    /// Its caller gave no decompiled text.
    NotDecompiled,
    /// Its caller decompiled, but the text cut the call's block.
    Cut,
}

impl fmt::Display for Missing {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Missing::TooLarge => write!(f, "the caller is {TOO_LARGE}"),
            Missing::NotDecompiled => f.write_str("the caller does not decompile"),
            Missing::Cut => f.write_str("the text cut its block"),
        }
    }
}

/// Fewest callers worth decompiling across the cores: one large caller
/// takes tens of milliseconds, so even a handful pays for the threads.
const DECOMPILE_PAR_MIN: usize = 8;

/// The call sites of a callee, as many as the decompiled callers make.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Gathered<'s, S> {
    /// The sites, in address order.
    pub(super) found: Vec<Found<'s, S>>,
    /// The functions calling the callee or reading its slot: how many were
    /// decompiled, and what each bound left.
    pub(super) callers: Coverage<Caller>,
    /// What became of each of those functions.
    pub(super) outcomes: BTreeMap<u64, Outcome>,
    /// The call sites: how many the decompiled text records, and why the
    /// rest are not.
    pub(super) sites: Coverage<Site>,
}

/// What became of one function calling a callee, the variants ordered
/// from read to the most lasting reason it was not.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Outcome {
    /// It was decompiled.
    Read,
    /// It was past the cap, this many read before it.
    PastCap(usize),
    /// It would take the read past this much in all ([`GATHERED_TOTAL`]).
    PastTotal(Size),
    /// It gave no decompiled text.
    NotDecompiled,
    /// It is too large to decompile ([`Size::too_large`]).
    TooLarge,
}

impl Outcome {
    /// Returns the cause that left the function unread.
    ///
    /// # Returns
    ///
    /// The cause, or `None` when it was read.
    pub(super) fn cause(self) -> Option<Cause> {
        match self {
            Outcome::Read => None,
            Outcome::PastCap(n) => Some(Cause::PastFirst(n)),
            Outcome::PastTotal(most) => Some(Cause::PastTotal {
                instructions: most.instructions,
                blocks: most.blocks,
            }),
            Outcome::NotDecompiled => Some(Cause::NotDecompiled),
            Outcome::TooLarge => Some(TOO_LARGE),
        }
    }
}

/// The functions that may call a callee, read from the cross-references
/// alone ([`xref_callers`]).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub(super) struct XrefCallers {
    /// The calling functions' entries.
    pub(super) functions: BTreeSet<u64>,
    /// Each call or jump instruction with the entry of the function making
    /// it.
    pub(super) branches: BTreeMap<u64, u64>,
}

/// Returns the functions that may call a callee, read from the
/// cross-references alone.
///
/// They are those with a call or a jump to one of its
/// entries or slots, and those reading a slot as data (`mov rsi,
/// [VirtualProtect]` before `call rsi`). The thunks' own jumps are left out:
/// a thunk is a way to the callee, not a caller of it.
///
/// # Arguments
///
/// * `a` - The analysis.
/// * `reach` - What the callee is reached through.
///
/// # Returns
///
/// The calling functions and their call or jump instructions.
pub(super) fn xref_callers(a: &Analysis, reach: &Reach) -> XrefCallers {
    let mut callers: BTreeSet<u64> = BTreeSet::new();
    let mut branches: BTreeMap<u64, u64> = BTreeMap::new();
    for (target, slot) in reach
        .entries
        .iter()
        .map(|e| (*e, false))
        .chain(reach.slots.iter().map(|s| (*s, true)))
        .take_while(|_| !crate::cancel::Cancel::raised())
    {
        for s in a.xrefs_to(target) {
            let Some(from) = s.from_entry.filter(|f| !reach.is_thunk(a, *f)) else {
                continue;
            };
            match s.kind {
                RefKind::Call | RefKind::Jmp => {
                    branches.insert(s.va, from);
                    callers.insert(from);
                }
                RefKind::Data if slot => {
                    callers.insert(from);
                }
                RefKind::Data | RefKind::Index | RefKind::Table | RefKind::Ptr => {}
            }
        }
    }
    XrefCallers {
        functions: callers,
        branches,
    }
}

/// Finds every call site of a callee from the decompiled text of its
/// callers.
///
/// The candidates are the functions [`xref_callers`] lists, less those too
/// large to decompile ([`Size::too_large`]), up to the cap and to
/// [`GATHERED_TOTAL`], the lowest `rank` first and the lowest addresses
/// first within one. Each the answer did not read yet is decompiled, across
/// the cores, and its recorded calls ([`call_sites`]) that reach the callee
/// are the sites: a call through a register loaded from the slot is found
/// that way too. A call or jump the cross-references list in a caller too
/// large or not decompiled, or in a block the text cut, is kept without
/// arguments; one in a caller past the cap or the total is only counted.
/// The thunks' own jumps are not call sites.
///
/// # Arguments
///
/// * `p` - The loaded image.
/// * `a` - The analysis.
/// * `o` - User names.
/// * `reach` - What the callee is reached through.
/// * `cap` - Most callers decompiled; the rest are counted.
/// * `spent` - What this answer read before, this call's callers added;
///   `reach` is one of the callees it was made for ([`Spent::on`]).
/// * `rank` - A caller's place in the order the bounds are spent in.
pub(super) fn gather<'s, S: Send>(
    p: &Program,
    a: &Analysis,
    o: &Overlay,
    reach: &Reach,
    cap: usize,
    spent: &'s mut Spent<'_, S>,
    rank: impl Fn(u64) -> usize,
) -> Gathered<'s, S> {
    let XrefCallers {
        functions: callers,
        mut branches,
    } = xref_callers(a, reach);
    let mut callers: Vec<u64> = callers.into_iter().collect();
    callers.sort_by_key(|&c| rank(c));
    let Picked {
        read: read_list,
        left: mut outcomes,
        mut coverage,
    } = pick(a, &callers, cap, GATHERED_TOTAL, &mut spent.size, |c| {
        spent.sites.contains_key(&c)
    });
    let unread: Vec<u64> = read_list
        .iter()
        .copied()
        .filter(|c| !spent.sites.contains_key(c))
        .collect();
    let (wanted, keep) = (spent.wanted, spent.keep);
    let decompiled = crate::analysis::striped_with(
        &unread,
        DECOMPILE_PAR_MIN,
        || (),
        |(), &c| {
            let sites = call_sites(p, a, o, c, |t| wanted.iter().any(|r| r.reaches(t)))?;
            let kept = sites.into_iter().map(|s| Kept {
                at: s.at,
                target: s.target,
                site: keep(s),
            });
            Some(kept.collect::<Vec<_>>())
        },
    );
    spent.sites.extend(unread.into_iter().zip(decompiled));
    let mut found: Vec<Found<'s, S>> = Vec::new();
    let mut failed = 0usize;
    for &caller in &read_list {
        let Some(Some(sites)) = spent.sites.get(&caller) else {
            failed += 1;
            outcomes.insert(caller, Outcome::NotDecompiled);
            continue;
        };
        outcomes.insert(caller, Outcome::Read);
        for kept in sites.iter().filter(|s| reach.reaches(s.target)) {
            branches.remove(&kept.at);
            found.push(Found {
                caller,
                at: kept.at,
                site: Ok(&kept.site),
            });
        }
    }
    coverage.cut(Cause::NotDecompiled, failed);
    let (mut past_sites, mut in_unread, mut not_in_text) = (0usize, 0usize, 0usize);
    for (at, caller) in branches {
        let missing = match outcomes.get(&caller) {
            Some(Outcome::Read) => Missing::Cut,
            Some(Outcome::TooLarge) => Missing::TooLarge,
            Some(Outcome::NotDecompiled) => Missing::NotDecompiled,
            Some(Outcome::PastCap(_) | Outcome::PastTotal(_)) | None => {
                past_sites += 1;
                continue;
            }
        };
        match missing {
            Missing::TooLarge | Missing::NotDecompiled => in_unread += 1,
            Missing::Cut => not_in_text += 1,
        }
        found.push(Found {
            caller,
            at,
            site: Err(missing),
        });
    }
    found.sort_by_key(|f| (f.at, f.caller));
    found.dedup_by_key(|f| (f.at, f.caller));
    let mut sites = Coverage::new(found.len().saturating_add(past_sites));
    sites.cut(
        Cause::InCallersNotRead,
        in_unread.saturating_add(past_sites),
    );
    sites.cut(Cause::NotInText, not_in_text);
    Gathered {
        found,
        callers: coverage,
        outcomes,
        sites,
    }
}

/// How a filter compares an argument.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Cmp {
    /// `aN=v`: equal to a number, containing a text, or unseen for `?`.
    Eq,
    /// `aN!=v`: anything `=` would not keep.
    Ne,
    /// `aN>v`: a constant above the number.
    Gt,
    /// `aN<v`: a constant below the number.
    Lt,
}

/// What a filter compares an argument with.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Want {
    /// A number, compared with a constant argument's value.
    Number(u64),
    /// `?`: a position the lifter recorded nothing for.
    Unseen,
    /// Text, a case-insensitive substring of the argument as written or of
    /// the string it points at.
    Text(String),
}

/// One `aN<op><value>` filter of a `calls` spec.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Predicate {
    /// The argument's position, zero-based (`a1` is 0).
    pos: usize,
    /// The comparison.
    cmp: Cmp,
    /// The value compared with.
    want: Want,
    /// The filter as written, for the header.
    shown: String,
}

impl Predicate {
    /// Reads one filter, `a3=0x40`, `a2!=?`, `a2>0x10000` or
    /// `a1=Software`.
    ///
    /// # Arguments
    ///
    /// * `token` - The filter as the spec carries it.
    ///
    /// # Returns
    ///
    /// The filter, or `None` when the token is not one (it is part of the
    /// callee's name).
    ///
    /// # Errors
    ///
    /// When it is one but its position is `a0` or `>`/`<` compares with
    /// something other than a number.
    fn parse(token: &str) -> Option<Result<Predicate, String>> {
        let rest = token.strip_prefix('a')?;
        let digits = rest.bytes().take_while(u8::is_ascii_digit).count();
        let (n, tail) = rest.split_at(digits);
        let (cmp, value) = [
            ("!=", Cmp::Ne),
            ("=", Cmp::Eq),
            (">", Cmp::Gt),
            ("<", Cmp::Lt),
        ]
        .into_iter()
        .find_map(|(op, cmp)| tail.strip_prefix(op).map(|v| (cmp, v)))?;
        let n: usize = n.parse().ok()?;
        let Some(pos) = n.checked_sub(1) else {
            return Some(Err(format!(
                "{token}: arguments count from one as the decompiler names them; a1 is the first"
            )));
        };
        let want = if value == "?" {
            Want::Unseen
        } else if let Some(v) = number(value) {
            Want::Number(v)
        } else {
            Want::Text(value.to_lowercase())
        };
        if matches!(cmp, Cmp::Gt | Cmp::Lt) && !matches!(want, Want::Number(_)) {
            return Some(Err(format!(
                "{token}: > and < compare with a number (0x-hex or decimal)"
            )));
        }
        Some(Ok(Predicate {
            pos,
            cmp,
            want,
            shown: token.to_owned(),
        }))
    }

    /// Tells whether a call's arguments pass the filter.
    ///
    /// # Arguments
    ///
    /// * `args` - The call's arguments by position.
    fn keeps(&self, args: &[CallArg]) -> bool {
        let arg = args.get(self.pos);
        let equal = || match &self.want {
            Want::Unseen => arg.is_none_or(|a| a.text == "?"),
            Want::Number(v) => arg.is_some_and(|a| a.value == Some(*v)),
            Want::Text(t) => arg.is_some_and(|a| {
                a.text.to_lowercase().contains(t)
                    || a.string
                        .as_ref()
                        .is_some_and(|s| s.to_lowercase().contains(t))
            }),
        };
        let value = arg.and_then(|a| a.value);
        match (self.cmp, &self.want) {
            (Cmp::Eq, _) => equal(),
            (Cmp::Ne, _) => !equal(),
            (Cmp::Gt, Want::Number(v)) => value.is_some_and(|x| x > *v),
            (Cmp::Lt, Want::Number(v)) => value.is_some_and(|x| x < *v),
            (Cmp::Gt | Cmp::Lt, Want::Unseen | Want::Text(_)) => false,
        }
    }
}

/// Reads a filter's number: `0x`-hex, decimal, or a negative decimal as
/// the word's two's complement.
///
/// # Arguments
///
/// * `s` - The text.
fn number(s: &str) -> Option<u64> {
    if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        return u64::from_str_radix(hex, 16).ok();
    }
    if let Some(neg) = s.strip_prefix('-') {
        return neg.parse::<u64>().ok().map(u64::wrapping_neg);
    }
    s.bytes()
        .all(|b| b.is_ascii_digit())
        .then(|| s.parse().ok())
        .flatten()
}

/// The declared parameter count of the import a call reaches, `this`
/// included, as the call passes them: what the decompiler reads for the
/// same call ([`prototype_at`]), so the row and the text agree.
///
/// # Arguments
///
/// * `p` - The loaded image.
/// * `a` - The analysis.
/// * `o` - The overlay, for a prototype stated at the import.
/// * `imports` - The import name tables ([`import_tables`]) and what the
///   project states, by slot, as this listing found it.
/// * `reached` - The thunk or slot the call reaches.
fn declared_params<'o>(
    p: &Program,
    a: &'o Analysis,
    o: &'o Overlay,
    (imports, memo): &(Arc<ImportNames>, ImportsStated<'o>),
    reached: u64,
) -> Option<usize> {
    let bitness = p.arch.bitness()?;
    let proto = prototype_at(p, a, o, imports, memo, bitness, reached)?;
    let params = if bitness == 32 {
        proto.stack_params()
    } else {
        proto.params
    };
    Some(usize::from(params) + usize::from(proto.this))
}

/// A call's arguments as a row lists them: padded with `?` to what the
/// import is declared to take, and with one `?` more where the text passes
/// fewer stack words than its callee reads.
///
/// # Arguments
///
/// * `site` - The recorded call.
/// * `declared` - The callee's declared parameter count, when known.
pub(super) fn listed_args(site: &CallSite, declared: Option<usize>) -> Vec<CallArg> {
    let mut args = site.args.clone();
    let want = declared.unwrap_or(args.len() + usize::from(site.short));
    while args.len() < want {
        args.push(CallArg {
            text: "?".to_owned(),
            value: None,
            string: None,
        });
    }
    args
}

/// Lists every call site of a function or an import with its arguments.
///
/// The spec is `<callee>[,aN<op><value>]...[,offset=<n>][,limit=<n>]`. The callee is a
/// function or an import by name or address; a call is counted whether it
/// is made directly, through a thunk, through the import slot, or through a
/// register loaded from the slot. Each row is a call as the pseudo-C makes
/// it, the arguments in the positions the callee reads them from: a
/// constant in hex, a string literal quoted, a global by name, any other
/// value as the expression the text writes, and `?` where the lifter saw
/// nothing (an import is padded to its declared parameters). Filters keep
/// the calls whose argument `aN` equals a number, contains a text (as
/// written or in the string it points at), is `?`, differs (`!=`), or is a
/// constant above or below a number (`>`, `<`). Rows are in address order,
/// [`CALLS_PAGE`] a page at most, `limit=` a smaller one; at most
/// [`CALLERS_MAX`] callers are decompiled, within [`GATHERED_TOTAL`].
///
/// # Arguments
///
/// * `p` - The loaded image.
/// * `a` - The analysis.
/// * `o` - User names.
/// * `spec` - The spec as the URI carries it.
///
/// # Returns
///
/// The header, then a row per call of the page.
///
/// # Errors
///
/// When the program does not decompile, the spec names no callee, a
/// filter, the offset or the limit does not read, or the callee is not an
/// entry.
pub fn calls_tsv(p: &Program, a: &Analysis, o: &Overlay, spec: &str) -> Result<String, String> {
    if let Some(why) = p.refuses(Feature::Decompile) {
        return Err(why);
    }
    let mut name_parts: Vec<&str> = Vec::new();
    let mut filters: Vec<Predicate> = Vec::new();
    let mut offset = 0usize;
    let mut limit: Option<usize> = None;
    for token in spec.split(',').map(str::trim) {
        if let Some(n) = token.strip_prefix("offset=") {
            offset = n
                .parse()
                .map_err(|_| format!("bad offset {n:?}: a row count"))?;
        } else if let Some(n) = token.strip_prefix("limit=") {
            limit = Some(crate::table::row_limit(n)?);
        } else if let Some(filter) = Predicate::parse(token) {
            filters.push(filter?);
        } else {
            name_parts.push(token);
        }
    }
    let name = name_parts.join(",");
    if name.is_empty() {
        return Err(
            "calls needs a function or an import: borer://calls/<name>[,aN=<value>]...".to_owned(),
        );
    }
    let va = crate::analysis::resolve_suggesting(p, a, o, &name)?;
    let reach = reach_of(p, a, o, va)?;
    let mut spent = reach.alone();
    let gathered = gather(p, a, o, &reach, CALLERS_MAX, &mut spent, |_| 0);
    let imports = (import_tables(p, a), ImportsStated::default());
    let named = reach.import.is_some();
    let declared = |s: &CallSite| named.then(|| declared_params(p, a, o, &imports, s.target))?;
    let rows: Vec<(&Found<'_, CallSite>, Vec<CallArg>)> = gathered
        .found
        .iter()
        .map(|f| {
            let args = |s| listed_args(s, declared(s));
            (f, f.site.map_or_else(|_| Vec::new(), args))
        })
        .filter(|(f, args)| {
            filters.is_empty() || (f.site.is_ok() && filters.iter().all(|w| w.keeps(args)))
        })
        .collect();
    let functions: BTreeSet<u64> = gathered.found.iter().map(|f| f.caller).collect();
    let via: Vec<String> = reach
        .slots
        .iter()
        .map(|s| format!("slot {s:#x}"))
        .chain(
            reach
                .entries
                .iter()
                .filter(|e| **e != va)
                .map(|e| format!("thunk {e:#x}")),
        )
        .collect();
    let mut out = format!(
        "# calls to {}{}: {} site{} in {} function{}\n",
        reach.name,
        if via.is_empty() {
            String::new()
        } else {
            format!(" ({})", via.join(", "))
        },
        gathered.found.len(),
        plural(gathered.found.len()),
        functions.len(),
        plural(functions.len())
    );
    let callers = &gathered.callers;
    if let Some(note) = callers.note() {
        let order = callers.capped().then_some(", the lowest addresses first");
        let _ = writeln!(out, "# {note}{}", order.unwrap_or_default());
    }
    if !filters.is_empty() {
        let shown: Vec<&str> = filters.iter().map(|w| w.shown.as_str()).collect();
        let _ = writeln!(
            out,
            "# where {}: {} site{}",
            shown.join(", "),
            rows.len(),
            plural(rows.len())
        );
    }
    let total = rows.len();
    let start = offset.min(total);
    let size = limit.map_or(CALLS_PAGE, |n| n.min(CALLS_PAGE));
    let page = &rows[start..total.min(start.saturating_add(size))];
    let _ = writeln!(out, "# {} from {offset}", showing(page.len(), total));
    if page.is_empty() {
        return Ok(out);
    }
    out.push_str("# site          caller                        call\n");
    for (f, args) in page {
        let caller = short_name(a, o, f.caller);
        let call = match f.site {
            Ok(site) => {
                let texts: Vec<&str> = args.iter().map(|a| a.text.as_str()).collect();
                format!(
                    "{}{}({})",
                    if site.tail { "return " } else { "" },
                    reach.name,
                    texts.join(", ")
                )
            }
            Err(missing) => format!("(not in the decompiled text: {missing})"),
        };
        let _ = writeln!(out, "{:<#15x} {caller:<29} {call}", f.at);
    }
    let next = start + page.len();
    if next < total {
        let mut again: Vec<String> = vec![name];
        again.extend(filters.iter().map(|w| w.shown.clone()));
        again.push(format!("offset={next}"));
        again.extend(limit.map(|n| format!("limit={n}")));
        let _ = writeln!(
            out,
            "# {} more; borer://calls/{} for the next page",
            total - next,
            again.join(",")
        );
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::{BUDGET_BLOCKS, CALLER_INSTRUCTIONS_MAX, CALLERS_MAX, GATHERED_TOTAL};

    /// The catalog's description of `borer://calls` states the bounds the
    /// read uses.
    ///
    /// # Panics
    ///
    /// When a bound is missing from the description.
    #[test]
    fn the_catalog_states_the_calls_bounds() {
        assert!(crate::answer::catalog::states_bounds(
            "borer://calls/{callee}",
            &[
                (",", CALLERS_MAX, "callers decompiled at most"),
                (
                    "would hold over",
                    GATHERED_TOTAL.instructions,
                    "instructions"
                ),
                ("or", GATHERED_TOTAL.blocks, "blocks together"),
                ("none over", CALLER_INSTRUCTIONS_MAX, "instructions"),
                ("or", BUDGET_BLOCKS, "blocks)"),
            ]
        ));
    }
}
