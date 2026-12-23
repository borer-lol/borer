//! Runtime imports: the APIs and DLLs a program resolves by name at run
//! time, read from what its resolver callers pass.

use super::calls::TOO_LARGE;
use super::coverage::{Caller, Cause, Coverage, Name};
use super::iocs::unescaped;
use super::*;
use crate::analysis::decompile::{CallArg, CallSite};

/// What a resolver looks up by the name it is passed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Looks {
    /// An exported function, by name or by an ordinal taken where it says.
    Function(Ordinal),
    /// A library, by its file name.
    Library,
}

/// Where a function lookup takes an export's ordinal instead of its name.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Ordinal {
    /// In the name argument, as a value below `0x10000`
    /// (`GetProcAddress`).
    InName,
    /// In the argument at this position, the first `0`, when the name is
    /// null (`LdrGetProcedureAddress`).
    At(usize),
}

/// How a resolver's name argument encodes its text.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Spelling {
    /// One byte a character, zero-terminated.
    Ansi,
    /// UTF-16, zero-terminated.
    Wide,
    /// An `ANSI_STRING`: a byte length, then a pointer-aligned pointer to
    /// one byte a character.
    AnsiString,
    /// A `UNICODE_STRING`: a byte length, then a pointer-aligned pointer to
    /// UTF-16.
    UnicodeString,
}

/// A resolver API and the argument it takes the name in.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Resolver {
    /// The bare API name.
    api: &'static str,
    /// What it looks up.
    looks: Looks,
    /// The name argument's position, the first `0`.
    name_at: usize,
    /// How the name is encoded.
    spelling: Spelling,
}

/// The resolver APIs whose name argument names a runtime import or DLL.
const RESOLVERS: [Resolver; 8] = [
    Resolver {
        api: "GetProcAddress",
        looks: Looks::Function(Ordinal::InName),
        name_at: 1,
        spelling: Spelling::Ansi,
    },
    Resolver {
        api: "LdrGetProcedureAddress",
        looks: Looks::Function(Ordinal::At(2)),
        name_at: 1,
        spelling: Spelling::AnsiString,
    },
    Resolver {
        api: "LoadLibraryA",
        looks: Looks::Library,
        name_at: 0,
        spelling: Spelling::Ansi,
    },
    Resolver {
        api: "LoadLibraryW",
        looks: Looks::Library,
        name_at: 0,
        spelling: Spelling::Wide,
    },
    Resolver {
        api: "LoadLibraryExA",
        looks: Looks::Library,
        name_at: 0,
        spelling: Spelling::Ansi,
    },
    Resolver {
        api: "LoadLibraryExW",
        looks: Looks::Library,
        name_at: 0,
        spelling: Spelling::Wide,
    },
    Resolver {
        api: "GetModuleHandleA",
        looks: Looks::Library,
        name_at: 0,
        spelling: Spelling::Ansi,
    },
    Resolver {
        api: "LdrLoadDll",
        looks: Looks::Library,
        name_at: 2,
        spelling: Spelling::UnicodeString,
    },
];

/// What one resolver call passes as the name.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Passed {
    /// A name of the kind the resolver looks up.
    Named(String),
    /// An export's ordinal.
    Ordinal,
    /// Nothing the reader spells: computed, hashed or decrypted.
    Unread,
}

/// Fewest resolver callers worth decompiling across the cores.
const RESOLVER_PAR_MIN: usize = 8;

/// Most callers one read takes ([`within_bounds`]), the lowest addresses
/// first; the rest are counted, so thousands of callers cannot hold the
/// triage that reads them.
const RESOLVER_CALLERS_MAX: usize = 256;

/// Most instructions the read resolver callers hold together, the lowest
/// addresses first; the callers past it are counted, so many mid-sized
/// callers cannot hold the triage either.
const RESOLVER_INSTRUCTIONS_TOTAL: usize = 262_144;

/// Most basic blocks the read resolver callers hold together.
///
/// Bounded apart from their instructions, since a branchy caller costs far
/// more: 32 callers at
/// [`BUDGET_BLOCKS`](crate::analysis::decompile::export::BUDGET_BLOCKS).
/// shell32's 130 resolver callers hold 37,903 blocks, so the bound has
/// over three times that in hand.
const RESOLVER_BLOCKS_TOTAL: usize = 32 * crate::analysis::decompile::export::BUDGET_BLOCKS;

/// Most runtime imports listed in one read.
pub(super) const DYNIMPORTS_MAX: usize = 400;

/// Most distinct names one read of the resolver callers keeps, functions
/// and libraries together; the names passed past it are counted.
const NAMES_MAX: usize = 4 * DYNIMPORTS_MAX;

/// Recovers the APIs and DLLs a program resolves at runtime.
///
/// A program that calls `GetProcAddress(h, "WriteProcessMemory")` imports
/// that function without it appearing in the import table, which is how
/// malware keeps its real capability off the list a quick look reads. The
/// callers of the resolver APIs are decompiled and the string each passes is
/// collected, so the hidden imports are named. Only the functions that call
/// a resolver are decompiled, across the cores, within the bounds
/// [`calls::Size::too_large`], [`RESOLVER_CALLERS_MAX`],
/// [`RESOLVER_INSTRUCTIONS_TOTAL`] and [`RESOLVER_BLOCKS_TOTAL`], so this
/// stays cheap; the first line counts the callers each bound left unread.
///
/// # Arguments
///
/// * `p` - The loaded image.
/// * `a` - The analysis: symbols and cross-references.
/// * `o` - User names.
///
/// # Returns
///
/// The DLLs loaded and the functions resolved, as text.
pub fn dynamic_imports_tsv(p: &Program, a: &Analysis, o: &Overlay) -> String {
    let found = resolved(p, a, o);
    let mut out = format!("# {}\n", found.summary().headline);
    if !found.passes.dlls.is_empty() {
        out.push_str("# loaded libraries:\n");
        for d in found.passes.dlls.iter().take(DYNIMPORTS_MAX) {
            let _ = writeln!(out, "  {d}");
        }
        elided_line(
            &mut out,
            found.passes.dlls.len(),
            DYNIMPORTS_MAX,
            " libraries",
        );
    }
    if !found.passes.apis.is_empty() {
        out.push_str("# resolved functions:\n");
        for f in found.passes.apis.iter().take(DYNIMPORTS_MAX) {
            let _ = writeln!(out, "  {f}");
        }
        elided_line(
            &mut out,
            found.passes.apis.len(),
            DYNIMPORTS_MAX,
            " functions",
        );
    }
    out
}

/// Returns the first line [`dynamic_imports_tsv`] answers, as a value.
///
/// # Arguments
///
/// * `p` - The loaded image.
/// * `a` - The analysis: symbols and cross-references.
/// * `o` - User names.
///
/// # Returns
///
/// The counts; `count` is the functions resolved, `at` the resolver
/// callers.
pub fn dynamic_imports_summary(p: &Program, a: &Analysis, o: &Overlay) -> Summary {
    resolved(p, a, o).summary()
}

/// What the resolvers of one kind at a call's slot read from it.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
struct Reading {
    /// The names they read.
    names: Vec<String>,
    /// One read an ordinal.
    ordinal: bool,
}

impl Reading {
    /// Tells whether a resolver of the kind read a name or an ordinal.
    fn spelled(&self) -> bool {
        self.ordinal || !self.names.is_empty()
    }
}

/// What the read resolver calls pass, as the read keeps it.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
struct Passes {
    /// Functions resolved by name.
    apis: BTreeSet<String>,
    /// Libraries loaded by name.
    dlls: BTreeSet<String>,
    /// The function lookups made.
    lookups: usize,
    /// Of those, the ones passing a name the reader cannot spell ([`passed`]).
    unread_lookups: usize,
    /// Calls at a slot a library load shares with a function lookup that pass
    /// a name the reader cannot spell.
    unread_shared: usize,
    /// How many distinct names were passed, and how many of them
    /// [`NAMES_MAX`] left.
    names: Coverage<Name>,
}

/// What the read resolver calls pass, tallied while they are read: the
/// names past [`NAMES_MAX`] are held only to count each once.
#[derive(Debug, Default)]
struct Tally {
    /// Functions resolved by name, the first [`NAMES_MAX`] names kept.
    apis: BTreeSet<String>,
    /// Libraries loaded by name, the first [`NAMES_MAX`] names kept.
    dlls: BTreeSet<String>,
    /// The function lookups made.
    lookups: usize,
    /// Of those, the ones passing a name the reader cannot spell.
    unread_lookups: usize,
    /// Calls at a slot a library load shares with a function lookup that
    /// pass no name the reader spells.
    unread_shared: usize,
    /// Functions passed past [`NAMES_MAX`], not kept.
    apis_dropped: BTreeSet<String>,
    /// Libraries passed past [`NAMES_MAX`], not kept.
    dlls_dropped: BTreeSet<String>,
}

impl Tally {
    /// Adds what one call passes, read under each resolver at its slot.
    ///
    /// Two import descriptors sharing a table name one slot for several
    /// resolvers, so the call is read as each. A library resolver that read
    /// a name makes it a load. Else it is a function lookup when a lookup
    /// resolver among them read a name, or when no library resolver is
    /// there, and an unread one when it read neither a name nor an ordinal.
    /// A call at a slot shared with a library load that reads no name is
    /// counted apart, since it may be a load: its arguments may read as an
    /// ordinal lookup's, as `LoadLibraryExW(name, NULL, flags)` does as
    /// `LdrGetProcedureAddress`'s.
    ///
    /// # Arguments
    ///
    /// * `p` - The loaded image, read where a name is an address.
    /// * `resolvers` - The resolvers at the call's slot.
    /// * `args` - The call's arguments by position.
    fn add(&mut self, p: &Program, resolvers: &[&Resolver], args: &[CallArg]) {
        let (mut functions, mut libraries): (Option<Reading>, Option<Reading>) = (None, None);
        for r in resolvers {
            let side = match r.looks {
                Looks::Function(_) => &mut functions,
                Looks::Library => &mut libraries,
            }
            .get_or_insert_default();
            match passed(p, r, args) {
                Passed::Named(name) => side.names.push(name),
                Passed::Ordinal => side.ordinal = true,
                Passed::Unread => {}
            }
        }
        let loads = libraries.as_ref().is_some_and(|l| !l.names.is_empty());
        let Some(functions) = functions.filter(|_| !loads) else {
            for name in libraries.into_iter().flat_map(|l| l.names) {
                self.keep_library(name);
            }
            return;
        };
        if libraries.is_some() && functions.names.is_empty() {
            self.unread_shared += 1;
            return;
        }
        self.lookups += 1;
        self.unread_lookups += usize::from(!functions.spelled());
        for name in functions.names {
            self.keep_function(name);
        }
    }

    /// Keeps one function name passed ([`keep`]).
    ///
    /// # Arguments
    ///
    /// * `name` - The function's name.
    fn keep_function(&mut self, name: String) {
        let full = self.full();
        keep(name, full, &mut self.apis, &mut self.apis_dropped);
    }

    /// Keeps one library name passed ([`keep`]).
    ///
    /// # Arguments
    ///
    /// * `name` - The library's name.
    fn keep_library(&mut self, name: String) {
        let full = self.full();
        keep(name, full, &mut self.dlls, &mut self.dlls_dropped);
    }

    /// Tells whether [`NAMES_MAX`] names are kept, functions and libraries
    /// together.
    fn full(&self) -> bool {
        self.apis.len() + self.dlls.len() >= NAMES_MAX
    }

    /// Returns what the read keeps: the names kept, and the count of every
    /// distinct name passed and of those [`NAMES_MAX`] left.
    fn finish(self) -> Passes {
        let dropped = self.apis_dropped.len() + self.dlls_dropped.len();
        let mut names = Coverage::new(self.apis.len() + self.dlls.len() + dropped);
        names.cut(Cause::PastFirst(NAMES_MAX), dropped);
        Passes {
            apis: self.apis,
            dlls: self.dlls,
            lookups: self.lookups,
            unread_lookups: self.unread_lookups,
            unread_shared: self.unread_shared,
            names,
        }
    }
}

/// Keeps one name passed, unless it is new and the names kept are full,
/// when it is counted.
///
/// # Arguments
///
/// * `name` - The name.
/// * `full` - Whether [`NAMES_MAX`] names are kept.
/// * `kept` - The names of its kind kept.
/// * `dropped` - The names of its kind counted, not kept.
fn keep(name: String, full: bool, kept: &mut BTreeSet<String>, dropped: &mut BTreeSet<String>) {
    if full && !kept.contains(&name) {
        dropped.insert(name);
    } else {
        kept.insert(name);
    }
}

/// What the resolver callers of a program pass by name.
pub(super) struct Resolved {
    /// What the read calls pass.
    passes: Passes,
    /// Entries of the functions calling a resolver, ascending.
    callers: Vec<u64>,
    /// How many of them were read, and what each bound left.
    coverage: Coverage<Caller>,
    /// The function lookup APIs the program imports, in [`RESOLVERS`]
    /// order.
    lookup_apis: Vec<&'static str>,
}

impl Resolved {
    /// Returns the counts line [`dynamic_imports_tsv`] starts with, which
    /// says how many callers went unread when a bound left any.
    fn summary(&self) -> Summary {
        let total = self.callers.len();
        let mut headline = format!(
            "{} function{} resolved at runtime, {} librar{} loaded, from {total} caller{}",
            self.passes.apis.len(),
            plural(self.passes.apis.len()),
            self.passes.dlls.len(),
            if self.passes.dlls.len() == 1 {
                "y"
            } else {
                "ies"
            },
            plural(total)
        );
        for note in [self.coverage.note(), self.passes.names.note()]
            .into_iter()
            .flatten()
        {
            let _ = write!(headline, "; {note}");
        }
        Summary::new(
            headline,
            self.passes.apis.len(),
            self.callers.iter().copied(),
        )
    }

    /// Returns the triage's blind spots of the runtime imports: the function
    /// lookups whose name the decompiler cannot read, the calls at a slot a
    /// load shares with a lookup that read no name (an ordinal there may be
    /// a load's flags), and the resolver callers left unread.
    ///
    /// # Returns
    ///
    /// The lines, none when every call and caller was read.
    pub(super) fn blind_spots(&self) -> Vec<String> {
        let mut spots = Vec::new();
        let (unread, total) = (self.passes.unread_lookups, self.passes.lookups);
        if unread > 0 {
            spots.push(format!(
                "{unread} of {total} function lookup{} ({}) {} a name the decompiler cannot read (computed, hashed or decrypted): the imports resolved there stay unseen",
                plural(total),
                self.lookup_apis.join(", "),
                passes(unread)
            ));
        }
        let shared = self.passes.unread_shared;
        if shared > 0 {
            spots.push(format!(
                "{shared} resolver call{} at a slot a library load shares with a lookup {} no name the decompiler reads, only a computed, hashed or decrypted one, or an ordinal a load's flags can mimic: what {} stays unseen",
                plural(shared),
                passes(shared),
                if shared == 1 { "it resolves" } else { "they resolve" }
            ));
        }
        if let Some(note) = self.coverage.note() {
            spots.push(format!(
                "resolvers: {note}, so the imports resolved in the callers not read stay unseen"
            ));
        }
        spots
    }
}

/// Returns `passes` or `pass`, agreeing with `count` calls.
///
/// # Arguments
///
/// * `count` - How many calls.
fn passes(count: usize) -> &'static str {
    if count == 1 { "passes" } else { "pass" }
}

/// Reads the names the callers of the resolver APIs pass
/// ([`dynamic_imports_tsv`]).
///
/// Each resolver slot is one entry however many import symbols name it,
/// and the callers are those of every such slot and of the thunks jumping
/// through it ([`xref_callers`]); a call is matched to its slot by one
/// lookup. Built once per set of names and kept in the memo, since the
/// triage reads it twice (its count and its blind spots). A raised cancel
/// flag reads no further symbol, caller or call. The callers within the
/// bounds are read ([`within_bounds`]) and the rest counted. Each is read once from
/// its structured decompile ([`crate::analysis::decompile::call_sites`]), with no layout or polish, and
/// every call reaching a resolver gives the name it passes
/// ([`passed`]).
///
/// # Arguments
///
/// * `p` - The loaded image.
/// * `a` - The analysis: symbols and cross-references.
/// * `o` - User names.
///
/// # Returns
///
/// The shared read: names passed, callers, and what each bound left unread.
pub(super) fn resolved(p: &Program, a: &Analysis, o: &Overlay) -> Arc<Resolved> {
    a.derived
        .get_or_build_named("dynamic_imports", o.fingerprint(), (), || resolve(p, a, o))
}

/// Builds what [`resolved`] keeps.
///
/// # Arguments
///
/// * `p` - The loaded image.
/// * `a` - The analysis: symbols and cross-references.
/// * `o` - User names.
///
/// # Returns
///
/// The read; with no resolver imported, or a cancel raised first, one with
/// no caller.
fn resolve(p: &Program, a: &Analysis, o: &Overlay) -> Resolved {
    let slots = resolver_slots(p);
    let reach = calls::Reach::imports(p, a, slots.keys().copied(), "resolvers".to_owned());
    let callers: Vec<u64> = xref_callers(a, &reach).functions.into_iter().collect();
    let (chosen, mut coverage) = within_bounds(a, &callers);
    let sites = crate::analysis::striped_with(
        &chosen,
        RESOLVER_PAR_MIN,
        || (),
        |(), &entry| resolver_calls(p, a, o, entry, &reach),
    );
    coverage.cut(
        Cause::NotDecompiled,
        sites.iter().filter(|s| s.is_none()).count(),
    );
    let mut tally = Tally::default();
    for site in sites
        .iter()
        .flatten()
        .flatten()
        .take_while(|_| !crate::cancel::Cancel::raised())
    {
        if let Some(resolvers) = reach
            .slot_of(a, site.target)
            .and_then(|slot| slots.get(&slot))
        {
            tally.add(p, resolvers, &site.args);
        }
    }
    Resolved {
        passes: tally.finish(),
        coverage,
        callers,
        lookup_apis: RESOLVERS
            .iter()
            .filter(|r| match r.looks {
                Looks::Function(_) => slots.values().flatten().any(|s| s.api == r.api),
                Looks::Library => false,
            })
            .map(|r| r.api)
            .collect(),
    }
}

/// Returns the resolvers each import slot holds, each once however many
/// import symbols name it there.
///
/// # Arguments
///
/// * `p` - The loaded image, for its import symbols.
///
/// # Returns
///
/// Each slot's resolvers in symbol order; with a cancel raised, the slots
/// read before it.
fn resolver_slots(p: &Program) -> BTreeMap<u64, Vec<&'static Resolver>> {
    let mut slots: BTreeMap<u64, Vec<&'static Resolver>> = BTreeMap::new();
    for s in p
        .symbols
        .iter()
        .filter(|s| s.kind == SymbolKind::Import && s.addr != 0)
        .take_while(|_| !crate::cancel::Cancel::raised())
    {
        let bare = bare_name(&s.name);
        if let Some(resolver) = RESOLVERS.iter().find(|r| r.api == bare) {
            let at = slots.entry(s.addr).or_default();
            if !at.contains(&resolver) {
                at.push(resolver);
            }
        }
    }
    slots
}

/// Returns the calls one resolver caller makes to a resolver, read from its
/// structured decompile ([`crate::analysis::decompile::call_sites`]).
///
/// # Arguments
///
/// * `p` - The loaded image.
/// * `a` - The analysis.
/// * `o` - User names.
/// * `entry` - The caller's entry.
/// * `reach` - The resolver slots and the thunks jumping through them.
///
/// # Returns
///
/// The calls, or `None` when the function does not decompile or the cancel
/// flag was raised before or while it did, so the caller counts as unread.
fn resolver_calls(
    p: &Program,
    a: &Analysis,
    o: &Overlay,
    entry: u64,
    reach: &calls::Reach,
) -> Option<Vec<CallSite>> {
    let raised = crate::cancel::Cancel::raised;
    let sites = (!raised())
        .then(|| crate::analysis::decompile::call_sites(p, a, o, entry, |t| reach.reaches(t)))
        .flatten();
    sites.filter(|_| !raised())
}

/// Picks the callers of a resolver or an input API to read, in address
/// order.
///
/// None is too large on its own ([`calls::Size::too_large`]), at most
/// [`RESOLVER_CALLERS_MAX`] are read, and together they hold no more than
/// [`RESOLVER_INSTRUCTIONS_TOTAL`] instructions and
/// [`RESOLVER_BLOCKS_TOTAL`] blocks.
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
    let mut read = Vec::new();
    let (mut large, mut past_count, mut past_total) = (0, 0, 0);
    let mut spent = Size::default();
    for &caller in callers {
        let size = Size::of(a, caller);
        let after = spent.plus(size);
        if size.too_large() {
            large += 1;
        } else if read.len() == RESOLVER_CALLERS_MAX {
            past_count += 1;
        } else if after.instructions > RESOLVER_INSTRUCTIONS_TOTAL
            || after.blocks > RESOLVER_BLOCKS_TOTAL
        {
            past_total += 1;
        } else {
            spent = after;
            read.push(caller);
        }
    }
    let mut coverage = Coverage::new(callers.len());
    coverage.cut(TOO_LARGE, large);
    coverage.cut(Cause::PastFirst(RESOLVER_CALLERS_MAX), past_count);
    coverage.cut(
        Cause::PastTotal {
            instructions: RESOLVER_INSTRUCTIONS_TOTAL,
            blocks: RESOLVER_BLOCKS_TOTAL,
        },
        past_total,
    );
    (read, coverage)
}

/// Longest name a resolver is read to pass, in characters.
const NAME_MAX: usize = 256;

/// Reads the name a resolver is passed at `va`, in its spelling.
///
/// Every character is [`printable`](crate::strings::printable), and the
/// name fits [`NAME_MAX`] characters: a zero-terminated one ends with a
/// zero unit within them, so
/// bytes with no terminator in reach, as an encrypted name gives, read as
/// no name; a counted one (`ANSI_STRING`, `UNICODE_STRING`) is read from
/// its buffer for its stated length.
///
/// # Arguments
///
/// * `p` - The loaded image.
/// * `va` - Where the name, or the counted string, starts.
/// * `spelling` - How the resolver encodes it.
///
/// # Returns
///
/// The name, or `None` when the bytes are not one.
fn spelled(p: &Program, va: u64, spelling: Spelling) -> Option<String> {
    let (unit, counted) = match spelling {
        Spelling::Ansi => (1, false),
        Spelling::Wide => (2, false),
        Spelling::AnsiString => (1, true),
        Spelling::UnicodeString => (2, true),
    };
    let raw = if counted {
        let len = match *p.read_va(va, 2)? {
            [lo, hi] => usize::from(u16::from_le_bytes([lo, hi])),
            _ => return None,
        };
        if len % unit != 0 || len > NAME_MAX * unit {
            return None;
        }
        let buffer = va.checked_add(crate::analysis::pointer_size(p))?;
        p.read_va(crate::analysis::read_word(p, buffer)?, len)?
    } else {
        p.read_va_upto(va, (NAME_MAX + 1) * unit)?
    };
    let mut name = String::new();
    for c in raw.chunks_exact(unit) {
        let code = match *c {
            [b] => u16::from(b),
            [lo, hi] => u16::from_le_bytes([lo, hi]),
            _ => return None,
        };
        if code == 0 {
            return (!counted).then_some(name);
        }
        let b = u8::try_from(code)
            .ok()
            .filter(|b| crate::strings::printable(*b))?;
        name.push(char::from(b));
    }
    counted.then_some(name)
}

/// Reads the name one resolver call passes.
///
/// The name is the resolver's name argument: its string literal (none for
/// a counted string, whose literal is the structure's bytes), no name when
/// longer than [`NAME_MAX`] characters or holding, once its C escapes are
/// undone ([`unescaped`]), a byte that is not
/// [`printable`](crate::strings::printable) ASCII, so no name carries a
/// line break into an answer, else the
/// name at its constant value in the resolver's spelling ([`spelled`]: one
/// kept in a code section prints as its address, one the overlay names as
/// that name), kept when it reads as the kind of name the resolver looks up
/// ([`library_name`], [`function_name`]). Else a function lookup passes an
/// ordinal where it takes one ([`Ordinal`]): a name below `0x10000` that is
/// no address in the image, or a nonzero ordinal beside a null name.
///
/// msvcrt's `rename` calls `GetProcAddress(hModule, 0x10003ecc)` for
/// `"MoveFileA"`, and triage called all 19 of its lookups unreadable.
///
/// # Arguments
///
/// * `p` - The loaded image, read where the name is an address.
/// * `resolver` - The resolver called.
/// * `args` - The call's arguments by position.
///
/// # Returns
///
/// The name, an ordinal, or [`Passed::Unread`] when the argument is missing
/// or reads as neither.
fn passed(p: &Program, resolver: &Resolver, args: &[CallArg]) -> Passed {
    /// Values below this passed as a function's name are ordinals.
    const ORDINAL_END: u64 = 0x1_0000;
    let Some(arg) = args.get(resolver.name_at) else {
        return Passed::Unread;
    };
    let literal = match resolver.spelling {
        Spelling::Ansi | Spelling::Wide => arg.string.clone(),
        Spelling::AnsiString | Spelling::UnicodeString => None,
    };
    let text = match literal {
        Some(name) => {
            let printable = unescaped(&name).bytes().all(crate::strings::printable);
            (name.chars().count() <= NAME_MAX && printable).then_some(name)
        }
        None => arg.value.and_then(|va| spelled(p, va, resolver.spelling)),
    };
    let kept = |name: &str| match resolver.looks {
        Looks::Function(_) => function_name(name),
        Looks::Library => library_name(name),
    };
    let ordinal = match resolver.looks {
        Looks::Function(Ordinal::InName) => arg
            .value
            .is_some_and(|v| v != 0 && v < ORDINAL_END && p.section_at(v).is_none()),
        Looks::Function(Ordinal::At(at)) => {
            arg.value == Some(0) && args.get(at).and_then(|o| o.value).is_some_and(|v| v != 0)
        }
        Looks::Library => false,
    };
    match text {
        Some(name) if kept(&name) => Passed::Named(name),
        Some(_) | None if ordinal => Passed::Ordinal,
        Some(_) | None => Passed::Unread,
    }
}
/// Whether a string looks like a library name, not a stray literal.
///
/// # Arguments
///
/// * `name` - The quoted argument.
fn library_name(name: &str) -> bool {
    name.to_lowercase().ends_with(".dll")
        || (name.len() >= 3
            && name
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '-'))
}

/// Whether a string looks like an exported function's name, not the bytes
/// of a structure the decompiler printed as a literal.
///
/// `LdrGetProcedureAddress` takes the name as an `ANSI_STRING`, whose
/// first four bytes are two lengths: `0x25, 0x26` printed as `L"%&"` and
/// was listed as a function resolved at run time. An export name is an
/// identifier, a C++ decorated one included (`?`, `@`, `$`).
///
/// # Arguments
///
/// * `name` - The literal's text.
fn function_name(name: &str) -> bool {
    name.starts_with(|c: char| c.is_ascii_alphabetic() || matches!(c, '_' | '?' | '@'))
        && name
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '?' | '@' | '$' | '.'))
}

#[cfg(test)]
mod tests {
    use super::calls::Reach;
    use super::{
        Cause, Coverage, NAMES_MAX, Passed, Passes, RESOLVERS, Resolved, Resolver, Tally, passed,
        resolver_calls, resolver_slots,
    };
    use crate::analysis::decompile::CallArg;
    use crate::analysis::{Analysis, Overlay};
    use crate::cancel::Cancel;
    use crate::program::{Program, Symbol, SymbolKind};

    /// Returns a call's arguments, each a constant or the literal it points
    /// at.
    ///
    /// # Arguments
    ///
    /// * `given` - Each argument's value and literal, the first one `a1`.
    fn args(given: &[(Option<u64>, Option<&str>)]) -> Vec<CallArg> {
        given
            .iter()
            .map(|(value, string)| CallArg {
                text: String::new(),
                value: *value,
                string: string.map(str::to_owned),
            })
            .collect()
    }

    /// Reads what a call to the resolver named `api` passes.
    ///
    /// # Arguments
    ///
    /// * `p` - The image the names are read from.
    /// * `api` - The resolver's bare name, one of [`RESOLVERS`].
    /// * `given` - The call's arguments ([`args`]).
    fn read(p: &Program, api: &str, given: &[(Option<u64>, Option<&str>)]) -> Option<Passed> {
        let resolver = RESOLVERS.iter().find(|r| r.api == api)?;
        Some(passed(p, resolver, &args(given)))
    }

    /// A structure the decompiler printed as a wide literal is not taken
    /// for the name of a function resolved at run time, and a decorated
    /// name is.
    ///
    /// # Panics
    ///
    /// When the structure's bytes are listed, or the name is not.
    #[test]
    fn a_structure_printed_as_a_literal_names_no_function() {
        let p = Program::raw_x64(&[0xc3]);
        assert_eq!(
            read(
                &p,
                "LdrGetProcedureAddress",
                &[(None, None), (Some(0x1_7000), Some("%&")), (Some(0), None)]
            ),
            Some(Passed::Unread)
        );
        assert_eq!(
            read(
                &p,
                "GetProcAddress",
                &[(None, None), (Some(0x1_7000), Some("?Run@@YAXXZ"))]
            ),
            Some(Passed::Named("?Run@@YAXXZ".to_owned()))
        );
    }

    /// Only a function lookup passing a value from 1 to `0xffff` as its
    /// name, or a nonzero ordinal beside a null name where it takes one,
    /// passes an ordinal.
    ///
    /// A library load passing one, a lookup passing zero (the flags
    /// `LoadLibraryExA` takes second, at a shared slot), or a null name
    /// beside a zero ordinal passes nothing it reads.
    ///
    /// # Panics
    ///
    /// When any is read otherwise.
    #[test]
    fn a_small_value_is_an_ordinal_only_to_a_function_lookup() {
        let p = Program::raw_x64(&[0xc3]);
        let small = [(Some(0x12), None), (Some(0x12), None)];
        assert_eq!(read(&p, "GetProcAddress", &small), Some(Passed::Ordinal));
        assert_eq!(read(&p, "LoadLibraryA", &small), Some(Passed::Unread));
        let zero = [(Some(0x12), None), (Some(0), None)];
        assert_eq!(read(&p, "GetProcAddress", &zero), Some(Passed::Unread));
        let null = |ordinal: u64| [(Some(0x12), None), (Some(0), None), (Some(ordinal), None)];
        assert_eq!(
            read(&p, "LdrGetProcedureAddress", &null(5)),
            Some(Passed::Ordinal)
        );
        assert_eq!(
            read(&p, "LdrGetProcedureAddress", &null(0)),
            Some(Passed::Unread)
        );
    }

    /// Past [`NAMES_MAX`] distinct names a new one is counted, not kept,
    /// and a name already kept is still taken; each name counts once.
    ///
    /// # Panics
    ///
    /// When more are kept, or the count line differs.
    #[test]
    fn names_past_the_bound_are_counted() {
        let mut tally = Tally::default();
        for i in 0..NAMES_MAX {
            tally.keep_function(format!("F{i}"));
        }
        tally.keep_library("user32.dll".to_owned());
        tally.keep_library("user32.dll".to_owned());
        tally.keep_function("F0".to_owned());
        let passes = tally.finish();
        assert_eq!(passes.apis.len(), NAMES_MAX);
        assert!(passes.dlls.is_empty());
        assert_eq!(
            passes.names.note().as_deref(),
            Some("1600 of 1601 names read (1 name past the first 1600)")
        );
    }

    /// One call read under three library resolvers at one slot passes its
    /// name once.
    ///
    /// # Panics
    ///
    /// When the name counts more than once, or is not loaded.
    #[test]
    fn a_call_read_under_three_resolvers_counts_its_name_once() {
        let p = Program::raw_x64(&[0xc3]);
        let resolvers: Vec<&Resolver> = ["LoadLibraryA", "LoadLibraryExA", "GetModuleHandleA"]
            .iter()
            .filter_map(|api| RESOLVERS.iter().find(|r| r.api == *api))
            .collect();
        assert_eq!(resolvers.len(), 3);
        let mut tally = Tally::default();
        tally.add(
            &p,
            &resolvers,
            &args(&[(Some(0x1_7000), Some("user32.dll"))]),
        );
        let passes = tally.finish();
        assert_eq!(passes.dlls.len(), 1);
        assert_eq!(passes.names, Coverage::new(1));
    }

    /// Two import symbols naming one resolver at one slot hold it there
    /// once, so each call through the slot is read under it once.
    ///
    /// # Panics
    ///
    /// When the slot holds the resolver twice, or holds another.
    #[test]
    fn a_resolver_named_twice_at_a_slot_is_held_once() {
        let mut p = Program::raw_x64(&[0xc3]);
        p.symbols = [
            "KERNEL32.dll!GetProcAddress",
            "api-ms-win-core-libraryloader-l1-1-0.dll!GetProcAddress",
            "KERNEL32.dll!LoadLibraryA",
        ]
        .map(|name| Symbol {
            name: name.to_owned(),
            addr: 0x1020,
            kind: SymbolKind::Import,
        })
        .to_vec();
        let slots = resolver_slots(&p);
        let apis: Vec<&str> = slots
            .get(&0x1020)
            .map_or_default(|at| at.iter().map(|r| r.api).collect());
        assert_eq!(apis, ["GetProcAddress", "LoadLibraryA"]);
    }

    /// A name the decompiler spells as a literal longer than
    /// [`NAME_MAX`](super::NAME_MAX)
    /// characters is no name, as the same bytes read at its address are not.
    ///
    /// # Panics
    ///
    /// When the long literal is read as a name.
    #[test]
    fn a_literal_past_the_name_bound_is_no_name() {
        let p = Program::raw_x64(&[0xc3]);
        let long = "A".repeat(300);
        assert_eq!(
            read(
                &p,
                "GetProcAddress",
                &[(None, None), (Some(0x1_7000), Some(&long))]
            ),
            Some(Passed::Unread)
        );
    }

    /// Callers are read in address order until the next would carry the
    /// total past 262,144 instructions or 131,072 blocks, and the rest are
    /// counted under that cause.
    ///
    /// Nine callers of 30,000 instructions read eight, and 33 of 4,000
    /// blocks read 32.
    ///
    /// # Panics
    ///
    /// When a caller past either total is read, or one within it is not.
    #[test]
    fn callers_are_read_up_to_the_totals() {
        let block = crate::analysis::BasicBlock {
            start: 0,
            end: 0,
            term: crate::analysis::BlockTerm::Ret,
            successors: smallvec::SmallVec::new(),
        };
        let sized = |entry: u64, instructions: usize, blocks: usize| {
            let mut f = super::super::listing::tests::bare(entry, None);
            f.instr_count = instructions;
            f.blocks = vec![block.clone(); blocks];
            f
        };
        let past = "(1 caller past 262144 instructions or 131072 blocks in all)";
        let long: Vec<u64> = (0..9).map(|i| 0x1000 + i * 0x10).collect();
        let short: Vec<u64> = (0..33).map(|i| 0x2000 + i * 0x10).collect();
        let mut a = Analysis {
            functions: long
                .iter()
                .map(|&e| sized(e, 30_000, 1))
                .chain(short.iter().map(|&e| sized(e, 1, 4_000)))
                .collect(),
            ..Analysis::default()
        };
        a.index_functions();
        let (read, coverage) = super::within_bounds(&a, &long);
        assert_eq!(read, long[..8]);
        assert_eq!(coverage.note(), Some(format!("8 of 9 callers read {past}")));
        let (read, coverage) = super::within_bounds(&a, &short);
        assert_eq!(read, short[..32]);
        assert_eq!(
            coverage.note(),
            Some(format!("32 of 33 callers read {past}"))
        );
    }

    /// The catalog's description of `borer://dynimports` states the bounds
    /// the read uses.
    ///
    /// # Panics
    ///
    /// When a bound is missing from the description.
    #[test]
    fn the_catalog_states_the_resolver_bounds() {
        let bounds = [
            ("at most", super::RESOLVER_CALLERS_MAX, "calling functions"),
            (
                "none over",
                super::calls::CALLER_INSTRUCTIONS_MAX,
                "instructions",
            ),
            (
                "or",
                crate::analysis::decompile::export::BUDGET_BLOCKS,
                "blocks and",
            ),
            ("and", super::RESOLVER_INSTRUCTIONS_TOTAL, "instructions"),
            ("or", super::RESOLVER_BLOCKS_TOTAL, "blocks in all"),
            ("keeps the first", NAMES_MAX, "distinct names"),
            ("at most", super::DYNIMPORTS_MAX, "functions"),
            ("and", super::DYNIMPORTS_MAX, "libraries"),
        ];
        assert!(crate::answer::catalog::states_bounds(
            "borer://dynimports",
            &bounds
        ));
    }

    /// The catalog's description of `borer://checks` states the bounds the
    /// read of the input API callers shares with the resolver read.
    ///
    /// # Panics
    ///
    /// When a bound is missing from the description.
    #[test]
    fn the_catalog_states_the_input_reader_bounds() {
        let instructions = super::calls::CALLER_INSTRUCTIONS_MAX;
        let blocks = crate::analysis::decompile::export::BUDGET_BLOCKS;
        assert!(crate::answer::catalog::states_bounds(
            "borer://checks",
            &[
                ("at most", super::RESOLVER_CALLERS_MAX, "calling functions"),
                ("none over", instructions, "instructions"),
                ("or", blocks, "blocks and"),
                ("and", super::RESOLVER_INSTRUCTIONS_TOTAL, "instructions"),
                ("or", super::RESOLVER_BLOCKS_TOTAL, "blocks in all"),
            ]
        ));
    }

    /// A resolver caller whose decompile is cancelled gives no calls, so it
    /// counts as unread; read whole it gives its one call.
    ///
    /// # Panics
    ///
    /// When the cancelled read gives calls, or the whole one does not.
    #[test]
    fn a_cancelled_caller_gives_no_calls() {
        let mut code = vec![0u8; 0x28];
        code[..7].copy_from_slice(&[0xff, 0x15, 0x1a, 0x00, 0x00, 0x00, 0xc3]);
        let mut p = Program::raw_x64(&code);
        p.symbols = vec![Symbol {
            name: "KERNEL32.dll!GetProcAddress".to_owned(),
            addr: 0x1020,
            kind: SymbolKind::Import,
        }];
        let a = Analysis::compute(&p);
        let o = Overlay::default();
        let reach = Reach::imports(&p, &a, [0x1020], String::new());
        let cancel = Cancel::new();
        cancel.raise();
        assert_eq!(
            cancel.within(|| resolver_calls(&p, &a, &o, 0x1000, &reach)),
            None
        );
        let whole = resolver_calls(&p, &a, &o, 0x1000, &reach);
        assert_eq!(whole.map(|sites| sites.len()), Some(1));
    }

    /// Bytes a name is read from must end within 256 printable characters:
    /// a run past that, or one broken by a byte no name holds, is no name.
    ///
    /// # Panics
    ///
    /// When either run is read as a name, or a whole name is not.
    #[test]
    fn a_name_must_end_within_its_bound() {
        let mut code = vec![0xc3u8; 0x10];
        code.extend([0x4b, 0x7a, 0x91, 0x00]);
        code.extend([b'A'; 257]);
        code.push(0);
        code.extend(*b"MoveFileA\0");
        let p = Program::raw_x64(&code);
        let at = |off: u64| [(None, None), (Some(0x1000 + off), None)];
        assert_eq!(read(&p, "GetProcAddress", &at(0x10)), Some(Passed::Unread));
        assert_eq!(read(&p, "GetProcAddress", &at(0x14)), Some(Passed::Unread));
        assert_eq!(
            read(&p, "GetProcAddress", &at(0x116)),
            Some(Passed::Named("MoveFileA".to_owned()))
        );
    }

    /// A caller that did not decompile is counted under that cause in the
    /// headline and the blind spot alike, not as too large or past a cap.
    ///
    /// # Panics
    ///
    /// When either line names another cause.
    #[test]
    fn a_caller_not_decompiled_is_named_so() {
        let mut coverage = Coverage::new(2);
        coverage.cut(Cause::NotDecompiled, 1);
        let found = Resolved {
            passes: Passes::default(),
            callers: vec![0x1000, 0x2000],
            coverage,
            lookup_apis: Vec::new(),
        };
        assert_eq!(
            found.summary().headline,
            "0 functions resolved at runtime, 0 libraries loaded, from 2 callers; 1 of 2 callers read (1 caller not decompiled)"
        );
        assert_eq!(
            found.blind_spots(),
            [
                "resolvers: 1 of 2 callers read (1 caller not decompiled), so the imports resolved in the callers not read stay unseen"
            ]
        );
    }

    /// A name the text spells as the address of a string in a code section
    /// is read there, as the literal it is.
    ///
    /// # Panics
    ///
    /// When the name at the address is not listed.
    #[test]
    fn a_name_spelled_as_its_address_is_read() {
        let mut code = vec![0xc3u8; 0x20];
        code[0x10..0x1a].copy_from_slice(b"MoveFileA\0");
        let p = Program::raw_x64(&code);
        assert_eq!(
            read(&p, "GetProcAddress", &[(None, None), (Some(0x1010), None)]),
            Some(Passed::Named("MoveFileA".to_owned()))
        );
    }
}
