//! Protection signals: anti-analysis sites, license checks, dynamically
//! resolved imports and packer evidence.

use super::calls::TOO_LARGE;
use super::coverage::{Caller, Cause, Coverage, Name};
use super::*;
use crate::analysis::decompile::{CallArg, CallSite};

/// Most sites listed per anti-analysis technique.
pub(super) const ANTI_SITES_MAX: usize = 12;

/// The import names that signal an anti-analysis technique.
///
/// The ones [`CRT_IMPORTS`] names come with every C runtime as well, so
/// they are listed but never decide the verdict. `NtQueryInformationProcess`
/// is listed without a debug-port claim; the call's class is a separate tell.
pub(super) const ANTI_IMPORTS: [(&str, &str); 8] = [
    ("isdebuggerpresent", "IsDebuggerPresent"),
    ("checkremotedebugger", "CheckRemoteDebuggerPresent"),
    ("ntqueryinformationprocess", "NtQueryInformationProcess"),
    (
        "ntsetinformationthread",
        "NtSetInformationThread (hide from debugger)",
    ),
    ("outputdebugstring", "OutputDebugString (exception probe)"),
    (
        "queryperformancecounter",
        "QueryPerformanceCounter (timing)",
    ),
    ("gettickcount", "GetTickCount (timing)"),
    ("ntclose", "NtClose (invalid-handle probe)"),
];

/// Labels of [`ANTI_IMPORTS`] the C runtime imports by itself (its failure
/// and timing paths): an ordinary program carries them, so they tip no
/// verdict.
const CRT_IMPORTS: [&str; 5] = [
    "IsDebuggerPresent",
    "OutputDebugString (exception probe)",
    "QueryPerformanceCounter (timing)",
    "GetTickCount (timing)",
    "NtClose (invalid-handle probe)",
];

/// Labels of [`ANTI_IMPORTS`] that also read ordinary process information.
///
/// The import is listed. It does not decide the verdict unless a call asks
/// for the debug port.
const QUIET_IMPORTS: [&str; 1] = ["NtQueryInformationProcess"];

/// Reports the anti-debug and anti-VM techniques the binary carries.
///
/// The loud ones are imports (`IsDebuggerPresent`); the stealthy ones are
/// bare instructions a compiler never emits in ordinary code, so finding them
/// at all is the signal. `rdtsc` times a region to catch a single-stepping
/// debugger; `cpuid` and the descriptor-table reads (`sidt`, `sgdt`, `sldt`,
/// `str`) fingerprint a hypervisor; `in` reads a hypervisor backdoor port; an
/// inline `int3` or `icebp` traps a debugger; a read of the PEB
/// (`gs:[0x60]`, `fs:[0x30]`) reaches the `BeingDebugged` byte. A little
/// `cpuid` is ordinary feature detection; a pile of these together is a
/// program that does not want to be watched. A PEB read decides alone only
/// when the next read names `BeingDebugged` or `NtGlobalFlag`; a plain one,
/// such as a loader or heap walk, only counts toward the pile.
///
/// Two of these a compiler does emit, and they are not counted: an `int3`
/// after a call, a branch, a return or another `int3` (nops aside) is the
/// trap MSVC and clang put after a call that does not return, or padding;
/// and the imports of [`CRT_IMPORTS`] come with every C runtime, so they
/// are listed without tipping the verdict. `NtQueryInformationProcess` is
/// listed the same way until a call asks for the debug port. The verdict
/// counts techniques, not sites: msvcrt's `_inp` is three `in` instructions
/// because reading a port is its job, and three sites of one instruction
/// are one technique.
///
/// # Arguments
///
/// * `p` - The loaded image.
/// * `a` - The analysis: functions and their blocks.
/// * `o` - User names.
///
/// # Returns
///
/// The techniques present, each with where they are, the instruction ones
/// first.
pub fn anti_analysis_tsv(p: &Program, a: &Analysis, o: &Overlay) -> String {
    let sites = anti_sites(p, a);
    let mut out = String::new();
    for (tag, at) in sites.iter() {
        let mut groups: Vec<(Option<u64>, Vec<String>)> = Vec::new();
        for &site in at.iter().take(ANTI_SITES_MAX) {
            let home = a.function_at(site).map(|f| f.entry);
            match groups.last_mut() {
                Some((g, list)) if *g == home => list.push(format!("{site:#x}")),
                _ => groups.push((home, vec![format!("{site:#x}")])),
            }
        }
        let shown = at.len().min(ANTI_SITES_MAX);
        let more = if at.len() > shown {
            format!(" +{} more", at.len() - shown)
        } else {
            String::new()
        };
        let place: Vec<String> = groups
            .iter()
            .map(|(home, list)| {
                let name = home.map_or_else(|| "no function".to_owned(), |e| name_of(a, o, e));
                format!("{} (in {name})", list.join(", "))
            })
            .collect();
        let _ = writeln!(
            out,
            "{:<32} {:>4}  {}{more}",
            tag,
            at.len(),
            place.join(", ")
        );
    }
    let imports = anti_imports(p);
    for label in &imports {
        let _ = writeln!(out, "{label:<32}  import");
    }
    format!(
        "# {}\n# technique                       sites  where\n{out}",
        anti_summary(&sites, &imports).1.headline
    )
}

/// Returns the first line [`anti_analysis_tsv`] answers, as a value.
///
/// # Arguments
///
/// * `p` - The loaded image.
/// * `a` - The analysis: functions and their blocks.
///
/// # Returns
///
/// The verdict; `count` is the techniques and telling imports listed,
/// `at` the first site of each instruction technique.
pub fn anti_analysis_summary(p: &Program, a: &Analysis) -> Summary {
    anti_analysis(p, a).1
}

/// Returns the anti-analysis verdict and the summary spelled from it.
///
/// # Arguments
///
/// * `p` - The loaded image.
/// * `a` - The analysis: functions and their blocks.
pub(crate) fn anti_analysis(p: &Program, a: &Analysis) -> (Resistance, Summary) {
    anti_summary(&anti_sites(p, a), &anti_imports(p))
}

/// What the anti-analysis tells a program carries add up to.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Resistance {
    /// Three strong techniques, a telling import, or one technique that
    /// decides alone: the program resists being watched.
    Resists,
    /// Some tells, within what ordinary code uses.
    Ordinary,
    /// No tell at all.
    Quiet,
}

impl std::fmt::Display for Resistance {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::Resists => "anti-analysis: a program that resists being watched",
            Self::Ordinary => "a few anti-analysis tells, within what ordinary code uses",
            Self::Quiet => "no anti-analysis tells",
        })
    }
}

/// The labels of [`ANTI_IMPORTS`] the image imports, each once, in import
/// table order.
///
/// # Arguments
///
/// * `p` - The loaded image.
fn anti_imports(p: &Program) -> Vec<&'static str> {
    let mut imports: Vec<&'static str> = Vec::new();
    for sym in &p.symbols {
        if !matches!(sym.kind, SymbolKind::Import) {
            continue;
        }
        let api = sym
            .name
            .rsplit('!')
            .next()
            .unwrap_or(&sym.name)
            .to_lowercase();
        for (frag, label) in ANTI_IMPORTS {
            if api.contains(frag) && !imports.contains(&label) {
                imports.push(label);
            }
        }
    }
    imports
}

/// Weighs the anti-analysis sites and imports into the verdict.
///
/// # Arguments
///
/// * `sites` - Each instruction technique's sites ([`anti_sites`]).
/// * `imports` - The telling imports ([`anti_imports`]).
fn anti_summary(
    sites: &BTreeMap<&'static str, Vec<u64>>,
    imports: &[&str],
) -> (Resistance, Summary) {
    let weak = |tag: &str| tag.starts_with("cpuid") || tag.starts_with("rdtsc (read)");
    let alone = |tag: &str| {
        tag.starts_with("int 2d")
            || tag.starts_with("peb read (")
            || tag.starts_with("hardware breakpoint")
            || tag.starts_with("debugger window")
            || tag.starts_with("debug block")
            || tag.starts_with("breakpoint ")
            || tag.starts_with("illegal opcode")
            || tag.starts_with("debug port")
    };
    let strong = sites.keys().filter(|tag| !weak(tag)).count();
    let instr_count: usize = sites.values().map(Vec::len).sum();
    let telling = imports
        .iter()
        .any(|label| !CRT_IMPORTS.contains(label) && !QUIET_IMPORTS.contains(label));
    let verdict = if strong >= 3 || telling || sites.keys().any(|tag| alone(tag)) {
        Resistance::Resists
    } else if instr_count + imports.len() == 0 {
        Resistance::Quiet
    } else {
        Resistance::Ordinary
    };
    let summary = Summary::new(
        verdict.to_string(),
        sites.len() + imports.len(),
        sites.values().filter_map(|at| at.first().copied()),
    );
    (verdict, summary)
}

/// Returns the sites of each anti-analysis instruction in the program's
/// functions, found once per analysis.
///
/// Every instruction of every function is decoded for them, and they are
/// facts of the code alone, so they are kept in [`Analysis::derived`]
/// rather than decoded again on every `antianalysis` and `triage` read.
///
/// # Arguments
///
/// * `p` - The loaded image.
/// * `a` - The analysis: functions and their blocks.
///
/// # Returns
///
/// Each technique's label and its instruction addresses, in function
/// then address order; empty for an architecture with no x86 decoder.
pub(super) fn anti_sites(p: &Program, a: &Analysis) -> Arc<BTreeMap<&'static str, Vec<u64>>> {
    a.derived.get_or_build("anti_sites", (), || {
        let mut sites: BTreeMap<&'static str, Vec<u64>> = BTreeMap::new();
        let Some(bits) = p.arch.bitness() else {
            return sites;
        };
        for f in &a.functions {
            for (tag, ip) in tells::sites(p, a, f, bits) {
                sites.entry(tag).or_default().push(ip);
            }
        }
        sites
    })
}

/// Phrases that mark a function as judging a key, serial or license.
///
/// Each is distinctive enough not to fire on ordinary text, matched as a
/// word ([`says_phrase`]); the generic `invalid` is left out because it
/// is in every argument check.
pub(super) const CHECK_PHRASES: [&str; 21] = [
    "serial",
    "license",
    "licensed",
    "unlicensed",
    "activation",
    "registration",
    "registered",
    "unregistered",
    "incorrect",
    "wrong password",
    "access denied",
    "product key",
    "unlock",
    "trial",
    "expired",
    "authenticate",
    "authentication",
    "congratulation",
    "not valid",
    "invalid key",
    "invalid serial",
];

/// Whether `text` says `phrase` as a word, or its plural.
///
/// `industrial` holds `trial`, and `serialization` holds `serial`, but
/// neither says it: the phrase must start a word and end one, an `s`
/// aside. The literal arrives escaped, so a `\n`, `\t` or `\r` before
/// the phrase is a break between words, not the letter it ends in.
///
/// # Arguments
///
/// * `text` - The literal, lowercased.
/// * `phrase` - A phrase of [`CHECK_PHRASES`].
fn says_phrase(text: &str, phrase: &str) -> bool {
    let word = |c: char| c.is_ascii_alphanumeric();
    text.match_indices(phrase).any(|(at, _)| {
        let head = text.get(..at).unwrap_or("");
        let escaped = ["\\n", "\\t", "\\r"].iter().any(|e| head.ends_with(e));
        let before = head.chars().next_back().filter(|_| !escaped);
        let mut after = text.get(at + phrase.len()..).unwrap_or("").chars();
        let next = match after.next() {
            Some('s') => after.next(),
            other => other,
        };
        !before.is_some_and(word) && !next.is_some_and(word)
    })
}

/// Most check functions listed in one read.
pub(super) const CHECKS_MAX: usize = 200;

/// Constants shown per check function.
pub(super) const CHECK_CONSTS_MAX: usize = 6;

/// One function that mentions a check phrase, and what it compares against.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Check {
    /// The function's entry.
    pub(super) entry: u64,
    /// The phrases it references, sorted.
    pub(super) phrases: Vec<String>,
    /// The telling constants it compares against, in first-seen order.
    pub(super) constants: Vec<u64>,
}

/// Finds the functions that decide whether a secret is valid.
///
/// A crackme or a license check reads an input and decides accept or reject;
/// the decision usually names itself, with a string like `incorrect serial`
/// or `activation`, and turns on a comparison against the expected value.
/// This lists each function that references such a phrase, the phrase, and
/// the distinctive constants it compares against, so the value the check
/// wants and the branch that enforces it are both in front of the reader.
/// A row claims a check, and the claim rests on a constant the function
/// compares against; a function that only mentions a phrase (an HTTP
/// authentication dialog, a signal named `authenticationRequired`) is
/// reported apart, as a mention and nothing more.
///
/// A crackme need not name its decision at all, so a second pass reads the
/// functions that take input (a call to argv, `scanf`, `recv`) and test a
/// value computed from it: a compare of what was read against a constant
/// or a call's result. Those are listed apart from the phrase-named rows,
/// since their claim rests on the flow, not on a string.
///
/// # Arguments
///
/// * `p` - The loaded image.
/// * `a` - The analysis: cross-references, functions, blocks.
/// * `o` - User names.
///
/// # Returns
///
/// The listing as text, the functions with the most telling constants first.
/// It reads every referenced string and decompiles the input readers, so
/// it is built once per set of names ([`Analysis::derived`]).
pub fn license_checks_tsv(p: &Program, a: &Analysis, o: &Overlay) -> String {
    license_checks(p, a, o).1.clone()
}

/// Returns the first line [`license_checks_tsv`] answers, as a value.
///
/// # Arguments
///
/// * `p` - The loaded image.
/// * `a` - The analysis: cross-references, functions, blocks.
/// * `o` - User names.
///
/// # Returns
///
/// The count of judging functions; `count` is how many compare against a
/// constant, `at` their entries.
pub fn license_checks_summary(p: &Program, a: &Analysis, o: &Overlay) -> Summary {
    license_checks(p, a, o).0.clone()
}

/// Returns the checks' summary and listing, built once per set of names.
///
/// # Arguments
///
/// * `p` - The loaded image.
/// * `a` - The analysis: cross-references, functions, blocks.
/// * `o` - User names.
fn license_checks(p: &Program, a: &Analysis, o: &Overlay) -> Arc<(Summary, String)> {
    a.derived
        .get_or_build_named("license_checks", o.fingerprint(), (), || checks_of(p, a, o))
}

/// Builds the summary and listing [`license_checks`] memoizes.
///
/// # Arguments
///
/// * `p` - The loaded image.
/// * `a` - The analysis: cross-references, functions, blocks.
/// * `o` - User names.
///
/// # Returns
///
/// As [`license_checks_summary`] and [`license_checks_tsv`].
fn checks_of(p: &Program, a: &Analysis, o: &Overlay) -> (Summary, String) {
    let mut found: BTreeMap<u64, BTreeSet<String>> = BTreeMap::new();
    for (target, lit) in literal_targets(p, a).iter() {
        let sites = a.xrefs_to(*target);
        let low = lit.to_lowercase();
        let matched: Vec<&str> = CHECK_PHRASES
            .iter()
            .copied()
            .filter(|ph| says_phrase(&low, ph))
            .collect();
        if matched.is_empty() {
            continue;
        }
        for site in sites {
            if let Some(entry) = site.from_entry {
                let e = found.entry(entry).or_default();
                for ph in &matched {
                    e.insert((*ph).to_owned());
                }
            }
        }
    }
    let bits = p.arch.bitness();
    let mut rows: Vec<Check> = found
        .iter()
        .map(|(entry, phrases)| Check {
            entry: *entry,
            phrases: phrases.iter().cloned().collect(),
            constants: bits.map_or_else(Vec::new, |b| check_constants(p, a, *entry, b)),
        })
        .collect();
    rows.sort_by_key(|c| (std::cmp::Reverse(c.constants.len()), c.entry));
    let (checks, mentions): (Vec<_>, Vec<_>) =
        rows.into_iter().partition(|c| !c.constants.is_empty());
    let readers = input_readers(p, a, o, &found, bits);
    let summary = Summary::new(
        format!(
            "{} function{} judge a key, serial or license{}",
            checks.len(),
            plural(checks.len()),
            if readers.is_empty() {
                String::new()
            } else {
                format!("; {} more test what they read", readers.len())
            }
        ),
        checks.len(),
        checks.iter().map(|c| c.entry),
    );
    let mut out = format!("# {}\n", summary.headline);
    if !mentions.is_empty() {
        let named: Vec<String> = mentions
            .iter()
            .take(CHECK_CONSTS_MAX)
            .map(|c| format!("{} ({})", name_of(a, o, c.entry), c.phrases.join(",")))
            .collect();
        let _ = writeln!(
            out,
            "# {} more mention a phrase and compare nothing constant: {}{}",
            mentions.len(),
            named.join(", "),
            plus_more(mentions.len(), CHECK_CONSTS_MAX)
        );
    }
    out.push_str("# function                       mentions          tests against\n");
    for c in checks.iter().take(CHECKS_MAX) {
        let cs: Vec<String> = c
            .constants
            .iter()
            .take(CHECK_CONSTS_MAX)
            .map(|c| format!("{c:#x}"))
            .collect();
        let _ = writeln!(
            out,
            "{:<32} {:<17} {}",
            name_of(a, o, c.entry),
            c.phrases.join(","),
            cs.join(", ")
        );
    }
    more_line(&mut out, checks.len(), CHECKS_MAX, "checks not listed");
    readers_line(&mut out, a, o, &readers);
    (summary, out)
}

/// Writes the line naming the input readers [`checks_of`] found, and what
/// each tests against; nothing when there are none.
///
/// # Arguments
///
/// * `out` - The listing.
/// * `a` - The analysis.
/// * `o` - User names.
/// * `readers` - The reader checks ([`input_readers`]).
fn readers_line(out: &mut String, a: &Analysis, o: &Overlay, readers: &[Check]) {
    if readers.is_empty() {
        return;
    }
    let named: Vec<String> = readers
        .iter()
        .take(CHECK_CONSTS_MAX)
        .map(|c| {
            format!(
                "{} ({})",
                name_of(a, o, c.entry),
                if c.constants.is_empty() {
                    "a value it parsed".to_owned()
                } else {
                    c.constants
                        .iter()
                        .take(CHECK_CONSTS_MAX)
                        .map(|v| format!("{v:#x}"))
                        .collect::<Vec<_>>()
                        .join(", ")
                }
            )
        })
        .collect();
    let _ = writeln!(
        out,
        "# {} read input and test what they compute against it: {}{}",
        readers.len(),
        named.join(", "),
        plus_more(readers.len(), CHECK_CONSTS_MAX)
    );
}

/// The APIs whose buffer or return carries input the program did not
/// compute: argv and its getters, console and stream reads, an environment
/// lookup.
///
/// Matched against an import's last name segment only, spelled exactly: a
/// whole-name substring would fire on every type named `RecvTimeoutError`
/// and every method ending in `_args`. Debug-named callees are matched
/// only as `env::args`, because the short names collide with ordinary
/// internals (`core::ptr::read` reads memory, not input).
pub(super) const INPUT_APIS: [&str; 16] = [
    "args",
    "argv",
    "__getmainargs",
    "getmainargs",
    "commandlinetoargvw",
    "commandlinetoargva",
    "getcommandlinea",
    "getcommandlinew",
    "scanf",
    "sscanf",
    "fgets",
    "gets",
    "getenv",
    "readline",
    "read",
    "recv",
];

/// Whether a callee symbol is one of the [`INPUT_APIS`] an input reader
/// calls.
///
/// # Arguments
///
/// * `s` - The callee's symbol.
pub(super) fn input_api(s: &Symbol) -> bool {
    if matches!(s.kind, SymbolKind::Import) {
        let bare = s.name.rsplit('!').next().unwrap_or(&s.name).to_lowercase();
        INPUT_APIS.contains(&bare.as_str())
    } else {
        s.name
            .split('<')
            .next()
            .is_some_and(|bare| bare == "std::env::args" || bare.ends_with("::env::args"))
    }
}

/// The functions that take input and test a value computed from it, found
/// without a phrase to name them.
///
/// Each reads input through one of the [`INPUT_APIS`] and then compares a
/// value its own code computed from memory it read against a call's result
/// or a telling constant ([`computed_vs_external`]): the shape of
/// `check(key(name), serial)`, keygen math on one side and the parsed
/// input on the other. The compare itself is required, not just a telling
/// constant somewhere in the function, because a reader that compares
/// sizes and limits against round numbers is ordinary code. Phrase-named
/// functions are left to the main table; this pass only adds what no
/// string names.
///
/// # Arguments
///
/// * `p` - The loaded image.
/// * `a` - The analysis: functions and their callees.
/// * `o` - User names.
/// * `phrased` - Entries the phrase pass already found, skipped.
/// * `bits` - The architecture bitness, if known.
///
/// # Returns
///
/// The reader checks, the most telling constants first, then by entry.
pub(super) fn input_readers(
    p: &Program,
    a: &Analysis,
    o: &Overlay,
    phrased: &BTreeMap<u64, BTreeSet<String>>,
    bits: Option<u32>,
) -> Vec<Check> {
    let mut imports: BTreeSet<u64> = BTreeSet::new();
    for sym in &p.symbols {
        if matches!(sym.kind, SymbolKind::Import) && input_api(sym) {
            for site in a.xrefs_to(sym.addr) {
                if let Some(entry) = site.from_entry {
                    imports.insert(entry);
                }
            }
        }
    }
    let mut rows: Vec<Check> = Vec::new();
    for f in &a.functions {
        if phrased.contains_key(&f.entry) {
            continue;
        }
        if a.symbol_at(p, f.entry)
            .is_some_and(|s| s.name.contains("env::args"))
        {
            continue;
        }
        let reads = imports.contains(&f.entry)
            || f.callees
                .iter()
                .any(|c| a.symbol_at(p, *c).is_some_and(input_api));
        if !reads {
            continue;
        }
        if !crate::analysis::decompile::decompile(p, a, o, f.entry)
            .is_some_and(|t| computed_vs_external(&t))
        {
            continue;
        }
        rows.push(Check {
            entry: f.entry,
            phrases: Vec::new(),
            constants: bits.map_or_else(Vec::new, |b| check_constants(p, a, f.entry, b)),
        });
    }
    rows.sort_by_key(|c| (std::cmp::Reverse(c.constants.len()), c.entry));
    rows
}

/// Assignment operators as the decompiler writes them, plain and
/// compound (a keygen mixes its reads into its accumulator with an
/// xor-assign).
pub(super) const ASSIGNS: [&str; 9] = [
    " = ", " += ", " -= ", " *= ", " ^= ", " |= ", " &= ", " <<= ", " >>= ",
];

/// Whether decompiled text compares a value computed from memory it read
/// against a value a call returned or a telling constant.
///
/// The text carries the flow borer needs: a variable assigned a read
/// through a pointer (`x = *(uint8_t*)p`), or the read itself inlined
/// into the compare, is the computed side; a variable assigned a call's
/// result (`y = parse(...)`) is the parsed side; and a `==`/`!=` between
/// the two is the check. A read inlined into the compare must face a
/// call's result directly: paired with a literal it would be any loop
/// testing a byte against a delimiter, and a literal only counts when it
/// is telling ([`telling_constant`]), the same standard the phrase-named
/// rows hold. Anything weaker (a compare of two calls, of two reads) is
/// ordinary code and stays out.
///
/// # Arguments
///
/// * `text` - The function's decompiled text.
pub(super) fn computed_vs_external(text: &str) -> bool {
    let mut from_reads: Vec<&str> = Vec::new();
    let mut from_calls: Vec<&str> = Vec::new();
    for line in text.lines() {
        let Some((lhs, rhs)) = ASSIGNS.iter().find_map(|op| line.split_once(op)) else {
            continue;
        };
        let var = lhs.trim();
        if var.is_empty() || !var.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
            continue;
        }
        if (rhs.contains("*(uint") || rhs.contains("*(int")) && !from_reads.contains(&var) {
            from_reads.push(var);
        } else if rhs.contains('(') && !from_calls.contains(&var) {
            from_calls.push(var);
        }
    }
    if from_reads.is_empty() && !text.contains("*(uint") && !text.contains("*(int") {
        return false;
    }
    text.lines().any(|line| {
        [" != ", " == "].iter().any(|op| {
            let Some(at) = line.find(op) else {
                return false;
            };
            let (l, r) = (&line[..at], &line[at + op.len()..]);
            (side(l, &from_reads) && (side(r, &from_calls) || telling(r)))
                || (side(r, &from_reads) && (side(l, &from_calls) || telling(l)))
                || (reads(l) && side(r, &from_calls))
                || (reads(r) && side(l, &from_calls))
        })
    })
}

/// Whether one side of a compare reads through a pointer, inlined.
///
/// # Arguments
///
/// * `s` - One side of a compare.
fn reads(s: &str) -> bool {
    s.contains("*(uint") || s.contains("*(int")
}

/// Whether one side of a compare names a variable from a set, as a whole
/// word: `r9` matches `(uint32_t)r9` and never `r90`.
///
/// # Arguments
///
/// * `s` - One side of a compare.
/// * `vars` - The variables looked for.
fn side(s: &str, vars: &[&str]) -> bool {
    vars.iter().any(|v| says_word(s, v))
}

/// Whether `s` mentions `word` delimited by anything but identifier
/// characters.
///
/// # Arguments
///
/// * `s` - The text searched.
/// * `word` - The identifier looked for.
fn says_word(s: &str, word: &str) -> bool {
    let is_id = |c: char| c.is_ascii_alphanumeric() || c == '_';
    let mut rest = s;
    while let Some(at) = rest.find(word) {
        let before = rest[..at].chars().next_back().is_none_or(|c| !is_id(c));
        let after = rest[at + word.len()..]
            .chars()
            .next()
            .is_none_or(|c| !is_id(c));
        if before && after {
            return true;
        }
        rest = &rest[at + word.len()..];
    }
    false
}

/// Whether one side of a compare is a telling constant.
///
/// # Arguments
///
/// * `s` - One side of a compare.
fn telling(s: &str) -> bool {
    s.split(|c: char| !(c.is_ascii_alphanumeric() || c == 'x' || c == 'X'))
        .filter(|t| t.starts_with(|c: char| c.is_ascii_digit()))
        .find_map(
            |t| match t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) {
                Some(hex) => u64::from_str_radix(hex, 16).ok(),
                None => t.parse::<u64>().ok(),
            },
        )
        .is_some_and(telling_constant)
}

/// The distinctive constants a function compares against.
///
/// A check tests the input against the value it wants, `cmp eax, 0x4a2b`.
/// A `sub`, `xor` or `and` counts only when a later instruction reads its
/// flags before they are overwritten. A hash mixes those immediates and
/// then overwrites the flags.
/// Small values (0, 1, sizes), the all-ones sentinels and page-sized round
/// numbers are not secrets, so they are left out.
///
/// # Arguments
///
/// * `p` - The loaded image.
/// * `a` - The analysis, for the function's blocks.
/// * `entry` - The function's entry.
/// * `bits` - The architecture bitness.
///
/// # Returns
///
/// The telling constants, in first-seen order, without duplicates.
pub(super) fn check_constants(p: &Program, a: &Analysis, entry: u64, bits: u32) -> Vec<u64> {
    if p.arch.bitness() != Some(bits) {
        return Vec::new();
    }
    let instrs = function_instructions(p, a, entry);
    let mut out: Vec<u64> = Vec::new();
    let mut seen: BTreeSet<u64> = BTreeSet::new();
    for (at, _) in instrs.iter().enumerate() {
        let Some(v) = compares::compare_immediate(&instrs, at) else {
            continue;
        };
        if telling_constant(v) && seen.insert(v) {
            out.push(v);
        }
    }
    out
}

/// Whether a constant is distinctive enough to be a secret a check tests.
///
/// A small aligned number is a struct field offset, not a secret; a
/// printable four-byte code (`0x6e696157`) is a deliberate magic value;
/// and otherwise a secret is large or has low bits set, unlike a round
/// limit. Four more shapes are limits, not secrets: the other all-ones
/// sentinels (`0xffff`, `0x7fffffff`, every read bound), a power of two
/// (`0x1000`, `0x10000`, every buffer size and page), a mask of nothing
/// but the two top bits (`0x40000000`, `0xc0000000`, the futex rwlock
/// reader and writer bits a synchronization wrapper compares state
/// against), and a power of ten (`1000000000`, a timeout or a size a
/// human wrote).
///
/// # Arguments
///
/// * `v` - The immediate.
pub(super) fn telling_constant(v: u64) -> bool {
    if v <= 0xff
        || v == u64::from(u32::MAX)
        || v == u64::MAX
        || v == u64::from(u16::MAX)
        || v == 0x7fff_ffff
    {
        return false;
    }
    if v < 0x1000 && v.is_multiple_of(4) {
        return false;
    }
    let bytes = crate::num::lo32(v).to_le_bytes();
    if u32::try_from(v).is_ok() && bytes.iter().all(|c| (0x20..0x7f).contains(c)) {
        return true;
    }
    if v >= 0x4000_0000 && v & 0x3fff_ffff == 0 {
        return false;
    }
    let mut power_of_ten = 10u64;
    while power_of_ten < v && power_of_ten <= u64::MAX / 10 {
        power_of_ten *= 10;
    }
    power_of_ten != v && v.count_ones() != 1 && (v >= 0x1000 || v & 0xf != 0)
}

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

/// Most resolver callers read, the lowest addresses first; the rest are
/// counted, so thousands of callers cannot hold the triage that reads them.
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
    /// What the read keeps.
    passes: Passes,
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
            self.passes.unread_shared += 1;
            return;
        }
        self.passes.lookups += 1;
        self.passes.unread_lookups += usize::from(!functions.spelled());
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
        keep(name, full, &mut self.passes.apis, &mut self.apis_dropped);
    }

    /// Keeps one library name passed ([`keep`]).
    ///
    /// # Arguments
    ///
    /// * `name` - The library's name.
    fn keep_library(&mut self, name: String) {
        let full = self.full();
        keep(name, full, &mut self.passes.dlls, &mut self.dlls_dropped);
    }

    /// Tells whether [`NAMES_MAX`] names are kept, functions and libraries
    /// together.
    fn full(&self) -> bool {
        self.passes.apis.len() + self.passes.dlls.len() >= NAMES_MAX
    }

    /// Returns what the read keeps: the names kept, and the count of every
    /// distinct name passed and of those [`NAMES_MAX`] left.
    fn finish(mut self) -> Passes {
        let dropped = self.apis_dropped.len() + self.dlls_dropped.len();
        let kept = self.passes.apis.len() + self.passes.dlls.len();
        self.passes.names = Coverage::new(kept + dropped);
        self.passes.names.cut(Cause::PastFirst(NAMES_MAX), dropped);
        self.passes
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
    /// load shares with a lookup that read none, and the resolver callers
    /// left unread.
    ///
    /// # Returns
    ///
    /// The lines, none when every call and caller was read.
    pub(super) fn blind_spots(&self) -> Vec<String> {
        let mut spots = Vec::new();
        let (unread, total) = (self.passes.unread_lookups, self.passes.lookups);
        if unread > 0 {
            spots.push(format!(
                "{unread} of {total} function lookup{} ({}) {}: the imports resolved there stay unseen",
                plural(total),
                self.lookup_apis.join(", "),
                unread_name(unread)
            ));
        }
        let shared = self.passes.unread_shared;
        if shared > 0 {
            spots.push(format!(
                "{shared} resolver call{} at a slot a library load shares with a lookup {}: what {} stays unseen",
                plural(shared),
                unread_name(shared),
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

/// Returns the clause saying that `count` calls pass a name the decompiler
/// cannot read, its verb agreeing with the count.
///
/// # Arguments
///
/// * `count` - How many calls.
fn unread_name(count: usize) -> String {
    format!(
        "{} a name the decompiler cannot read (computed, hashed or decrypted)",
        if count == 1 { "passes" } else { "pass" }
    )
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

/// Picks the resolver callers to read, in address order.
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
fn within_bounds(a: &Analysis, callers: &[u64]) -> (Vec<u64>, Coverage<Caller>) {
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
/// Every character is [`printable`], and the name fits [`NAME_MAX`]
/// characters: a zero-terminated one ends with a zero unit within them, so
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
        let c = u8::try_from(code)
            .ok()
            .map(char::from)
            .filter(|c| printable(*c))?;
        name.push(c);
    }
    counted.then_some(name)
}

/// Tells whether a character may stand in a name a resolver is passed:
/// printable ASCII, so no name carries a line break into an answer.
///
/// # Arguments
///
/// * `c` - The character.
fn printable(c: char) -> bool {
    c.is_ascii_graphic() || c == ' '
}

/// Reads the name one resolver call passes.
///
/// The name is the resolver's name argument: its string literal (none for
/// a counted string, whose literal is the structure's bytes), no name when
/// longer than [`NAME_MAX`] characters or holding one that is not
/// [`printable`], else the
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
            (name.chars().count() <= NAME_MAX && name.chars().all(printable)).then_some(name)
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
pub(super) fn library_name(name: &str) -> bool {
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
pub(super) fn function_name(name: &str) -> bool {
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
        resolver_calls, resolver_slots, says_phrase,
    };
    use crate::analysis::decompile::CallArg;
    use crate::analysis::{Analysis, Overlay};
    use crate::cancel::Cancel;
    use crate::program::{Symbol, SymbolKind};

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

    /// A phrase counts as a word or its plural, not inside another word.
    ///
    /// # Panics
    ///
    /// When a phrase inside another word counts, or a word does not.
    #[test]
    fn a_phrase_counts_as_a_word() {
        assert!(says_phrase("invalid serial number", "serial"));
        assert!(says_phrase("enter your serials", "serial"));
        assert!(says_phrase("unregistered copy", "unregistered"));
        assert!(says_phrase("unlicensed copy", "unlicensed"));
        assert!(says_phrase("this copy is licensed", "licensed"));
        assert!(says_phrase("trial expired.", "trial"));
        assert!(says_phrase("\\nlicense: %s", "license"));
        assert!(!says_phrase("industrial control", "trial"));
        assert!(!says_phrase("serialization failed", "serial"));
        assert!(!says_phrase("unregistered copy", "registered"));
    }
    use crate::program::Program;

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
            .map(|at| at.iter().map(|r| r.api).collect())
            .unwrap_or_default();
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
            ("the first", NAMES_MAX, "distinct names"),
        ];
        assert!(crate::answer::catalog::states_bounds(
            "borer://dynimports",
            &bounds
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

/// Entropy at or above which a section reads as compressed or encrypted.
pub(super) const PACKED_ENTROPY: f64 = 7.2;

/// Imports below which the table is a stub that resolves the rest at runtime.
pub(super) const THIN_IMPORTS: usize = 12;

/// Executable bytes per function above which the code found cannot be the
/// whole program: ordinary compiled code runs a few hundred bytes a
/// function, and a packer leaves one stub in front of megabytes.
pub(super) const SPARSE_CODE: u64 = 2048;

/// What the protection verdict and the triage say of a UPX image whose
/// entry is no known stub and lies outside its filled UPX0.
const MAYBE_UNPACKED: &str = "may already be unpacked";

/// The blind spot a protection verdict raises about what the static report
/// describes.
///
/// A packed or protected verdict means the strings, imports and
/// capabilities describe the stub, not the payload; a UPX image that may
/// already be unpacked says the same as unsure; an unpacked one, that its
/// imports may be only the stub's few.
///
/// # Arguments
///
/// * `p` - The loaded image, for its entry.
/// * `packing` - The protection report's verdict ([`protection_tsv`]).
///
/// # Returns
///
/// The line without its `# blind spot: ` prefix, or `None` for a plain
/// image.
pub(super) fn stub_spot(p: &Program, packing: &Packing) -> Option<String> {
    let head = match packing {
        Packing::Unpacked => return Some(
            "unpacked: the imports and capabilities above may be only the stub's few; the payload resolved its own at run time"
                .to_owned(),
        ),
        Packing::Protected(..) => "protected",
        Packing::Packed => "packed",
        Packing::Plain | Packing::PlainWeak | Packing::PlainOneMark => return None,
    };
    let entry = hex_or_dash(p.entry);
    let maybe =
        matches!(packing, Packing::Protected(listed) if *listed == [Packer::UpxMaybeUnpacked]);
    Some(if maybe {
        format!(
            "{head}: the file {MAYBE_UNPACKED}; if a stub still runs at the entry, the strings, imports and capabilities above describe it, not the payload; borer://unpack/{entry} runs it"
        )
    } else {
        format!(
            "{head}: the strings, imports and capabilities above describe the stub, not the payload; borer://unpack/{entry} runs the stub"
        )
    })
}

/// Section names an ELF linker places before `.text`: stubs and init code,
/// not where a program's code begins.
const ELF_STUB_SECTIONS: [&str; 5] = [".init", ".plt", ".plt.got", ".plt.sec", ".fini"];

/// The Visual Basic runtimes whose import makes an image P-code and forms
/// the runtime reads, not machine code.
const VB_RUNTIMES: [&str; 2] = ["msvbvm60.dll", "msvbvm50.dll"];

/// The marks any packer leaves whatever its name, strong and weak.
///
/// A strong mark is one packing needs and a compiler does not leave: most
/// of the file at high entropy, file bytes both writable and executable
/// (counted once with an entry point in them, one fact), an entry point in
/// other writable memory, or executable bytes with almost no code found in
/// them (not for a .NET or Visual Basic image, whose program is CIL or
/// P-code the runtime reads, not machine code). A weak mark is ordinary in
/// plain builds too, so it only backs a strong one: a thin import table
/// (not for a .NET image, which imports one function by design, nor an ELF
/// that links dynamically), an entry point past the first code section
/// (a writable section with no file bytes, such as MSVC's `.textbss`, and
/// an ELF's `.init` and `.plt` do not count as first; an empty read-only
/// code section a packer stripped does), and TLS callbacks, which
/// `MinGW` and MSVC write on their own.
///
/// # Arguments
///
/// * `p` - The loaded image.
/// * `a` - The analysis, for how much code was found.
/// * `share` - Percent of the file's section bytes at [`PACKED_ENTROPY`] or
///   above, `None` when the sections hold no file bytes.
/// * `wx` - Sections both writable and executable.
///
/// # Returns
///
/// The strong marks and the weak ones, each a sentence of evidence.
fn packing_marks(
    p: &Program,
    a: &Analysis,
    share: Option<u64>,
    wx: &[&Section],
) -> (Vec<String>, Vec<String>) {
    let (mut strong, mut weak) = (Vec::new(), Vec::new());
    if let Some(pct) = share.filter(|&pct| pct >= 50) {
        strong.push(format!(
            "{pct}% of the file is at entropy {PACKED_ENTROPY} or above"
        ));
    }
    let backed: Vec<&Section> = wx.iter().copied().filter(|s| s.file_size > 0).collect();
    if !backed.is_empty() {
        let names: Vec<String> = backed
            .iter()
            .map(|s| {
                if s.name.is_empty() {
                    format!("{:#x}", s.va.0)
                } else {
                    s.name.clone()
                }
            })
            .collect();
        strong.push(format!("writable and executable: {}", names.join(", ")));
    }
    let entry_section = p.entry.and_then(|e| p.section_at(e));
    let entry_writable =
        entry_section.is_some_and(|s| s.writable && !backed.iter().any(|w| w.va == s.va));
    if entry_writable {
        strong.push("the entry point sits in writable memory".to_owned());
    }
    let clr = p.headers.directories.contains(&"clr");
    let vb = p
        .headers
        .libraries
        .iter()
        .any(|l| VB_RUNTIMES.iter().any(|r| l.eq_ignore_ascii_case(r)));
    let code_bytes: u64 = p
        .sections
        .iter()
        .filter(|s| s.executable)
        .map(|s| s.file_size)
        .sum();
    let covered = from_usize(a.functions.len());
    if !clr && !vb && code_bytes > 0x10000 && covered * SPARSE_CODE < code_bytes {
        strong.push(format!(
            "{covered} functions in {} KB of executable bytes, one per {} bytes",
            code_bytes / 1024,
            code_bytes / covered.max(1)
        ));
    }
    let imports = p
        .symbols
        .iter()
        .filter(|s| matches!(s.kind, SymbolKind::Import))
        .count();
    let by_design = clr || (p.format == BinaryFormat::Elf && imports > 0);
    if imports < THIN_IMPORTS && !by_design {
        weak.push(format!("{imports} imports, too few to run a program"));
    }
    let elf = p.format == BinaryFormat::Elf;
    let first_code = p.sections.iter().find(|s| {
        let bss = s.file_size == 0 && s.writable;
        s.executable && !bss && !(elf && ELF_STUB_SECTIONS.contains(&s.name.as_str()))
    });
    if let (Some(sec), Some(first)) = (entry_section, first_code)
        && sec.va != first.va
        && !entry_writable
    {
        weak.push(format!(
            "entry point in {}, not the first code section",
            sec.name
        ));
    }
    if !p.headers.tls_callbacks.is_empty() {
        weak.push(format!(
            "{} TLS callback(s), which run before the entry point",
            p.headers.tls_count()
        ));
    }
    (strong, weak)
}

/// Reports the marks a packer or protector leaves.
///
/// Nothing here decrypts anything: it says what the image looks like before
/// it unpacks itself, which is what decides whether reading the static text
/// is worth anything. The name comes from [`packer_marks`]; the rest is
/// evidence any packer leaves whatever its name: a high-entropy body, an
/// import table too thin to run the program, a section that is both
/// writable and executable, an entry point outside the code, an entry point
/// in writable memory, and executable bytes with almost no code found in
/// them. UPX's marks on an image its layout shows unpacked ([`upx_entry`])
/// read as unpacked, or as protected but maybe already unpacked, not as
/// packed.
///
/// # Arguments
///
/// * `p` - The loaded image.
/// * `a` - The analysis, for how much code was found.
///
/// # Returns
///
/// The verdict, the evidence and the section table.
pub fn protection_tsv(p: &Program, a: &Analysis) -> String {
    let found = protection_of(p, a);
    let mut out = format!("# {}\n", found.summary().headline);
    for e in &found.evidence {
        let _ = writeln!(out, "# - {e}");
    }
    out.push_str("# section      va             raw         virtual  rwx  entropy\n");
    out.push_str(&found.rows);
    out
}

/// Returns the first line [`protection_tsv`] answers, as a value.
///
/// # Arguments
///
/// * `p` - The loaded image.
/// * `a` - The analysis, for how much code was found.
///
/// # Returns
///
/// The verdict; `count` is the marks of evidence listed under it, `at`
/// empty (the marks are about the file's layout).
pub fn protection_summary(p: &Program, a: &Analysis) -> Summary {
    protection_of(p, a).summary()
}

/// What the marks a packer or protector leaves add up to.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Packing {
    /// Packers or protectors named by their marks, in family name order.
    Protected(Vec<Packer>),
    /// UPX marks on an image whose entry is not the stub.
    Unpacked,
    /// No name, but a strong mark and at least two marks in all.
    Packed,
    /// No mark at all.
    Plain,
    /// Weak marks only.
    PlainWeak,
    /// One strong mark and nothing else.
    PlainOneMark,
}

/// A packer or protector a verdict names.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Packer {
    /// A family whose marks the image carries, by name.
    Named(&'static str),
    /// UPX, on an image whose layout says it may already be unpacked.
    UpxMaybeUnpacked,
}

impl std::fmt::Display for Packer {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Named(name) => f.write_str(name),
            Self::UpxMaybeUnpacked => write!(f, "UPX ({MAYBE_UNPACKED})"),
        }
    }
}

impl std::fmt::Display for Packing {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Protected(listed) => {
                let listed: Vec<String> = listed.iter().map(Packer::to_string).collect();
                write!(f, "protected: {}", listed.join(", "))
            }
            Self::Unpacked => f.write_str(
                "unpacked: UPX marks, but its entry is not the stub (a dump or an unpacked image)",
            ),
            Self::Packed => f.write_str("packed: no name, but the marks are there"),
            Self::Plain => f.write_str("plain: no packer marks"),
            Self::PlainWeak => f.write_str(
                "plain: no mark only packing leaves (entropy, writable code, sparse code)",
            ),
            Self::PlainOneMark => f.write_str("plain: one mark only, not enough to call it packed"),
        }
    }
}

/// The verdict on an image's packing, its evidence and its section table.
pub(crate) struct Protection {
    /// The verdict.
    pub(crate) packing: Packing,
    /// One sentence per mark: each named family's, then the strong and the
    /// weak ones.
    pub(crate) evidence: Vec<String>,
    /// The section table's rows, one line each.
    pub(crate) rows: String,
}

impl Protection {
    /// Returns the verdict line [`protection_tsv`] starts with.
    pub(crate) fn summary(&self) -> Summary {
        Summary::new(self.packing.to_string(), self.evidence.len(), [])
    }
}

/// Reads the marks a packer or protector leaves ([`protection_tsv`]).
///
/// # Arguments
///
/// * `p` - The loaded image.
/// * `a` - The analysis, for how much code was found.
pub(crate) fn protection_of(p: &Program, a: &Analysis) -> Protection {
    let names = packer_marks(p);
    let mut rows = String::new();
    let mut packed_bytes = 0u64;
    let mut total_bytes = 0u64;
    let mut wx: Vec<&Section> = Vec::new();
    for s in &p.sections {
        let len = usize::try_from(s.file_size).unwrap_or(0);
        let e = p.read_va(s.va.0, len).map_or(0.0, crate::entropy::shannon);
        total_bytes += s.file_size;
        if e >= PACKED_ENTROPY {
            packed_bytes += s.file_size;
        }
        if s.writable && s.executable {
            wx.push(s);
        }
        let grows = s.vsize > s.file_size * 2 && s.file_size > 0;
        let _ = writeln!(
            rows,
            "{:<12} {:#012x}  {:>10}  {:>10}  {}  {e:>5.2}{}",
            s.name,
            s.va.0,
            s.file_size,
            s.vsize,
            s.perms(),
            if grows { "  expands in memory" } else { "" }
        );
    }
    let share = (total_bytes > 0).then(|| packed_bytes * 100 / total_bytes);
    let (strong, weak) = packing_marks(p, a, share, &wx);
    let upx = upx_entry(p);
    let listed: Vec<Packer> = names
        .keys()
        .filter_map(|&n| match (n, upx) {
            ("UPX", UpxEntry::Unpacked) => None,
            ("UPX", UpxEntry::MaybeUnpacked) => Some(Packer::UpxMaybeUnpacked),
            _ => Some(Packer::Named(n)),
        })
        .collect();
    let packing = if !listed.is_empty() {
        Packing::Protected(listed)
    } else if !names.is_empty() {
        Packing::Unpacked
    } else if !strong.is_empty() && strong.len() + weak.len() >= 2 {
        Packing::Packed
    } else if strong.is_empty() && weak.is_empty() {
        Packing::Plain
    } else if strong.is_empty() {
        Packing::PlainWeak
    } else {
        Packing::PlainOneMark
    };
    let mut evidence: Vec<String> = names
        .iter()
        .map(|(name, marks)| format!("{name}: {}", marks.join("; ")))
        .collect();
    evidence.extend(strong.into_iter().chain(weak));
    Protection {
        packing,
        evidence,
        rows,
    }
}
