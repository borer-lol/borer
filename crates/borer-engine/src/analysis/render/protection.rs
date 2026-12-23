//! Protection signals: anti-analysis sites, license checks and packer
//! evidence.

use super::coverage::{Caller, Cause, Coverage};
use super::*;
use crate::cancel::Cancel;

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
/// since their claim rests on the flow, not on a string. That pass reads
/// a bounded number of functions, and the first line counts the ones each
/// bound left unread.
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
    let (readers, coverage) = input_readers(p, a, o, &found, bits);
    let summary = Summary::new(
        format!(
            "{} function{} judge a key, serial or license{}{}",
            checks.len(),
            plural(checks.len()),
            if readers.is_empty() {
                String::new()
            } else {
                format!("; {} more test what they read", readers.len())
            },
            coverage
                .note()
                .map_or_else(String::new, |note| format!("; input APIs: {note}"))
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
/// string names. The callers are those of the imports' slots and of the
/// thunks jumping through them ([`xref_callers`]), and those calling an
/// input function linked into the program; a thunk is none itself. The
/// ones within the bounds are decompiled across the cores
/// ([`within_bounds`]) and the rest counted. A raised cancel flag reads no
/// further symbol, function or caller.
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
/// The reader checks, the most telling constants first, then by entry, and
/// how many of the input API callers were read and what each bound left.
pub(super) fn input_readers(
    p: &Program,
    a: &Analysis,
    o: &Overlay,
    phrased: &BTreeMap<u64, BTreeSet<String>>,
    bits: Option<u32>,
) -> (Vec<Check>, Coverage<Caller>) {
    let slots = p
        .symbols
        .iter()
        .take_while(|_| !Cancel::raised())
        .filter(|s| s.kind == SymbolKind::Import && s.addr != 0 && input_api(s))
        .map(|s| s.addr);
    let reach = calls::Reach::imports(p, a, slots, "input APIs".to_owned());
    let mut callers = xref_callers(a, &reach).functions;
    callers.extend(
        a.functions
            .iter()
            .take_while(|_| !Cancel::raised())
            .filter(|f| {
                f.callees
                    .iter()
                    .any(|c| a.symbol_at(p, *c).is_some_and(input_api))
            })
            .map(|f| f.entry)
            .filter(|&entry| !reach.is_thunk(a, entry)),
    );
    let callers: Vec<u64> = callers
        .into_iter()
        .filter(|entry| !phrased.contains_key(entry))
        .filter(|&entry| {
            a.symbol_at(p, entry)
                .is_none_or(|s| !s.name.contains("env::args"))
        })
        .collect();
    let (chosen, mut coverage) = within_bounds(a, &callers);
    let answers = crate::analysis::striped_with(
        &chosen,
        RESOLVER_PAR_MIN,
        || (),
        |(), &entry| tests_input(p, a, o, entry),
    );
    coverage.cut(
        Cause::NotDecompiled,
        answers.iter().filter(|t| t.is_none()).count(),
    );
    let mut rows: Vec<Check> = chosen
        .into_iter()
        .zip(answers)
        .filter(|(_, tests)| *tests == Some(true))
        .map(|(entry, _)| Check {
            entry,
            phrases: Vec::new(),
            constants: bits.map_or_else(Vec::new, |b| check_constants(p, a, entry, b)),
        })
        .collect();
    rows.sort_by_key(|c| (std::cmp::Reverse(c.constants.len()), c.entry));
    (rows, coverage)
}

/// Tells whether one input API caller tests a value computed from what it
/// read ([`computed_vs_external`]).
///
/// # Arguments
///
/// * `p` - The loaded image.
/// * `a` - The analysis.
/// * `o` - User names.
/// * `entry` - The caller's entry.
///
/// # Returns
///
/// The answer, or `None` when the function does not decompile or the cancel
/// flag was raised before or while it did, so the caller counts as unread.
fn tests_input(p: &Program, a: &Analysis, o: &Overlay, entry: u64) -> Option<bool> {
    let text = (!Cancel::raised())
        .then(|| crate::analysis::decompile::decompile(p, a, o, entry))
        .flatten()?;
    (!Cancel::raised()).then(|| computed_vs_external(&text))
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

#[cfg(test)]
mod tests {
    use super::{says_phrase, tests_input};
    use crate::analysis::{Analysis, Overlay};
    use crate::cancel::Cancel;
    use crate::program::Program;

    /// An input API caller whose decompile is cancelled counts as unread,
    /// not as one that tests nothing it read.
    ///
    /// # Panics
    ///
    /// When the cancelled read gives an answer, or the whole one does not.
    #[test]
    fn a_cancelled_input_reader_gives_no_answer() {
        let p = Program::raw_x64(&[0xc3]);
        let a = Analysis::compute(&p);
        let o = Overlay::default();
        let cancel = Cancel::new();
        cancel.raise();
        assert_eq!(cancel.within(|| tests_input(&p, &a, &o, 0x1000)), None);
        assert_eq!(tests_input(&p, &a, &o, 0x1000), Some(false));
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
