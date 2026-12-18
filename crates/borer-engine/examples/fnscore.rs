//! Function discovery scored against a PDB's ground truth.
//!
//! ```text
//! cargo run --release --example fnscore -- <binary> [pdb] [options]
//!
//!   --samples <n>    addresses listed under each class (default 12)
//!   --bounds         list the functions found short, with what was missed
//!   --probe <a,b..>  say what the PDB and borer each have at these addresses
//!   --pack <file>    run with a pack, and score the library names it gives
//!                    (the shipped sets' names are scored whenever one fits)
//! ```
//!
//! Without a pdb, the public one is fetched from the Microsoft symbol server
//! into `target/symcache` (`BORER_SYMCACHE` names another directory). The
//! Windows system DLLs score that way; a program built with `/Zi` scores
//! against its own full PDB, which names the statics too.
//!
//! Recall is the share of the PDB's functions borer found, precision the
//! share of borer's functions the PDB names, and the boundaries the share of
//! the functions whose size the PDB states that borer covers exactly: no
//! byte of theirs left out (padding aside) and none of another function's
//! taken. An `__except` body inside its function is the function's own
//! code to both, and is left out of the count.

#![expect(clippy::print_stdout, reason = "it reports on stdout")]

use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use borer_engine::analysis::{Analysis, BlockTerm, FuncletRole, Function, NameSource};
use borer_engine::num::{saturating_usize, usize_f64};
use borer_engine::pack::{Pack, Packs};
use borer_engine::program::Program;
use pdb::FallibleIterator;

/// A function the PDB names: its size when the PDB states it, and its name.
struct Truth {
    /// The size, from a module's procedure record; a public has none.
    size: Option<u32>,
    /// The name, decorated as the PDB has it.
    name: String,
    /// Every name the PDB gives the address: identical functions the
    /// linker folded into one keep each of theirs.
    aliases: Vec<String>,
}

/// What the command line asked for.
struct Options {
    /// The binary.
    binary: PathBuf,
    /// Its PDB, when given.
    pdb: Option<PathBuf>,
    /// Addresses listed under each class.
    samples: usize,
    /// Whether to list the short functions.
    bounds: bool,
    /// Addresses to explain.
    probe: Vec<u64>,
    /// A pack to run with.
    pack: Option<PathBuf>,
}

/// Reads the command line.
///
/// # Arguments
///
/// * `args` - The arguments after the program's name.
///
/// # Errors
///
/// When the binary is missing or an option is not understood.
fn options(args: &[String]) -> Result<Options, Box<dyn Error>> {
    let mut out = Options {
        binary: PathBuf::new(),
        pdb: None,
        samples: 12,
        bounds: false,
        probe: Vec::new(),
        pack: None,
    };
    let mut positional = Vec::new();
    let mut i = 0;
    while i < args.len() {
        let a = args[i].as_str();
        let value = |i: usize| -> Result<&String, Box<dyn Error>> {
            args.get(i + 1)
                .ok_or_else(|| format!("{a} needs a value").into())
        };
        match a {
            "--samples" => {
                out.samples = value(i)?.parse()?;
                i += 1;
            }
            "--bounds" => out.bounds = true,
            "--probe" => {
                for p in value(i)?.split(',') {
                    let p = p.trim().trim_start_matches("0x");
                    out.probe.push(u64::from_str_radix(p, 16)?);
                }
                i += 1;
            }
            "--pack" => {
                out.pack = Some(PathBuf::from(value(i)?));
                i += 1;
            }
            _ => positional.push(PathBuf::from(a)),
        }
        i += 1;
    }
    let mut positional = positional.into_iter();
    out.binary = positional.next().ok_or("usage: fnscore <binary> [pdb]")?;
    out.pdb = positional.next();
    Ok(out)
}

/// Fetches the program's PDB from the Microsoft symbol server, unless it is
/// in the cache already.
///
/// # Arguments
///
/// * `program` - The loaded image, whose debug directory names the PDB.
///
/// # Returns
///
/// The cached file, or `None` when the image names no PDB or the fetch
/// fails.
fn fetch_pdb(program: &Program) -> Option<PathBuf> {
    let id = program.headers.debug_id.as_deref()?;
    let (path, rest) = id.rsplit_once(" (pdb ")?;
    let guid_age = rest.strip_suffix(')')?;
    let name = path.rsplit(['\\', '/']).next()?.to_owned();
    let cache = std::env::var_os("BORER_SYMCACHE")
        .map_or_else(|| PathBuf::from("target/symcache"), PathBuf::from);
    let dir = cache.join(&name).join(guid_age);
    let out = dir.join(&name);
    if matches!(borer_engine::program::checked_metadata(&out), Ok(Some(m)) if m.is_file()) {
        return Some(out);
    }
    std::fs::create_dir_all(&dir).ok()?;
    let url = format!("https://msdl.microsoft.com/download/symbols/{name}/{guid_age}/{name}");
    let ok = std::process::Command::new("curl")
        .args(["-sfL", "-A", "Microsoft-Symbol-Server/10.0.0.0", "-o"])
        .arg(&out)
        .arg(&url)
        .status()
        .ok()?
        .success();
    if !ok {
        eprintln!("fetch failed: {url}");
        return None;
    }
    Some(out)
}

/// Reads the PDB's functions by RVA: every public marked function or code,
/// and every module procedure and thunk, which carry a size.
///
/// # Arguments
///
/// * `path` - The PDB.
///
/// # Errors
///
/// When the PDB cannot be read.
fn truth(path: &Path) -> Result<BTreeMap<u32, Truth>, pdb::Error> {
    #[expect(
        clippy::disallowed_methods,
        reason = "a development tool reads its input"
    )]
    let mut pdb = pdb::PDB::open(std::fs::File::open(path)?)?;
    let map = pdb.address_map()?;
    let mut out: BTreeMap<u32, Truth> = BTreeMap::new();
    let globals = pdb.global_symbols()?;
    let mut it = globals.iter();
    while let Some(s) = it.next()? {
        if let Ok(pdb::SymbolData::Public(p)) = s.parse()
            && (p.function || p.code)
            && let Some(rva) = p.offset.to_rva(&map)
        {
            let name = p.name.to_string().into_owned();
            out.entry(rva.0)
                .or_insert_with(|| Truth {
                    size: None,
                    name: name.clone(),
                    aliases: Vec::new(),
                })
                .aliases
                .push(name);
        }
    }
    let dbi = pdb.debug_information()?;
    let mut modules = dbi.modules()?;
    while let Some(m) = modules.next()? {
        let Some(info) = pdb.module_info(&m)? else {
            continue;
        };
        let mut syms = info.symbols()?;
        while let Some(s) = syms.next()? {
            let (rva, len, name) = match s.parse() {
                Ok(pdb::SymbolData::Procedure(p)) => (
                    p.offset.to_rva(&map),
                    p.len,
                    p.name.to_string().into_owned(),
                ),
                Ok(pdb::SymbolData::Thunk(t)) => (
                    t.offset.to_rva(&map),
                    u32::from(t.len),
                    t.name.to_string().into_owned(),
                ),
                _ => continue,
            };
            let Some(rva) = rva else { continue };
            let e = out.entry(rva.0).or_insert_with(|| Truth {
                size: None,
                name: name.clone(),
                aliases: Vec::new(),
            });
            e.size = Some(len);
            if e.name.is_empty() {
                e.name.clone_from(&name);
            }
            e.aliases.push(name);
        }
    }
    Ok(out)
}

/// The identifiers of a name, the words demanglers spell differently left
/// out.
///
/// `{closure#0}` and `closure$0`, `impl$2` and `enum2$` are such words.
/// With `outer`, only the identifiers outside every template or generic
/// argument list are kept.
///
/// # Arguments
///
/// * `name` - A name as [`plain_name`] gives it.
/// * `outer` - Whether to leave out what sits between angle brackets.
fn words(name: &str, outer: bool) -> Vec<&str> {
    /// Words one spelling has and the other does not.
    const NOISE: &[&str] = &[
        "closure",
        "closure_env",
        "impl",
        "enum2",
        "tuple",
        "ref",
        "ref_mut",
        "slice2",
        "str",
        "dyn",
        "as",
        "mut",
        "shim",
        "vtable",
        "dynamic",
        "initializer",
        "for",
        "const",
        "class",
        "struct",
        "__rustc",
        "_",
    ];
    let mut depth = 0usize;
    let mut out = Vec::new();
    let mut start = None;
    for (i, c) in name.char_indices().chain([(name.len(), ' ')]) {
        let ident = c.is_ascii_alphanumeric() || c == '_';
        if ident && start.is_none() {
            start = Some(i);
        }
        if !ident && let Some(from) = start.take() {
            let w = &name[from..i];
            if (!outer || depth == 0)
                && !NOISE.contains(&w)
                && !w.bytes().all(|b| b.is_ascii_digit())
            {
                out.push(w);
            }
        }
        match c {
            '<' => depth += 1,
            '>' => depth = depth.saturating_sub(1),
            _ => {}
        }
    }
    out
}

/// Whether two names spell one function.
///
/// They do when they share the last word outside every argument list and
/// one name's outer words are all among the other's words
/// (`<std::path::Component as core::cmp::PartialEq>::eq` and
/// `std::path::impl$124::eq`).
///
/// # Arguments
///
/// * `a` / `b` - The names, as [`plain_name`] gives them.
fn same_function(a: &str, b: &str) -> bool {
    let (oa, ob) = (words(a, true), words(b, true));
    let (wa, wb) = (words(a, false), words(b, false));
    oa.last().is_some()
        && oa.last() == ob.last()
        && (ob.iter().all(|w| wa.contains(w)) || oa.iter().all(|w| wb.contains(w)))
}

/// A name as both a PDB and a library spell it: demangled and bare, the
/// 32-bit C decorations and the spellings the two demanglers differ on
/// evened out.
///
/// # Arguments
///
/// * `name` - A name from either side.
fn plain_name(name: &str) -> String {
    let d = borer_engine::search::demangled_name(name);
    let d = if name.starts_with('?') {
        d
    } else {
        let t = d
            .strip_prefix('_')
            .or_else(|| d.strip_prefix('@'))
            .unwrap_or(&d);
        match t.rsplit_once('@') {
            Some((h, n)) if !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()) => h.to_owned(),
            _ => t.to_owned(),
        }
    };
    d.replace("class ", "")
        .replace("struct ", "")
        .replace("__cdecl *", "__cdecl*")
        .replace("__stdcall *", "__stdcall*")
        .replace("unsigned __int64", "uint64_t")
        .replace("__int64", "int64_t")
        .trim_start_matches('_')
        .to_owned()
}

/// Cuts a name for a listing.
///
/// # Arguments
///
/// * `name` - The name.
/// * `n` - Most characters kept.
fn short(name: &str, n: usize) -> String {
    name.chars().take(n).collect()
}

/// Indexes each declared start by the farthest end reached through that start.
///
/// # Arguments
///
/// * `ranges` - Unsorted, possibly nested half-open address ranges.
///
/// # Returns
///
/// The maximum enclosing end at each distinct start, including earlier ranges.
fn declared_ends(ranges: &[(u64, u64)]) -> BTreeMap<u64, u64> {
    let mut ends = BTreeMap::new();
    for &(start, end) in ranges {
        let slot = ends.entry(start).or_insert(end);
        *slot = (*slot).max(end);
    }
    let mut farthest = 0;
    for end in ends.values_mut() {
        farthest = farthest.max(*end);
        *end = farthest;
    }
    ends
}

/// Collects the addresses at which the mapped section can change.
///
/// # Arguments
///
/// * `program` - The scored binary.
///
/// # Returns
///
/// Sorted boundaries, including the image base for mapped headers.
fn section_edges(program: &Program) -> BTreeSet<u64> {
    program
        .sections
        .iter()
        .flat_map(|s| [s.span().start, s.span().end])
        .chain([program.image_base])
        .collect()
}

/// Counts bytes other than int3 in one gap, including unreadable addresses.
///
/// # Arguments
///
/// * `program` - The scored binary.
/// * `edges` - Every section start and end, including overlapping sections.
/// * `lo` - The first address of the gap.
/// * `hi` - The first address after it.
///
/// # Returns
///
/// The number of non-padding or missing bytes in the half-open interval.
fn non_padding(program: &Program, edges: &BTreeSet<u64>, lo: u64, hi: u64) -> u64 {
    if lo >= hi {
        return 0;
    }
    let mut start = lo;
    let mut count = 0;
    for end in edges.range(lo + 1..hi).copied().chain([hi]) {
        let bytes = program
            .read_va_upto(start, saturating_usize(end - start))
            .unwrap_or_default();
        let padding = bytes.iter().filter(|&&b| b == 0xcc).count();
        count += end - start - borer_engine::num::from_usize(padding);
        start = end;
    }
    count
}

/// Scores one binary and prints the report.
///
/// # Errors
///
/// When the binary, the PDB or the pack cannot be read.
fn main() -> Result<(), Box<dyn Error>> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let opts = options(&args)?;
    let program = Program::load(&opts.binary)?;
    let pdb_path = match &opts.pdb {
        Some(p) => p.clone(),
        None => fetch_pdb(&program).ok_or("no PDB given and none fetched")?,
    };
    #[expect(
        clippy::disallowed_methods,
        reason = "the scorer reports how long discovery took"
    )]
    let started = std::time::Instant::now();
    let a = match &opts.pack {
        Some(file) => {
            let text = String::from_utf8(borer_engine::program::read_regular(file, u64::MAX)?)?;
            let (pack, _) = Pack::parse(&text, &file.display().to_string())?;
            Analysis::compute_with(&program, Arc::new(Packs { packs: vec![pack] }))
        }
        None => Analysis::compute(&program),
    };
    let secs = started.elapsed().as_secs_f64();
    let base = program.image_base;
    let exec = |va: u64| program.sections.iter().any(|s| s.executable && s.holds(va));
    let truth: BTreeMap<u64, Truth> = truth(&pdb_path)?
        .into_iter()
        .map(|(rva, t)| (base + u64::from(rva), t))
        .filter(|(va, _)| exec(*va))
        .collect();
    let starts: Vec<u64> = truth.keys().copied().collect();
    let extent = |va: u64| -> u64 {
        match truth.get(&va).and_then(|t| t.size) {
            Some(n) if n > 0 => va + u64::from(n),
            _ => starts
                .get(starts.partition_point(|&s| s <= va))
                .copied()
                .unwrap_or(va + 1),
        }
    };
    let truth_owner = |va: u64| -> Option<u64> {
        let i = starts.partition_point(|&s| s <= va).checked_sub(1)?;
        let s = starts[i];
        (va < extent(s)).then_some(s)
    };
    let found: BTreeMap<u64, &Function> = a
        .functions
        .iter()
        .filter(|f| !matches!(f.funclet.map(|x| x.role), Some(FuncletRole::Except(_))))
        .map(|f| (f.entry, f))
        .collect();
    let mut covered: BTreeMap<u64, (u64, u64)> = BTreeMap::new();
    for f in &a.functions {
        for b in &f.blocks {
            covered.insert(b.start, (b.end, f.entry));
        }
    }
    let owner = |va: u64| -> Option<u64> {
        covered
            .range(..=va)
            .next_back()
            .filter(|(_, (end, _))| va < *end)
            .map(|(_, (_, e))| *e)
    };
    let declared = declared_ends(&program.function_ranges);

    let hit = truth.keys().filter(|va| found.contains_key(va)).count();
    let recall = 100.0 * usize_f64(hit) / usize_f64(truth.len().max(1));
    let precision = 100.0 * usize_f64(hit) / usize_f64(found.len().max(1));
    println!("{}  ({secs:.1}s)", opts.binary.display());
    println!(
        "  truth {} ({} sized), borer {}, matched {hit}",
        truth.len(),
        truth.values().filter(|t| t.size.is_some()).count(),
        found.len()
    );
    println!("  recall {recall:.2}%  precision {precision:.2}%");
    if a.incomplete {
        println!("  INCOMPLETE: the walk's budget ran out");
    }

    let mut misses: BTreeMap<&str, Vec<u64>> = BTreeMap::new();
    for &va in truth.keys() {
        if found.contains_key(&va) {
            continue;
        }
        let size = extent(va) - va;
        let class = match owner(va) {
            Some(_) => "absorbed into another function",
            None if size <= 2 => "undecoded, tiny (<=2 bytes)",
            None if declared.contains_key(&va) => "undecoded, with an exception-table entry",
            None => "undecoded",
        };
        misses.entry(class).or_default().push(va);
    }
    let mut extras: BTreeMap<&str, Vec<u64>> = BTreeMap::new();
    for &va in found.keys() {
        if truth.contains_key(&va) {
            continue;
        }
        let class = match truth_owner(va) {
            Some(s) if truth[&s].size.is_some() => "inside a sized truth function",
            Some(_) => "inside a public's span (may be a static the PDB leaves out)",
            None => "outside every truth function",
        };
        extras.entry(class).or_default().push(va);
    }

    let edges = section_edges(&program);
    let bitness = if program.is_64 { 64 } else { 32 };
    let nop_run = |lo: u64, hi: u64| -> bool {
        let Some(bytes) = program.read_va(lo, saturating_usize(hi - lo)) else {
            return false;
        };
        let mut d = borer_engine::isa::x86::Decoder::with_ip(
            bitness,
            bytes,
            lo,
            borer_engine::isa::x86::DecoderOptions::NONE,
        );
        d.iter().all(|i| {
            matches!(
                i.mnemonic(),
                borer_engine::isa::x86::Mnemonic::Nop | borer_engine::isa::x86::Mnemonic::Int3
            )
        })
    };
    let (mut exact, mut chunked) = (0usize, 0usize);
    let mut shorts: Vec<(u64, u64, u64, u64)> = Vec::new();
    let mut longs: Vec<(u64, u64, u64)> = Vec::new();
    for (&va, t) in &truth {
        let (Some(f), Some(n)) = (found.get(&va), t.size) else {
            continue;
        };
        let end = va + u64::from(n);
        let mut inside: Vec<(u64, u64)> = Vec::new();
        let mut other: Option<u64> = None;
        let mut far = false;
        for b in &f.blocks {
            if b.start >= va && b.start < end {
                inside.push((b.start, b.end.min(end)));
            } else {
                match truth_owner(b.start) {
                    Some(o) if o != va && truth[&o].size.is_some() => other = other.or(Some(o)),
                    _ => far = true,
                }
            }
        }
        inside.sort_unstable();
        let mut cur = va;
        let mut missing = 0u64;
        let mut first_gap: Option<u64> = None;
        for (lo, hi) in inside {
            if lo > cur && !nop_run(cur, lo) {
                let m = non_padding(&program, &edges, cur, lo);
                if m > 0 {
                    first_gap = first_gap.or(Some(cur));
                }
                missing += m;
            }
            cur = cur.max(hi);
        }
        let has_switch = f
            .blocks
            .iter()
            .any(|b| b.term == BlockTerm::Indirect && !b.successors.is_empty());
        if !has_switch {
            let m = non_padding(&program, &edges, cur, end);
            if m > 0 {
                first_gap = first_gap.or(Some(cur));
            }
            missing += m;
        }
        if let Some(o) = other {
            longs.push((va, o, end));
        } else if missing > 0 {
            shorts.push((va, missing, first_gap.unwrap_or(cur), end));
        } else {
            exact += 1;
        }
        chunked += usize::from(far);
    }
    let sized = exact + shorts.len() + longs.len();
    if sized > 0 {
        println!(
            "  boundaries over {sized} sized: exact {:.2}%, short {}, enters another {} (with far chunks {chunked})",
            100.0 * usize_f64(exact) / usize_f64(sized),
            shorts.len(),
            longs.len()
        );
    }
    for (class, v) in &misses {
        println!("  MISS {class}: {}", v.len());
        for va in v.iter().take(opts.samples) {
            let into = owner(*va).map_or_default(|e| format!(" in {e:#x}"));
            println!(
                "      {va:#x} +{} {}{into}",
                extent(*va) - va,
                short(&truth[va].name, 60)
            );
        }
    }
    if !found.is_empty() {
        let (mut begins, mut inside, mut undeclared) = (0, 0, 0);
        for &va in found.keys().filter(|va| !truth.contains_key(va)) {
            if declared.contains_key(&va) {
                begins += 1;
            } else if declared
                .range(..va)
                .next_back()
                .is_some_and(|(_, &end)| va < end)
            {
                inside += 1;
            } else {
                undeclared += 1;
            }
        }
        println!(
            "  extras by the exception table: {begins} begin a declared function, {inside} inside one, {undeclared} undeclared (leaf or chunk)"
        );
    }
    for (class, v) in &extras {
        println!("  EXTRA {class}: {}", v.len());
        for va in v.iter().take(opts.samples) {
            let inside = truth_owner(*va)
                .map_or_default(|s| format!(" in {s:#x} {}", short(&truth[&s].name, 50)));
            println!("      {va:#x}{inside}");
        }
    }
    if opts.bounds {
        for (va, missing, from, end) in shorts.iter().take(opts.samples) {
            println!(
                "  SHORT {va:#x} missing {missing} bytes from {from:#x} of ..{end:#x} {}",
                short(&truth[va].name, 60)
            );
        }
        for (va, o, end) in longs.iter().take(opts.samples) {
            println!(
                "  ENTERS {va:#x} (..{end:#x}) enters {o:#x} {} / {}",
                short(&truth[va].name, 40),
                short(&truth[o].name, 40)
            );
        }
    }
    for &va in &opts.probe {
        let t = truth_owner(va).map_or_else(
            || "none".to_owned(),
            |s| format!("{s:#x}+{} {}", extent(s) - s, short(&truth[&s].name, 60)),
        );
        let b = owner(va).map_or_else(|| "none".to_owned(), |e| format!("{e:#x}"));
        println!("  PROBE {va:#x}: truth {t}; borer {b}");
    }
    if opts.pack.is_some() || a.library_names.shipped > 0 {
        let (mut right, mut spelled, mut wrong) = (0, 0, 0);
        for f in a
            .functions
            .iter()
            .filter(|f| f.name_source == NameSource::Library)
        {
            let got = plain_name(f.name.as_deref().unwrap_or(""));
            let aliases: Vec<&String> = truth
                .get(&f.entry)
                .map_or_default(|t| t.aliases.iter().collect());
            if aliases.iter().any(|w| plain_name(w) == got) {
                right += 1;
            } else if aliases.iter().any(|w| same_function(&plain_name(w), &got)) {
                spelled += 1;
            } else {
                wrong += 1;
                if wrong <= opts.samples {
                    let want: Vec<String> = aliases.iter().map(|w| plain_name(w)).collect();
                    println!(
                        "  LIBRARY NAME {:#x}: {got}, the PDB says {}",
                        f.entry,
                        if want.is_empty() {
                            "nothing".to_owned()
                        } else {
                            want.join(" | ")
                        }
                    );
                }
            }
        }
        let shipped: BTreeSet<&str> = borer_engine::libsets::for_program(&program)
            .into_iter()
            .flat_map(|(_, set)| set.iter().map(|f| f.name.as_str()))
            .collect();
        let known: Vec<u64> = truth
            .iter()
            .filter(|(_, t)| t.aliases.iter().any(|n| shipped.contains(n.as_str())))
            .map(|(va, _)| *va)
            .collect();
        let found = known
            .iter()
            .filter(|va| {
                a.function(**va)
                    .is_some_and(|f| f.entry == **va && f.name_source == NameSource::Library)
            })
            .count();
        println!(
            "  shipped sets: the PDB names {} functions a shipped set holds, {found} of them named by it",
            known.len()
        );
        println!(
            "  library names: {right} as the PDB has them, {spelled} spelled otherwise, {wrong} differ; {}",
            borer_engine::analysis::libnames::library_names_tsv(&a.library_names).trim()
        );
    }
    Ok(())
}

/// Checks nested declarations, duplicate starts, section crossings and holes.
///
/// # Panics
///
/// If the index loses the longest containing function or a gap count changes.
#[test]
fn score_keeps_overlaps_and_unmapped_bytes() {
    use borer_engine::program::{Arch, Section};
    let ends = declared_ends(&[(7, 8), (2, 15), (2, 6), (19, 20)]);
    assert_eq!(ends.values().copied().collect::<Vec<_>>(), [15, 15, 20]);
    let program = Program::raw(
        vec![0xcc, 1, 0xcc, 0xcc],
        Arch::X86_64,
        0,
        None,
        vec![
            Section::mapped(".a", 16, 0, 2, false, true),
            Section::mapped(".b", 19, 2, 2, false, true),
        ],
    );
    let edges = section_edges(&program);
    assert_eq!(non_padding(&program, &edges, 16, 21), 2);
    assert_eq!(non_padding(&program, &edges, 21, 20), 0);
}
