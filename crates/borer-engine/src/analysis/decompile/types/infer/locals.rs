//! Stack-local type refinement: `bool` for 0/1 flags and library pointers
//! (`char*`, `FILE*`, `struct group*`, `struct passwd*`) from call uses and
//! assigned results.

use super::super::super::evidence::whole_read;
use super::super::super::lexer::{Lex, Line, lex};
use super::super::*;
use super::{FOLLOW_MAX, Slot, bit_operand, call_is_whole, cast_before, known_slot, sole_rhs};
use crate::analysis::typelib;
use crate::program::BinaryFormat;
use std::cell::OnceCell;

/// Retypes stack locals whose uses prove them `bool` or a library pointer
/// (`char*`, `FILE*`, `struct group*`, `struct passwd*`).
///
/// # Arguments
///
/// * `lines` - The function's lines, rewritten in place.
///
/// # Returns
///
/// Whether any local declaration changed.
pub(in crate::analysis::decompile) fn refine_locals(lines: &mut Vec<String>) -> bool {
    let mut ptrs = Pointers::default();
    let mut arrays: Vec<(String, u64)> = Vec::new();
    let mut word_lines: Vec<Vec<usize>> = Vec::new();
    let mut bools: Vec<String> = Vec::new();
    let index = LocalLines::of(lines);
    let definers = Definers::new(lines);
    for (kind, name) in declared_locals(lines) {
        let at = index.on(lines, name);
        match kind {
            Declared::Word => {
                if let Some(ty) = local_api_pointer(&definers, &at, name) {
                    ptrs.push(name, ty);
                } else if let Some(span) = byte_buffer_local_span(lines, &index, &at, name) {
                    arrays.push((name.to_owned(), span));
                }
                word_lines.push(at);
            }
            Declared::Flag => {
                if is_bool_local(lines, &at, name) {
                    bools.push(name.to_owned());
                }
            }
        }
    }
    let sig_changed = propagate_char_ptr_params(lines, &ptrs.found);
    copied_pointers(lines, word_lines, &mut ptrs, &arrays, sig_changed);
    if ptrs.found.is_empty() && arrays.is_empty() && bools.is_empty() {
        return sig_changed;
    }
    rewrite_local_declarations(lines, &ptrs.found, &arrays, &bools);
    true
}

/// What a declared stack local may be retyped to.
#[derive(Debug, Clone, Copy)]
enum Declared {
    /// A machine word, which may hold a library pointer or a byte buffer.
    Word,
    /// A byte, which may be a `bool`.
    Flag,
}

/// The declared types [`refine_locals`] retypes, each with the space
/// before the names, and what each may become.
const DECLARED: [(&str, Declared); 3] = [
    ("uint64_t ", Declared::Word),
    ("uint32_t ", Declared::Word),
    ("uint8_t ", Declared::Flag),
];

/// Returns the stack locals the declarations of `lines` give a type of
/// [`DECLARED`], each with what it may become, in the order declared.
///
/// # Arguments
///
/// * `lines` - The function's lines.
fn declared_locals(lines: &[String]) -> impl Iterator<Item = (Declared, &str)> {
    lines
        .iter()
        .filter(|l| !l.contains("//"))
        .filter_map(|l| {
            DECLARED
                .iter()
                .find_map(|&(ty, kind)| Some((kind, l.strip_prefix(ty)?.strip_suffix(';')?)))
        })
        .flat_map(|(kind, names)| names.split(", ").map(move |name| (kind, name.trim())))
        .filter(|(_, name)| name.starts_with("local_"))
}

/// Stack locals resolved to library pointer types.
#[derive(Debug, Default)]
struct Pointers {
    /// Each local with its type, in the order found, which is the order
    /// their new declarations are written in.
    found: Vec<(String, &'static str)>,
    /// The type each local was first found to have.
    by_name: BTreeMap<String, &'static str>,
}

impl Pointers {
    /// Adds a local of a library pointer type.
    ///
    /// # Arguments
    ///
    /// * `name` - The local.
    /// * `ty` - Its type.
    fn push(&mut self, name: &str, ty: &'static str) {
        self.found.push((name.to_owned(), ty));
        self.by_name.entry(name.to_owned()).or_insert(ty);
    }

    /// Returns the type a local was found to have.
    ///
    /// # Arguments
    ///
    /// * `name` - A variable.
    ///
    /// # Returns
    ///
    /// The type, or `None` when `name` was not found a pointer.
    fn get(&self, name: &str) -> Option<&'static str> {
        self.by_name.get(name).copied()
    }
}

/// Types the stack word locals a copy of a typed local gives a library
/// pointer type, until no local takes a new type.
///
/// A local copied from a local not typed yet waits. Once every answer
/// that waits for nothing is in, a round decides the waiting locals
/// together, against what is typed when it starts: a copy from a local
/// that does not wait reads as no type, and a copy from a local that
/// still waits keeps the local waiting. What a round types wakes the
/// locals that read it; a local it leaves untyped frees those waiting
/// for it alone. A round reads only the locals that were woken or freed
/// since the last, so each round costs what it changes, and locals that
/// wait for each other stay words. So the types never depend on the
/// order the locals are declared in, and a local copied from two locals
/// of different types stays a word, however its copies pass through
/// other waiting locals.
///
/// A local is read again only once a name one of its readings looked up
/// ([`local_copy_pointer`]'s `reads`) is typed, and one that waits only
/// once every local it waits for is, so a chain of copies costs a
/// reading per link, in any order, and a local copied from every link
/// two in all.
///
/// # Arguments
///
/// * `lines` - The function, its signature already retyped.
/// * `word_lines` - The lines that hold each [`Declared::Word`] local
///   ([`LocalLines::on`]), in the order declared.
/// * `ptrs` - The locals typed so far, extended in place.
/// * `arrays` - The locals typed as byte buffers, which keep that type.
/// * `sig_changed` - Whether the signature was retyped, so a library
///   call's result may type a local it did not before.
fn copied_pointers(
    lines: &[String],
    word_lines: Vec<Vec<usize>>,
    ptrs: &mut Pointers,
    arrays: &[(String, u64)],
    sig_changed: bool,
) {
    let definers = Definers::new(lines);
    let buffers: BTreeSet<&str> = arrays.iter().map(|(n, _)| n.as_str()).collect();
    let words: Vec<WordLocal<'_>> = declared_locals(lines)
        .filter_map(|(kind, name)| match kind {
            Declared::Word => Some(name),
            Declared::Flag => None,
        })
        .zip(word_lines)
        .filter(|(name, _)| !buffers.contains(name))
        .map(|(name, at)| WordLocal {
            name,
            at,
            api: None,
            stale: true,
            waits: false,
            waits_on: BTreeSet::new(),
            blocked: false,
        })
        .collect();
    let mut list = Worklist {
        definers: &definers,
        candidates: words.iter().map(|w| w.name).collect(),
        words,
        readers: BTreeMap::new(),
        sig_changed,
    };
    loop {
        while list.words.iter().any(|w| w.stale) {
            for k in 0..list.words.len() {
                let Some(word) = list.words.get_mut(k).filter(|w| w.stale) else {
                    continue;
                };
                word.stale = false;
                word.blocked = false;
                let (name, waited) = (word.name, word.waits);
                if ptrs.get(name).is_none() {
                    let ty = list.read(k, ptrs, Round::Strict);
                    let left = waited && list.words.get(k).is_some_and(|w| !w.waits);
                    if ty.is_some() || left {
                        list.settle(ptrs, k, ty);
                    }
                }
            }
        }
        let waiting: BTreeSet<&str> = (list.words.iter())
            .filter(|w| w.waits && ptrs.get(w.name).is_none())
            .map(|w| w.name)
            .collect();
        let fresh: Vec<usize> = (list.words.iter().enumerate())
            .filter(|(_, w)| !w.blocked && waiting.contains(w.name))
            .map(|(k, _)| k)
            .collect();
        let mut decided = Vec::new();
        for k in fresh {
            let ty = list.read(k, ptrs, Round::Decide(&waiting));
            if let Some(w) = list.words.get_mut(k) {
                w.blocked = w.waits;
                if !w.waits {
                    decided.push((k, ty));
                }
            }
        }
        if decided.is_empty() {
            break;
        }
        for (k, ty) in decided {
            list.settle(ptrs, k, ty);
        }
    }
}

/// The stack word locals [`copied_pointers`] reads, with who reads whom.
struct Worklist<'d, 'a> {
    /// The function, with what declares or defines each name.
    definers: &'d Definers<'a>,
    /// The names of `words`, which a copy may wait for.
    candidates: BTreeSet<&'a str>,
    /// Each local in declaration order.
    words: Vec<WordLocal<'a>>,
    /// Each local of `candidates` with the locals whose readings looked it
    /// up while it was untyped, by index into `words`.
    readers: BTreeMap<&'a str, BTreeSet<usize>>,
    /// Whether the signature was retyped.
    sig_changed: bool,
}

impl Worklist<'_, '_> {
    /// Returns the type a local's copies give it, or its library call
    /// use when they give none.
    ///
    /// # Arguments
    ///
    /// * `k` - The local, by index into `words`.
    /// * `ptrs` - The locals typed so far.
    /// * `round` - The locals a copy waits for while untyped.
    ///
    /// # Returns
    ///
    /// The type, or `None` when it has none or waits.
    fn read(&mut self, k: usize, ptrs: &Pointers, round: Round<'_, '_>) -> Option<&'static str> {
        let definers = self.definers;
        let sig_changed = self.sig_changed;
        let waiting = match round {
            Round::Strict => &self.candidates,
            Round::Decide(waiting) => waiting,
        };
        let word = self.words.get_mut(k)?;
        let mut reads = Vec::new();
        let copied = local_copy_pointer(definers, &word.at, word.name, ptrs, waiting, &mut reads);
        word.waits = copied.is_err();
        word.waits_on.clear();
        for (read, link) in reads {
            if ptrs.get(read).is_some() || !self.candidates.contains(read) {
                continue;
            }
            self.readers.entry(read).or_default().insert(k);
            if word.waits && matches!(link, Link::Source) && waiting.contains(read) {
                word.waits_on.insert(read);
            }
        }
        copied.ok()?.or_else(|| {
            *word.api.get_or_insert_with(|| {
                sig_changed
                    .then(|| local_api_pointer(definers, &word.at, word.name))
                    .flatten()
            })
        })
    }

    /// Settles a local that stopped waiting: types it, or frees the
    /// locals a round found waiting for it alone.
    ///
    /// # Arguments
    ///
    /// * `ptrs` - The locals typed so far, extended in place.
    /// * `k` - The local, by index into `words`.
    /// * `ty` - The type its reading gave it, if any.
    fn settle(&mut self, ptrs: &mut Pointers, k: usize, ty: Option<&'static str>) {
        let Some(name) = self.words.get(k).map(|w| w.name) else {
            return;
        };
        match ty {
            Some(ty) if ptrs.get(name).is_none() => self.type_word(ptrs, name, ty),
            Some(_) => {}
            None => {
                for &reader in self.readers.get(name).into_iter().flatten() {
                    if let Some(w) = self.words.get_mut(reader)
                        && w.blocked
                        && w.waits_on.remove(name)
                    {
                        w.blocked = !w.waits_on.is_empty();
                    }
                }
            }
        }
    }

    /// Types a local and marks the locals that read it to be read again,
    /// save one still waiting for another local.
    ///
    /// # Arguments
    ///
    /// * `ptrs` - The locals typed so far, extended in place.
    /// * `name` - The local.
    /// * `ty` - Its type.
    fn type_word(&mut self, ptrs: &mut Pointers, name: &str, ty: &'static str) {
        ptrs.push(name, ty);
        for &reader in self.readers.get(name).into_iter().flatten() {
            if let Some(w) = self.words.get_mut(reader) {
                let still_waits = w.waits_on.remove(name) && !w.waits_on.is_empty();
                w.stale |= !still_waits;
            }
        }
    }
}

/// A stack word local [`copied_pointers`] may type.
struct WordLocal<'a> {
    /// The local's name.
    name: &'a str,
    /// The lines that hold it ([`LocalLines::on`]).
    at: Vec<usize>,
    /// The type a library call's use gives it, once read.
    api: Option<Option<&'static str>>,
    /// Whether a name one of its readings looked up was typed since, or
    /// it was never read.
    stale: bool,
    /// Whether its last reading waited for a local not typed yet.
    waits: bool,
    /// The locals its last reading waited for that are not typed yet.
    waits_on: BTreeSet<&'a str>,
    /// Whether a round read it waiting for a local that round left
    /// waiting, so it is not read again until that local is settled.
    blocked: bool,
}

/// Which untyped locals a reading by [`Worklist::read`] waits for.
#[derive(Debug, Clone, Copy)]
enum Round<'r, 'a> {
    /// Every candidate, while answers that wait for nothing come in.
    Strict,
    /// Only these, once no answer that waits for nothing is left.
    Decide(&'r BTreeSet<&'a str>),
}

/// How a local looked up by [`local_copy_pointer`] relates to the local
/// it reads.
#[derive(Debug, Clone, Copy)]
enum Link {
    /// The local is copied from it, or written in the same chain.
    Source,
    /// It is copied from the local.
    Target,
}

/// A copy's source that may yet be typed, which the copy waits for.
#[derive(Debug)]
struct Waits;

/// Where the stack locals of a text appear, read once for all of them.
///
/// [`refine_locals`] reads every line that names each `local_` variable,
/// which a scan of the whole text for each found at the cost of the text
/// times its locals. Every line holding the text `local_x` holds it as
/// the start of a run of identifier characters after a `local_`, so the
/// lines of every such run beginning with `local_x` are all the lines that
/// hold it, words or not.
#[derive(Debug, Default)]
struct LocalLines {
    /// Each run of identifier characters starting at a `local_`, with the
    /// lines it is on, ascending.
    runs: BTreeMap<String, Vec<usize>>,
    /// The frame offset of each `local_<hex>` the declarations declare,
    /// ascending.
    declared: Vec<i64>,
}

impl LocalLines {
    /// Indexes a text.
    ///
    /// # Arguments
    ///
    /// * `lines` - The function, header lines included.
    fn of(lines: &[String]) -> Self {
        let mut index = Self::default();
        for (k, line) in lines.iter().enumerate() {
            for (at, _) in line.match_indices("local_") {
                let rest = line.get(at..).unwrap_or_default();
                let end = rest.find(|c: char| !is_ident_char(c)).unwrap_or(rest.len());
                let on = index
                    .runs
                    .entry(rest.get(..end).unwrap_or(rest).to_owned())
                    .or_default();
                if on.last() != Some(&k) {
                    on.push(k);
                }
            }
        }
        index.declared = lines
            .iter()
            .filter(|l| is_declaration(l))
            .flat_map(|l| {
                l.trim_end_matches(';')
                    .split_once(' ')
                    .map_or("", |(_, names)| names)
                    .split(", ")
                    .filter_map(|n| {
                        n.trim()
                            .trim_start_matches('*')
                            .split('[')
                            .next()
                            .and_then(local_depth)
                    })
            })
            .collect();
        index.declared.sort_unstable();
        index
    }

    /// The lines that hold `name` anywhere in their text.
    ///
    /// # Arguments
    ///
    /// * `lines` - The lines indexed.
    /// * `name` - A variable's name.
    ///
    /// # Returns
    ///
    /// Their indices, ascending; every line's when `name` is not a
    /// `local_` identifier.
    fn on(&self, lines: &[String], name: &str) -> Vec<usize> {
        if !name.starts_with("local_") || !name.chars().all(is_ident_char) {
            return (0..lines.len()).collect();
        }
        let mut at: Vec<usize> = self
            .runs
            .range::<str, _>((std::ops::Bound::Included(name), std::ops::Bound::Unbounded))
            .take_while(|(run, _)| run.starts_with(name))
            .flat_map(|(_, on)| on.iter().copied())
            .collect();
        at.sort_unstable();
        at.dedup();
        at
    }
}

/// What declares or defines the names of a function's lines, read the
/// first time a reader asks, once for every name rather than once per
/// name.
///
/// Its readers are [`classify_rhs`] and [`classify_ident_rhs`], which
/// follow an assigned value to what declares it, and [`known_slot`],
/// which follows a format argument. It borrows the lines, so they cannot
/// change while it is alive.
#[derive(Debug)]
struct Definers<'a> {
    /// The lines, with the lines each word is on.
    text: IndexedLines<'a>,
    /// The identifiers a located declaration (`char *optarg; // @...`)
    /// types `char *`, once read.
    char_globals: OnceCell<BTreeSet<String>>,
    /// The text after `// signature: ` of each signature line, in order,
    /// once read.
    signatures: OnceCell<Vec<&'a str>>,
}

impl<'a> Definers<'a> {
    /// Returns a function's definers, none read yet.
    ///
    /// # Arguments
    ///
    /// * `lines` - The function, header lines included.
    fn new(lines: &'a [String]) -> Self {
        Self {
            text: IndexedLines::new(lines),
            char_globals: OnceCell::new(),
            signatures: OnceCell::new(),
        }
    }

    /// Returns the function's lines.
    ///
    /// # Returns
    ///
    /// The lines, header lines included.
    fn lines(&self) -> &'a [String] {
        self.text.lines()
    }

    /// Tells whether a located declaration types `name` `char *`.
    ///
    /// # Arguments
    ///
    /// * `name` - An identifier.
    fn char_global(&self, name: &str) -> bool {
        self.char_globals
            .get_or_init(|| {
                self.lines()
                    .iter()
                    .filter_map(|l| {
                        let (code, note) = l.split_once(" //")?;
                        let code: String = code
                            .trim()
                            .trim_start_matches("extern ")
                            .split_whitespace()
                            .collect();
                        let name = code.strip_prefix("char*")?.strip_suffix(';')?;
                        (is_ident(name) && note.trim_start().starts_with('@'))
                            .then(|| name.to_owned())
                    })
                    .collect()
            })
            .contains(name)
    }

    /// Returns the text after `// signature: ` of each signature line, in
    /// order.
    ///
    /// # Returns
    ///
    /// The signatures, read the first time.
    fn signatures(&self) -> &[&'a str] {
        self.signatures.get_or_init(|| {
            self.lines()
                .iter()
                .filter_map(|l| l.strip_prefix("// signature: "))
                .collect()
        })
    }
}

/// Replaces refined local variable names in declaration lines and splices their
/// new declarations directly after the last modified declaration line.
fn rewrite_local_declarations(
    lines: &mut Vec<String>,
    ptrs: &[(String, &'static str)],
    arrays: &[(String, u64)],
    bools: &[String],
) {
    let taken: BTreeSet<&str> = ptrs
        .iter()
        .map(|(n, _)| n.as_str())
        .chain(arrays.iter().map(|(n, _)| n.as_str()))
        .chain(bools.iter().map(String::as_str))
        .collect();
    let mut at = None;
    for (i, line) in lines.iter_mut().enumerate() {
        if line.contains("//") {
            continue;
        }
        let Some((ty, rest)) = DECLARED
            .iter()
            .find_map(|&(t, _)| Some((t.trim_end(), line.strip_prefix(t)?.strip_suffix(';')?)))
        else {
            continue;
        };
        let all: Vec<&str> = rest.split(", ").map(str::trim).collect();
        let kept: Vec<&str> = all.iter().copied().filter(|n| !taken.contains(n)).collect();
        if kept.len() != all.len() {
            *line = if kept.is_empty() {
                String::from("\u{0}")
            } else {
                format!("{ty} {};", kept.join(", "))
            };
            at = Some(i);
        }
    }
    if let Some(i) = at {
        let mut added: Vec<String> = ptrs
            .iter()
            .map(|(name, ty)| {
                ty.strip_suffix(" *")
                    .map_or_else(|| format!("{ty} {name};"), |b| format!("{b} *{name};"))
            })
            .chain(
                arrays
                    .iter()
                    .map(|(name, span)| format!("uint8_t {name}[{span}];")),
            )
            .collect();
        if !bools.is_empty() {
            added.push(format!("bool {};", bools.join(", ")));
        }
        lines.splice(i + 1..i + 1, added);
    }
    lines.retain(|l| l != "\u{0}");
}

/// Retypes an untyped word parameter in `// signature:` to `char *` when it is
/// copied into a `char*` stack local and only used in byte-offset sums.
fn propagate_char_ptr_params(lines: &mut [String], ptrs: &[(String, &'static str)]) -> bool {
    let Some(sig_idx) = lines.iter().position(|l| l.starts_with("// signature: ")) else {
        return false;
    };
    let mut changed = false;
    for (local, ty) in ptrs {
        if *ty != "char*" {
            continue;
        }
        let prefix = format!("{local} = ");
        let Some(param) = lines.iter().find_map(|l| {
            let p = l.trim().strip_prefix(&prefix)?.strip_suffix(';')?;
            is_param_name(p).then(|| p.to_owned())
        }) else {
            continue;
        };
        if assigned_values(&*lines, &param) > 0 {
            continue;
        }
        let copy_stmt = format!("{local} = {param};");
        let valid_uses = lines
            .iter()
            .filter(|l| !l.starts_with("//") && !is_declaration(l))
            .all(|l| {
                if l.trim() == copy_stmt {
                    return true;
                }
                word_positions(l, &param).into_iter().all(|at| {
                    let head = l.get(..at).unwrap_or("");
                    let tail = l.get(at + param.len()..).unwrap_or("");
                    cast_before(head).is_none()
                        && (head.ends_with(" + ") || tail.starts_with(" + "))
                })
            });
        if !valid_uses {
            continue;
        }
        for suf in [",", ")"] {
            let old = format!("uint64_t {param}{suf}");
            if lines[sig_idx].contains(&old) {
                lines[sig_idx] = lines[sig_idx].replace(&old, &format!("char *{param}{suf}"));
                changed = true;
            }
        }
    }
    changed
}

/// Returns the stack byte span of `name` when it is an address-only stack buffer
/// passed to a call alongside a buffer length fitting its stack span.
fn byte_buffer_local_span(
    lines: &[String],
    index: &LocalLines,
    at: &[usize],
    name: &str,
) -> Option<u64> {
    let base = local_depth(name)?;
    let below = index.declared.partition_point(|&d| d < base);
    let top = below
        .checked_sub(1)
        .and_then(|k| index.declared.get(k))
        .copied()
        .unwrap_or(0);
    let span = u64::try_from(base.saturating_sub(top)).ok()?;
    if span < 16 {
        return None;
    }
    let mut sized_call = false;
    let mut seen = false;
    for line in at
        .iter()
        .filter_map(|&k| lines.get(k))
        .filter(|l| !l.starts_with("//") && !is_declaration(l))
    {
        for at in word_positions(line, name) {
            seen = true;
            let head = line.get(..at).unwrap_or("");
            let tail = line.get(at + name.len()..).unwrap_or("");
            let before_amp = head.strip_suffix('&')?;
            if !(before_amp.ends_with('(') || before_amp.ends_with(", "))
                || !(tail.starts_with(", ") || tail.starts_with(')'))
            {
                return None;
            }
            if let Some(arg) = tail
                .strip_prefix(", ")
                .and_then(|r| r.split([',', ')']).next())
                && let Some(n) = parse_const(arg.trim())
                && (16..=span).contains(&n)
            {
                sized_call = true;
            }
        }
    }
    (seen && sized_call).then_some(span)
}

/// The library pointer type (`char*`, `FILE*`, `struct group*`,
/// `struct passwd*`) a stack slot's call arguments or assigned call
/// results agree on, when every other use hands the value on whole.
///
/// # Arguments
///
/// * `definers` - The function, header lines included, with what
///   declares or defines each name.
/// * `at` - The lines that hold `name` ([`LocalLines::on`]).
/// * `name` - The stack local's name.
fn local_api_pointer(definers: &Definers<'_>, at: &[usize], name: &str) -> Option<&'static str> {
    let lines = definers.lines();
    let mut found: Option<&'static str> = None;
    let mut byte_step = false;
    let amp = format!("&{name}");
    let on = || at.iter().filter_map(|&k| Some((k, lines.get(k)?)));
    for (_, line) in on().filter(|(_, l)| !l.starts_with("//")) {
        if line.contains(&amp) {
            return None;
        }
    }
    for (before, line) in on().filter(|(_, l)| !l.starts_with("//") && !is_declaration(l)) {
        let chain = chain_write(line, name);
        if let Some((value, _)) = chain
            && !check_chain_write(definers, name, value, before, &mut found, &mut byte_step)
        {
            return None;
        }
        for part in header_parts(line.trim()) {
            if let Some((lhs, rhs)) = part.split_once(" = ")
                && lhs.trim() == name
                && !check_chain_write(
                    definers,
                    name,
                    rhs.trim(),
                    before,
                    &mut found,
                    &mut byte_step,
                )
            {
                return None;
            }
        }
        for at in word_positions(line, name) {
            let head = line.get(..at).unwrap_or("");
            let tail = line.get(at + name.len()..).unwrap_or("");
            if chain.is_some() && (tail.starts_with(" = ") || head.ends_with(" = ")) {
                continue;
            }
            if (head.trim_end().ends_with("for (") || head.ends_with("; "))
                && tail.starts_with(" = ")
            {
                continue;
            }
            if !check_pointer_read(
                definers,
                line,
                at,
                before,
                head,
                tail,
                &mut found,
                &mut byte_step,
            ) {
                return None;
            }
        }
    }
    if found.is_none()
        && byte_step
        && on().any(|(_, l)| {
            !l.starts_with("//")
                && (l.contains(&format!("*(uint8_t*){name}"))
                    || l.contains(&format!("*(int8_t*){name}")))
        })
    {
        found = Some("char*");
    }
    found.filter(|&f| !byte_step || f == "char*")
}

/// Checks that a read or step of `name` at byte `at` in `line` is compatible
/// with a library pointer type (`char*` or `FILE*`).
///
/// # Arguments
///
/// * `definers` - The function, header lines included, with what
///   declares or defines each name.
/// * `line` - The line containing the occurrence.
/// * `at` - Byte offset of `name` in `line`.
/// * `before` - Line index of `line`.
/// * `head` - Prefix of `line` before `at`.
/// * `tail` - Suffix of `line` after `name`.
/// * `found` - Pointer type agreed on so far.
/// * `byte_step` - Set when the occurrence steps by bytes or dereferences a byte.
#[expect(
    clippy::too_many_arguments,
    reason = "borrows the scan state of the enclosing line loop"
)]
fn check_pointer_read(
    definers: &Definers<'_>,
    line: &str,
    at: usize,
    before: usize,
    head: &str,
    tail: &str,
    found: &mut Option<&'static str>,
    byte_step: &mut bool,
) -> bool {
    if head.ends_with(" = ") && (tail.starts_with(" + ") || tail.starts_with(" - ")) {
        *byte_step = true;
        return true;
    }
    if (head.ends_with("*(uint8_t*)(") || head.ends_with("*(int8_t*)("))
        && (tail.starts_with(" + ") || tail.starts_with(" - "))
    {
        *byte_step = true;
        return true;
    }
    if head.trim().is_empty()
        && let Some(rest) = tail.strip_prefix(" += ")
        && let Some(rhs) = rest.trim().strip_suffix(';')
        && is_step(rhs)
    {
        *byte_step = true;
        return true;
    }
    if head.ends_with("*(uint8_t*)") || head.ends_with("*(int8_t*)") {
        *byte_step = true;
        return true;
    }
    if tail
        .strip_prefix(" - ")
        .and_then(|r| r.split([';', ')', ',']).next())
        .is_some_and(|rhs| is_ident(rhs.trim()))
        || head
            .strip_suffix(" - ")
            .and_then(|h| h.rsplit(['(', ',', ' ']).next())
            .is_some_and(|lhs| is_ident(lhs.trim()))
    {
        *byte_step = true;
        return true;
    }
    if cast_before(head).is_some()
        || [" = ", " += ", " -= ", " |= ", " &= ", " ^= ", "++", "--"]
            .iter()
            .any(|op| tail.starts_with(op))
    {
        return false;
    }
    match known_slot(&definers.text, line, at, before) {
        Some(Slot::Narrow(_)) => false,
        Some(Slot::Pointer(t)) => {
            let mapped = match t.as_str() {
                "char *" => "char*",
                "FILE *" => "FILE*",
                _ => return false,
            };
            agrees(found, mapped)
        }
        Some(Slot::Other) | None => {
            let l = Line {
                text: line,
                toks: lex(line),
            };
            let Some(k) = l.toks.iter().position(|t| t.at == at) else {
                return false;
            };
            !bit_operand(&l, k) && whole_read(&l, k)
        }
    }
}

/// Checks the right-hand side of a chain write to `name`, updating `found`
/// and `byte_step`.
///
/// # Arguments
///
/// * `definers` - The function, header lines included, with what
///   declares or defines each name.
/// * `name` - The stack local's name.
/// * `rhs` - The right-hand side of the assignment.
/// * `before` - The line index of the assignment.
/// * `found` - The pointer type found so far.
/// * `byte_step` - Set when `rhs` steps from `name`.
fn check_chain_write(
    definers: &Definers<'_>,
    name: &str,
    rhs: &str,
    before: usize,
    found: &mut Option<&'static str>,
    byte_step: &mut bool,
) -> bool {
    if let Some(rest) = rhs
        .strip_prefix(&format!("{name} + "))
        .or_else(|| rhs.strip_prefix(&format!("{name} - ")))
        && is_step(rest.trim())
    {
        *byte_step = true;
        return true;
    }
    match classify_rhs(definers, rhs, 0, before) {
        RhsType::Known(ty) => agrees(found, ty),
        RhsType::Neutral => true,
        RhsType::NonPointer => false,
    }
}

/// How an assigned right-hand side relates to a library pointer type.
enum RhsType {
    /// A known library pointer (`"char*"`, `"FILE*"` or a tagged struct's,
    /// `"struct passwd *"`).
    Known(&'static str),
    /// A null constant, unknown call, or untyped identifier compatible with a pointer.
    Neutral,
    /// A non-pointer expression (integer call result, comparison, arithmetic, etc.).
    NonPointer,
}

/// The library pointer classification of an assigned right-hand side.
///
/// # Arguments
///
/// * `definers` - The function, header lines included, with what
///   declares or defines each name.
/// * `rhs` - The right-hand side of an assignment.
/// * `depth` - Assignments already followed. Stops at [`FOLLOW_MAX`]: an
///   indexed base steps 2 at once.
/// * `before` - The line index of the assignment.
fn classify_rhs(definers: &Definers<'_>, rhs: &str, depth: u8, before: usize) -> RhsType {
    if depth >= FOLLOW_MAX {
        return RhsType::NonPointer;
    }
    let rhs = rhs.trim();
    if matches!(rhs, "0" | "NULL" | "nullptr") {
        return RhsType::Neutral;
    }
    let l = Line {
        text: rhs,
        toks: lex(rhs),
    };
    if l.toks.len() == 1
        && l.toks[0].lex == Lex::Literal
        && rhs.starts_with('"')
        && rhs.ends_with('"')
    {
        return RhsType::Known("char*");
    }
    if is_ident(rhs) {
        return classify_ident_rhs(definers, rhs, depth, before);
    }
    if let Some(param) = rhs
        .strip_suffix("->field_0x0")
        .or_else(|| rhs.strip_prefix('*'))
        .filter(|p| is_ident(p))
        && definers.signatures().iter().any(|sig| {
            sig.split(['(', ',', ')'])
                .map(str::trim)
                .any(|p| p == format!("char **{param}") || p == format!("const char **{param}"))
        })
    {
        return RhsType::Known("char*");
    }
    if let Some(base) = rhs
        .strip_prefix("((uint64_t*)")
        .and_then(|r| r.split_once(")["))
        .map(|(b, _)| b)
        .filter(|b| is_ident(b) && rhs.ends_with(']'))
        && matches!(
            classify_ident_rhs(definers, base, depth + 1, before),
            RhsType::Known("char**")
        )
    {
        return RhsType::Known("char*");
    }
    if l.toks.len() >= 3 && l.is(1, "(") && l.toks[0].lex == Lex::Name && call_is_whole(&l) {
        let callee = l.word(0);
        let Some(decl) = typelib::declared(callee, BinaryFormat::Elf)
            .or_else(|| typelib::declared(callee, BinaryFormat::Pe))
        else {
            return RhsType::Neutral;
        };
        return match decl.ret {
            "char *" | "const char *" => RhsType::Known("char*"),
            "FILE *" => RhsType::Known("FILE*"),
            "void *" => RhsType::Neutral,
            t if typelib::struct_pointer(t) => RhsType::Known(t),
            _ => RhsType::NonPointer,
        };
    }
    if let Some((a, b)) = ternary_arms(&l) {
        return match (
            classify_rhs(definers, a, depth + 1, before),
            classify_rhs(definers, b, depth + 1, before),
        ) {
            (RhsType::NonPointer, _) | (_, RhsType::NonPointer) => RhsType::NonPointer,
            (RhsType::Known(t1), RhsType::Known(t2)) if t1 != t2 => RhsType::NonPointer,
            (RhsType::Known(t), _) | (_, RhsType::Known(t)) => RhsType::Known(t),
            (RhsType::Neutral, RhsType::Neutral) => RhsType::Neutral,
        };
    }
    if let Some((a, b)) = rhs.split_once(" + ")
        && !a.contains('(')
        && !b.contains(')')
        && (matches!(
            classify_rhs(definers, a, depth + 1, before),
            RhsType::Known("char*")
        ) || matches!(
            classify_rhs(definers, b, depth + 1, before),
            RhsType::Known("char*")
        ))
    {
        return RhsType::Known("char*");
    }
    RhsType::NonPointer
}

/// Classifies an identifier right-hand side by what declares or defines it.
///
/// A signature parameter, a located global the text declares `char *`
/// (the C library's `optarg`, which the declaration states only when the
/// binary's format exports it, [`typelib::data_type`]) and a
/// single-assignment definition each say what it is.
fn classify_ident_rhs(definers: &Definers<'_>, rhs: &str, depth: u8, before: usize) -> RhsType {
    if definers.char_global(rhs) {
        return RhsType::Known("char*");
    }
    let params = definers
        .signatures()
        .iter()
        .flat_map(|sig| sig.split(['(', ',', ')']))
        .map(str::trim);
    for p in params {
        if ["char *", "const char *", "uint8_t *", "int8_t *"]
            .iter()
            .any(|t| p == format!("{t}{rhs}"))
        {
            return RhsType::Known("char*");
        }
        if p == format!("void **{rhs}") {
            return RhsType::Known("void**");
        }
        if p == format!("char **{rhs}") || p == format!("const char **{rhs}") {
            return RhsType::Known("char**");
        }
        if p == format!("FILE *{rhs}") {
            return RhsType::Known("FILE*");
        }
        if let Some((ty, n)) = p.rsplit_once(' ')
            && n == rhs
            && narrow_type(ty.trim()).is_some()
        {
            return RhsType::NonPointer;
        }
    }
    if let Some(src) = sole_rhs(&definers.text, rhs, before) {
        return classify_rhs(definers, src, depth + 1, before);
    }
    RhsType::Neutral
}

/// Tells whether `param`'s layout is a contiguous run of two or more `u64`
/// fields from offset zero, every one of them read as a string.
pub(super) fn string_pointer_array(lines: &[String], param: &str) -> bool {
    let prefix = format!("// layout {param}: ");
    let Some(layout) = lines.iter().find_map(|l| l.strip_prefix(&prefix)) else {
        return false;
    };
    let fields: Vec<&str> = layout.split(", ").collect();
    if fields.len() < 2 {
        return false;
    }
    for (i, entry) in fields.iter().enumerate() {
        let off = i * 8;
        if *entry != format!("0x{off:x} u64") {
            return false;
        }
        let field = format!("{param}->field_0x{off:x}");
        let is_str = lines.iter().any(|l| {
            !l.starts_with("//")
                && (l.contains(&format!("strcmp({field},"))
                    || l.contains(&format!("strrchr({field},"))
                    || l.contains(&format!("*(uint8_t*){field}")))
        });
        if !is_str {
            return false;
        }
    }
    true
}

/// Tells whether `param`'s layout is a single `0x0 u32` field copied to or
/// from a stack local and never used otherwise.
pub(super) fn single_field_int_ptr(lines: &[String], param: &str) -> bool {
    if !lines
        .iter()
        .any(|l| l == &format!("// layout {param}: 0x0 u32"))
    {
        return false;
    }
    let field = format!("{param}->field_0x0");
    let mut local_copy = false;
    for line in lines.iter().filter(|l| !l.starts_with("//")) {
        for at in word_positions(line, param) {
            if line
                .get(at + param.len()..)
                .and_then(|t| t.strip_prefix("->field_0x0"))
                .is_none_or(|r| r.starts_with(is_ident_char))
            {
                return false;
            }
        }
        if let Some((lhs, rhs)) = line
            .trim()
            .strip_suffix(';')
            .and_then(|s| s.split_once(" = "))
            && ((lhs == field && rhs.starts_with("local_"))
                || (rhs == field && lhs.starts_with("local_")))
        {
            local_copy = true;
        }
    }
    local_copy
}

/// Tells whether `param`'s layout is a single `0x0 u64` field copied into a
/// stack local that steps by bytes (`local_N += 1` or `*(uint8_t*)local_N`).
pub(super) fn single_field_char_ptr_ptr(lines: &[String], param: &str) -> bool {
    if !lines
        .iter()
        .any(|l| l == &format!("// layout {param}: 0x0 u64"))
    {
        return false;
    }
    let field = format!("{param}->field_0x0");
    let mut copied_local = None;
    for line in lines.iter().filter(|l| !l.starts_with("//")) {
        for at in word_positions(line, param) {
            if line
                .get(at + param.len()..)
                .and_then(|t| t.strip_prefix("->field_0x0"))
                .is_none_or(|r| r.starts_with(is_ident_char))
            {
                return false;
            }
        }
        if let Some((lhs, rhs)) = line
            .trim()
            .strip_suffix(';')
            .and_then(|s| s.split_once(" = "))
            && rhs == field
            && lhs.starts_with("local_")
        {
            copied_local = Some(lhs.to_owned());
        }
    }
    let Some(local) = copied_local else {
        return false;
    };
    lines.iter().any(|l| {
        !l.starts_with("//")
            && (l.contains(&format!("*(uint8_t*){local}"))
                || l.contains(&format!("*(int8_t*){local}")))
    }) && lines.iter().any(|l| {
        !l.starts_with("//")
            && (l.trim().starts_with(&format!("{local} += "))
                || l.trim().starts_with(&format!("{local} = {local} + ")))
    })
}

/// Splits a top-level ternary expression into its two arms.
///
/// # Arguments
///
/// * `l` - The expression.
fn ternary_arms<'a>(l: &Line<'a>) -> Option<(&'a str, &'a str)> {
    let mut depth = 0i32;
    let mut q = None;
    let mut c = None;
    for (k, tok) in l.toks.iter().enumerate() {
        match l.word(k) {
            "(" | "[" => depth += 1,
            ")" | "]" => depth -= 1,
            "?" if depth == 0 && q.is_none() => q = Some(tok),
            ":" if depth == 0 && q.is_some() && c.is_none() => c = Some(tok),
            _ => {}
        }
    }
    let (q, c) = (q?, c?);
    Some((l.text.get(q.end..c.at)?.trim(), l.text.get(c.end..)?.trim()))
}

/// The library pointer type (`char*` or `FILE*`) a stack slot takes from a
/// copy of another typed stack slot.
///
/// The slot may only step by bytes or compare with the source slot. The
/// other targets of a chain write (`a = b = v;`) pass their type on only
/// when `v` is no constant: slots zeroed together share the zero, not
/// what each holds later.
///
/// # Arguments
///
/// * `definers` - The function, header lines included, with what
///   declares or defines each name.
/// * `at` - The lines that hold `name` ([`LocalLines::on`]).
/// * `name` - The stack local's name.
/// * `ptrs` - Stack locals already resolved to library pointer types.
/// * `waiting` - The locals that may yet be typed: a copy from one still
///   untyped, or a chain write beside one, waits for it. A local copied
///   into is read as it is: it takes its type from its own sources, not
///   this one.
/// * `reads` - Takes each name looked up in `ptrs`, with how it relates
///   to `name`: the answer changes only when one of them is resolved.
///
/// # Returns
///
/// The type, or `None` when the copies give none or disagree. A line
/// that waits decides nothing, but the lines after it are still read,
/// so `reads` holds every local it waits for.
///
/// # Errors
///
/// [`Waits`] when a local of `waiting` it looks up is not typed yet and
/// no other line rules a type out.
fn local_copy_pointer<'a>(
    definers: &Definers<'a>,
    at: &[usize],
    name: &str,
    ptrs: &Pointers,
    waiting: &BTreeSet<&str>,
    reads: &mut Vec<(&'a str, Link)>,
) -> Result<Option<&'static str>, Waits> {
    let lines = definers.lines();
    let mut typed = |local: &'a str, link: Link| {
        reads.push((local, link));
        match (ptrs.get(local), link) {
            (Some(ty), Link::Source | Link::Target) => Ok(Some(ty)),
            (None, Link::Source) if waiting.contains(local) => Err(Waits),
            (None, Link::Source | Link::Target) => Ok(None),
        }
    };
    let address = format!("&{name}");
    let on = || at.iter().filter_map(|&k| Some((k, lines.get(k)?)));
    if on().any(|(_, l)| !l.starts_with("//") && l.contains(&address)) {
        return Ok(None);
    }
    let mut found: Option<&'static str> = None;
    let mut byte_step = false;
    let mut waits = false;
    'lines: for (before, line) in on().filter(|(_, l)| !l.starts_with("//") && !is_declaration(l)) {
        let chain = chain_write(line, name);
        if let Some((rhs, targets)) = &chain {
            let rhs = *rhs;
            let constant = parse_const(rhs).is_some() || matches!(rhs, "NULL" | "nullptr");
            let mut target = None;
            for &lhs in targets.iter().filter(|&&lhs| !constant && lhs != name)
            {
                let Ok(ty) = typed(lhs, Link::Source) else {
                    waits = true;
                    continue 'lines;
                };
                target = ty;
                if target.is_some() {
                    break;
                }
            }
            if let Some(ty) = target {
                if !agrees(&mut found, ty) {
                    return Ok(None);
                }
            } else {
                let Some((base, stepped)) = stepped_base(rhs) else {
                    return Ok(None);
                };
                let Ok(source) = typed(base, Link::Source) else {
                    waits = true;
                    continue 'lines;
                };
                if let Some(ty) = source {
                    if !agrees(&mut found, ty) {
                        return Ok(None);
                    }
                    byte_step |= stepped;
                } else if !matches!(rhs, "0" | "NULL" | "nullptr")
                    && !matches!(classify_rhs(definers, rhs, 0, before), RhsType::Neutral)
                {
                    return Ok(None);
                }
            }
        } else if let Some((lhs, rhs)) = (statement(line).and_then(|s| s.split_once(" = ")))
            .or_else(|| {
                header_parts(line.trim())
                    .next()
                    .and_then(|init| init.split_once(" = "))
            })
            && rhs.split(" + ").next().unwrap_or("") == name
            && let Some(ty) = typed(lhs, Link::Target)?
            && !agrees(&mut found, ty)
        {
            return Ok(None);
        }
        for at in word_positions(line, name) {
            let head = line.get(..at).unwrap_or("");
            let tail = line.get(at + name.len()..).unwrap_or("");
            if chain.is_some() && (tail.starts_with(" = ") || head.ends_with(" = ")) {
                continue;
            }
            if !check_pointer_read(
                definers,
                line,
                at,
                before,
                head,
                tail,
                &mut found,
                &mut byte_step,
            ) {
                return Ok(None);
            }
        }
    }
    if waits {
        return Err(Waits);
    }
    Ok(found.filter(|&f| !byte_step || f == "char*"))
}

/// Takes `ty` as the type found unless another was found before.
///
/// # Arguments
///
/// * `found` - The type found so far, set to `ty` when it agrees.
/// * `ty` - The type a use gives.
///
/// # Returns
///
/// Whether `ty` agrees with the type found before, if any.
fn agrees(found: &mut Option<&'static str>, ty: &'static str) -> bool {
    if found.is_some_and(|f| f != ty) {
        return false;
    }
    *found = Some(ty);
    true
}

/// Returns the local a chain write's right-hand side copies, and whether
/// it steps from it.
///
/// # Arguments
///
/// * `rhs` - The right-hand side, `base` or `base + step`.
///
/// # Returns
///
/// The base and whether it steps, or `None` when the step is no
/// constant, identifier or byte read.
fn stepped_base(rhs: &str) -> Option<(&str, bool)> {
    let Some((base, step)) = rhs.split_once(" + ") else {
        return Some((rhs, false));
    };
    is_step(step.trim()).then_some((base.trim(), true))
}

/// Returns a line's statement, without its `;`.
///
/// # Arguments
///
/// * `line` - The line.
///
/// # Returns
///
/// The statement, or `None` when the line ends in no `;`.
fn statement(line: &str) -> Option<&str> {
    line.trim().strip_suffix(';')
}

/// Splits a chain write (`a = b = v;`) of identifiers that writes `name`
/// at its ` = ` signs.
///
/// # Arguments
///
/// * `line` - The line.
/// * `name` - The variable.
///
/// # Returns
///
/// The value written, trimmed, and the identifiers written in order, or
/// `None` when the line is no such write.
fn chain_write<'l>(line: &'l str, name: &str) -> Option<(&'l str, Vec<&'l str>)> {
    let parts: Vec<&str> = statement(line)?.split(" = ").collect();
    let (value, targets) = parts.split_last()?;
    (!targets.is_empty() && targets.iter().all(|p| is_ident(p)) && targets.contains(&name))
        .then(|| (value.trim(), targets.to_vec()))
}

/// Tells whether a pointer may step by an operand: a constant, a
/// variable, or a byte read of a variable or of one parenthesized
/// address.
///
/// # Arguments
///
/// * `operand` - The operand, trimmed.
fn is_step(operand: &str) -> bool {
    match operand.strip_prefix("*(uint8_t*)") {
        Some(read) => {
            is_ident(read)
                || (read.starts_with('(') && matching_paren(read, 0) == Some(read.len() - 1))
        }
        None => parse_const(operand).is_some() || is_ident(operand),
    }
}

/// Tells whether a `uint8_t` stack local is used only as a `bool`.
///
/// # Arguments
///
/// * `lines` - The function, header lines included.
/// * `at` - The lines that hold `name` ([`LocalLines::on`]).
/// * `name` - The local's name, a `local_` one.
fn is_bool_local(lines: &[String], at: &[usize], name: &str) -> bool {
    let (mut zero, mut one, mut rel_write, mut reads) = (false, false, false, 0usize);
    let mut all_reads_zero_test = true;
    for line in at
        .iter()
        .filter_map(|&k| lines.get(k))
        .filter(|l| !l.starts_with("//") && !is_declaration(l))
    {
        let positions = word_positions(line, name);
        if positions.is_empty() {
            continue;
        }
        let chain = chain_write(line, name);
        if let Some((rhs, _)) = &chain {
            if matches!(*rhs, "0" | "false") {
                zero = true;
            } else if matches!(*rhs, "1" | "true") {
                one = true;
            } else if is_bool_expr(rhs) {
                rel_write = true;
            } else {
                return false;
            }
        }
        for at in positions {
            let head = line.get(..at).unwrap_or("");
            let tail = line.get(at + name.len()..).unwrap_or("");
            if chain.is_some() && tail.starts_with(" = ") {
                continue;
            }
            if head.ends_with(['&', '*'])
                || tail.starts_with(['[', '.'])
                || tail.starts_with("->")
                || [
                    " = ", " += ", " -= ", " |= ", " &= ", " ^= ", " *= ", " /= ", " %= ", " <<= ",
                    " >>= ", "++", "--",
                ]
                .iter()
                .any(|op| tail.starts_with(op))
                || head.ends_with("++")
                || head.ends_with("--")
            {
                return false;
            }
            reads += 1;
            let z = [" == 0", " != 0"].iter().any(|op| {
                tail.strip_prefix(op)
                    .is_some_and(|r| !r.starts_with(|c: char| c.is_ascii_alphanumeric()))
            });
            all_reads_zero_test &= z;
        }
    }
    (rel_write && (zero || one || reads > 0)) || (zero && one && reads > 0 && all_reads_zero_test)
}

/// Tells whether `rhs` is a relational or boolean expression at top level.
///
/// # Arguments
///
/// * `rhs` - The right-hand side of an assignment.
fn is_bool_expr(rhs: &str) -> bool {
    let l = Line {
        text: rhs.trim(),
        toks: lex(rhs.trim()),
    };
    if l.toks.is_empty() {
        return false;
    }
    let mut depth = 0i32;
    let mut rel_or_logic = false;
    let mut arith = false;
    for k in 0..l.toks.len() {
        let w = l.word(k);
        match w {
            "(" | "[" => depth += 1,
            ")" | "]" => {
                depth -= 1;
                if depth < 0 {
                    return false;
                }
            }
            "|" | "^" | "&" | "?" | ":" if depth == 0 => return false,
            "==" | "!=" | "<=" | ">=" | "<" | ">" | "&&" | "||" if depth == 0 => {
                rel_or_logic = true;
            }
            "+" | "-" | "/" | "%" | "<<" | ">>" if depth == 0 => arith = true,
            "*" if depth == 0
                && k > 0
                && (matches!(l.word(k - 1), ")" | "]") || l.toks[k - 1].lex != Lex::Punct) =>
            {
                arith = true;
            }
            _ => {}
        }
    }
    depth == 0 && (rel_or_logic || (l.is(0, "!") && !arith))
}

#[cfg(test)]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
mod tests {
    use super::{LocalLines, refine_locals};

    /// A stack local is indexed on every line that holds its name.
    ///
    /// That is inside a longer word too, and on no other line; a name that
    /// is no `local_` identifier gets every line, and the declared offsets
    /// are read in order.
    #[test]
    fn a_local_is_found_on_every_line_that_holds_it() {
        let text: Vec<String> = [
            "uint64_t local_10, local_18;",
            "local_10 = 1;",
            "x = mylocal_10 + local_100;",
            "y = local_18;",
            "// local_1",
            "z = &local_1;",
        ]
        .map(str::to_owned)
        .into();
        let index = LocalLines::of(&text);
        for name in [
            "local_1",
            "local_10",
            "local_18",
            "local_100",
            "local_2",
            "local_1 0",
        ] {
            let all: Vec<usize> = (0..text.len())
                .filter(|&k| name.contains(' ') || text[k].contains(name))
                .collect();
            assert_eq!(index.on(&text, name), all, "{name}");
        }
        assert_eq!(index.declared, [0x10, 0x18]);
    }

    /// Stack locals take `bool` and `char*` when their writes and reads
    /// agree, cyclic copy chains stop at a bounded depth, and integer reads,
    /// prefix parameter names, and arithmetic after `!` refuse retyping.
    #[test]
    fn stack_locals_refine_from_their_uses() {
        let mut lines: Vec<String> = [
            "// signature: uint32_t f(uint64_t a1, char *a10)",
            "uint64_t local_40, local_38, local_30, local_28, local_20, local_18, local_10;",
            "uint8_t local_a, local_9;",
            "",
            "var1 = var2;",
            "var2 = var1;",
            "local_10 = var1;",
            "local_9 = a10 != 0;",
            "local_a = !a1 + 2;",
            "local_18 = strdup(a10);",
            "local_20 = local_18 + 1;",
            "local_28 = local_18;",
            "local_30 = a1;",
            "local_38 = strchr(a10, 97);",
            "local_38 = strlen(a10);",
            "local_40 = strchr(a10, 97) == 0;",
            "if (local_9 != 0 && local_a != 0 && local_38 != 0 && local_40 != 0) {",
            "  puts(local_20);",
            "}",
            "return (local_28 & 0xff) + local_30 + local_10;",
        ]
        .into_iter()
        .map(str::to_owned)
        .collect();
        assert!(refine_locals(&mut lines));
        let joined = lines.join("\n");
        assert!(joined.contains("bool local_9;"), "{joined}");
        assert!(joined.contains("uint8_t local_a;"), "{joined}");
        assert!(
            joined.contains("uint64_t local_40, local_38, local_30, local_28, local_10;"),
            "{joined}"
        );
        assert!(joined.contains("char* local_18;"), "{joined}");
        assert!(joined.contains("char* local_20;"), "{joined}");
    }

    /// Returns `text`'s lines as [`refine_locals`] leaves them.
    ///
    /// # Arguments
    ///
    /// * `text` - A function, one line per entry, header lines included.
    ///
    /// # Returns
    ///
    /// The lines after the pass, changed or not.
    fn refined(text: &[&str]) -> Vec<String> {
        let mut lines: Vec<String> = text.iter().map(|l| (*l).to_owned()).collect();
        refine_locals(&mut lines);
        lines
    }

    /// A local stepping from a parameter the first pass retyped `char *`
    /// is read against the retyped signature, not the one before.
    #[test]
    fn a_local_reads_the_signature_its_pass_retyped() {
        let lines = refined(&[
            "// signature: void f(uint64_t a1)",
            "uint64_t local_18, local_10;",
            "",
            "local_10 = a1;",
            "local_18 = a1 + 1;",
            "puts(local_10);",
            "puts(local_18);",
        ]);
        assert!(lines.contains(&"char* local_18;".to_owned()), "{lines:?}");
    }

    /// A local copied from a variable assigned once is typed by that one
    /// assignment, found through the lines that name the variable.
    #[test]
    fn a_local_copied_from_an_integer_keeps_its_word() {
        let lines = refined(&[
            "// signature: void f(char *a1)",
            "uint64_t local_10;",
            "",
            "var1 = strlen(a1);",
            "local_10 = var1;",
            "puts(local_10);",
        ]);
        assert!(
            lines.contains(&"uint64_t local_10;".to_owned()),
            "{lines:?}"
        );
    }

    /// A chain of copies longer than one assignment's follow cap types each
    /// local from the one it copies, whatever order they are declared in.
    #[test]
    fn a_long_copy_chain_types_its_last_local() {
        let lines = refined(&[
            "// signature: void f(char **a1)",
            "uint64_t local_10, local_18, local_20, local_28, local_30;",
            "",
            "local_30 = a1;",
            "local_28 = ((uint64_t*)local_30)[1];",
            "local_20 = local_28;",
            "local_18 = local_20;",
            "local_10 = local_18;",
        ]);
        assert!(lines.contains(&"char* local_10;".to_owned()), "{lines:?}");
    }

    /// A local copied from a `char*` and from a `FILE*` local stays a
    /// word, whichever of its sources is declared first.
    #[test]
    fn a_local_copied_from_two_types_stays_a_word_in_any_order() {
        let body = [
            "",
            "local_20 = g();",
            "local_28 = h();",
            "puts(local_20);",
            "fclose(local_28);",
            "while (a1 != 0) {",
            "  local_10 = local_20;",
            "  local_10 = local_18;",
            "  local_18 = local_28;",
            "}",
        ];
        let [first, second] = [
            "uint64_t local_10, local_18, local_20, local_28;",
            "uint64_t local_18, local_10, local_20, local_28;",
        ]
        .map(|declared| {
            let text: Vec<&str> = ["// signature: void f(uint64_t a1)", declared]
                .into_iter()
                .chain(body)
                .collect();
            refined(&text)
        });
        assert_eq!(first, second);
        assert!(!first.contains(&"char* local_10;".to_owned()), "{first:?}");
    }

    /// A local whose only assignment indexes itself is followed a bounded
    /// number of times, not until the depth overflows.
    #[test]
    fn a_self_indexed_local_is_followed_a_bounded_time() {
        let lines = refined(&[
            "// signature: void f(uint64_t a1)",
            "uint64_t local_10, local_20, local_28;",
            "",
            "local_20 = ((uint64_t*)local_20)[local_28];",
            "local_10 = local_20;",
            "g(local_10);",
        ]);
        assert!(
            lines.contains(&"uint64_t local_10, local_20, local_28;".to_owned()),
            "{lines:?}"
        );
    }

    /// A stack local holding only a library's struct pointer, handed on
    /// whole, takes the library's type; one whose fields are read keeps
    /// its word.
    #[test]
    fn a_library_struct_pointer_types_its_local() {
        let mut lines: Vec<String> = [
            "// signature: uint32_t f(char *a1)",
            "uint64_t local_18, local_10;",
            "",
            "local_10 = getpwnam(a1);",
            "local_18 = getgrnam(a1);",
            "if (local_10 == 0) {",
            "  return 1;",
            "}",
            "return *(uint32_t*)(local_18 + 0x10) + endpw(local_10);",
        ]
        .into_iter()
        .map(str::to_owned)
        .collect();
        assert!(refine_locals(&mut lines));
        let joined = lines.join("\n");
        assert!(joined.contains("struct passwd *local_10;"), "{joined}");
        assert!(joined.contains("uint64_t local_18;"), "{joined}");
    }
}
