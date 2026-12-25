//! Stack-local type refinement: `bool` for 0/1 flags and library pointers
//! (`char*`, `FILE*`, `struct group*`, `struct passwd*`) from call uses and
//! assigned results.

use super::super::super::evidence::whole_read;
use super::super::super::lexer::{Lex, Line};
use super::super::*;
use super::{FOLLOW_MAX, Slot, Text, bit_operand, call_is_whole, cast_before, known_slot};
use crate::analysis::{components, typelib};
use crate::program::BinaryFormat;
use std::cell::{LazyCell, OnceCell, RefCell};

mod stepped;

use stepped::{Stepped, added_pointer, sum_tail};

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
    if declared_locals(lines).next().is_none() {
        return false;
    }
    let mut ptrs = Pointers::default();
    let mut arrays: Vec<(String, u64)> = Vec::new();
    let mut words: Vec<(String, Vec<usize>)> = Vec::new();
    let mut bools: Vec<String> = Vec::new();
    let index = LocalLines::of(lines);
    let definers = Definers::new(lines);
    let chains = ChainWrites::of(lines);
    for (kind, name) in declared_locals(lines) {
        let at: Vec<usize> = (index.on(lines, name).into_iter())
            .filter(|&k| !index.declares(k))
            .collect();
        match kind {
            Declared::Word => {
                if let Some(ty) = local_api_pointer(&definers, &chains, &at, name) {
                    ptrs.push(name, ty);
                } else if let Some(span) = byte_buffer_local_span(lines, &index, &at, name) {
                    arrays.push((name.to_owned(), span));
                } else {
                    words.push((name.to_owned(), at));
                }
            }
            Declared::Flag => {
                if is_bool_local(lines, &chains, &at, name) {
                    bools.push(name.to_owned());
                }
            }
        }
    }
    let signature = propagate_char_ptr_params(lines, &index, &ptrs.found);
    let sig_changed = signature.is_some();
    if let Some((at, updated)) = signature {
        drop((definers, chains));
        lines[at] = updated;
        if !words.is_empty() {
            copied_pointers(
                &Definers::new(lines),
                &ChainWrites::of(lines),
                &words,
                &mut ptrs,
                true,
            );
        }
    } else if !words.is_empty() {
        copied_pointers(&definers, &chains, &words, &mut ptrs, false);
    }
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

/// Types the stack word locals copies give a library pointer type.
///
/// A copy (`a = b;`, `a = b + 1;`) feeds the source's value to its target,
/// and the targets of one chain write `a = b = v;` of no constant `v`
/// feed each other, as they hold one value. Locals that feed each other
/// round a cycle form one group ([`components()`]), typed as [`flow`] says. A
/// local is ruled out of the graph by its own uses ([`local_copies`]),
/// or by copying a ruled out local whose assignment reads as no pointer
/// or as another pointer type than its uses give ([`rule_out_copies`]).
/// No copy passes a ruled out local's value on, whatever it holds.
///
/// Each edge of the graph is followed once and no type depends on the
/// order the locals are declared in. The first pass's indexes are reused
/// unless changing the signature invalidates them.
/// Each local scans every line that names it, so a line naming m locals
/// is read m times, and each copy from a ruled out local looks up that
/// local's sole assignment ([`rule_out_copies`]).
///
/// Once the signature was retyped, a local's library call uses
/// ([`local_api_pointer`]) speak for it when its own copies say nothing,
/// and one so typed whose uses rule a copy out passes its type on as a
/// typed local.
///
/// # Arguments
///
/// * `definers` - Definitions with the current signature.
/// * `chains` - Assignments in the same text.
/// * `words` - The stack word locals still untyped and no byte buffer,
///   each with the lines that hold it ([`LocalLines::on`]), in the order
///   declared.
/// * `ptrs` - The locals typed so far, extended in place.
/// * `sig_changed` - Whether the signature was retyped.
fn copied_pointers(
    definers: &Definers<'_>,
    chains: &ChainWrites<'_>,
    words: &[(String, Vec<usize>)],
    ptrs: &mut Pointers,
    sig_changed: bool,
) {
    let index: BTreeMap<&str, Local> = (words.iter().enumerate().rev())
        .map(|(k, (name, _))| (name.as_str(), Local(k)))
        .collect();
    let api = |Local(k): Local| {
        let (name, at) = words.get(k)?;
        sig_changed
            .then(|| local_api_pointer(definers, chains, at, name))
            .flatten()
    };
    let shared = chains.shared(ptrs);
    let mut state: Vec<Word> = (words.iter().enumerate())
        .map(|(k, (name, at))| {
            local_copies(definers, chains, &shared, at, name, ptrs, &index)
                .map_or_else(|| Word::RuledOut(api(Local(k))), Word::Member)
        })
        .collect();
    rule_out_copies(definers, words, &mut state, api);
    let siblings = chains.siblings(&index);
    let feeds = copy_graph(&state, &siblings);
    let group: Vec<Group> = components(&feeds).into_iter().map(Group).collect();
    let mut agreed = vec![Agreed::default(); state.len()];
    for (k, (word, &Group(g))) in state.iter().zip(&group).enumerate() {
        let Some(copies) = word.copies() else {
            continue;
        };
        agreed[g].step |= copies.byte_step;
        let linked = (copies.sources.iter().map(|&(j, _)| j))
            .chain(copies.targets.iter().copied())
            .filter_map(|Local(j)| state[j].typed());
        (copies.found.or_else(|| api(Local(k))).into_iter())
            .chain(linked)
            .for_each(|ty| agreed[g].take(ty));
    }
    for line in &siblings {
        let mut typed = Agreed::default();
        (line.iter())
            .filter_map(|&Local(j)| state[j].typed())
            .for_each(|ty| typed.take(ty));
        for &Local(j) in line.iter().filter(|&&j| is_member(&state, j)) {
            agreed[group[j].0].meet(typed.ty);
        }
    }
    flow(&mut agreed, &feeds, &group);
    for (((name, _), word), &Group(g)) in words.iter().zip(&state).zip(&group) {
        let ty = match word {
            Word::Member(_) => agreed[g].ty(),
            Word::RuledOut(ty) => *ty,
        };
        if let Some(ty) = ty {
            ptrs.push(name, ty);
        }
    }
}

/// A stack word local [`copied_pointers`] may type, by its place among
/// the word locals in the order declared.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Local(usize);

impl From<Local> for usize {
    /// Returns the local's place among the word locals.
    fn from(Local(k): Local) -> Self {
        k
    }
}

/// A group of locals that feed each other round a cycle ([`components()`]),
/// numbered so that a group feeds only groups of lower numbers.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Group(usize);

/// What a stack word local's own lines make of it.
#[derive(Debug)]
enum Word {
    /// A local of the copy graph, with what its own lines say.
    Member(Copies),
    /// A local outside the copy graph, ruled out by its own uses, or by
    /// copying a local whose assignment reads as no pointer or as another
    /// pointer type, with the library pointer type its call uses give
    /// once the signature was retyped.
    RuledOut(Option<&'static str>),
}

impl Word {
    /// Returns what a member's lines say.
    ///
    /// # Returns
    ///
    /// The copies, or `None` for a local ruled out.
    fn copies(&self) -> Option<&Copies> {
        match self {
            Self::Member(copies) => Some(copies),
            Self::RuledOut(_) => None,
        }
    }

    /// Returns the type a ruled out local passes on as a typed local.
    ///
    /// # Returns
    ///
    /// The type its call uses give, or `None` for a member or a local
    /// they give none.
    fn typed(&self) -> Option<&'static str> {
        match self {
            Self::Member(_) => None,
            Self::RuledOut(ty) => *ty,
        }
    }
}

/// Tells whether a local is part of the copy graph.
///
/// # Arguments
///
/// * `state` - What each word local's lines make of it.
/// * `local` - The local.
fn is_member(state: &[Word], local: Local) -> bool {
    state[local.0].copies().is_some()
}

/// Rules out each member copying a ruled out local whose assignment
/// reads as no pointer, or as a pointer of another type than the
/// member's uses give, until no member is ruled out.
///
/// A ruled out local is read through the assignments it is given
/// ([`classify_rhs`]), at the line of each copy from it. A member it
/// rules out is read again for the members copying it, so each copy is
/// read at most once.
///
/// # Arguments
///
/// * `definers` - The function, header lines included, with what
///   declares or defines each name.
/// * `words` - The stack word locals, each with the lines that hold it.
/// * `state` - What each local's lines make of it, updated in place.
/// * `api` - The type a local's library call uses give, once the
///   signature was retyped.
fn rule_out_copies(
    definers: &Definers<'_>,
    words: &[(String, Vec<usize>)],
    state: &mut [Word],
    api: impl Fn(Local) -> Option<&'static str>,
) {
    let mut read_by: Vec<Vec<(Local, usize)>> = vec![Vec::new(); state.len()];
    for (k, word) in state.iter().enumerate() {
        for &(Local(j), before) in word.copies().map_or(&[][..], |c| &c.sources) {
            read_by[j].push((Local(k), before));
        }
    }
    let mut out: Vec<Local> = (0..state.len())
        .map(Local)
        .filter(|&j| !is_member(state, j))
        .collect();
    while let Some(Local(j)) = out.pop() {
        for &(reader, before) in &read_by[j] {
            let keeps = match &mut state[reader.0] {
                Word::Member(copies) => {
                    rhs_agrees(definers, &words[j].0, before, &mut copies.found)
                }
                Word::RuledOut(_) => continue,
            };
            if !keeps {
                state[reader.0] = Word::RuledOut(api(reader));
                out.push(reader);
            }
        }
    }
}

/// Returns the copy graph of the members: the locals each local feeds.
///
/// A copy feeds its source to its target, and the members a chain write
/// of no constant fills feed each other, as a path both ways.
///
/// # Arguments
///
/// * `state` - What each word local's lines make of it.
/// * `siblings` - The word locals each chain write of no constant
///   fills ([`ChainWrites::siblings`]).
fn copy_graph(state: &[Word], siblings: &[Vec<Local>]) -> Vec<Vec<Local>> {
    let mut feeds: Vec<Vec<Local>> = vec![Vec::new(); state.len()];
    for (k, copies) in (state.iter().enumerate()).filter_map(|(k, w)| Some((k, w.copies()?))) {
        for &(Local(j), _) in copies.sources.iter().filter(|&&(j, _)| is_member(state, j)) {
            feeds[j].push(Local(k));
        }
        feeds[k].extend(copies.targets.iter().filter(|&&j| is_member(state, j)));
    }
    for line in siblings {
        let mut members = line.iter().copied().filter(|&j| is_member(state, j));
        let Some(mut last) = members.next() else {
            continue;
        };
        for next in members {
            feeds[last.0].push(next);
            feeds[next.0].push(last);
            last = next;
        }
    }
    feeds
}

/// Types each group of the copy graph from what its members agree on.
///
/// The groups are walked sources first: each takes the one type its
/// members' own uses, the typed locals they are copied to or from, and
/// the groups feeding it agree on. A group that takes no type feeds
/// nothing; one whose uses disagree, or that steps by bytes through
/// anything but a `char*`, makes every group it feeds a word too. Then,
/// sinks first, a group nothing types takes what the groups it feeds
/// pass on, as a local copied into a typed local holds its type.
///
/// # Arguments
///
/// * `agreed` - What each group's members agree on, by group, updated
///   in place.
/// * `feeds` - The locals each local feeds ([`copy_graph`]).
/// * `group` - The group of each local ([`components()`]).
fn flow(agreed: &mut [Agreed], feeds: &[Vec<Local>], group: &[Group]) {
    let mut order: Vec<usize> = (0..feeds.len()).collect();
    order.sort_by_key(|&k| std::cmp::Reverse(group[k]));
    let between = |k: usize| {
        let Group(from) = group[k];
        (feeds[k].iter())
            .map(|j| group[j.0].0)
            .filter(move |&to| to != from)
            .map(move |to| (from, to))
    };
    for &k in &order {
        for (from, to) in between(k) {
            let passed = agreed[from].passes();
            agreed[to].meet(passed);
        }
    }
    let open: Vec<bool> = agreed.iter().map(Agreed::is_open).collect();
    for &k in order.iter().rev() {
        for (from, to) in between(k).filter(|&(from, _)| open[from]) {
            let passed = agreed[to].passes();
            agreed[from].meet(passed);
        }
    }
}

/// What the members of a group of copy-linked locals agree on.
#[derive(Debug, Clone, Copy, Default)]
struct Agreed {
    /// The type their uses give.
    ty: Evidence,
    /// Whether a member steps by bytes.
    step: bool,
}

impl Agreed {
    /// Takes a type a member's use gives.
    ///
    /// # Arguments
    ///
    /// * `ty` - The type.
    fn take(&mut self, ty: &'static str) {
        self.meet(Evidence::One(ty));
    }

    /// Takes what another group or a set of uses gives.
    ///
    /// # Arguments
    ///
    /// * `given` - What they give.
    fn meet(&mut self, given: Evidence) {
        self.ty = match (self.ty, given) {
            (held, Evidence::Nothing) => held,
            (Evidence::Nothing, given) => given,
            (Evidence::One(held), Evidence::One(ty)) if held == ty => Evidence::One(held),
            (Evidence::One(_) | Evidence::Conflict, Evidence::One(_) | Evidence::Conflict) => {
                Evidence::Conflict
            }
        };
    }

    /// Returns what the group passes on to the groups it feeds.
    ///
    /// # Returns
    ///
    /// Its one type, nothing when it has none, or a conflict when its uses
    /// disagree or it steps by bytes through anything but a `char*`.
    fn passes(&self) -> Evidence {
        match self.ty {
            Evidence::One(ty) if !self.step || ty == "char*" => Evidence::One(ty),
            Evidence::One(_) | Evidence::Conflict => Evidence::Conflict,
            Evidence::Nothing => Evidence::Nothing,
        }
    }

    /// Returns the type the group takes.
    ///
    /// # Returns
    ///
    /// The one type its uses agree on, or `None` when they give none or
    /// two, or step by bytes through anything but a `char*`.
    fn ty(&self) -> Option<&'static str> {
        match self.passes() {
            Evidence::One(ty) => Some(ty),
            Evidence::Nothing | Evidence::Conflict => None,
        }
    }

    /// Tells whether nothing types the group.
    fn is_open(&self) -> bool {
        match self.ty {
            Evidence::Nothing => true,
            Evidence::One(_) | Evidence::Conflict => false,
        }
    }
}

/// The types the uses of a group give.
#[derive(Debug, Clone, Copy, Default)]
enum Evidence {
    /// No use gives a type.
    #[default]
    Nothing,
    /// Every use that gives a type gives this one.
    One(&'static str),
    /// Two uses give different types.
    Conflict,
}

/// What a stack word local's own lines say of its type.
#[derive(Debug, Default)]
struct Copies {
    /// The type its uses, and the typed locals copied to or from it,
    /// agree on.
    found: Option<&'static str>,
    /// Whether a use steps it by bytes.
    byte_step: bool,
    /// The word locals it is copied from, each with the line of the copy.
    sources: Vec<(Local, usize)>,
    /// The word locals it is copied into.
    targets: Vec<Local>,
}

/// The chain writes `a = b = v;` of identifiers in a function's lines,
/// each line parsed once.
#[derive(Debug, Default)]
struct ChainWrites<'l> {
    /// Each chain write, by the index of its line.
    by_line: BTreeMap<usize, ChainWrite<'l>>,
}

/// One chain write `a = b = v;`, a plain copy `a = v;` included.
#[derive(Debug)]
struct ChainWrite<'l> {
    /// The identifiers written, sorted, each with its place among them.
    targets: Vec<(&'l str, usize)>,
    /// The value written, trimmed.
    value: &'l str,
}

impl<'l> ChainWrites<'l> {
    /// Returns the chain writes of `lines`, comment lines skipped.
    ///
    /// # Arguments
    ///
    /// * `lines` - The function's lines.
    fn of(lines: &'l [String]) -> Self {
        let by_line = (lines.iter().enumerate())
            .filter(|(_, l)| !l.starts_with("//"))
            .filter_map(|(k, l)| Some((k, ChainWrite::parse(statement(l)?)?)))
            .collect();
        Self { by_line }
    }

    /// Returns the chain write of a line when it writes `name`.
    ///
    /// # Arguments
    ///
    /// * `line` - The line's index.
    /// * `name` - The variable.
    fn writing(&self, line: usize, name: &str) -> Option<&ChainWrite<'l>> {
        self.by_line.get(&line).filter(|w| w.writes(name))
    }

    /// Returns the chain writes of two or more targets and no constant,
    /// which link their targets.
    fn linking(&self) -> impl Iterator<Item = (&usize, &ChainWrite<'l>)> {
        (self.by_line.iter()).filter(|(_, w)| w.targets.len() > 1 && !w.constant())
    }

    /// Returns the type of the first target `ptrs` types of each chain
    /// write that links its targets ([`Self::linking`]), by the index of
    /// its line.
    ///
    /// # Arguments
    ///
    /// * `ptrs` - Stack locals already resolved to library pointer types.
    fn shared(&self, ptrs: &Pointers) -> BTreeMap<usize, &'static str> {
        (self.linking())
            .filter_map(|(&k, w)| {
                let typed = w
                    .targets
                    .iter()
                    .filter_map(|&(t, at)| Some((at, ptrs.get(t)?)));
                Some((k, typed.min_by_key(|&(at, _)| at)?.1))
            })
            .collect()
    }

    /// Returns the word locals each chain write of no constant fills,
    /// for each that fills two or more.
    ///
    /// # Arguments
    ///
    /// * `index` - Each word local by name.
    fn siblings(&self, index: &BTreeMap<&str, Local>) -> Vec<Vec<Local>> {
        (self.linking())
            .map(|(_, w)| (w.targets.iter()).filter_map(|(t, _)| index.get(t).copied()))
            .map(Iterator::collect::<Vec<Local>>)
            .filter(|line| line.len() > 1)
            .collect()
    }
}

impl<'l> ChainWrite<'l> {
    /// Parses a statement as a chain write of identifiers.
    ///
    /// # Arguments
    ///
    /// * `statement` - The statement, without its `;`.
    ///
    /// # Returns
    ///
    /// The write, or `None` when the statement is no such write.
    fn parse(statement: &'l str) -> Option<Self> {
        let parts: Vec<&str> = statement.split(" = ").collect();
        let (value, written) = parts.split_last()?;
        if written.is_empty() || !written.iter().all(|t| is_ident(t)) {
            return None;
        }
        let mut targets: Vec<(&str, usize)> = written.iter().copied().zip(0..).collect();
        targets.sort_unstable();
        Some(Self {
            targets,
            value: value.trim(),
        })
    }

    /// Tells whether the write fills `name`.
    ///
    /// # Arguments
    ///
    /// * `name` - The variable.
    fn writes(&self, name: &str) -> bool {
        (self.targets.binary_search_by(|&(t, _)| t.cmp(name))).is_ok()
    }

    /// Tells whether the value written is a constant: slots zeroed
    /// together share the zero, not what each holds later.
    fn constant(&self) -> bool {
        parse_const(self.value).is_some() || matches!(self.value, "NULL" | "nullptr")
    }
}

/// Where the stack locals of a text appear, read once for all of them.
///
/// [`refine_locals`] reads every line that names each `local_` variable,
/// which a scan of the whole text for each found at the cost of the text
/// times its locals. Every line holding the text `local_x` holds it as
/// the start of a run of identifier characters after a `local_`, so the
/// lines of every such run beginning with `local_x` are all the lines that
/// hold it, words or not.
///
/// Each line is told a declaration or not once ([`LocalLines::declares`]),
/// so a line declaring every local is skipped by each, not read by each.
/// A declaration names each local whole (`name`, `*name`, `name[len]`),
/// with no `&`, `(` or `=`, so no reader of a local's lines finds its
/// address, a call, a load or a write there.
#[derive(Debug, Default)]
struct LocalLines {
    /// Each run of identifier characters starting at a `local_`, with the
    /// lines it is on, ascending.
    runs: BTreeMap<String, Vec<usize>>,
    /// Whether each line is a declaration ([`is_declaration`]), by index.
    declarations: Vec<bool>,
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
        index.declarations = lines.iter().map(|l| is_declaration(l)).collect();
        index.declared = (lines.iter().zip(&index.declarations))
            .filter(|&(_, &declares)| declares)
            .flat_map(|(l, _)| {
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

    /// Tells whether line `line` declares variables ([`is_declaration`]).
    ///
    /// # Arguments
    ///
    /// * `line` - A line index; one past the text reads as no declaration.
    fn declares(&self, line: usize) -> bool {
        self.declarations.get(line).copied().unwrap_or(false)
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
    /// The lines, with the lines each word is on and the one value each
    /// name is assigned before a use.
    text: Text<'a>,
    /// The identifiers a located declaration (`char *optarg; // @...`)
    /// types `char *`, once read.
    char_globals: OnceCell<BTreeSet<String>>,
    /// The text after `// signature: ` of each signature line, in order,
    /// once read.
    signatures: OnceCell<Vec<&'a str>>,
    /// What the writes of each stack local asked about make of it, once
    /// read.
    stepped: RefCell<BTreeMap<String, Option<Stepped<'a>>>>,
}

impl<'a> Definers<'a> {
    /// Returns a function's definers, none read yet.
    ///
    /// # Arguments
    ///
    /// * `lines` - The function, header lines included.
    fn new(lines: &'a [String]) -> Self {
        Self {
            text: Text::new(lines),
            char_globals: OnceCell::new(),
            signatures: OnceCell::new(),
            stepped: RefCell::default(),
        }
    }

    /// Returns the function's lines.
    ///
    /// # Returns
    ///
    /// The lines, header lines included.
    fn lines(&self) -> &'a [String] {
        self.text.indexed.lines()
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

    /// Returns what the writes of a stack local make of it
    /// ([`Stepped::of`]), reading them the first time.
    ///
    /// # Arguments
    ///
    /// * `name` - The local's name.
    ///
    /// # Returns
    ///
    /// The writes, or `None` when one may give it another value.
    fn stepped(&self, name: &str) -> Option<Stepped<'a>> {
        if let Some(known) = self.stepped.borrow().get(name) {
            return known.clone();
        }
        let read = Stepped::of(self, name);
        self.stepped
            .borrow_mut()
            .insert(name.to_owned(), read.clone());
        read
    }

    /// Splits each signature at its parentheses and commas.
    ///
    /// # Returns
    ///
    /// The trimmed pieces in order: every parameter's declaration is one.
    fn parameters(&self) -> impl Iterator<Item = &'a str> {
        self.signatures()
            .iter()
            .flat_map(|sig| sig.split(['(', ',', ')']))
            .map(str::trim)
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
///
/// Returns the signature's line and replacement only if it changes.
fn propagate_char_ptr_params(
    lines: &[String],
    index: &LocalLines,
    ptrs: &[(String, &'static str)],
) -> Option<(usize, String)> {
    let (sig_idx, signature) = lines
        .iter()
        .enumerate()
        .find(|(_, line)| line.starts_with("// signature: "))?;
    let mut updated: Option<String> = None;
    for (local, ty) in ptrs {
        if *ty != "char*" {
            continue;
        }
        let prefix = format!("{local} = ");
        let Some(param) = index.on(lines, local).into_iter().find_map(|k| {
            let line = lines.get(k)?.trim();
            let p = line.strip_prefix(&prefix)?.strip_suffix(';')?;
            is_param_name(p).then(|| p.to_owned())
        }) else {
            continue;
        };
        if assigned_values(lines, &param) > 0 {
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
            let current = updated.as_deref().unwrap_or(signature);
            if current.contains(&old) {
                updated = Some(current.replace(&old, &format!("char *{param}{suf}")));
            }
        }
    }
    updated.map(|s| (sig_idx, s))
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
        .filter(|l| !l.starts_with("//"))
    {
        for at in word_positions(line, name) {
            seen = true;
            let (head, tail) = around(line, at, name);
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
/// * `chains` - The function's chain writes.
/// * `at` - The lines other than declarations that hold `name`
///   ([`LocalLines::on`]).
/// * `name` - The stack local's name.
fn local_api_pointer(
    definers: &Definers<'_>,
    chains: &ChainWrites<'_>,
    at: &[usize],
    name: &str,
) -> Option<&'static str> {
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
    for (before, line) in on().filter(|(_, l)| !l.starts_with("//")) {
        let chain = chains.writing(before, name);
        if let Some(chain) = chain
            && !check_chain_write(
                definers,
                name,
                chain.value,
                before,
                &mut found,
                &mut byte_step,
            )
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
        let tokens = LazyCell::new(|| Line::of(line));
        for at in word_positions(line, name) {
            let (head, tail) = around(line, at, name);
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
                &tokens,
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

/// Returns what a line holds before and after the name at byte `at`.
///
/// # Arguments
///
/// * `line` - The line.
/// * `at` - The byte the name starts at.
/// * `name` - The name.
fn around<'l>(line: &'l str, at: usize, name: &str) -> (&'l str, &'l str) {
    let head = line.get(..at).unwrap_or("");
    (head, line.get(at + name.len()..).unwrap_or(""))
}

/// Checks that a read or step of `name` at byte `at` in `line` is compatible
/// with a library pointer type (`char*` or `FILE*`).
///
/// # Arguments
///
/// * `definers` - The function, header lines included, with what
///   declares or defines each name.
/// * `line` - The line containing the occurrence, split into tokens when
///   first read.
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
fn check_pointer_read<'t>(
    definers: &Definers<'_>,
    line: &LazyCell<Line<'t>, impl FnOnce() -> Line<'t>>,
    at: usize,
    before: usize,
    head: &str,
    tail: &str,
    found: &mut Option<&'static str>,
    byte_step: &mut bool,
) -> bool {
    if head.ends_with(" = ")
        && (tail.starts_with(" - ")
            || (tail.starts_with(" + ")
                && added_pointer(definers, sum_tail(tail), before).is_none()))
    {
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
    let Some(k) = line.token_at(at) else {
        return false;
    };
    match known_slot(&definers.text, line, k, before) {
        Some(Slot::Narrow(_)) => false,
        Some(Slot::Pointer(t)) => {
            let mapped = match t.as_str() {
                "char *" => "char*",
                "FILE *" => "FILE*",
                _ => return false,
            };
            agrees(found, mapped)
        }
        Some(Slot::Other) | None => !bit_operand(line, k) && whole_read(line, k),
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
    rhs_agrees(definers, rhs, before, found)
}

/// Tells whether an assigned value may be a pointer of the type found,
/// taking its type when it is a known one.
///
/// # Arguments
///
/// * `definers` - The function, header lines included, with what
///   declares or defines each name.
/// * `rhs` - The value assigned.
/// * `before` - The line index of the assignment.
/// * `found` - The pointer type found so far.
fn rhs_agrees(
    definers: &Definers<'_>,
    rhs: &str,
    before: usize,
    found: &mut Option<&'static str>,
) -> bool {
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
    let l = Line::of(rhs);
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
        && is_sum(definers, &l)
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
    for p in definers.parameters() {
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
        if declares_narrow(p, rhs) {
            return RhsType::NonPointer;
        }
    }
    if let Some(src) = definers.text.sole_rhs(rhs, before) {
        return classify_rhs(definers, src, depth + 1, before);
    }
    RhsType::Neutral
}

/// Tells whether a parameter's declaration gives `name` a narrow integer
/// type ([`narrow_type`]).
///
/// # Arguments
///
/// * `param` - The declaration, `uint32_t a2`.
/// * `name` - An identifier.
fn declares_narrow(param: &str, name: &str) -> bool {
    param
        .rsplit_once(' ')
        .is_some_and(|(ty, n)| n == name && narrow_type(ty.trim()).is_some())
}

/// Tells whether `param`'s layout is a contiguous run of two or more `u64`
/// fields from offset zero, every one of them read as a string.
pub(super) fn string_pointer_array(lines: &[String], param: &str) -> bool {
    let Some(layout) = layouts(lines, param).next() else {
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

/// Returns the fields of each `// layout` note on `param`, in line order.
///
/// # Arguments
///
/// * `lines` - The function, header lines included.
/// * `param` - The parameter name.
fn layouts<'l>(lines: &'l [String], param: &str) -> impl Iterator<Item = &'l str> {
    let prefix = format!("// layout {param}: ");
    lines
        .iter()
        .filter_map(move |l| l.strip_prefix(prefix.as_str()))
}

/// Tells whether `param`'s layout is a single `0x0 u32` field copied to or
/// from a stack local and never used otherwise.
pub(super) fn single_field_int_ptr(lines: &[String], param: &str) -> bool {
    if !layouts(lines, param).any(|l| l == "0x0 u32") {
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
    if !layouts(lines, param).any(|l| l == "0x0 u64") {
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

/// Returns what a stack word local's own lines say of its type, and the
/// word locals a copy links it to.
///
/// The local may only step by bytes or compare with what it copies. A
/// chain write (`a = b = v;`) whose other targets a typed local is among
/// gives that type, and its value is not read; the targets it links are
/// [`ChainWrites::siblings`].
///
/// # Arguments
///
/// * `definers` - The function, header lines included, with what
///   declares or defines each name.
/// * `chains` - The function's chain writes.
/// * `shared` - The type a typed target of each chain write that links
///   its targets gives, by line ([`ChainWrites::shared`]).
/// * `at` - The lines other than declarations that hold `name`
///   ([`LocalLines::on`]).
/// * `name` - The stack local's name.
/// * `ptrs` - Stack locals already resolved to library pointer types.
/// * `words` - The untyped stack word locals a copy may link to.
///
/// # Returns
///
/// What its lines say, or `None` when a use rules a pointer out: its
/// address is taken, a use or a value written to it is no pointer, or
/// two uses give different types.
fn local_copies(
    definers: &Definers<'_>,
    chains: &ChainWrites<'_>,
    shared: &BTreeMap<usize, &'static str>,
    at: &[usize],
    name: &str,
    ptrs: &Pointers,
    words: &BTreeMap<&str, Local>,
) -> Option<Copies> {
    let lines = definers.lines();
    let address = format!("&{name}");
    let on = || at.iter().filter_map(|&k| Some((k, lines.get(k)?)));
    if on().any(|(_, l)| !l.starts_with("//") && l.contains(&address)) {
        return None;
    }
    let mut copies = Copies::default();
    for (before, line) in on().filter(|(_, l)| !l.starts_with("//")) {
        let chain = chains.writing(before, name);
        let tokens = LazyCell::new(|| Line::of(line));
        for at in word_positions(line, name) {
            let (head, tail) = around(line, at, name);
            if chain.is_some() && (tail.starts_with(" = ") || head.ends_with(" = ")) {
                continue;
            }
            if !check_pointer_read(
                definers,
                &tokens,
                at,
                before,
                head,
                tail,
                &mut copies.found,
                &mut copies.byte_step,
            ) {
                return None;
            }
        }
        if let Some(chain) = chain {
            let rhs = chain.value;
            if let Some(&ty) = shared.get(&before) {
                if !agrees(&mut copies.found, ty) {
                    return None;
                }
                continue;
            }
            let (base, stepped) = stepped_base(rhs)?;
            if stepped
                && base != name
                && let Some(ty) = added_pointer(definers, rhs, before)
            {
                let sum_agrees = if ty == "char*" && is_ident(base) {
                    agrees(&mut copies.found, ty)
                } else {
                    rhs_agrees(definers, rhs, before, &mut copies.found)
                };
                if !sum_agrees {
                    return None;
                }
                continue;
            }
            if let Some(ty) = ptrs.get(base) {
                if !agrees(&mut copies.found, ty) {
                    return None;
                }
                copies.byte_step |= stepped;
            } else if let Some(&j) = words.get(base) {
                copies.sources.push((j, before));
                copies.byte_step |= stepped;
            } else if !matches!(rhs, "0" | "NULL" | "nullptr")
                && !matches!(classify_rhs(definers, rhs, 0, before), RhsType::Neutral)
            {
                return None;
            }
        } else if let Some((lhs, rhs)) = (statement(line).and_then(|s| s.split_once(" = ")))
            .or_else(|| {
                header_parts(line.trim())
                    .next()
                    .and_then(|init| init.split_once(" = "))
            })
            && rhs.split(" + ").next().unwrap_or("") == name
        {
            if let Some(ty) = ptrs.get(lhs) {
                if !agrees(&mut copies.found, ty) {
                    return None;
                }
            } else if let Some(&j) = words.get(lhs) {
                copies.targets.push(j);
            }
        }
    }
    Some(copies)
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
/// * `chains` - The function's chain writes.
/// * `at` - The lines other than declarations that hold `name`
///   ([`LocalLines::on`]).
/// * `name` - The local's name, a `local_` one.
fn is_bool_local(lines: &[String], chains: &ChainWrites<'_>, at: &[usize], name: &str) -> bool {
    let (mut zero, mut one, mut rel_write, mut reads) = (false, false, false, 0usize);
    let mut all_reads_zero_test = true;
    for (k, line) in (at.iter())
        .filter_map(|&k| Some((k, lines.get(k)?)))
        .filter(|(_, l)| !l.starts_with("//"))
    {
        let positions = word_positions(line, name);
        if positions.is_empty() {
            continue;
        }
        let chain = chains.writing(k, name);
        if let Some(&ChainWrite { value: rhs, .. }) = chain {
            if matches!(rhs, "0" | "false") {
                zero = true;
            } else if matches!(rhs, "1" | "true") {
                one = true;
            } else if is_bool_expr(rhs) {
                rel_write = true;
            } else {
                return false;
            }
        }
        for at in positions {
            let (head, tail) = around(line, at, name);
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
    let l = Line::of(rhs.trim());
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
            "*" if depth == 0 && follows_operand(&l, k) => arith = true,
            _ => {}
        }
    }
    depth == 0 && (rel_or_logic || (l.is(0, "!") && !arith))
}

/// Tells whether no operator at an expression's top level keeps a pointer
/// plus an offset from being a pointer.
///
/// `*`, `/` and `%` bind inside an operand of the sum, and a `-` before an
/// integer literal or a narrow parameter steps back. Any other `-` may be a
/// pointer difference. Every operator that binds looser than `+` takes the
/// sum as its operand.
///
/// # Arguments
///
/// * `definers` - The function, whose signature types the parameters.
/// * `l` - The expression.
fn is_sum(definers: &Definers<'_>, l: &Line<'_>) -> bool {
    let mut depth = 0i32;
    for (k, tok) in l.toks.iter().enumerate() {
        match l.word(k) {
            "(" | "[" => depth += 1,
            ")" | "]" => depth -= 1,
            "+" | "*" | "/" | "%" | "->" | "." | "::" => {}
            "-" if parse_const(l.word(k + 1)).is_some()
                || (definers.parameters()).any(|p| declares_narrow(p, l.word(k + 1))) => {}
            _ if depth == 0 && tok.lex == Lex::Punct && follows_operand(l, k) => return false,
            _ => {}
        }
    }
    true
}

/// Tells whether the token before token `k` ends an operand, so an operator
/// at `k` is binary.
///
/// # Arguments
///
/// * `l` - The expression.
/// * `k` - The operator's index.
fn follows_operand(l: &Line<'_>, k: usize) -> bool {
    k > 0 && (matches!(l.word(k - 1), ")" | "]") || l.toks[k - 1].lex != Lex::Punct)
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
