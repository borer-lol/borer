//! Addresses as an agent types them: hex, decimal or a name, resolved to
//! a virtual address or a function entry, with the nearest names offered
//! when nothing matches.

use std::fmt;

use super::decompile::expr_render::{bare as bare_spelling, told_symbol};
use super::decorated::{NAME_BLOCK, NAME_BLOCKS_MIN, split_decorated};
use super::*;
use crate::cancel::Cancel;
use crate::program::Arch;
use crate::search::demangled_or_raw;

/// Parses an address as typed by an agent.
///
/// Bare digits are decimal: `140001064` is `0x8583f28`, and hex takes its
/// `0x`. Text with a hex letter and no `0x` (`14000106a`) can only be hex,
/// so it reads as hex. A name that spells a number (`cafe`, `1234`) is
/// [`resolve`]'s to find before this reading applies.
///
/// # Arguments
///
/// * `s` - `0x`-prefixed hex, plain decimal, or bare hex; surrounding whitespace is ignored.
///
/// # Returns
///
/// The address, or `None` when `s` is not a number in any of those forms.
pub fn parse_addr(s: &str) -> Option<u64> {
    let t = s.trim();
    if let Some(h) = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) {
        return u64::from_str_radix(h, 16).ok();
    }
    t.parse::<u64>()
        .ok()
        .or_else(|| u64::from_str_radix(t, 16).ok())
}

/// Tells whether address text carries a `0x` prefix, the one spelling that
/// is an address whatever names exist.
///
/// # Arguments
///
/// * `s` - The text as typed; surrounding whitespace is ignored.
#[must_use]
pub fn hex_prefixed(s: &str) -> bool {
    let t = s.trim();
    t.starts_with("0x") || t.starts_with("0X")
}

/// Parses a file offset as typed by an agent: `off:` or `off=`, in any
/// case, before a number.
///
/// Bytes no section maps (an overlay, the headers, a file with no
/// sections) have no virtual address, so a read names them by where they
/// sit in the file. `off=` is how `strings` and `search` print such a
/// place, so a row can be read back as it was printed.
///
/// # Arguments
///
/// * `s` - The text; the number after the prefix takes any form
///   [`parse_addr`] accepts.
///
/// # Returns
///
/// The offset, or `None` when `s` is not an offset in that form.
pub fn parse_off(s: &str) -> Option<u64> {
    parse_addr(after_prefix(s.trim(), "off")?)
}

/// Returns the text after a prefix word and `:` or `=`, the word in any
/// case (`rva:`, `RVA=`, `off:`).
///
/// # Arguments
///
/// * `text` - The text as typed.
/// * `word` - The prefix word, lowercase ASCII.
///
/// # Returns
///
/// `None` when the text does not start with the prefix.
pub(crate) fn after_prefix<'t>(text: &'t str, word: &str) -> Option<&'t str> {
    text.get(..word.len())
        .filter(|head| head.eq_ignore_ascii_case(word))?;
    text.get(word.len()..)?.strip_prefix([':', '='])
}

/// Returns the virtual address of a relative address inside the loaded
/// image.
///
/// The image ends where its last section that maps any byte ends: an
/// empty section (a `.tbss` past the rest) does not extend it.
///
/// # Arguments
///
/// * `program` - Supplies the image base and the sections.
/// * `rva` - The address relative to the image base.
///
/// # Errors
///
/// When the address is at or past the image's end, naming the image's
/// range.
pub fn rva_va(program: &Program, rva: u64) -> Result<u64, String> {
    let base = program.image_base;
    let size = program
        .sections
        .iter()
        .map(crate::program::Section::span)
        .filter(|span| !span.is_empty())
        .map(|span| span.end)
        .fold(base, u64::max)
        .saturating_sub(base);
    (rva < size)
        .then(|| base.checked_add(rva))
        .flatten()
        .ok_or_else(|| {
            format!(
                "rva {rva:#x} is past the image, which spans rva 0x0..{size:#x} ({base:#x}..{:#x})",
                base.saturating_add(size)
            )
        })
}

/// Reads text that is an address whatever names exist.
///
/// # Arguments
///
/// * `s` - The text as typed; surrounding whitespace is ignored.
///
/// # Returns
///
/// The address, or `None` for text without `0x` ([`hex_prefixed`]) or with
/// more than a number behind it.
#[must_use]
pub fn hex_address(s: &str) -> Option<u64> {
    parse_addr(s).filter(|_| hex_prefixed(s))
}

/// Returns the virtual address of a place written relative to the image
/// or the file: `rva:<n>`, `off:<n>`, or `<module>+<n>` where the module
/// is the loaded file's name.
///
/// Every number reads as [`parse_addr`] reads it: hex with `0x` or a hex
/// letter, decimal otherwise, so `game.dll+0x1040` and `MyApp + 4160`
/// are one offset. A prefix takes `:` or `=` and any case. The module
/// matches the file's name with any number of its extensions stripped, in
/// any case; a module that is not the loaded file is not this form
/// ([`image_miss`] says so).
///
/// # Arguments
///
/// * `program` - Supplies the image base, the sections and the file's name.
/// * `text` - The place as typed.
///
/// # Returns
///
/// `None` when the text is in none of the forms; else the address, or
/// why it is none: an offset past the image ([`rva_va`]) or a file offset
/// no section maps.
#[must_use]
pub fn relative_va(program: &Program, text: &str) -> Option<Result<u64, String>> {
    let t = text.trim();
    if let Some(off) = parse_off(t) {
        return Some(
            program
                .offset_to_va(off)
                .ok_or_else(|| format!("file offset {off:#x} is in no mapped section")),
        );
    }
    if let Some(rva) = after_prefix(t, "rva").and_then(parse_addr) {
        return Some(rva_va(program, rva));
    }
    let (module, off) = module_offset(t)?;
    let rva = parse_addr(off)?;
    names_file(program, module).then(|| rva_va(program, rva))
}

/// Returns what a miss adds when its text is written in a relative form
/// that names no place: a prefix with no number, an offset past 64 bits,
/// or a head that is not the loaded file's name.
///
/// # Arguments
///
/// * `program` - Supplies the file's name.
/// * `text` - The text that matched nothing.
///
/// # Returns
///
/// The clause, starting `; `, or nothing.
#[must_use]
pub fn image_miss(program: &Program, text: &str) -> String {
    let t = text.trim();
    if let Some(word) = ["rva", "off"]
        .into_iter()
        .find(|word| after_prefix(t, word).is_some())
    {
        return format!("; {word}: takes a number, 0x-hex or decimal");
    }
    let Some((head, off)) = module_offset(t) else {
        return String::new();
    };
    let digits = off
        .strip_prefix("0x")
        .or_else(|| off.strip_prefix("0X"))
        .unwrap_or(off);
    let number = !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_hexdigit());
    match (number, parse_addr(off)) {
        (true, None) => format!("; the offset {off} does not fit 64 bits"),
        (true, Some(_)) if !head.is_empty() && !names_file(program, head) => format!(
            "; if {head} names a module, it is not the loaded file ({}): load it to read its addresses",
            file_name(program)
        ),
        (true, Some(_)) | (false, _) => String::new(),
    }
}

/// Splits `<module>+<n>` at its last `+` into the module and the
/// offset's text, each trimmed.
///
/// # Arguments
///
/// * `t` - The trimmed text.
///
/// # Returns
///
/// `None` when the text holds no `+`.
fn module_offset(t: &str) -> Option<(&str, &str)> {
    let (module, off) = t.rsplit_once('+')?;
    Some((module.trim(), off.trim()))
}

/// Returns the loaded file's name, empty when it has none.
///
/// # Arguments
///
/// * `program` - Supplies the path.
fn file_name(program: &Program) -> String {
    program
        .path
        .file_name()
        .map_or_else(String::new, |n| n.to_string_lossy().into_owned())
}

/// Tells whether a module name is the loaded file's with any number of
/// its trailing extensions stripped (`libfoo.so.1`, `libfoo.so` or
/// `libfoo`), in any case.
///
/// # Arguments
///
/// * `program` - Supplies the path.
/// * `module` - The name as typed.
fn names_file(program: &Program, module: &str) -> bool {
    let file = file_name(program);
    std::iter::successors(Some(file.as_str()), |name| {
        name.rsplit_once('.').map(|(stem, _)| stem)
    })
    .any(|name| !name.is_empty() && name.eq_ignore_ascii_case(module))
}

/// Returns the entry of the discovered function containing an address.
///
/// An import's slot holds a pointer to code in another module, so asking
/// for the function there (`decompile GetLastError` where no thunk wraps
/// it) is answered with what the slot is, not as a function not found.
/// The start of a .NET method's IL body is refused the same way: it is not
/// x86 code, and a function a sweep made of its bytes would be noise.
///
/// # Arguments
///
/// * `program` - Supplies the symbol table.
/// * `analysis` - Supplies the functions.
/// * `va` - The address.
///
/// # Returns
///
/// The function's entry.
///
/// # Errors
///
/// Says the address is an import's slot or an IL body, or that no
/// discovered function contains it ([`no_function_at`]).
pub fn function_entry(program: &Program, analysis: &Analysis, va: u64) -> Result<u64, String> {
    if let Some(m) = program
        .clr()
        .and_then(|c| c.method_at(program.image_base, va))
        .filter(|m| m.body == crate::clr::Body::Il)
    {
        return Err(format!(
            "{va:#x} is the IL body of .NET method {:#010x} {}: borer does not decompile IL; disassemble_function, function, function_strings and xrefs on it read its CIL; borer://clr lists the methods",
            m.token, m.name
        ));
    }
    if let Some(f) = analysis.function_at(va) {
        return Ok(f.entry);
    }
    match analysis.import_at(program, va) {
        Some(s) => Err(format!(
            "{va:#x} is the import slot of {}: its code is in another module, so no function here; xrefs {va:#x} lists its callers",
            s.name
        )),
        None => Err(no_function_at(program, analysis, va)),
    }
}

/// Says that no discovered function contains `va`, and what to try.
///
/// An address in a section the file holds no bytes for names that
/// section and why it holds none there. One no section declares names the
/// image's span, says whether it lies between sections or outside them
/// and, when the image base plus it is mapped, that address, since an RVA
/// passed for a virtual address is the usual slip; one inside names the
/// nearest function before it.
///
/// # Arguments
///
/// * `program` - Supplies the sections and the image base.
/// * `analysis` - Supplies the functions.
/// * `va` - The address no function contains.
///
/// # Returns
///
/// The sentence a tool answers with.
#[must_use]
pub fn no_function_at(program: &Program, analysis: &Analysis, va: u64) -> String {
    let span = program
        .sections
        .iter()
        .map(|s| (s.span().start, s.span().end))
        .reduce(|(lo, hi), (a, b)| (lo.min(a), hi.max(b)));
    match span {
        Some((lo, hi)) if program.section_at(va).is_none() => {
            if let Some(why) = program.unbacked_at(va) {
                return format!("no discovered function contains {va:#x}: it is {why}");
            }
            let rva = program
                .image_base
                .checked_add(va)
                .filter(|&at| at != va && program.declared_at(at).is_some())
                .map_or_else(String::new, |at| {
                    format!("; as an RVA it is {at:#x}, which is mapped")
                });
            let place = if (lo..hi).contains(&va) {
                "in no section, between the image's sections"
            } else {
                "outside the image"
            };
            format!(
                "no discovered function contains {va:#x}: it is {place} ({lo:#x}..{hi:#x}){rva}"
            )
        }
        Some(_) | None => {
            let before = analysis
                .functions
                .iter()
                .take_while(|f| f.entry <= va)
                .last()
                .map_or_else(String::new, |f| {
                    format!(
                        "; the nearest function before it is {} at {:#x}",
                        f.name
                            .as_deref()
                            .map_or_else(|| format!("sub_{:x}", f.entry), str::to_owned),
                        f.entry
                    )
                });
            format!("no discovered function contains {va:#x}{before}")
        }
    }
}

/// Why a text denotes no address, each cause with its message.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ResolveError {
    /// The request was stopped before the names were indexed, so whether the
    /// text names something is not known.
    Stopped(String),
    /// The text names nothing, or a place the image does not have.
    Unknown(String),
    /// The text names several addresses.
    Ambiguous(String),
}

impl fmt::Display for ResolveError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Stopped(why) | Self::Unknown(why) | Self::Ambiguous(why) => f.write_str(why),
        }
    }
}

impl std::error::Error for ResolveError {}

impl From<ResolveError> for String {
    /// Returns the message.
    fn from(error: ResolveError) -> Self {
        match error {
            ResolveError::Stopped(why)
            | ResolveError::Unknown(why)
            | ResolveError::Ambiguous(why) => why,
        }
    }
}

/// Reads a text that denotes no one address as none, for a caller that then
/// tries it as something else.
///
/// # Arguments
///
/// * `found` - What the text resolved to.
///
/// # Errors
///
/// [`ResolveError::Stopped`], since the text may still denote one.
pub fn unless_stopped(found: Result<u64, ResolveError>) -> Result<Option<u64>, ResolveError> {
    match found {
        Ok(va) => Ok(Some(va)),
        Err(ResolveError::Unknown(_) | ResolveError::Ambiguous(_)) => Ok(None),
        Err(stopped @ ResolveError::Stopped(_)) => Err(stopped),
    }
}

/// Resolves an address or a name to a virtual address.
///
/// Names match case-insensitively against overlay names, discovered function
/// names, `sub_<hex>`, and symbols (imports and exports, with or without
/// their `dll!` prefix, mangled or demangled). The names the decompiler
/// writes for a class's singleton global (`Class::instance`) and its vtable
/// (`Class::vftable`) resolve too, so a live read can start from either. An
/// import named by both its IAT slot and a thunk function resolves to the
/// function, the thing tools decompile, graph and cross-reference.
///
/// `0x`-prefixed text is always an address. Any other text is looked up as
/// a name first and read as a number ([`parse_addr`]) only when no name
/// matches: a function named `add`, `cafe` or `1234` was unreachable by
/// name while the number reading came first. Text no name matches that is
/// written relative to the image or the file, `rva:<n>`, `off:<n>` or
/// `<module>+<n>`, is read through the image base ([`relative_va`]).
///
/// # Arguments
///
/// * `program` - Supplies the symbol table.
/// * `analysis` - Supplies function names and entries.
/// * `overlay` - Supplies user names.
/// * `text` - An address in any form [`parse_addr`] or [`relative_va`]
///   accepts, or a name.
///
/// # Returns
///
/// The unique address the text denotes.
///
/// # Errors
///
/// [`ResolveError::Unknown`] when nothing matches (with the tools to try
/// next), or when a relative place lies past the image or in no section; a
/// miss written as an `rva:` or as another module's offset says so
/// ([`image_miss`]). As [`resolve_name`] when several addresses match or the
/// request was stopped.
pub fn resolve(
    program: &Program,
    analysis: &Analysis,
    overlay: &Overlay,
    text: &str,
) -> Result<u64, ResolveError> {
    resolve_noting(program, analysis, overlay, text, String::new)
}

/// Resolves an address or a name as [`resolve`] does, and a name nothing
/// matches is answered with the names nearest it ([`nearest_names`]).
///
/// For an agent's argument, where the right name one edit away saves a
/// listing; [`resolve`] stays without the search for callers that try
/// many names and use only the hits.
///
/// # Arguments
///
/// * `program` - Supplies the symbol table.
/// * `analysis` - Supplies function names and entries.
/// * `overlay` - Supplies user names.
/// * `text` - An address in any form [`parse_addr`] accepts, or a name.
///
/// # Returns
///
/// The unique address the text denotes.
///
/// # Errors
///
/// As [`resolve`], a miss naming up to [`NEAREST_NAMES`] names.
pub fn resolve_suggesting(
    program: &Program,
    analysis: &Analysis,
    overlay: &Overlay,
    text: &str,
) -> Result<u64, ResolveError> {
    resolve_noting(program, analysis, overlay, text, || {
        let near = nearest_names(program, analysis, overlay, text);
        if near.is_empty() {
            String::new()
        } else {
            format!("; nearest: {}", near.join(", "))
        }
    })
}

/// What a name nothing matches ends with: the tools that list the names,
/// in the MCP tools' syntax. A caller speaking another syntax (the CLI)
/// replaces it with its own.
pub const LIST_HINT: &str = "; try functions(filter=...) or symbols(filter=...)";

/// Most names a miss suggests ([`resolve_suggesting`]).
pub const NEAREST_NAMES: usize = 3;

/// Returns the names nearest one that names nothing.
///
/// The candidates are the overlay's names, and the functions' and mapped
/// symbols' names without their `dll!` prefix, as [`resolve`] matches
/// them, ranked by [`crate::text::nearest`].
///
/// # Arguments
///
/// * `program` - Supplies the symbol table.
/// * `analysis` - Supplies function names.
/// * `overlay` - Supplies user names.
/// * `text` - The name that matched nothing.
///
/// # Returns
///
/// At most [`NEAREST_NAMES`] names, nearest first, each escaped to one line.
#[must_use]
pub fn nearest_names(
    program: &Program,
    analysis: &Analysis,
    overlay: &Overlay,
    text: &str,
) -> Vec<String> {
    let names = overlay
        .names
        .values()
        .map(String::as_str)
        .chain(
            analysis
                .functions
                .iter()
                .filter_map(|f| f.name.as_deref().map(bare_name)),
        )
        .chain(
            program
                .symbols
                .iter()
                .filter(|s| s.addr != 0)
                .map(|s| bare_name(&s.name)),
        );
    crate::text::nearest(text, names, NEAREST_NAMES)
        .into_iter()
        .map(crate::text::one_line)
        .collect()
}

/// What [`resolve`] finds a name by besides the overlay: a function, by its
/// entry, or a mapped symbol, by its place in [`Program::symbols`].
///
/// Ordered as [`NameRow`]s of one name are: functions first, each kind in
/// its table's order.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Named {
    /// The function with this entry.
    Function(u64),
    /// The symbol at this index.
    Symbol(usize),
}

/// Longest lowercased name, in bytes, the index holds as text.
///
/// It is meant to hold an ordinary C++ signature whole, and bounds what a
/// symbol of thirty bytes, which can spell a megabyte, makes the index hold.
const NAME_KEPT: usize = 256;

/// A lowercased name as [`name_index`] holds it, a function of the name
/// alone, so equal keys are equal names.
#[derive(Debug, PartialEq, Eq, PartialOrd, Ord)]
enum NameKey {
    /// The name.
    Text(Box<str>),
    /// The first bytes of the SHA-256 of a name past [`NAME_KEPT`]; a file
    /// can aim a weaker hash at another's name.
    Digest([u8; 16]),
}

impl NameKey {
    /// Returns the key of a name.
    ///
    /// # Arguments
    ///
    /// * `lower` - The lowercased name.
    fn of(lower: String) -> Self {
        if lower.len() <= NAME_KEPT {
            return Self::Text(lower.into_boxed_str());
        }
        let digest = crate::hashing::sha256(lower.as_bytes());
        Self::Digest(digest.first_chunk().copied().unwrap_or_default())
    }

    /// Returns the hash [`name_index`] sorts by before the key itself.
    fn hash(&self) -> u64 {
        let mut h = reads::FNV_BASIS;
        match self {
            Self::Text(text) => reads::fnv1a(&mut h, text.as_bytes()),
            Self::Digest(digest) => reads::fnv1a(&mut h, digest),
        }
        h
    }
}

/// One name and one thing that goes by it, as [`name_index`] gathers them.
#[derive(Debug, PartialEq, Eq, PartialOrd, Ord)]
struct NameRow {
    /// The key's hash, which tells most names apart without reading them.
    /// Names made to share one still differ by their key.
    hash: u64,
    /// The name.
    key: NameKey,
    /// What goes by it.
    named: Named,
}

/// One name of a [`NameIndex`].
#[derive(Debug)]
struct NameEntry {
    /// The key's hash.
    hash: u64,
    /// The name.
    key: NameKey,
    /// The first place in [`NameIndex::named`] of what goes by it, up to the
    /// next name's.
    from: usize,
}

/// Parts [`sort_rows`] sorts the rows in, one for each value of the first byte
/// of a hash.
const NAME_PARTS: usize = 1 << u8::BITS;

/// What goes by each lowercased name, a name many symbols share held once.
#[derive(Debug)]
struct NameIndex {
    /// Each name once, by hash, then by key.
    names: Vec<NameEntry>,
    /// What goes by the names, one name after another, in the order of
    /// [`Named`] under each.
    named: Vec<Named>,
}

impl NameIndex {
    /// Indexes rows in any order.
    ///
    /// The rows are sorted, not hashed into a table, so no choice of names
    /// makes them collide.
    ///
    /// # Arguments
    ///
    /// * `rows` - A row for each name of each function and symbol.
    ///
    /// # Returns
    ///
    /// The index, `None` when a raised [`Cancel`] in force stopped the sort.
    fn of(mut rows: Vec<NameRow>) -> Option<Self> {
        if !sort_rows(&mut rows) {
            return None;
        }
        let named = rows.iter().map(|row| row.named).collect();
        let mut names: Vec<NameEntry> = rows
            .into_iter()
            .enumerate()
            .map(|(from, NameRow { hash, key, .. })| NameEntry { hash, key, from })
            .collect();
        names.dedup_by(|next, kept| next.hash == kept.hash && next.key == kept.key);
        names.shrink_to_fit();
        Some(Self { names, named })
    }

    /// Returns what goes by a name, functions first.
    ///
    /// # Arguments
    ///
    /// * `lower` - The lowercased name.
    fn named(&self, lower: &str) -> &[Named] {
        let key = NameKey::of(lower.to_owned());
        let sought = (key.hash(), &key);
        let Ok(at) = self
            .names
            .binary_search_by(|name| (name.hash, &name.key).cmp(&sought))
        else {
            return &[];
        };
        let mut starts = self.names.iter().skip(at).map(|name| name.from);
        let from = starts.next().unwrap_or_default();
        let to = starts.next().unwrap_or(self.named.len());
        self.named.get(from..to).unwrap_or_default()
    }
}

/// Sorts rows in place, looking for a raised [`Cancel`] in force between two
/// short sorts.
///
/// The rows are swapped into the part their hash starts with first, and each
/// part is sorted on its own.
///
/// # Arguments
///
/// * `rows` - The rows, in any order.
///
/// # Returns
///
/// Whether the rows are sorted, `false` when the flag stopped it.
#[must_use]
fn sort_rows(rows: &mut [NameRow]) -> bool {
    let part = |row: &NameRow| usize::from(row.hash.to_be_bytes()[0]);
    let mut ends = [0; NAME_PARTS];
    for row in &*rows {
        ends[part(row)] += 1;
    }
    let mut next = [0; NAME_PARTS];
    let mut start = 0;
    for (next, end) in next.iter_mut().zip(&mut ends) {
        *next = start;
        start += *end;
        *end = start;
    }
    let mut start = 0;
    for (at, &end) in ends.iter().enumerate() {
        if Cancel::raised() {
            return false;
        }
        while next[at] < end {
            let to = part(&rows[next[at]]);
            if to != at {
                rows.swap(next[at], next[to]);
            }
            next[to] += 1;
        }
        rows[start..end].sort_unstable();
        start = end;
    }
    true
}

/// Files a function or a symbol under each lowercased name it is matched by:
/// its name, then its bare name, its demangled form and the form the
/// pseudo-C prints it in, where they differ.
///
/// # Arguments
///
/// * `rows` - Receives a row per name.
/// * `named` - The function or symbol.
/// * `name` - The name as stored.
/// * `shown` - Its demangled form, for a name matched by that too.
/// * `arch` - What the code runs on, for the form the pseudo-C prints.
fn file_names(rows: &mut Vec<NameRow>, named: Named, name: &str, shown: Option<&str>, arch: Arch) {
    let bare = bare_name(name);
    let bare_differs = Some(bare).filter(|&bare| bare != name);
    let shown_differs = shown.filter(|&shown| shown != name && shown != bare);
    let printed = bare_spelling(arch, shown.unwrap_or(name));
    let printed_differs = Some(&*printed)
        .filter(|&printed| printed != name && printed != bare && Some(printed) != shown);
    let names = [Some(name), bare_differs, shown_differs, printed_differs];
    rows.extend(names.into_iter().flatten().map(|name| {
        let key = NameKey::of(name.to_lowercase());
        NameRow {
            hash: key.hash(),
            key,
            named,
        }
    }));
}

/// Files the mapped symbols of a run of the symbol table ([`file_names`]),
/// up to the first one a raised [`Cancel`] in force is seen at.
///
/// # Arguments
///
/// * `rows` - Receives the rows.
/// * `first` - The place of the run's first symbol in the table.
/// * `symbols` - The run.
/// * `arch` - What the code runs on.
fn file_symbols(rows: &mut Vec<NameRow>, first: usize, symbols: &[Symbol], arch: Arch) {
    for (at, s) in (first..).zip(symbols).filter(|(_, s)| s.addr != 0) {
        if Cancel::raised() {
            return;
        }
        let shown = demangled_or_raw(&s.name);
        file_names(rows, Named::Symbol(at), &s.name, Some(&shown), arch);
    }
}

/// Returns every function and mapped symbol by each lowercased name
/// [`resolve`] matches it by ([`file_names`]), built once per analysis.
///
/// A lookup walked every function and symbol, demangling each, per name:
/// most of a millisecond on a DLL of a few thousand functions, in every tool
/// given a name.
///
/// # Arguments
///
/// * `program` - Supplies the symbol table.
/// * `analysis` - Supplies function names and entries, and holds the index.
///
/// # Returns
///
/// The index, `None` when a raised [`Cancel`] in force stopped it before it
/// was whole; the next lookup builds it afresh.
fn name_index(program: &Program, analysis: &Analysis) -> Arc<Option<NameIndex>> {
    analysis.derived.get_or_build("name_index", (), || {
        let mut rows = Vec::new();
        for f in &analysis.functions {
            if Cancel::raised() {
                return None;
            }
            if let Some(name) = &f.name {
                file_names(
                    &mut rows,
                    Named::Function(f.entry),
                    name,
                    None,
                    program.arch,
                );
            }
        }
        let (few, many) = split_decorated(&program.symbols);
        file_symbols(&mut rows, 0, few, program.arch);
        let firsts = (few.len()..).step_by(NAME_BLOCK);
        let blocks: Vec<(usize, &[Symbol])> = firsts.zip(many.chunks(NAME_BLOCK)).collect();
        let filed = striped_with(
            &blocks,
            NAME_BLOCKS_MIN,
            || (),
            |(), &(first, symbols)| {
                let mut rows = Vec::new();
                file_symbols(&mut rows, first, symbols, program.arch);
                rows.shrink_to_fit();
                rows
            },
        );
        if Cancel::raised() {
            return None;
        }
        rows.reserve_exact(filed.iter().map(Vec::len).sum());
        for block in filed {
            rows.extend(block);
        }
        NameIndex::of(rows)
    })
}

/// Tells whether `name` lowercases to `lower`, a text already lowercased,
/// allocating only when either holds a character past ASCII.
///
/// # Arguments
///
/// * `name` - The name as stored.
/// * `lower` - The lowercased text it is matched against.
fn lower_eq(name: &str, lower: &str) -> bool {
    if name.is_ascii() && lower.is_ascii() {
        name.eq_ignore_ascii_case(lower)
    } else {
        name.to_lowercase() == lower
    }
}

/// Tells whether a name is `lower` as it is stored, bare or demangled, not
/// only as the pseudo-C prints it.
///
/// # Arguments
///
/// * `name` - The name as stored.
/// * `lower` - The lowercased text it is matched against.
fn stored_as(name: &str, lower: &str) -> bool {
    lower_eq(name, lower)
        || lower_eq(bare_name(name), lower)
        || lower_eq(&demangled_or_raw(name), lower)
}

/// Tells whether the pseudo-C prints a name of the user's as `lower`.
///
/// It reads every name of a project once per name looked up, so the first
/// letter and the length turn away most before the spelling is worked out.
///
/// # Arguments
///
/// * `arch` - What the code runs on.
/// * `name` - The name as stated.
/// * `lower` - The lowercased text it is matched against.
fn printed_as(arch: Arch, name: &str, lower: &str) -> bool {
    let bare = bare_name(name).as_bytes();
    bare.len() <= lower.len()
        && bare
            .first()
            .zip(lower.as_bytes().first())
            .is_some_and(|(a, b)| *b == b'_' || !a.is_ascii() || a.eq_ignore_ascii_case(b))
        && lower_eq(&bare_spelling(arch, name), lower)
}

/// The addresses that answer to a name, each with what it is.
type Hits = Vec<(u64, String)>;

/// Keeps one hit an address, and of several addresses the functions, then
/// those the file names itself.
///
/// # Arguments
///
/// * `analysis` - The functions.
/// * `hits` - The hits, in any order.
/// * `own` - The addresses a symbol that is no import gives the name.
fn narrow(analysis: &Analysis, hits: &mut Hits, own: &BTreeSet<u64>) {
    hits.sort();
    hits.dedup_by_key(|h| h.0);
    if hits.iter().any(|(va, _)| analysis.function(*va).is_some()) {
        hits.retain(|(va, _)| analysis.function(*va).is_some());
    }
    if hits.len() > 1 && hits.iter().any(|(va, _)| own.contains(va)) {
        hits.retain(|(va, _)| own.contains(va));
    }
}

/// [`resolve`], with `miss` saying more about a name nothing matches.
///
/// # Arguments
///
/// * `program` - Supplies the symbol table.
/// * `analysis` - Supplies function names and entries.
/// * `overlay` - Supplies user names.
/// * `text` - An address or a name.
/// * `miss` - Builds what a miss says after its first clause; called only
///   on a miss.
///
/// # Returns
///
/// The unique address the text denotes.
///
/// # Errors
///
/// As [`resolve`].
fn resolve_noting(
    program: &Program,
    analysis: &Analysis,
    overlay: &Overlay,
    text: &str,
    miss: impl FnOnce() -> String,
) -> Result<u64, ResolveError> {
    if let Some(va) = hex_address(text) {
        return Ok(va);
    }
    if let Some(va) = resolve_name(program, analysis, overlay, text)? {
        return Ok(va);
    }
    relative_va(program, text)
        .unwrap_or_else(|| {
            parse_addr(text).ok_or_else(|| {
                format!(
                    "{} is neither an address nor a known name{}{}{LIST_HINT}",
                    crate::text::quoted(text),
                    image_miss(program, text),
                    miss()
                )
            })
        })
        .map_err(ResolveError::Unknown)
}

/// Returns the address a name denotes, the text read as nothing but a
/// name: `sub_<hex>`, an overlay name, a function, a symbol, or a class's
/// `::instance` or `::vftable`.
///
/// A name also answers to the form the pseudo-C prints it in. What is
/// printed so and what is stored so are narrowed each on its own, so of two
/// symbols `a1` and `a1_` the text `a1_`, which is `a1` printed, is
/// ambiguous. A data symbol told apart by its address answers to that name
/// too ([`told_symbol`]).
///
/// # Arguments
///
/// * `program` - Supplies the symbol table.
/// * `analysis` - Supplies function names and entries.
/// * `overlay` - Supplies user names.
/// * `text` - The name, matched case-insensitively.
///
/// # Returns
///
/// The address, or `None` when no name matches.
///
/// # Errors
///
/// [`ResolveError::Ambiguous`] when several addresses match, listing up to
/// six, and [`ResolveError::Stopped`] when the request was stopped before
/// the names were indexed.
pub fn resolve_name(
    program: &Program,
    analysis: &Analysis,
    overlay: &Overlay,
    text: &str,
) -> Result<Option<u64>, ResolveError> {
    let want = text.trim().to_lowercase();
    if let Some(hex) = want.strip_prefix("sub_")
        && let Ok(va) = u64::from_str_radix(hex, 16)
    {
        return Ok(Some(va));
    }
    let mut hits: Hits = Vec::new();
    let mut printed: Hits = Vec::new();
    for (va, n) in &overlay.names {
        if lower_eq(n, &want) {
            hits.push((*va, n.clone()));
        } else if printed_as(program.arch, n, &want) {
            printed.push((*va, n.clone()));
        }
    }
    let index = name_index(program, analysis);
    let Some(index) = &*index else {
        return Err(ResolveError::Stopped(format!(
            "the request was stopped before the names were indexed, so {} was not looked up",
            crate::text::quoted(text)
        )));
    };
    let mut own: BTreeSet<u64> = BTreeSet::new();
    for named in index.named(&want) {
        match *named {
            Named::Function(entry) => {
                let Some(name) = analysis.function(entry).and_then(|f| f.name.as_ref()) else {
                    continue;
                };
                let stored = stored_as(name, &want);
                let into = if stored { &mut hits } else { &mut printed };
                into.push((entry, name.clone()));
            }
            Named::Symbol(i) => {
                let Some(s) = program.symbols.get(i) else {
                    continue;
                };
                let plain = lower_eq(&s.name, &want) || lower_eq(bare_name(&s.name), &want);
                let stored = plain || stored_as(&s.name, &want);
                if s.kind != SymbolKind::Import && (plain || !stored) {
                    own.insert(s.addr);
                }
                let into = if stored { &mut hits } else { &mut printed };
                into.push((s.addr, format!("{} {}", s.kind.name(), s.name)));
            }
        }
    }
    if let Some(s) = told_symbol(program, analysis, &want) {
        printed.push((s.addr, format!("{} {}", s.kind.name(), s.name)));
        own.insert(s.addr);
    }
    if let Some(class) = want.strip_suffix("::instance") {
        for (addr, c) in &analysis.classes.global_hints {
            if c.to_lowercase() == class {
                hits.push((*addr, format!("{c}::instance")));
            }
        }
    }
    if let Some(class) = want.strip_suffix("::vftable") {
        for (va, c) in &analysis.classes.vtables {
            if c.to_lowercase() == class {
                hits.push((*va, format!("{c}::vftable")));
            }
        }
    }
    narrow(analysis, &mut hits, &own);
    narrow(analysis, &mut printed, &own);
    hits.append(&mut printed);
    hits.sort();
    hits.dedup_by_key(|h| h.0);
    match hits.len() {
        0 => Ok(None),
        1 => Ok(Some(hits[0].0)),
        _ => Err(ResolveError::Ambiguous(format!(
            "{} is ambiguous: {}",
            crate::text::quoted(text),
            hits.iter()
                .take(6)
                .map(|(va, n)| format!("{va:#x} ({n})"))
                .collect::<Vec<_>>()
                .join(", ")
        ))),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Names on both sides of the longest kept as text resolve by the raw
    /// and the demangled spelling in any case, and to no other name of their
    /// length.
    ///
    /// # Panics
    ///
    /// When a name resolves to another's address or to none.
    #[test]
    fn a_name_too_long_to_keep_resolves_as_a_short_one_does() {
        let spelled = |len: usize, last: char| format!("{}{last}", "n".repeat(len - 1));
        let lengths = [NAME_KEPT - 1, NAME_KEPT, NAME_KEPT + 1, 4 * NAME_KEPT];
        let names: Vec<String> = lengths
            .iter()
            .flat_map(|&len| ['a', 'b'].map(|last| spelled(len, last)))
            .collect();
        let mut p = Program::raw_x64(&[0xc3]); // ASM: ret
        p.symbols = (0x1000..)
            .zip(&names)
            .map(|(addr, name)| Symbol {
                name: format!("_Z{}{name}v", name.len()),
                addr,
                kind: SymbolKind::Data,
            })
            .collect();
        let (a, o) = (Analysis::default(), Overlay::default());
        for (s, name) in p.symbols.iter().zip(&names) {
            for text in [s.name.clone(), format!("{name}()")] {
                assert_eq!(resolve_name(&p, &a, &o, &text), Ok(Some(s.addr)), "{text}");
                let upper = text.to_uppercase();
                assert_eq!(resolve_name(&p, &a, &o, &upper), Ok(Some(s.addr)), "{text}");
            }
        }
        for len in lengths {
            let absent = format!("{}()", spelled(len, 'c'));
            assert_eq!(resolve_name(&p, &a, &o, &absent), Ok(None), "{absent}");
        }
    }

    /// A lookup in a stopped request says so instead of calling the name
    /// unknown, whether the calling thread or the workers index the names,
    /// and the next one finds it.
    ///
    /// An index built before answers a stopped request too.
    ///
    /// # Panics
    ///
    /// When a stopped lookup answers, its cut index is kept, or a whole one
    /// is refused.
    #[test]
    fn a_lookup_in_a_stopped_request_says_so() {
        for count in [1, 0x2000] {
            let mut p = Program::raw_x64(&[0xc3]); // ASM: ret
            p.symbols = (0x1000..0x1000 + count)
                .map(|addr| Symbol {
                    name: format!("_ZN3app7c{addr:06}3getEv"),
                    addr,
                    kind: SymbolKind::Data,
                })
                .collect();
            let (a, o) = (Analysis::default(), Overlay::default());
            let cancel = Cancel::new();
            cancel.raise();
            let name = "app::c004096::get()";
            for text in [name, "nothing"] {
                let refused = cancel.within(|| resolve_suggesting(&p, &a, &o, text));
                assert!(matches!(refused, Err(ResolveError::Stopped(_))), "{text}");
            }
            assert_eq!(cancel.within(|| resolve(&p, &a, &o, "0x1000")), Ok(0x1000));
            assert_eq!(resolve(&p, &a, &o, name), Ok(0x1000));
            assert_eq!(cancel.within(|| resolve(&p, &a, &o, name)), Ok(0x1000));
        }
    }

    /// An index is put together from rows in any order, and not at all once
    /// the request was stopped after the rows were filed.
    ///
    /// # Panics
    ///
    /// When a stopped build hands back an index, or a whole one is out of
    /// order.
    #[test]
    fn a_stop_after_the_names_are_filed_leaves_no_index() {
        let filed = || {
            let mut rows = Vec::new();
            for at in (0..1000).rev() {
                let name = format!("n{}", at % 700);
                file_names(&mut rows, Named::Symbol(at), &name, None, Arch::Unknown);
            }
            rows
        };
        let cancel = Cancel::new();
        cancel.raise();
        assert!(cancel.within(|| NameIndex::of(filed())).is_none());
        let index = NameIndex::of(filed()).unwrap();
        assert_eq!((index.names.len(), index.named.len()), (700, 1000));
        assert!(
            index
                .names
                .is_sorted_by(|a, b| (a.hash, &a.key) < (b.hash, &b.key))
        );
        assert_eq!(
            index.named("n299"),
            [Named::Symbol(299), Named::Symbol(999)]
        );
        assert_eq!(index.named("n300"), [Named::Symbol(300)]);
        assert_eq!(index.named("n700"), []);
    }

    /// A name three thousand symbols share is held once and names each of
    /// them in the table's order.
    ///
    /// # Panics
    ///
    /// When a shared name is held twice, or names something else.
    #[test]
    fn a_name_many_symbols_share_is_held_once() {
        let mut p = Program::raw_x64(&[0xc3]); // ASM: ret
        p.symbols = (0x1000..0x2770)
            .map(|addr| Symbol {
                name: match addr % 2 {
                    0 => "_ZN3app3getEv".to_owned(),
                    _ => "_ZN3app3setEv".to_owned(),
                },
                addr,
                kind: SymbolKind::Data,
            })
            .collect();
        let (few, many) = split_decorated(&p.symbols);
        assert!(!few.is_empty() && many.len() > NAME_BLOCK * NAME_BLOCKS_MIN);
        let index = name_index(&p, &Analysis::default());
        let index = (*index).as_ref().expect("nothing stops it");
        assert_eq!((index.names.len(), index.named.len()), (4, 2 * 0x1770));
        let every_other = |first: usize| (first..0x1770).step_by(2).map(Named::Symbol);
        let get: Vec<Named> = every_other(0).collect();
        let set: Vec<Named> = every_other(1).collect();
        assert_eq!(index.named("_zn3app3getev"), get);
        assert_eq!(index.named("app::get()"), get);
        assert_eq!(index.named("_zn3app3setev"), set);
        assert_eq!(index.named("app::set()"), set);
        assert_eq!(index.named("app::put()"), []);
    }
}
