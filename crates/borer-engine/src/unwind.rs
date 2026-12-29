//! The x64 exception tables' handler data: the funclets a function's
//! handler runs on its frame.
//!
//! A 64-bit function that has destructors to run, a `catch` to enter or a
//! `__try` to guard registers a handler in its unwind information, and the
//! data after the handler's address says what it guards. `__CxxFrameHandler3`
//! reads a `FuncInfo` - the record the 32-bit runtime reads, with
//! image-relative addresses - whose unwind map names the cleanup funclets
//! and whose try-block map names the catch funclets. `__C_specific_handler`
//! reads a scope table, one record per `__try`, naming the filter or
//! `__finally` funclet and the `__except` body. Every one of those is code
//! the runtime enters with the parent's frame, that nothing calls and no
//! instruction names: a function of its own to a walk, and a piece of its
//! parent to a reader. A Rust binary carries three of them for every
//! function that has something to drop.
//!
//! `__CxxFrameHandler4`, the runtime since Visual Studio 2019, reads the
//! same maps written compactly: a header byte says which are present,
//! counts and states are variable-length integers, and only the addresses
//! keep their four bytes.
//!
//! The handler is named when the program names it - an import thunk, an
//! export - and told by the shape of its data when it does not: a runtime
//! linked in statically has no name, and the same records.

use std::collections::{BTreeMap, BTreeSet};

use crate::isa::x86::{FlowControl, OpKind, Register};

use crate::analysis::guards::{Clause, ClauseKind, Dialect, Guard};
use crate::analysis::{FuncletRole, read_u32};
use crate::fxmap::FxHashMap;
use crate::headers::ExceptionHandler;
use crate::num::from_usize;
use crate::program::{Program, SymbolKind};

/// Most `__try` scopes read from one table.
const SCOPES_MAX: u32 = 4096;
/// Most unwind states read from one `FuncInfo`.
const STATES_MAX: u32 = 4096;
/// Most try blocks read from one `FuncInfo`.
const TRY_BLOCKS_MAX: u32 = 1024;
/// Most catch clauses read from one try block.
const CATCHES_MAX: u32 = 64;
/// Most IP-to-state entries read from one `FuncInfo`.
const IP_MAP_MAX: u32 = 1 << 16;
/// The `FuncInfo` magic numbers `__CxxFrameHandler3` accepts.
const MAGIC: std::ops::RangeInclusive<u32> = 0x1993_0520..=0x1993_0522;

/// The bits of the unwind info's first byte below its flags, its version.
const VERSION_BITS: u32 = 3;
/// The unwind info flags of a handler: for an exception, or a termination.
const HANDLER: u8 = 3;
/// The flag of unwind info that continues another entry's.
const CHAINED: u8 = 4;
/// Bytes of one `RUNTIME_FUNCTION` entry.
const ENTRY_LEN: u64 = 12;
/// The unwind code of a pushed register.
const PUSH_NONVOL: u8 = 0;
/// The unwind code of an allocation too long for [`ALLOC_SMALL`].
const ALLOC_LARGE: u8 = 1;
/// The unwind code of an allocation whose length it holds itself.
const ALLOC_SMALL: u8 = 2;
/// The unwind code of the frame register's setting.
const SET_FPREG: u8 = 3;
/// The unwind code of a register stored within reach of one operand.
const SAVE_NONVOL: u8 = 4;
/// The unwind code of a register stored past that.
const SAVE_NONVOL_FAR: u8 = 5;
/// The unwind code of an epilogue's place, in version 2.
const EPILOG: u8 = 6;
/// The unwind code of a vector register stored within reach of one operand.
const SAVE_XMM128: u8 = 8;
/// The unwind code of a vector register stored past that.
const SAVE_XMM128_FAR: u8 = 9;

/// A funclet the tables name.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Funclet {
    /// Entry of the function whose frame it runs on.
    pub parent: u64,
    /// Where it begins.
    pub entry: u64,
    /// What the runtime runs it for.
    pub role: FuncletRole,
}

/// What a handler's data is, once told.
enum Kind {
    /// A `FuncInfo` at this address.
    Cxx3(u64),
    /// A compact `FuncInfo4` at this address.
    Cxx4(u64),
    /// A scope table at the data itself.
    Seh,
    /// Something without funclets: a security-cookie check, a format this
    /// does not read.
    Other,
}

/// What one reading of the exception tables found.
#[derive(Debug, Default)]
pub(crate) struct Read<T> {
    /// What was read.
    pub(crate) found: T,
    /// Entries of the functions whose table was not read whole: there was no
    /// room left for it, or it is over a cap ([`Records`]). Any may hold a
    /// handler that resumes its function.
    pub(crate) unread: BTreeSet<u64>,
}

/// The guards each function's x64 table declares, by the function's entry.
pub(crate) type Guards = Read<BTreeMap<u64, Vec<Guard>>>;

/// What one reading of a program's exception tables may still hold.
///
/// Any number of functions may name one table, and each keeps its own rows
/// of it, for the addresses in them count from the function. Without
/// sharing no table comes near the bound, so a reading stops there: the
/// functions after it have nothing, and are told apart ([`Read::unread`]).
pub(crate) struct Records {
    /// Records left.
    left: usize,
    /// Whether one was refused, or a table was over its own cap, since
    /// [`Self::refused`] was last asked.
    refused: bool,
}

impl Records {
    /// Bytes of the file for each record, the size of the smallest call site.
    const FILE_BYTES: usize = 4;
    /// Fewest records a reading may hold, some six megabytes.
    const MIN: usize = 1 << 16;
    /// Bytes of a type's name that count for one record more.
    const NAME_BYTES: usize = 64;

    /// Sizes a reading for a program.
    ///
    /// # Arguments
    ///
    /// * `program` - The loaded image.
    pub(crate) fn of(program: &Program) -> Self {
        Self {
            left: (program.bytes.len() / Self::FILE_BYTES).max(Self::MIN),
            refused: false,
        }
    }

    /// Takes room for `count` records.
    ///
    /// # Arguments
    ///
    /// * `count` - The records.
    ///
    /// # Returns
    ///
    /// `None` when there is not enough, which ends the reading.
    pub(crate) fn take(&mut self, count: usize) -> Option<()> {
        let left = self.left.checked_sub(count);
        self.left = left.unwrap_or(0);
        self.refused |= left.is_none();
        left.map(|_| ())
    }

    /// Holds a count the file states to its cap, and notes a table over it.
    ///
    /// # Arguments
    ///
    /// * `count` - The count.
    /// * `most` - The cap.
    pub(crate) fn capped<T: Ord>(&mut self, count: T, most: T) -> T {
        self.refused |= count > most;
        count.min(most)
    }

    /// Tells whether a table was cut since this was last asked.
    pub(crate) fn refused(&mut self) -> bool {
        std::mem::take(&mut self.refused)
    }

    /// Forgets a table over its cap, for bytes only guessed to be one; what
    /// there was no room for stays noted.
    fn guessed(&mut self) {
        self.refused &= self.left == 0;
    }

    /// Takes room for a clause and the name of the type it catches.
    ///
    /// # Arguments
    ///
    /// * `name` - The name.
    ///
    /// # Returns
    ///
    /// `None` when there is not enough ([`Self::take`]).
    pub(crate) fn clause(&mut self, name: &str) -> Option<()> {
        self.take(1 + name.len() / Self::NAME_BYTES)
    }
}

/// Lists every funclet the x64 exception tables name.
///
/// # Arguments
///
/// * `program` - The loaded image.
///
/// # Returns
///
/// One entry per funclet, in address order; a funclet two tables name
/// keeps the first parent.
#[must_use]
pub fn funclets(program: &Program) -> Vec<Funclet> {
    let mut out = parented(program);
    out.dedup_by_key(|f| f.entry);
    out
}

/// Lists every funclet the x64 exception tables name under each function
/// whose frame it runs on: a linker folds the identical cleanups of several
/// functions into one.
///
/// # Arguments
///
/// * `program` - The loaded image.
///
/// # Returns
///
/// One entry per funclet and parent, in the order of their addresses.
pub(crate) fn parented(program: &Program) -> Vec<Funclet> {
    let mut out = named(program).found;
    out.retain(|f| !resumes_parent(program, f));
    out.sort_unstable_by_key(|f| (f.entry, f.parent));
    out.dedup_by_key(|f| (f.entry, f.parent));
    out
}

/// Returns the entries of the functions the runtime may resume after an
/// exception in them: those with a `catch` or an `__except`, wherever its
/// code lies, and none with only cleanups to run.
///
/// # Arguments
///
/// * `program` - The loaded image.
///
/// # Returns
///
/// The entries, with those of the functions whose handler the loader kept no
/// record of among the unread, and those that continue an entry the table does
/// not hold among the found ([`unkept`]).
pub(crate) fn catching(program: &Program) -> Read<BTreeSet<u64>> {
    let named = named(program);
    let mut out = unkept(program);
    out.unread.extend(named.unread);
    let resuming = named
        .found
        .into_iter()
        .filter(|f| matches!(f.role, FuncletRole::Catch(..) | FuncletRole::Except(_)));
    out.found.extend(resuming.map(|f| f.parent));
    out
}

/// Visits the handlers the x64 exception tables register, in table order.
///
/// # Arguments
///
/// * `program` - The loaded image; a 32-bit one has none.
/// * `visit` - Takes what the reading may still hold, a handler and what its
///   data is.
///
/// # Returns
///
/// The functions whose table was cut ([`Records::refused`]).
fn each_handler(
    program: &Program,
    mut visit: impl FnMut(&mut Records, &ExceptionHandler, Kind),
) -> BTreeSet<u64> {
    let mut unread = BTreeSet::new();
    if !program.is_64 {
        return unread;
    }
    let names = HandlerNames::of(program);
    let records = &mut Records::of(program);
    for h in &program.headers.exception_handlers {
        let read = kind(program, &names, records, h);
        visit(records, h, read);
        if records.refused() {
            unread.insert(h.function);
        }
    }
    unread
}

/// Reads every handler the x64 exception tables name, `__except` bodies
/// inside their parents included.
///
/// # Arguments
///
/// * `program` - The loaded image.
///
/// # Returns
///
/// The handlers in table order, one several functions name once for each.
fn named(program: &Program) -> Read<Vec<Funclet>> {
    let mut found = Vec::new();
    let unread = each_handler(program, |records, h, kind| match kind {
        Kind::Cxx3(info) => {
            cxx3(program, records, h.function, info, &mut found);
        }
        Kind::Cxx4(info) => {
            if let Some(read) = cxx4(program, records, h.function, info) {
                found.extend(read.funclets);
            }
        }
        Kind::Seh => {
            if let Some(read) = seh(program, records, h.function, h.data) {
                found.extend(read);
            }
        }
        Kind::Other => {}
    });
    Read { found, unread }
}

/// Tells whether the x64 exception table registers a handler for the code
/// at `va`, understood or not.
///
/// It reads the file's own table ([`runtime_function`]): the loader keeps no
/// handler of an entry past the heap bar or of unwind info whose version it
/// does not know. The flags sit in the same bits in every version. A
/// chained or indirect entry leaves the handler to another one, and counts
/// as registering it.
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `va` - The address, a function's entry.
///
/// # Returns
///
/// `Some(false)` without a table or an entry covering `va`, `None` when the
/// entry or its unwind info cannot be read.
pub(crate) fn registers_handler(program: &Program, va: u64) -> Option<bool> {
    let Some((_, unwind)) = runtime_function(program, va)? else {
        return Some(false);
    };
    let head = *program.read_va(unwind, 1)?.first()?;
    Some(unwind & 1 != 0 || head >> VERSION_BITS != 0)
}

/// Finds the x64 exception table's entry that covers `va`, by the binary
/// search Windows dispatches an exception with.
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `va` - The address.
///
/// # Returns
///
/// Where the entry's code begins and its unwind info's address, whose low
/// bit marks an indirect entry; `Some(None)` without a table or an entry
/// covering `va`, `None` when an entry cannot be read.
fn runtime_function(program: &Program, va: u64) -> Option<Option<(u64, u64)>> {
    let Some((table, len)) = program.headers.exception_table.filter(|_| program.is_64) else {
        return Some(None);
    };
    let field = |k, at| entry_field(program, table, k, at);
    let (mut from, mut to) = (0, len / ENTRY_LEN);
    while from < to {
        let middle = from.midpoint(to);
        if field(middle, 0)? <= va {
            from = middle + 1;
        } else {
            to = middle;
        }
    }
    let Some(entry) = from.checked_sub(1) else {
        return Some(None);
    };
    if field(entry, 4)? <= va {
        return Some(None);
    }
    Some(Some((field(entry, 0)?, field(entry, 8)?)))
}

/// Reads an address of an entry of the x64 exception table.
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `table` - The table's address.
/// * `k` - The entry.
/// * `at` - The field's offset: 0 for where the code begins, 4 for where it
///   ends, 8 for its unwind info.
fn entry_field(program: &Program, table: u64, k: u64, at: u64) -> Option<u64> {
    let entry = table.checked_add(k.checked_mul(ENTRY_LEN)?)?;
    let rva = read_u32(program, entry.checked_add(at)?)?;
    program.image_base.checked_add(u64::from(rva))
}

/// Lists the functions the x64 exception table registers a handler for that
/// the loader kept no record of ([`crate::headers::Headers::exception_table`]).
///
/// At most the entries the file has room for are read, whatever the table
/// states. One that cannot be read is left out, and so is a chained or
/// indirect one whose head is listed itself. Unwind info that cannot be read
/// counts as naming a handler.
///
/// # Arguments
///
/// * `program` - The loaded image.
///
/// # Returns
///
/// The functions as the unread, and as the found those that continue an entry
/// the table does not hold, whose handler nothing else names.
fn unkept(program: &Program) -> Read<BTreeSet<u64>> {
    let (mut found, mut unread) = (BTreeSet::new(), BTreeSet::new());
    let Some((table, len)) = program.headers.exception_table.filter(|_| program.is_64) else {
        return Read { found, unread };
    };
    let handlers = &program.headers.exception_handlers;
    let mut kept: Vec<u64> = handlers.iter().map(|h| h.function).collect();
    kept.sort_unstable();
    let entries = len.min(from_usize(program.bytes.len())) / ENTRY_LEN;
    for k in 0..entries {
        let field = |at| entry_field(program, table, k, at);
        let (Some(begin), Some(end), Some(unwind)) = (field(0), field(4), field(8)) else {
            continue;
        };
        if begin >= end || kept.binary_search(&begin).is_ok() {
            continue;
        }
        if let Some(head) = continued(program, unwind) {
            let start = entry_field(program, head, 0, 0);
            let covering = start.and_then(|va| runtime_function(program, va)?);
            if start.is_none() || covering.map(|(begin, _)| begin) != start {
                found.insert(begin);
            }
        } else {
            let first = program.read_va(unwind, 1).and_then(|b| b.first());
            if first.is_none_or(|h| (h >> VERSION_BITS) & (HANDLER | CHAINED) != 0) {
                unread.insert(begin);
            }
        }
    }
    Read { found, unread }
}

/// Returns where the entry that a chained or indirect one continues lies.
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `unwind` - The entry's unwind info, whose low bit marks an indirect
///   entry.
///
/// # Returns
///
/// Its address, or `None` where the entry has unwind info of its own or none
/// that can be read.
fn continued(program: &Program, unwind: u64) -> Option<u64> {
    if unwind & 1 != 0 {
        return Some(unwind & !1);
    }
    let &[first, _, count, _] = program.read_va(unwind, 4)?.first_chunk::<4>()?;
    let codes = 2 * u64::from(count).next_multiple_of(2);
    let after = unwind.checked_add(4 + codes)?;
    ((first >> VERSION_BITS) & CHAINED != 0).then_some(after)
}

/// How far below its entry stack pointer an x64 function's frame lies.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Frame {
    /// Bytes down to the address the runtime hands a funclet of the function
    /// in `rdx`: the stack pointer the prologue leaves, or, where it sets a
    /// frame register, the stack pointer then.
    pub(crate) handed: i64,
    /// Bytes down to the stack pointer the prologue leaves, on which the
    /// body and the handlers inside it run.
    pub(crate) body: i64,
}

/// Returns where an x64 function's frame lies, as its unwind info states it.
///
/// The codes stand last instruction first.
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `entry` - The function's entry.
///
/// # Returns
///
/// The frame, or `None` where no unwind info of the function's own states
/// it: none covers it, the entry is chained or indirect, or a code is not
/// one a compiler's prologue has.
pub(crate) fn frame(program: &Program, entry: u64) -> Option<Frame> {
    let (begin, unwind) = runtime_function(program, entry)??;
    let &[first, _, count, _] = program.read_va(unwind, 4)?.first_chunk::<4>()?;
    let version = first & ((1 << VERSION_BITS) - 1);
    let chained = unwind & 1 != 0 || (first >> VERSION_BITS) & CHAINED != 0;
    if begin != entry || chained || !(1..=2).contains(&version) {
        return None;
    }
    let codes = program.read_va(unwind.checked_add(4)?, 2 * usize::from(count))?;
    let mut codes = codes.as_chunks::<2>().0.iter().copied();
    let (mut size, mut later) = (0i64, 0i64);
    while let Some([_, code]) = codes.next() {
        let info = i64::from(code >> 4);
        let mut operand = || Some(i64::from(u16::from_le_bytes(codes.next()?)));
        match (code & 0xf, info) {
            (PUSH_NONVOL, _) => size += 8,
            (ALLOC_SMALL, _) => size += info * 8 + 8,
            (ALLOC_LARGE, 0) => size += operand()? * 8,
            (ALLOC_LARGE, 1) => size += operand()? + (operand()? << 16),
            (SET_FPREG, _) => later += std::mem::take(&mut size),
            (SAVE_NONVOL | SAVE_XMM128, _) => {
                operand()?;
            }
            (SAVE_NONVOL_FAR | SAVE_XMM128_FAR, _) => {
                operand()?;
                operand()?;
            }
            (EPILOG, _) if version == 2 => {}
            _ => return None,
        }
    }
    Some(Frame {
        handed: size,
        body: size + later,
    })
}

/// Lists where the functions the x64 exception tables name resume after
/// a handler: code of the parent that none of the parent's instructions
/// reaches, since only the runtime jumps there.
///
/// `__CxxFrameHandler4` keeps each catch's continuation in the record, the
/// address the runtime jumps to once the catch funclet returns; the older
/// runtime has the funclet return it instead, so its records name none. A
/// scope table's `__except` body is one too when it lies inside the range
/// the table declares for its parent; one moved away is a funclet.
///
/// # Arguments
///
/// * `program` - The loaded image.
///
/// # Returns
///
/// `(parent entry, continuation)` pairs, sorted, each once.
#[must_use]
pub fn continuations(program: &Program) -> Vec<(u64, u64)> {
    let mut out = Vec::new();
    each_handler(program, |records, h, kind| match kind {
        Kind::Cxx4(info) => {
            if let Some(found) = cxx4(program, records, h.function, info) {
                out.extend(found.continuations.into_iter().map(|c| (h.function, c)));
            }
        }
        Kind::Seh => {
            if let Some(found) = seh(program, records, h.function, h.data) {
                out.extend(
                    found
                        .iter()
                        .filter(|f| resumes_parent(program, f))
                        .map(|f| (f.parent, f.entry)),
                );
            }
        }
        Kind::Cxx3(_) | Kind::Other => {}
    });
    out.sort_unstable();
    out.dedup();
    out
}

/// Reads the guarded regions every x64 function's handler data declares.
///
/// A `FuncInfo` (either encoding) gives each try block a range of states
/// and the IP-to-state map gives each state its instruction ranges; a
/// scope table gives each `__try` its range directly. Records of one
/// table that share a handler and a target are one `__try` laid out in
/// pieces.
///
/// # Arguments
///
/// * `program` - The loaded image.
///
/// # Returns
///
/// The guards of each function whose table holds any, by entry.
#[must_use]
pub(crate) fn guards(program: &Program) -> Guards {
    let mut out = BTreeMap::new();
    let unread = each_handler(program, |records, h, kind| {
        let found = match kind {
            Kind::Cxx3(info) => cxx3_guards(program, records, h.function, info),
            Kind::Cxx4(info) => cxx4_guards(program, records, h.function, info),
            Kind::Seh => seh_guards(program, records, h.function, h.data),
            Kind::Other => None,
        };
        if let Some(found) = found.filter(|g| !g.is_empty()) {
            out.entry(h.function).or_insert(found);
        }
    });
    Read { found: out, unread }
}

/// Returns where the function the exception table declares at `parent`
/// ends.
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `parent` - The function's entry.
///
/// # Returns
///
/// The end, or `None` when the table declares no function there.
fn parent_end(program: &Program, parent: u64) -> Option<u64> {
    let ranges = &program.function_ranges;
    let k = ranges.partition_point(|r| r.0 < parent);
    ranges.get(k).filter(|r| r.0 == parent).map(|r| r.1)
}

/// Turns an IP-to-state map into the instruction ranges of each state.
///
/// Each entry holds from its address to the next entry's, and the last to
/// the parent's end; ranges outside the parent's own extent (a funclet's
/// entries, kept in the same map) are dropped.
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `parent` - The function's entry.
/// * `map` - `(address, state)` entries in any order.
///
/// # Returns
///
/// `(start, end, state)` for each non-empty range, by state.
fn state_spans(program: &Program, parent: u64, mut map: Vec<(u64, i64)>) -> Vec<(u64, u64, i64)> {
    map.sort_unstable();
    let end = parent_end(program, parent).unwrap_or(u64::MAX);
    let mut out = Vec::new();
    for (k, &(ip, state)) in map.iter().enumerate() {
        let next = map.get(k + 1).map_or(end, |n| n.0).min(end);
        if ip >= parent && ip < next {
            out.push((ip, next, state));
        }
    }
    out.sort_by_key(|span| span.2);
    out
}

/// Builds a guard from the states a try block spans.
///
/// A block without an instruction in its states or without a clause makes
/// none.
///
/// # Arguments
///
/// * `records` - What the reading may still hold.
/// * `spans` - The ranges of each state, by state ([`state_spans`]): any number
///   of try blocks may read them, so each looks only at its own.
/// * `states` - The try block's states.
/// * `clauses` - Its catch clauses.
/// * `out` - Where the guard goes.
///
/// # Returns
///
/// `None` when the reading may hold no more.
fn try_block(
    records: &mut Records,
    spans: &[(u64, u64, i64)],
    states: &std::ops::RangeInclusive<i64>,
    clauses: Vec<Clause>,
    out: &mut Vec<Guard>,
) -> Option<()> {
    let first = spans.partition_point(|s| s.2 < *states.start());
    let past = spans.partition_point(|s| s.2 <= *states.end());
    let own = spans.get(first..past).unwrap_or_default();
    records.take(own.len())?;
    let ranges: Vec<(u64, u64)> = own.iter().map(|s| (s.0, s.1)).collect();
    if !ranges.is_empty() && !clauses.is_empty() {
        out.push(Guard {
            dialect: Dialect::Cxx,
            ranges: crate::analysis::guards::merged(ranges),
            clauses,
        });
    }
    Some(())
}

/// Spells the declaration a catch handler names.
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `adjectives` - The handler's `HT_*` flags.
/// * `descriptor` - The caught type's descriptor, `None` for `catch (...)`.
///
/// # Returns
///
/// The declaration as C++ writes it (`const Error &`), or `...`.
pub(crate) fn catch_decl(program: &Program, adjectives: u32, descriptor: Option<u64>) -> String {
    /// `HT_IsConst`.
    const CONST: u32 = 0x01;
    /// `HT_IsReference`.
    const REFERENCE: u32 = 0x08;
    /// `HT_IsStdDotDot`.
    const DOT_DOT: u32 = 0x40;
    let Some(ty) = descriptor
        .filter(|_| adjectives & DOT_DOT == 0)
        .and_then(|d| crate::analysis::rtti::caught_type(program, d))
    else {
        return "...".to_owned();
    };
    let constant = if adjectives & CONST != 0 {
        "const "
    } else {
        ""
    };
    let reference = if adjectives & REFERENCE != 0 {
        " &"
    } else {
        ""
    };
    format!("{constant}{ty}{reference}")
}

/// Reads the try blocks a `FuncInfo` declares.
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `records` - What the reading may still hold.
/// * `parent` - The function the record belongs to.
/// * `info` - The `FuncInfo` address.
///
/// # Returns
///
/// The guards, or `None` when the maps do not hold together.
fn cxx3_guards(
    program: &Program,
    records: &mut Records,
    parent: u64,
    info: u64,
) -> Option<Vec<Guard>> {
    let base = program.image_base;
    let rva = |at: u64| {
        read_u32(program, at)
            .filter(|&v| v != 0)
            .map(|v| base.wrapping_add(u64::from(v)))
    };
    let blocks = read_u32(program, info.wrapping_add(12))?;
    let n_ip = read_u32(program, info.wrapping_add(20))?;
    let capped =
        records.capped(blocks, TRY_BLOCKS_MAX) < blocks || records.capped(n_ip, IP_MAP_MAX) < n_ip;
    if blocks == 0 || capped {
        return None;
    }
    let tmap = rva(info.wrapping_add(16))?;
    let ipmap = rva(info.wrapping_add(24))?;
    let mut map = Vec::new();
    for k in 0..u64::from(n_ip) {
        records.take(1)?;
        let at = ipmap.wrapping_add(k * 8);
        let ip = base.wrapping_add(u64::from(read_u32(program, at)?));
        let state = read_u32(program, at.wrapping_add(4))?.cast_signed();
        map.push((ip, i64::from(state)));
    }
    let spans = state_spans(program, parent, map);
    let mut out = Vec::new();
    for block in 0..u64::from(blocks) {
        records.take(1)?;
        let entry = tmap.wrapping_add(block * 20);
        let low = read_u32(program, entry)?.cast_signed();
        let high = read_u32(program, entry.wrapping_add(4))?.cast_signed();
        let catches = read_u32(program, entry.wrapping_add(12))?;
        let handlers = rva(entry.wrapping_add(16))?;
        let mut clauses = Vec::new();
        for clause in 0..u64::from(records.capped(catches, CATCHES_MAX)) {
            let h = handlers.wrapping_add(clause * 20);
            let adjectives = read_u32(program, h)?;
            let funclet = rva(h.wrapping_add(12))?;
            if !crate::analysis::is_executable_va(program, funclet) {
                return None;
            }
            let caught = catch_decl(program, adjectives, rva(h.wrapping_add(4)));
            records.clause(&caught)?;
            clauses.push(Clause {
                kind: ClauseKind::Catch(caught),
                funclet: Some(funclet),
                resume: None,
                selector: None,
            });
        }
        let states = i64::from(low)..=i64::from(high);
        try_block(records, &spans, &states, clauses, &mut out)?;
    }
    Some(out)
}

/// Reads the try blocks a compact `FuncInfo4` declares.
///
/// The header byte says which maps follow; the IP-to-state map is always
/// there, a count then pairs of compact integers: the distance from the
/// previous entry's address (the first from the function's start) and the
/// state plus one. A separated function, whose map is split by code
/// segment, is not read.
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `records` - What the reading may still hold.
/// * `parent` - The function the record belongs to.
/// * `info` - The `FuncInfo4` address.
///
/// # Returns
///
/// The guards, or `None` when the record does not hold together.
fn cxx4_guards(
    program: &Program,
    records: &mut Records,
    parent: u64,
    info: u64,
) -> Option<Vec<Guard>> {
    /// `isSeparated`: the IP-to-state map is split by code segment.
    const SEPARATED: u8 = 0x02;
    let base = program.image_base;
    let header = *program.read_va(info, 1)?.first()?;
    if header & SEPARATED != 0 || header & 0x10 == 0 {
        return None;
    }
    let mut at = info.wrapping_add(1);
    if header & 0x04 != 0 {
        at = at.wrapping_add(4);
    }
    if header & 0x08 != 0 {
        at = at.wrapping_add(4);
    }
    let try_map = base.wrapping_add(u64::from(read_u32(program, at)?));
    let ipmap = base.wrapping_add(u64::from(read_u32(program, at.wrapping_add(4))?));
    let (n_ip, mut q) = counted(program, records, ipmap, IP_MAP_MAX)?;
    let mut map = Vec::new();
    let mut ip = parent;
    for _ in 0..n_ip {
        records.take(1)?;
        let (delta, next) = compact(program, q)?;
        let (state, next) = compact(program, next)?;
        q = next;
        ip = ip.wrapping_add(u64::from(delta));
        map.push((ip, i64::from(state) - 1));
    }
    let spans = state_spans(program, parent, map);
    let (count, mut q) = counted(program, records, try_map, TRY_BLOCKS_MAX)?;
    let mut out = Vec::new();
    for _ in 0..count {
        records.take(1)?;
        let (low, next) = compact(program, q)?;
        let (high, next) = compact(program, next)?;
        q = compact(program, next)?.1;
        let handlers = base.wrapping_add(u64::from(read_u32(program, q)?));
        q = q.wrapping_add(4);
        let (catches, mut h) = counted(program, records, handlers, CATCHES_MAX)?;
        let mut clauses = Vec::new();
        for _ in 0..catches {
            let flags = *program.read_va(h, 1)?.first()?;
            h = h.wrapping_add(1);
            let mut adjectives = 0;
            if flags & 0x01 != 0 {
                let (v, next) = compact(program, h)?;
                adjectives = v;
                h = next;
            }
            let mut descriptor = None;
            if flags & 0x02 != 0 {
                descriptor = Some(read_u32(program, h)?)
                    .filter(|&v| v != 0)
                    .map(|v| base.wrapping_add(u64::from(v)));
                h = h.wrapping_add(4);
            }
            if flags & 0x04 != 0 {
                h = compact(program, h)?.1;
            }
            let funclet = base.wrapping_add(u64::from(read_u32(program, h)?));
            h = h.wrapping_add(4);
            let mut resume = None;
            for _ in 0..((flags >> 4) & 3) {
                let cont = if flags & 0x08 != 0 {
                    let rva = read_u32(program, h)?;
                    h = h.wrapping_add(4);
                    base.wrapping_add(u64::from(rva))
                } else {
                    let (offset, next) = compact(program, h)?;
                    h = next;
                    parent.wrapping_add(u64::from(offset))
                };
                resume = resume.or(Some(cont));
            }
            if !crate::analysis::is_executable_va(program, funclet) {
                return None;
            }
            let caught = catch_decl(program, adjectives, descriptor);
            records.clause(&caught)?;
            clauses.push(Clause {
                kind: ClauseKind::Catch(caught),
                funclet: Some(funclet),
                resume,
                selector: None,
            });
        }
        let states = i64::from(low)..=i64::from(high);
        try_block(records, &spans, &states, clauses, &mut out)?;
    }
    Some(out)
}

/// Reads the `__try` regions a scope table declares.
///
/// Records that share a handler and a target are one `__try` laid out in
/// pieces and become one guard. An `__except` body inside the parent is
/// where the parent resumes; one moved out of it is a funclet.
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `records` - What the reading may still hold.
/// * `parent` - The function the table belongs to.
/// * `data` - The table's address.
///
/// # Returns
///
/// The guards in table order, or `None` when the table does not hold
/// together ([`seh`]).
fn seh_guards(
    program: &Program,
    records: &mut Records,
    parent: u64,
    data: u64,
) -> Option<Vec<Guard>> {
    seh(program, records, parent, data)?;
    let count = read_u32(program, data)?;
    let base = program.image_base;
    let end = parent_end(program, parent);
    let mut out: Vec<Guard> = Vec::new();
    let mut by_handler = FxHashMap::<(u32, u32), usize>::default();
    for i in 0..u64::from(count) {
        let rec = data.wrapping_add(4 + i * 16);
        let begin = base.wrapping_add(u64::from(read_u32(program, rec)?));
        let stop = base.wrapping_add(u64::from(read_u32(program, rec.wrapping_add(4))?));
        let handler = read_u32(program, rec.wrapping_add(8))?;
        let target = read_u32(program, rec.wrapping_add(12))?;
        let index = *by_handler.entry((handler, target)).or_insert(out.len());
        if let Some(g) = out.get_mut(index) {
            g.ranges.push((begin, stop));
            continue;
        }
        let at = |rva: u32| base.wrapping_add(u64::from(rva));
        let clause = if target == 0 {
            Clause {
                kind: ClauseKind::Finally,
                funclet: Some(at(handler)),
                resume: None,
                selector: None,
            }
        } else {
            let body = at(target);
            let inside = body > parent && end.is_some_and(|e| body < e);
            Clause {
                kind: ClauseKind::Except((handler > 1).then(|| at(handler))),
                funclet: (!inside).then_some(body),
                resume: Some(body),
                selector: None,
            }
        };
        out.push(Guard {
            dialect: Dialect::Seh,
            ranges: vec![(begin, stop)],
            clauses: vec![clause],
        });
    }
    for g in &mut out {
        g.ranges = crate::analysis::guards::merged(std::mem::take(&mut g.ranges));
    }
    Some(out)
}

/// Whether a funclet is an `__except` body inside the range the exception
/// table declares for its parent: a label of the parent, not a funclet.
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `f` - The funclet.
fn resumes_parent(program: &Program, f: &Funclet) -> bool {
    if !matches!(f.role, FuncletRole::Except(_)) {
        return false;
    }
    let ranges = &program.function_ranges;
    let k = ranges.partition_point(|r| r.0 < f.parent);
    ranges
        .get(k)
        .is_some_and(|&(start, end)| start == f.parent && f.entry > start && f.entry < end)
}

/// What a `FuncInfo4` names.
struct Cxx4 {
    /// The funclets its maps name.
    funclets: Vec<Funclet>,
    /// Where the parent resumes after each catch, in the code.
    continuations: Vec<u64>,
}

/// The handler names one walk of the exception tables looks up, by address.
///
/// PERF: every handler is named by a symbol lookup, and a linear scan per
/// handler over every symbol was most of the walk on a PDB-carrying binary;
/// one pass over the symbols makes each lookup a hash probe. `or_insert`
/// keeps the first symbol of an address in file order, exactly what `find`
/// returned.
struct HandlerNames {
    /// Address to the first non-import symbol there.
    named: FxHashMap<u64, usize>,
    /// IAT/GOT slot to the first import there.
    imports: FxHashMap<u64, usize>,
}

impl HandlerNames {
    /// Indexes the program's symbols by address.
    ///
    /// # Arguments
    ///
    /// * `program` - The loaded image.
    ///
    /// # Returns
    ///
    /// The lookup tables for one walk.
    fn of(program: &Program) -> Self {
        let mut named: FxHashMap<u64, usize> = FxHashMap::default();
        let mut imports: FxHashMap<u64, usize> = FxHashMap::default();
        for (i, s) in program.symbols.iter().enumerate() {
            if s.kind == SymbolKind::Import {
                imports.entry(s.addr).or_insert(i);
            } else {
                named.entry(s.addr).or_insert(i);
            }
        }
        Self { named, imports }
    }

    /// Reads the name of the handler at `va`, lowercased.
    ///
    /// # Arguments
    ///
    /// * `program` - The loaded image.
    /// * `va` - The handler's address.
    ///
    /// # Returns
    ///
    /// The symbol name there, or the import's a thunk jumps to, or `None`.
    fn name(&self, program: &Program, va: u64) -> Option<String> {
        if let Some(&i) = self.named.get(&va) {
            return Some(program.symbols[i].name.to_lowercase());
        }
        let jump = crate::analysis::functions::decode_at(program, 64, va)?;
        if jump.flow_control() != FlowControl::IndirectBranch
            || jump.op0_kind() != OpKind::Memory
            || jump.memory_index() != Register::None
        {
            return None;
        }
        let slot = if jump.is_ip_rel_memory_operand() {
            jump.ip_rel_memory_address()
        } else if jump.memory_base() == Register::None {
            jump.memory_displacement64()
        } else {
            return None;
        };
        self.imports
            .get(&slot)
            .map(|&i| program.symbols[i].name.to_lowercase())
    }
}

/// Tells what a handler's data is.
///
/// The handler's name decides when the program has one; otherwise the data
/// is read as a `FuncInfo` address and then as a scope table, and believed
/// only when it holds together as one.
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `names` - The handler-name lookups for this walk.
/// * `records` - What the reading may still hold.
/// * `h` - The handler record.
fn kind(
    program: &Program,
    names: &HandlerNames,
    records: &mut Records,
    h: &ExceptionHandler,
) -> Kind {
    let name = names.name(program, h.handler).unwrap_or_default();
    let info = read_u32(program, h.data).map(|rva| program.image_base.wrapping_add(u64::from(rva)));
    let cxx3 =
        info.filter(|&i| read_u32(program, i).is_some_and(|m| MAGIC.contains(&(m & 0x1fff_ffff))));
    if name.contains("cxxframehandler3")
        || (name.contains("gshandlercheck_eh") && !name.contains("eh4"))
    {
        return cxx3.map_or(Kind::Other, Kind::Cxx3);
    }
    if name.contains("c_specific_handler") || name.contains("gshandlercheck_seh") {
        return Kind::Seh;
    }
    if name.contains("cxxframehandler4") || name.contains("eh4") {
        return info.map_or(Kind::Other, Kind::Cxx4);
    }
    if !name.is_empty() {
        return Kind::Other;
    }
    let told = match cxx3 {
        Some(i) => Kind::Cxx3(i),
        None if seh(program, records, h.function, h.data).is_some() => Kind::Seh,
        None => match info {
            Some(i)
                if cxx4(program, records, h.function, i)
                    .is_some_and(|f| !f.funclets.is_empty()) =>
            {
                Kind::Cxx4(i)
            }
            _ => Kind::Other,
        },
    };
    records.guessed();
    told
}

/// Reads a compact integer, the encoding `FuncInfo4` uses for its counts,
/// states and offsets.
///
/// The low bits of the first byte give the length: `xxx0` one byte,
/// `xx01` two, `x011` three, `0111` four, `1111` a full word after the
/// marker; the value is the little-endian bytes shifted past the marker.
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `at` - Where the integer begins.
///
/// # Returns
///
/// The value and the address after it, or `None` off the end of the image.
fn compact(program: &Program, at: u64) -> Option<(u32, u64)> {
    let first = *program.read_va(at, 1)?.first()?;
    let (len, shift) = match first & 0x0f {
        n if n & 1 == 0 => (1, 1),
        n if n & 3 == 1 => (2, 2),
        n if n & 7 == 3 => (3, 3),
        7 => (4, 4),
        _ => (5, 0),
    };
    if len == 5 {
        return Some((read_u32(program, at.wrapping_add(1))?, at.wrapping_add(5)));
    }
    let bytes = program.read_va(at, len)?;
    let mut v: u32 = 0;
    for (i, b) in bytes.iter().enumerate() {
        v |= u32::from(*b) << (8 * i);
    }
    Some((v >> shift, at.wrapping_add(from_usize(len))))
}

/// Reads the compact count a map of a `FuncInfo4` opens with.
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `records` - Notes a map over the cap.
/// * `at` - Where the map begins.
/// * `most` - The most entries it may have.
///
/// # Returns
///
/// The count and the first entry's address, or `None` for more entries than
/// that and as [`compact`].
fn counted(program: &Program, records: &mut Records, at: u64, most: u32) -> Option<(u32, u64)> {
    compact(program, at).filter(|&(count, _)| records.capped(count, most) == count)
}

/// Reads the funclets a `FuncInfo4` names.
///
/// The header byte says which maps are present; the unwind map is a count
/// then entries of a type-and-offset word followed by the action's address
/// when the type has one, the try-block map a count then entries whose
/// handler array holds each catch's flags, optional fields, handler
/// address and continuations.
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `records` - What the reading may still hold.
/// * `parent` - The function the record belongs to.
/// * `info` - The `FuncInfo4` address.
///
/// # Returns
///
/// The funclets and continuations, or `None` when the record does not hold
/// together: a funclet outside the code, a count beyond reason, bytes off
/// the image.
fn cxx4(program: &Program, records: &mut Records, parent: u64, info: u64) -> Option<Cxx4> {
    let base = program.image_base;
    let code =
        |rva: u32| crate::analysis::is_executable_va(program, base.wrapping_add(u64::from(rva)));
    let header = *program.read_va(info, 1)?.first()?;
    let mut at = info.wrapping_add(1);
    if header & 0x04 != 0 {
        at = at.wrapping_add(4);
    }
    let unwind_map = if header & 0x08 != 0 {
        let rva = read_u32(program, at)?;
        at = at.wrapping_add(4);
        Some(base.wrapping_add(u64::from(rva)))
    } else {
        None
    };
    let try_map = if header & 0x10 != 0 {
        let rva = read_u32(program, at)?;
        Some(base.wrapping_add(u64::from(rva)))
    } else {
        None
    };
    let mut out = Vec::new();
    let mut continuations = Vec::new();
    if let Some(map) = unwind_map {
        let (count, mut q) = counted(program, records, map, STATES_MAX)?;
        for state in 0..count {
            records.take(1)?;
            let (word, next) = compact(program, q)?;
            q = next;
            if word & 3 != 0 {
                let action = read_u32(program, q)?;
                q = q.wrapping_add(4);
                if action == 0 || !code(action) {
                    return None;
                }
                if matches!(word & 3, 1 | 2) {
                    q = compact(program, q)?.1;
                    continue;
                }
                out.push(Funclet {
                    parent,
                    entry: base.wrapping_add(u64::from(action)),
                    role: FuncletRole::Unwind(state),
                });
            }
        }
    }
    if let Some(map) = try_map {
        let (count, mut q) = counted(program, records, map, TRY_BLOCKS_MAX)?;
        for block in 0..count {
            records.take(1)?;
            for _ in 0..3 {
                q = compact(program, q)?.1;
            }
            let handlers = base.wrapping_add(u64::from(read_u32(program, q)?));
            q = q.wrapping_add(4);
            let (catches, mut h) = counted(program, records, handlers, CATCHES_MAX)?;
            for clause in 0..catches {
                records.take(1)?;
                let flags = *program.read_va(h, 1)?.first()?;
                h = h.wrapping_add(1);
                if flags & 0x01 != 0 {
                    h = compact(program, h)?.1;
                }
                if flags & 0x02 != 0 {
                    h = h.wrapping_add(4);
                }
                if flags & 0x04 != 0 {
                    h = compact(program, h)?.1;
                }
                let handler = read_u32(program, h)?;
                h = h.wrapping_add(4);
                for _ in 0..((flags >> 4) & 3) {
                    let at = if flags & 0x08 != 0 {
                        let rva = read_u32(program, h)?;
                        h = h.wrapping_add(4);
                        base.wrapping_add(u64::from(rva))
                    } else {
                        let (offset, next) = compact(program, h)?;
                        h = next;
                        parent.wrapping_add(u64::from(offset))
                    };
                    if crate::analysis::is_executable_va(program, at) {
                        continuations.push(at);
                    }
                }
                if handler == 0 || !code(handler) {
                    return None;
                }
                out.push(Funclet {
                    parent,
                    entry: base.wrapping_add(u64::from(handler)),
                    role: FuncletRole::Catch(block, clause),
                });
            }
        }
    }
    Some(Cxx4 {
        funclets: out,
        continuations,
    })
}

/// Reads the funclets a `FuncInfo` names into `out`.
///
/// The unwind map holds one action per state, the try-block map one
/// handler array per `try`; on x64 a handler entry is twenty bytes and every
/// address is image-relative.
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `records` - What the reading may still hold.
/// * `parent` - The function the record belongs to.
/// * `info` - The `FuncInfo` address.
/// * `out` - Where the funclets go.
///
/// # Returns
///
/// `None` when the reading may hold no more; `out` has those before.
fn cxx3(
    program: &Program,
    records: &mut Records,
    parent: u64,
    info: u64,
    out: &mut Vec<Funclet>,
) -> Option<()> {
    let base = program.image_base;
    let rva = |at: u64| {
        read_u32(program, at)
            .filter(|&v| v != 0)
            .map(|v| base.wrapping_add(u64::from(v)))
    };
    let code = |va: u64| crate::analysis::is_executable_va(program, va);
    if let (Some(states), Some(map)) = (
        read_u32(program, info.wrapping_add(4)),
        rva(info.wrapping_add(8)),
    ) {
        for state in 0..records.capped(states, STATES_MAX) {
            records.take(1)?;
            let at = map.wrapping_add(u64::from(state) * 8 + 4);
            if let Some(action) = rva(at)
                && code(action)
            {
                out.push(Funclet {
                    parent,
                    entry: action,
                    role: FuncletRole::Unwind(state),
                });
            }
        }
    }
    if let (Some(blocks), Some(tmap)) = (
        read_u32(program, info.wrapping_add(12)),
        rva(info.wrapping_add(16)),
    ) {
        for block in 0..records.capped(blocks, TRY_BLOCKS_MAX) {
            records.take(1)?;
            let entry = tmap.wrapping_add(u64::from(block) * 20);
            let (Some(catches), Some(handlers)) = (
                read_u32(program, entry.wrapping_add(12)),
                rva(entry.wrapping_add(16)),
            ) else {
                continue;
            };
            for clause in 0..records.capped(catches, CATCHES_MAX) {
                records.take(1)?;
                let at = handlers.wrapping_add(u64::from(clause) * 20 + 12);
                if let Some(handler) = rva(at)
                    && code(handler)
                {
                    out.push(Funclet {
                        parent,
                        entry: handler,
                        role: FuncletRole::Catch(block, clause),
                    });
                }
            }
        }
    }
    Some(())
}

/// Reads a scope table's funclets.
///
/// Each record guards `begin..end` of the parent with a handler and a jump
/// target. A `__finally` names its funclet as the handler and no target;
/// an `__except` names its filter funclet as the handler - or `1` for
/// `EXCEPTION_EXECUTE_HANDLER`, no filter - and its body as the target,
/// which is a label inside the parent nothing else reaches.
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `records` - What the reading may still hold.
/// * `parent` - The function the table belongs to.
/// * `data` - The table's address.
///
/// # Returns
///
/// The funclets, or `None` when the bytes do not hold together as a scope
/// table: a count of zero or beyond reason, a range outside the code, a
/// handler that is neither a funclet nor the constant.
fn seh(program: &Program, records: &mut Records, parent: u64, data: u64) -> Option<Vec<Funclet>> {
    let count = read_u32(program, data)?;
    if count == 0 || records.capped(count, SCOPES_MAX) < count {
        return None;
    }
    let base = program.image_base;
    let code =
        |rva: u32| crate::analysis::is_executable_va(program, base.wrapping_add(u64::from(rva)));
    let mut out = Vec::new();
    for i in 0..count {
        records.take(1)?;
        let rec = data.wrapping_add(4 + u64::from(i) * 16);
        let begin = read_u32(program, rec)?;
        let end = read_u32(program, rec.wrapping_add(4))?;
        let handler = read_u32(program, rec.wrapping_add(8))?;
        let target = read_u32(program, rec.wrapping_add(12))?;
        if begin >= end || !code(begin) || !code(end - 1) || handler == 0 {
            return None;
        }
        if handler > 1 {
            if !code(handler) {
                return None;
            }
            out.push(Funclet {
                parent,
                entry: base.wrapping_add(u64::from(handler)),
                role: if target == 0 {
                    FuncletRole::Finally(i)
                } else {
                    FuncletRole::Filter(i)
                },
            });
        }
        if target != 0 {
            if !code(target) {
                return None;
            }
            out.push(Funclet {
                parent,
                entry: base.wrapping_add(u64::from(target)),
                role: FuncletRole::Except(i),
            });
        }
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use std::ops::RangeInclusive;
    use std::path::PathBuf;

    use super::{
        Frame, Funclet, Records, continuations, frame, funclets, guards, state_spans, try_block,
    };
    use crate::analysis::FuncletRole;
    use crate::analysis::guards::{Clause, ClauseKind, Dialect, Guard};
    use crate::headers::{ExceptionHandler, Headers};
    use crate::program::{Arch, BinaryFormat, FileOff, Program, Section, Symbol, SymbolKind, Va};

    /// Image base of the fixtures.
    const BASE: u64 = 0x1_4000_0000;

    /// Builds an x64 image: `.text` of code at `BASE + 0x1000`, `.rdata`
    /// holding `data` at `BASE + 0x2000`, and one handler registered for the
    /// function at `BASE + 0x1000` with its data at `BASE + 0x2000`.
    ///
    /// # Panics
    ///
    /// Never: the thunk's offset is a constant that fits a `u32`.
    fn image(data: &[u8], handler_name: Option<&str>) -> Program {
        let mut bytes = vec![0u8; 0x3000];
        for at in [0x1000usize, 0x1100, 0x1200, 0x1300] {
            bytes[at] = 0xc3; // ASM: ret
        }
        let thunk = 0x1400usize;
        bytes[thunk..thunk + 6].copy_from_slice(&[0xff, 0x25, 0x00, 0x00, 0x00, 0x00]);
        let rel = (0x2800u32)
            .wrapping_sub(u32::try_from(thunk + 6).expect("the thunk sits inside the image"));
        bytes[thunk + 2..thunk + 6].copy_from_slice(&rel.to_le_bytes());
        bytes[0x2000..0x2000 + data.len()].copy_from_slice(data);
        let section = |name: &str, off: u64, executable: bool| Section {
            name: name.to_owned(),
            va: Va(BASE + off),
            vsize: 0x1000,
            file_off: FileOff(off),
            file_size: 0x1000,
            lost: 0,
            thread_local: false,
            readable: true,
            writable: false,
            executable,
        };
        let mut symbols = Vec::new();
        if let Some(name) = handler_name {
            symbols.push(Symbol {
                name: format!("vcruntime140.dll!{name}"),
                addr: BASE + 0x2800,
                kind: SymbolKind::Import,
            });
        }
        let headers = Headers {
            exception_handlers: vec![ExceptionHandler {
                function: BASE + 0x1000,
                handler: BASE + 0x1400,
                data: BASE + 0x2000,
            }],
            ..Headers::default()
        };
        let sections = vec![
            section(".text", 0x1000, true),
            section(".rdata", 0x2000, false),
        ];
        let section_index = Program::index_sections(&sections);
        Program {
            path: PathBuf::new(),
            bytes,
            format: BinaryFormat::Pe,
            arch: Arch::X86_64,
            is_64: true,
            entry: Some(BASE + 0x1000),
            image_base: BASE,
            sections,
            section_index,
            symbols,
            function_ranges: Vec::new(),
            headers,
            debug_functions: Vec::new(),
            debug_types: std::collections::BTreeMap::new(),
            debug_typedefs: std::collections::BTreeMap::new(),
            debug_globals: Vec::new(),
            pdb: None,
            pdb_record: None,
            pdb_source: None,
            flat_fallback: false,
            relocs: crate::reloc::Relocs::default(),
            go: None,
            clr: None,
            parent: None,
            modes: crate::isa::a32::Modes::default(),
            digest: std::sync::OnceLock::new(),
        }
    }

    /// A scope table with a `__finally` and an `__except` with a filter.
    fn scope_table() -> Vec<u8> {
        let mut d = Vec::new();
        d.extend_from_slice(&2u32.to_le_bytes());
        for v in [0x1000u32, 0x1010, 0x1100, 0] {
            d.extend_from_slice(&v.to_le_bytes());
        }
        for v in [0x1010u32, 0x1020, 0x1200, 0x1300] {
            d.extend_from_slice(&v.to_le_bytes());
        }
        d
    }

    /// Nonadjacent records with the same handler and target share the
    /// first guard without changing the order of the other guards.
    ///
    /// # Panics
    ///
    /// If repeated handler ranges are lost or reordered.
    #[test]
    fn repeated_handlers_merge_in_table_order() {
        let mut data = scope_table();
        data[0] = 3;
        for v in [0x1020u32, 0x1030, 0x1100, 0] {
            data.extend_from_slice(&v.to_le_bytes());
        }
        let p = image(&data, Some("__C_specific_handler"));
        let found = guards(&p).found;
        let rows = &found[&(BASE + 0x1000)];
        assert_eq!(rows.len(), 2);
        assert_eq!(
            rows[0].ranges,
            [
                (BASE + 0x1000, BASE + 0x1010),
                (BASE + 0x1020, BASE + 0x1030)
            ]
        );
        assert_eq!(rows[1].ranges, [(BASE + 0x1010, BASE + 0x1020)]);
    }

    /// Functions that share a table of guards have them up to what a reading
    /// may hold, and the ones after that none.
    ///
    /// The table's hundred try blocks each span every state, so each guard
    /// has the hundred ranges of its function.
    ///
    /// # Panics
    ///
    /// When more functions or fewer have guards.
    #[test]
    fn shared_try_blocks_stop_at_what_a_reading_may_hold() {
        let mut data = Vec::new();
        for word in [0x2004u32, 0x1993_0522, 0, 0, 100, 0x2020, 200, 0x27f0] {
            data.extend(word.to_le_bytes());
        }
        for word in [0u32, 0, 0, 1, 0x2e30].repeat(100) {
            data.extend(word.to_le_bytes());
        }
        for k in 0..200u32 {
            data.extend((0x1100 + k).to_le_bytes());
            data.extend((k % 2).to_le_bytes());
        }
        for word in [0x40u32, 0, 0, 0x1100, 0] {
            data.extend(word.to_le_bytes());
        }
        let mut p = image(&data, Some("__CxxFrameHandler3"));
        let first = p.headers.exception_handlers[0].clone();
        p.headers.exception_handlers = (0..20)
            .map(|k| ExceptionHandler {
                function: first.function + k,
                ..first.clone()
            })
            .collect();
        let found = guards(&p).found;
        let ranges = |g: &Guard| g.ranges.len();
        let shapes: Vec<(usize, usize)> = found
            .values()
            .map(|rows| (rows.len(), rows.iter().map(ranges).sum()))
            .collect();
        assert_eq!(shapes, [(100, 10_000); 6]);
        let after: Vec<u64> = (6..20).map(|k| first.function + k).collect();
        assert!(guards(&p).unread.into_iter().eq(after));
    }

    /// A scope table names the `__finally`, the filter and the `__except` body.
    ///
    /// # Panics
    ///
    /// When a funclet is missed or misread.
    #[test]
    fn a_scope_table_names_its_funclets() {
        let p = image(&scope_table(), Some("__C_specific_handler"));
        let found = funclets(&p);
        let parent = BASE + 0x1000;
        assert_eq!(
            found,
            vec![
                Funclet {
                    parent,
                    entry: BASE + 0x1100,
                    role: FuncletRole::Finally(0)
                },
                Funclet {
                    parent,
                    entry: BASE + 0x1200,
                    role: FuncletRole::Filter(1)
                },
                Funclet {
                    parent,
                    entry: BASE + 0x1300,
                    role: FuncletRole::Except(1)
                },
            ]
        );
    }

    /// An `__except` body inside its parent's declared range is where the
    /// parent resumes, not a funclet.
    ///
    /// # Panics
    ///
    /// When the body is listed as a funclet or not as a continuation.
    #[test]
    fn a_near_except_body_resumes_its_parent() {
        let mut p = image(&scope_table(), Some("__C_specific_handler"));
        p.function_ranges = vec![(BASE + 0x1000, BASE + 0x1400)];
        let parent = BASE + 0x1000;
        assert!(
            funclets(&p)
                .iter()
                .all(|f| !matches!(f.role, FuncletRole::Except(_)))
        );
        assert_eq!(funclets(&p).len(), 2);
        assert_eq!(continuations(&p), vec![(parent, BASE + 0x1300)]);
    }

    /// The same table is read without a name for its handler.
    ///
    /// A runtime linked in statically leaves the handler unnamed, and the
    /// records are the same.
    ///
    /// # Panics
    ///
    /// When the unnamed table is not read.
    #[test]
    fn an_unnamed_scope_table_is_told_by_its_shape() {
        let p = image(&scope_table(), None);
        assert_eq!(funclets(&p).len(), 3);
    }

    /// A security-cookie handler's data is not a scope table.
    ///
    /// `__GSHandlerCheck` keeps one word, the cookie's frame offset, and the
    /// bytes after it are whatever follows; read as a count and records they
    /// do not hold together, and nothing is invented.
    ///
    /// # Panics
    ///
    /// When a funclet is invented from a cookie offset.
    #[test]
    fn a_cookie_offset_is_not_a_scope_table() {
        let mut d = 0x20u32.to_le_bytes().to_vec();
        d.extend_from_slice(&[0x11; 64]);
        assert!(funclets(&image(&d, None)).is_empty());
        assert!(funclets(&image(&d, Some("__GSHandlerCheck"))).is_empty());
    }

    /// A compact `FuncInfo4` names the same funclets.
    ///
    /// The record is laid out the way `__CxxFrameHandler4` reads it: a
    /// header byte, the maps' addresses, then counts and states as compact
    /// integers with only the addresses at full width.
    ///
    /// # Panics
    ///
    /// When a funclet is missed or misread.
    #[test]
    fn a_compact_funcinfo_names_its_funclets() {
        let mut d = vec![0u8; 0x100];
        let put =
            |d: &mut Vec<u8>, at: usize, v: u32| d[at..at + 4].copy_from_slice(&v.to_le_bytes());
        put(&mut d, 0x0, 0x2010);
        d[0x10] = 0x08 | 0x10;
        put(&mut d, 0x11, 0x2040);
        put(&mut d, 0x15, 0x2060);
        d[0x40] = 2 << 1;
        d[0x41] = 1 << 1;
        put(&mut d, 0x42, 0x1300);
        d[0x46] = 0x20 << 1;
        d[0x47] = 3 << 1;
        put(&mut d, 0x48, 0x1100);
        d[0x60] = 1 << 1;
        d[0x61] = 0;
        d[0x62] = 0;
        d[0x63] = 0;
        put(&mut d, 0x64, 0x2080);
        d[0x80] = 1 << 1;
        d[0x81] = 0x01 | 0x08 | 0x10;
        d[0x82] = 0x40 << 1;
        put(&mut d, 0x83, 0x1200);
        put(&mut d, 0x87, 0x1000);
        let parent = BASE + 0x1000;
        let expect = vec![
            Funclet {
                parent,
                entry: BASE + 0x1100,
                role: FuncletRole::Unwind(1),
            },
            Funclet {
                parent,
                entry: BASE + 0x1200,
                role: FuncletRole::Catch(0, 0),
            },
        ];
        assert_eq!(funclets(&image(&d, Some("__CxxFrameHandler4"))), expect);
        assert_eq!(funclets(&image(&d, None)), expect);
        assert_eq!(
            continuations(&image(&d, None)),
            vec![(parent, BASE + 0x1000)]
        );
    }

    /// A `FuncInfo` names the unwind actions and the catch handlers.
    ///
    /// The record and its maps are laid out in `.rdata` the way the x64
    /// runtime reads them: image-relative addresses, twenty-byte handler
    /// entries.
    ///
    /// # Panics
    ///
    /// When a funclet is missed or misread.
    #[test]
    fn a_funcinfo_names_its_funclets() {
        let mut d = vec![0u8; 0x100];
        let put =
            |d: &mut Vec<u8>, at: usize, v: u32| d[at..at + 4].copy_from_slice(&v.to_le_bytes());
        put(&mut d, 0x0, 0x2010);
        put(&mut d, 0x10, 0x1993_0522);
        put(&mut d, 0x14, 2);
        put(&mut d, 0x18, 0x2040);
        put(&mut d, 0x1c, 1);
        put(&mut d, 0x20, 0x2060);
        put(&mut d, 0x40, u32::MAX);
        put(&mut d, 0x44, 0);
        put(&mut d, 0x48, 0);
        put(&mut d, 0x4c, 0x1100);
        put(&mut d, 0x60, 0);
        put(&mut d, 0x64, 0);
        put(&mut d, 0x68, 1);
        put(&mut d, 0x6c, 1);
        put(&mut d, 0x70, 0x2080);
        put(&mut d, 0x80, 0);
        put(&mut d, 0x84, 0);
        put(&mut d, 0x88, 0);
        put(&mut d, 0x8c, 0x1200);
        put(&mut d, 0x90, 0);
        let parent = BASE + 0x1000;
        let expect = vec![
            Funclet {
                parent,
                entry: BASE + 0x1100,
                role: FuncletRole::Unwind(1),
            },
            Funclet {
                parent,
                entry: BASE + 0x1200,
                role: FuncletRole::Catch(0, 0),
            },
        ];
        assert_eq!(funclets(&image(&d, Some("__CxxFrameHandler3"))), expect);
        assert_eq!(funclets(&image(&d, None)), expect);
    }

    /// A try block takes the ranges of its own states alone, in address order,
    /// wherever they lie among the ranges of others.
    ///
    /// # Panics
    ///
    /// When a range is missed or another state's is taken.
    #[test]
    fn a_try_block_takes_the_ranges_of_its_own_states() {
        let mut p = image(&[0; 0x100], None);
        let at = BASE + 0x1000;
        p.function_ranges = vec![(at, at + 0x60)];
        let map = [2, 0, 1, 0, -1, 2].into_iter().zip(0u64..);
        let map = map.map(|(state, k)| (at + 0x10 * k, state)).collect();
        let spans = state_spans(&p, at, map);
        let clause = Clause {
            kind: ClauseKind::Catch("...".to_owned()),
            funclet: None,
            resume: None,
            selector: None,
        };
        for (states, want) in [
            (0..=0, &[(0x10, 0x20), (0x30, 0x40)][..]),
            (0..=1, &[(0x10, 0x40)][..]),
            (-1..=-1, &[(0x40, 0x50)][..]),
            (2..=9, &[(0x00, 0x10), (0x50, 0x60)][..]),
            (3..=9, &[][..]),
            (RangeInclusive::new(1, 0), &[][..]),
        ] {
            let mut out = Vec::new();
            let clauses = vec![clause.clone()];
            let taken = try_block(&mut Records::of(&p), &spans, &states, clauses, &mut out);
            assert_eq!(taken, Some(()));
            let found = out.iter().flat_map(|g| &g.ranges);
            let found: Vec<(u64, u64)> = found.map(|r| (r.0 - at, r.1 - at)).collect();
            assert_eq!(found, want, "{states:?}");
        }
    }

    /// A `FuncInfo`'s try block covers the instructions its IP-to-state map
    /// puts in its states, and its catch names the type its descriptor
    /// spells.
    ///
    /// # Panics
    ///
    /// When the guard is missed or misread.
    #[test]
    fn a_funcinfo_try_block_spans_its_states() {
        let mut d = vec![0u8; 0x100];
        let put =
            |d: &mut Vec<u8>, at: usize, v: u32| d[at..at + 4].copy_from_slice(&v.to_le_bytes());
        put(&mut d, 0x0, 0x2010);
        for (k, v) in [0x1993_0522u32, 1, 0x2040, 1, 0x2060, 3, 0x20a0]
            .iter()
            .enumerate()
        {
            put(&mut d, 0x10 + 4 * k, *v);
        }
        put(&mut d, 0x40, u32::MAX);
        for (k, v) in [0u32, 0, 0, 1, 0x2080].iter().enumerate() {
            put(&mut d, 0x60 + 4 * k, *v);
        }
        for (k, v) in [0x08u32, 0x20c0, 0, 0x1200, 0].iter().enumerate() {
            put(&mut d, 0x80 + 4 * k, *v);
        }
        for (k, v) in [0x1000u32, u32::MAX, 0x1004, 0, 0x1010, u32::MAX]
            .iter()
            .enumerate()
        {
            put(&mut d, 0xa0 + 4 * k, *v);
        }
        d[0xd0..0xdc].copy_from_slice(b".?AVError@@\0");
        let mut p = image(&d, Some("__CxxFrameHandler3"));
        p.function_ranges = vec![(BASE + 0x1000, BASE + 0x1100)];
        let found = guards(&p).found;
        assert_eq!(
            found.get(&(BASE + 0x1000)),
            Some(&vec![Guard {
                dialect: Dialect::Cxx,
                ranges: vec![(BASE + 0x1004, BASE + 0x1010)],
                clauses: vec![Clause {
                    kind: ClauseKind::Catch("Error &".to_owned()),
                    funclet: Some(BASE + 0x1200),
                    resume: None,
                    selector: None,
                }],
            }]),
            "{found:x?}"
        );
    }

    /// A compact `FuncInfo4`'s IP-to-state map counts each entry from the
    /// one before, its states stored one up, and a catch keeps the
    /// continuation its record names.
    ///
    /// # Panics
    ///
    /// When the guard is missed or misread.
    #[test]
    fn a_compact_funcinfo_try_block_spans_its_states() {
        let mut d = vec![0u8; 0x100];
        let put =
            |d: &mut Vec<u8>, at: usize, v: u32| d[at..at + 4].copy_from_slice(&v.to_le_bytes());
        put(&mut d, 0x0, 0x2010);
        d[0x10] = 0x10;
        put(&mut d, 0x11, 0x2060);
        put(&mut d, 0x15, 0x20a0);
        d[0x60] = 1 << 1;
        put(&mut d, 0x64, 0x2080);
        d[0x80] = 1 << 1;
        d[0x81] = 0x01 | 0x08 | 0x10;
        d[0x82] = 0x40 << 1;
        put(&mut d, 0x83, 0x1200);
        put(&mut d, 0x87, 0x1080);
        d[0xa0..0xa5].copy_from_slice(&[2 << 1, 4 << 1, 1 << 1, 0xc << 1, 0]);
        let mut p = image(&d, Some("__CxxFrameHandler4"));
        p.function_ranges = vec![(BASE + 0x1000, BASE + 0x1100)];
        let found = guards(&p).found;
        assert_eq!(
            found.get(&(BASE + 0x1000)),
            Some(&vec![Guard {
                dialect: Dialect::Cxx,
                ranges: vec![(BASE + 0x1004, BASE + 0x1010)],
                clauses: vec![Clause {
                    kind: ClauseKind::Catch("...".to_owned()),
                    funclet: Some(BASE + 0x1200),
                    resume: Some(BASE + 0x1080),
                    selector: None,
                }],
            }]),
            "{found:x?}"
        );
    }

    /// Each scope-table record is a `__try` over its range: a `__finally`
    /// names its funclet, an `__except` its filter and the body inside
    /// the function the runtime resumes at.
    ///
    /// # Panics
    ///
    /// When a guard is missed or misread.
    #[test]
    fn a_scope_table_record_is_a_guard() {
        let mut p = image(&scope_table(), Some("__C_specific_handler"));
        p.function_ranges = vec![(BASE + 0x1000, BASE + 0x1400)];
        let found = guards(&p).found;
        let seh = |ranges, kind, funclet, resume| Guard {
            dialect: Dialect::Seh,
            ranges,
            clauses: vec![Clause {
                kind,
                funclet,
                resume,
                selector: None,
            }],
        };
        assert_eq!(
            found.get(&(BASE + 0x1000)),
            Some(&vec![
                seh(
                    vec![(BASE + 0x1000, BASE + 0x1010)],
                    ClauseKind::Finally,
                    Some(BASE + 0x1100),
                    None
                ),
                seh(
                    vec![(BASE + 0x1010, BASE + 0x1020)],
                    ClauseKind::Except(Some(BASE + 0x1200)),
                    None,
                    Some(BASE + 0x1300)
                ),
            ]),
            "{found:x?}"
        );
    }

    /// A frame is as large as the codes of its function's own unwind info
    /// add up to, and what follows a frame register's setting lies below the
    /// address a funclet is handed.
    ///
    /// # Panics
    ///
    /// When a size is misread, or one is claimed that nothing states.
    #[test]
    fn unwind_codes_state_a_frame() {
        let size = |first: u8, codes: &[[u8; 2]]| {
            let mut data = Vec::new();
            for v in [0x1000u32, 0x1010, 0x200c] {
                data.extend_from_slice(&v.to_le_bytes());
            }
            data.extend([first, 0x10, u8::try_from(codes.len()).unwrap_or(0), 0]);
            data.extend(codes.concat());
            let mut p = image(&data, None);
            p.headers.exception_table = Some((BASE + 0x2000, 12));
            frame(&p, BASE + 0x1000)
        };
        let whole = |size: i64| {
            Some(Frame {
                handed: size,
                body: size,
            })
        };
        let small = [0x05, 0x52];
        let push = [0x01, 0x50];
        let far = [[0x10, 0x74], [0x08, 0x00]];
        assert_eq!(size(0x01, &[]), whole(0));
        assert_eq!(size(0x19, &[small, push]), whole(0x38));
        assert_eq!(size(0x01, &[far[0], far[1], small, push]), whole(0x38));
        let epilogues = [[0x01, 0x16], [0x20, 0x06]];
        assert_eq!(size(0x02, &[epilogues[0], epilogues[1], push]), whole(8));
        assert_eq!(
            size(0x01, &[[0x07, 0x01], [0x41, 0x00], push]),
            whole(0x210)
        );
        let large = [[0x07, 0x11], [0x10, 0x00], [0x02, 0x00]];
        assert_eq!(size(0x01, &large), whole(0x2_0010));
        let framed = [[0x0a, 0x02], [0x06, 0x03], push];
        let set_first = Frame {
            handed: 8,
            body: 0x10,
        };
        assert_eq!(size(0x01, &framed), Some(set_first));
        assert_eq!(size(0x21, &[small]), None);
        assert_eq!(size(0x01, &[[0x01, 0x0a]]), None);
        assert_eq!(size(0x01, &[[0x07, 0x01]]), None);
    }
}
