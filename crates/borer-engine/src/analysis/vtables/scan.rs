//! The register and stack scan of one function that follows `this` and the
//! tables it is given: inputs, locals, calls and the stores they make.

use std::collections::{BTreeMap, BTreeSet};

use super::hints::told_class;
use super::{
    ANCESTORS_MAX, ClassInfo, Conv, MS_ARGS, MS_VOLATILE, PROLOGUE_MAX, READ_LINKS_MAX, SYSV_ARGS,
    SYSV_VOLATILE, Scan, Tracked, X86_ARGS, X86_VOLATILE,
};
use crate::analysis::classes::class_of;
use crate::analysis::decompile::abi::{ArgReads, Elsewhere};
use crate::analysis::functions::decode_block;
use crate::analysis::naming::in_data;
use crate::analysis::{Analysis, Function, HandedBack, striped};
use crate::isa::x86::{
    FlowControl, Instruction, InstructionInfoFactory, Mnemonic, OpAccess, OpKind, Register,
};
use crate::program::{BinaryFormat, Program};

/// Splits a template instantiation into its template and its argument
/// text: `A::B<C,D>` gives `A::B` and `C,D`.
///
/// # Arguments
///
/// * `name` - The type's name.
pub(super) fn template_args(name: &str) -> Option<(&str, &str)> {
    let open = name.find('<')?;
    let inner = name.strip_suffix('>')?;
    Some((name.get(..open)?, inner.get(open + 1..)?))
}

/// A parameter: its function's entry and its argument position.
pub(super) type ParamKey = (u64, u8);

/// Where a parameter's votes and bounds come from, gathered once before
/// the rounds of [`infer`](super::infer) type the parameters, by function entry and
/// argument position.
#[derive(Default)]
pub(super) struct Inputs<'a> {
    /// First-hand votes: the tables holding a function, a named member
    /// handing on its `this`, a singleton's slot.
    pub(super) firsthand: BTreeMap<ParamKey, BTreeSet<&'a str>>,
    /// Second-hand votes of a fixed class: a caller handing on a parameter
    /// its signature declares, with the caller.
    pub(super) relayed: BTreeMap<ParamKey, Vec<(u64, &'a str)>>,
    /// Second-hand votes of whatever class a caller's own parameter has,
    /// with the caller and that parameter.
    pub(super) hinted: BTreeMap<ParamKey, Vec<(u64, ParamKey)>>,
    /// Bounds from the callees a parameter is handed to.
    pub(super) bounds: BTreeMap<ParamKey, Vec<Bounded<'a>>>,
    /// The parameters whose class each parameter's class goes into.
    pub(super) readers: BTreeMap<ParamKey, BTreeSet<ParamKey>>,
}

impl<'a> Inputs<'a> {
    /// Adds what `f` hands its callees: its `this`, first-hand when its name
    /// makes it a member of a class, else the class it has itself; and the
    /// parameters it passes on untouched.
    ///
    /// # Arguments
    ///
    /// * `f` - The caller.
    /// * `scan` - Its scan.
    /// * `named` - The class its name gives, and whether it is a member of
    ///   it ([`member_class`]); `None` for a function its name gives none.
    pub(super) fn add_caller(
        &mut self,
        f: &'a Function,
        scan: &Scan,
        named: Option<(&'a str, bool)>,
    ) {
        match named {
            Some((class, true)) => {
                for &(target, p) in &scan.this_calls {
                    self.firsthand.entry((target, p)).or_default().insert(class);
                }
            }
            Some((_, false)) => {}
            None => {
                for &(target, p) in &scan.this_calls {
                    self.hinted
                        .entry((target, p))
                        .or_default()
                        .push((f.entry, (f.entry, 0)));
                    self.readers
                        .entry((f.entry, 0))
                        .or_default()
                        .insert((target, p));
                }
            }
        }
        for (target, p, val) in &scan.calls {
            let Tracked::Param(n) = val else {
                continue;
            };
            if f.signature.is_some() {
                if let Some(class) = told_class(f, Some(scan), *n) {
                    self.relayed
                        .entry((*target, *p))
                        .or_default()
                        .push((f.entry, class));
                }
            } else {
                self.hinted
                    .entry((*target, *p))
                    .or_default()
                    .push((f.entry, (f.entry, *n)));
                self.readers
                    .entry((f.entry, *n))
                    .or_default()
                    .insert((*target, *p));
            }
        }
    }

    /// Adds the votes of the singletons whose slots a scan hands its callees.
    ///
    /// # Arguments
    ///
    /// * `scan` - The caller's scan.
    /// * `tls_slots` - Singleton classes by TLS slot.
    pub(super) fn add_slots(&mut self, scan: &Scan, tls_slots: &'a BTreeMap<u64, String>) {
        for (target, p, val) in &scan.calls {
            if let Tracked::TlsSlot(off) = val
                && let Some(class) = tls_slots.get(off)
            {
                self.firsthand
                    .entry((*target, *p))
                    .or_default()
                    .insert(class);
            }
        }
    }

    /// Returns every parameter something votes for or bounds.
    pub(super) fn params(&self) -> BTreeSet<ParamKey> {
        self.firsthand
            .keys()
            .chain(self.relayed.keys())
            .chain(self.hinted.keys())
            .chain(self.bounds.keys())
            .copied()
            .collect()
    }
}

/// A caller's local: its entry, the block it is filled and handed on in,
/// and its offset in the frame.
pub(super) type Local = (u64, u64, u64);

/// The locals callers hand their callees, gathered once before the rounds
/// of [`infer`](super::infer).
#[derive(Default)]
pub(super) struct Locals {
    /// The locals handed to each parameter.
    pub(super) args: BTreeMap<ParamKey, Vec<Local>>,
    /// The classes a local holds a copy of: the classes the caller's own
    /// signature declares for the parameters it copied from.
    pub(super) copies: BTreeMap<Local, BTreeSet<String>>,
}

impl Locals {
    /// Gathers the locals every scanned caller hands its callees, and the
    /// parameters each holds a copy of.
    ///
    /// # Arguments
    ///
    /// * `analysis` - The functions.
    /// * `scans` - Scans, with the locals each hands on and fills.
    pub(super) fn gather(analysis: &Analysis, scans: &BTreeMap<u64, Scan>) -> Self {
        let mut out = Self::default();
        for (&entry, scan) in scans {
            for &(target, p, at, block) in &scan.frame_args {
                out.args
                    .entry((target, p))
                    .or_default()
                    .push((entry, block, at));
            }
            let Some(f) = analysis.function(entry) else {
                continue;
            };
            for &(at, n, block) in &scan.frame_copies {
                if let Some(class) = told_class(f, Some(scan), n) {
                    out.copies
                        .entry((entry, block, at))
                        .or_default()
                        .insert(class.to_owned());
                }
            }
        }
        out
    }
}

/// A callee's bound on a parameter handed to it.
pub(super) enum Bounded<'a> {
    /// The class the callee's name or declared signature gives.
    Used(&'a str),
    /// Whatever class the callee's parameter has.
    Given(ParamKey),
}

/// Returns the class a function's name gives and whether it is a member of
/// it, taking `this` first: not a static, and a declared signature leaves an
/// argument it reads undeclared, or is `const`.
///
/// PERF: the class is borrowed from the name; the rounds ask it of every
/// scan, and cloning each whole qualified name was a pass of its own.
///
/// # Arguments
///
/// * `f` - The function.
/// * `renames` - Names chosen by this pass.
/// * `statics` - Class-named functions whose first argument is not `this`.
/// * `scan` - Its scan.
///
/// # Returns
///
/// The class name and the member verdict, or `None` when the name gives no
/// class.
pub(super) fn member_class<'a>(
    f: &'a Function,
    renames: &'a BTreeMap<u64, String>,
    statics: &'a BTreeSet<u64>,
    scan: &Scan,
) -> Option<(&'a str, bool)> {
    let name = match renames.get(&f.entry) {
        Some(renamed) => renamed.as_str(),
        None => f.name.as_deref()?,
    };
    let class = class_of(name)?;
    let member = !statics.contains(&f.entry)
        && match &f.signature {
            Some(sig) => sig.object_when(|| scan.shows_object),
            None => true,
        };
    Some((class, member))
}

/// Borrows a class and its parent names, bounding cyclic hierarchies.
///
/// # Arguments
///
/// * `classes` - The available parent links.
/// * `class` - The class to start from.
pub(super) fn lineage<'a>(
    classes: &'a BTreeMap<String, ClassInfo>,
    class: &'a str,
) -> impl Iterator<Item = &'a str> {
    std::iter::successors(Some(class), move |name| {
        classes.get(*name).and_then(ClassInfo::parent_name)
    })
    .take(ANCESTORS_MAX + 1)
}

/// Picks the calling convention's registers: where `this` arrives, what a
/// call may change and where the arguments travel.
///
/// # Arguments
///
/// * `program` - Its format selects the convention.
/// * `bitness` - 32 or 64.
pub(super) fn conv_of(program: &Program, bitness: u32) -> Conv {
    if bitness == 32 {
        return Conv {
            this: Register::ECX,
            volatile: &X86_VOLATILE,
            args: &X86_ARGS,
        };
    }
    match program.format {
        BinaryFormat::Elf | BinaryFormat::MachO => Conv {
            this: Register::RDI,
            volatile: &SYSV_VOLATILE,
            args: &SYSV_ARGS,
        },
        BinaryFormat::Pe | BinaryFormat::Raw | BinaryFormat::Archive => Conv {
            this: Register::RCX,
            volatile: &MS_VOLATILE,
            args: &MS_ARGS,
        },
    }
}

impl Conv {
    /// Tells whether the convention is System V x64, which splits a class over
    /// registers.
    fn splits(&self) -> bool {
        self.args == SYSV_ARGS
    }
}

impl Scan {
    /// Adds what a block leaves in `rax` if the function ends there.
    ///
    /// A block a call or a trap ends never returns. One that jumps out of the
    /// function leaves it to code that is not followed.
    ///
    /// # Arguments
    ///
    /// * `block` - The block.
    /// * `rax` - What `rax` holds past it, `None` when that is not followed.
    fn leave(&mut self, block: &Block, rax: Option<HandedBack>) {
        let Some(rax) = rax else {
            return;
        };
        let out = match block.code.last().map(Instruction::flow_control) {
            Some(FlowControl::Return) => rax,
            Some(
                FlowControl::Call
                | FlowControl::IndirectCall
                | FlowControl::Interrupt
                | FlowControl::Exception,
            ) => return,
            flow => {
                let branches = flow == Some(FlowControl::ConditionalBranch);
                if block.next.len() > usize::from(branches) {
                    return;
                }
                HandedBack::Unknown
            }
        };
        self.hands_back = Some(match (self.hands_back.unwrap_or(out), out) {
            (HandedBack::Other, _) | (_, HandedBack::Other) => HandedBack::Other,
            (HandedBack::First, HandedBack::First) => HandedBack::First,
            (HandedBack::Unknown, _) | (_, HandedBack::Unknown) => HandedBack::Unknown,
        });
    }
}

/// Splits a constructor or destructor name into its class and kind.
///
/// `A::B::B` and `A::B<T>::B` are constructors (a `_2` disambiguation
/// suffix from naming allowed), `A::B::~B` a destructor.
///
/// # Arguments
///
/// * `name` - A qualified function name.
///
/// # Returns
///
/// `(class, is_destructor)`, or `None` for any other method.
pub(super) fn ctor_class(name: &str) -> Option<(&str, bool)> {
    let class = class_of(name)?;
    let method = name.get(class.len() + 2..)?;
    let last = last_component(class);
    let base = last.split('<').next().unwrap_or(last);
    if base.is_empty() {
        return None;
    }
    if let Some(rest) = method.strip_prefix('~') {
        return (rest == base).then_some((class, true));
    }
    let plain = method
        .rsplit_once('_')
        .filter(|(_, n)| !n.is_empty() && n.chars().all(|c| c.is_ascii_digit()))
        .map_or(method, |(m, _)| m);
    (method == base || plain == base).then_some((class, false))
}

/// Returns the last `::`-separated component of a qualified name, template
/// arguments kept with their component.
///
/// # Arguments
///
/// * `name` - The qualified name.
fn last_component(name: &str) -> &str {
    let mut depth = 0i32;
    let mut start = 0;
    let bytes = name.as_bytes();
    for (i, &c) in bytes.iter().enumerate() {
        match c {
            b'<' => depth += 1,
            b'>' if bytes.get(i.wrapping_sub(1)) != Some(&b'-') => depth -= 1,
            b':' if depth == 0 && i > 0 && bytes.get(i - 1) == Some(&b':') => start = i + 1,
            _ => {}
        }
    }
    name.get(start..).unwrap_or(name)
}

/// Scans functions across the cores ([`striped`]), each with
/// [`scan_function`]; the results are keyed by entry, so the order they
/// come in changes nothing.
///
/// # Arguments
///
/// * `program` - Bytes and sections.
/// * `functions` - The functions to scan.
/// * `bitness` - 32 or 64.
/// * `conv` - The calling convention's registers.
pub(super) fn scan_all(
    program: &Program,
    functions: &[&Function],
    bitness: u32,
    conv: &Conv,
) -> Vec<(u64, Scan)> {
    striped(functions, |f| {
        (f.entry, scan_function(program, f, bitness, conv))
    })
}

/// The register `r` stands for at `bitness`: its 64-bit self on 64-bit
/// code, the 32-bit one it aliases on 32-bit code.
///
/// # Arguments
///
/// * `r` - Any register.
/// * `bitness` - 32 or 64.
pub(super) fn full_reg(r: Register, bitness: u32) -> Register {
    if bitness == 64 {
        r.full_register()
    } else {
        r.full_register32()
    }
}

/// Tells whether an access may write its register.
///
/// # Arguments
///
/// * `access` - The access.
fn writes(access: OpAccess) -> bool {
    matches!(
        access,
        OpAccess::Write | OpAccess::ReadWrite | OpAccess::CondWrite | OpAccess::ReadCondWrite
    )
}

/// A block's decoded instructions and its in-function successors.
struct Block {
    /// The instructions in address order.
    code: Vec<Instruction>,
    /// Indices of successor blocks, excluding tail calls.
    next: smallvec::SmallVec<[usize; 2]>,
}

/// Register facts common to every path into a block.
#[derive(Clone)]
struct Registers {
    /// Registers holding the receiver.
    this: BTreeSet<Register>,
    /// Other values tracked by [`step`].
    vals: BTreeMap<Register, Tracked>,
    /// What `rax` holds, in a function whose returns are followed.
    rax: Option<HandedBack>,
}

impl Tracked {
    /// Tells whether the value is known not to be what the first argument
    /// register came in with.
    fn is_not_first(self) -> bool {
        match self {
            Self::Result(_) => false,
            Self::Table(_)
            | Self::Field(_)
            | Self::FieldAddr(_)
            | Self::TlsArray
            | Self::TlsBlock
            | Self::TlsSlot(_)
            | Self::Const(_)
            | Self::Param(_)
            | Self::Global(_)
            | Self::Frame(_)
            | Self::Copied(..) => true,
        }
    }
}

impl Registers {
    /// Starts the receiver and other arguments in their incoming registers.
    ///
    /// # Arguments
    ///
    /// * `conv` - The calling convention's registers.
    /// * `f` - The function, whose signature makes its returns matter.
    fn new(conv: &Conv, f: &Function) -> Self {
        let vals = conv
            .args
            .iter()
            .enumerate()
            .filter(|(_, r)| **r != conv.this)
            .filter_map(|(i, r)| u8::try_from(i).ok().map(|n| (*r, Tracked::Param(n))))
            .collect();
        Self {
            this: BTreeSet::from([conv.this]),
            vals,
            rax: (conv.splits() && f.signature.is_some()).then_some(HandedBack::Other),
        }
    }

    /// Follows what `rax` holds over an instruction [`step`] took.
    ///
    /// A write of less than the whole register leaves no address in it.
    ///
    /// # Arguments
    ///
    /// * `instr` - The instruction.
    /// * `info` - Register-access facts.
    fn follow_rax(&mut self, instr: &Instruction, info: &mut InstructionInfoFactory) {
        let Some(rax) = &mut self.rax else {
            return;
        };
        let full = |r: Register| r.full_register() == Register::RAX;
        let calls = matches!(
            instr.flow_control(),
            FlowControl::Call | FlowControl::IndirectCall
        );
        let mut used = info.info(instr).used_registers().iter();
        if !calls && !used.any(|r| full(r.register()) && writes(r.access())) {
            return;
        }
        let op0 = instr.op0_register();
        let narrow = instr.op0_kind() == OpKind::Register && full(op0) && op0.size() < 8;
        let tracked = self.vals.get(&Register::RAX).copied();
        *rax = if !narrow && self.this.contains(&Register::RAX) {
            HandedBack::First
        } else if narrow || tracked.is_some_and(Tracked::is_not_first) {
            HandedBack::Other
        } else {
            HandedBack::Unknown
        };
    }

    /// Carries the first path's facts to a block and intersects later paths.
    ///
    /// # Arguments
    ///
    /// * `incoming` - The destination's facts, absent until first reached.
    ///
    /// # Returns
    ///
    /// Whether the block was reached for the first time or lost a fact.
    fn reach(&self, incoming: &mut Option<Self>) -> bool {
        let Some(old) = incoming else {
            *incoming = Some(self.clone());
            return true;
        };
        let before = (old.this.len(), old.vals.len(), old.rax);
        old.this.retain(|r| self.this.contains(r));
        old.vals.retain(|r, v| self.vals.get(r) == Some(v));
        if old.rax != self.rax {
            old.rax = Some(HandedBack::Unknown);
        }
        before != (old.this.len(), old.vals.len(), old.rax)
    }

    /// Propagates an exit state, moving it along a straight-line edge.
    ///
    /// # Arguments
    ///
    /// * `next` - The successor indices.
    /// * `incoming` - The facts known at each block.
    /// * `changed` - Called for each successor whose facts changed.
    fn send(self, next: &[usize], incoming: &mut [Option<Self>], mut changed: impl FnMut(usize)) {
        if let [to] = next
            && incoming[*to].is_none()
        {
            incoming[*to] = Some(self);
            changed(*to);
            return;
        }
        for &to in next {
            if self.reach(&mut incoming[to]) {
                changed(to);
            }
        }
    }
}

/// Seeds the entry and settles register facts if any edge goes backwards.
///
/// A block runs when reached, then only when it loses at least one
/// register fact. The register file bounds the number of revisits.
///
/// # Arguments
///
/// * `program` - Bytes and sections.
/// * `blocks` - Decoded control flow.
/// * `(entry, start)` - The function's entry block index, and the registers
///   there.
/// * `bitness` - 32 or 64.
/// * `conv` - The calling convention's registers.
/// * `info` - Register-access facts.
///
/// # Returns
///
/// The incoming registers and whether the scan still needs to propagate them.
fn incoming_registers(
    program: &Program,
    blocks: &[Block],
    (entry, start): (usize, Registers),
    bitness: u32,
    conv: &Conv,
    info: &mut InstructionInfoFactory,
) -> (Vec<Option<Registers>>, bool) {
    let mut incoming = vec![None; blocks.len()];
    incoming[entry] = Some(start);
    if blocks
        .iter()
        .enumerate()
        .all(|(i, b)| b.next.iter().all(|&s| s > i))
    {
        return (incoming, true);
    }
    let mut work = BTreeSet::from([entry]);
    while let Some(k) = work.pop_first() {
        let block = &blocks[k];
        if block.next.is_empty() {
            continue;
        }
        let Some(mut regs) = incoming[k].clone() else {
            continue;
        };
        let mut scratch = Scan::default();
        for instr in &block.code {
            step(program, instr, bitness, conv, &mut regs, &mut scratch, info);
            regs.follow_rax(instr, info);
        }
        regs.send(&block.next, &mut incoming, |to| {
            work.insert(to);
        });
    }
    (incoming, false)
}

/// Checks that every path to the targets passes the required blocks in order.
///
/// The walk stops at each required block. Any later block reached before
/// its turn has a path bypassing a requirement. Resuming at each stop
/// visits each block's outgoing edges at most once, even around loops.
///
/// # Arguments
///
/// * `blocks` - Decoded control flow.
/// * `entry` - The function's entry block index.
/// * `required` - Candidate base call or preceding table stores.
/// * `targets` - Store blocks that require those predecessors.
fn dominates(blocks: &[Block], entry: usize, required: &[usize], targets: &[usize]) -> bool {
    let mut reached = vec![false; blocks.len()];
    let mut work = vec![entry];
    for &stop in required {
        if reached[stop] {
            return false;
        }
        while let Some(k) = work.pop() {
            if k != stop && !reached[k] {
                reached[k] = true;
                work.extend_from_slice(&blocks[k].next);
            }
        }
        work.push(stop);
    }
    targets.iter().all(|&k| !reached[k])
}

/// Checks whether distinct table writes could be mistaken for a sequence.
///
/// # Arguments
///
/// * `blocks` - Decoded control flow.
/// * `entry` - The function's entry block index.
/// * `sites` - Blocks with one or more table writes.
/// * `tables` - Table addresses in instruction order.
fn conflicting_stores(blocks: &[Block], entry: usize, sites: &[usize], tables: &[u64]) -> bool {
    let [earlier @ .., last] = sites else {
        return false;
    };
    !earlier.is_empty()
        && tables.windows(2).any(|w| w[0] != w[1])
        && !dominates(blocks, entry, earlier, &[*last])
}

/// Rejects a base call or a table sequence unsupported by control flow.
///
/// # Arguments
///
/// * `scan` - The collected evidence.
/// * `blocks` - Decoded control flow.
/// * `entry` - The function's entry block index.
/// * `first_call` - Block with the candidate base constructor call.
/// * `receivers` - Blocks storing tables through the receiver.
/// * `results` - Blocks storing tables through a call result.
fn check_construction(
    scan: &mut Scan,
    blocks: &[Block],
    entry: usize,
    first_call: Option<usize>,
    receivers: &[usize],
    results: &[usize],
) {
    scan.conflicting_stores = conflicting_stores(blocks, entry, receivers, &scan.stores);
    if scan.conflicting_stores
        || first_call.is_some_and(|call| {
            call != entry
                && receivers.iter().any(|&k| k != call)
                && !dominates(blocks, entry, &[call], receivers)
        })
    {
        scan.first_this_call = None;
    }
    if conflicting_stores(blocks, entry, results, &scan.result_stores) {
        scan.result_stores.clear();
    }
}

/// Follows `this`, the incoming arguments and the table addresses loaded
/// into registers along control flow, recording votes in address order.
///
/// Each argument register starts as the parameter it carries, so a call
/// that passes a parameter straight on records which one, and a class
/// known for that parameter reaches the callee. The register `this` arrives
/// in is left to the `this` tracking, and a class that arrives by flow votes
/// beside the classes `this` carries.
/// A tail jump ([`tail_target`]) hands the argument registers to its target
/// as they stand, so it records them as a call does, apart until
/// [`settle_tails`] knows which ones the target reads.
///
/// # Arguments
///
/// * `program` - Bytes and sections.
/// * `f` - The function.
/// * `bitness` - 32 or 64.
/// * `conv` - The calling convention's registers.
pub(super) fn scan_function(program: &Program, f: &Function, bitness: u32, conv: &Conv) -> Scan {
    let index = |addr: &u64| f.blocks.binary_search_by_key(addr, |b| b.start).ok();
    let Some(entry) = index(&f.entry) else {
        return Scan::default();
    };
    let blocks: Vec<Block> = f
        .blocks
        .iter()
        .map(|b| Block {
            code: decode_block(program, bitness, b),
            next: b.successors.iter().filter_map(index).collect(),
        })
        .collect();
    let mut scan = Scan {
        vararg_fixed: crate::analysis::decompile::lift::vararg_fixed(
            bitness,
            crate::analysis::decompile::abi::conv_at(program, f.entry, bitness),
            blocks
                .iter()
                .flat_map(|b| &b.code)
                .take(PROLOGUE_MAX)
                .take_while(|i| !matches!(i.flow_control(), FlowControl::Call)),
        ),
        ..Scan::default()
    };
    let mut info = InstructionInfoFactory::new();
    scan.args_read = entry_reads(entry, &blocks, bitness, conv, &mut info);
    let start = (entry, Registers::new(conv, f));
    let (mut incoming, propagate) =
        incoming_registers(program, &blocks, start, bitness, conv, &mut info);
    let mut first_call = None;
    let mut receivers = smallvec::SmallVec::<[usize; 2]>::new();
    let mut results = smallvec::SmallVec::<[usize; 2]>::new();
    for (k, (b, block)) in f.blocks.iter().zip(&blocks).enumerate() {
        let Some(mut regs) = incoming[k].take() else {
            continue;
        };
        let start = b.start;
        let early = start < f.entry;
        let marks = (
            scan.this_calls.len(),
            scan.calls.len(),
            scan.tail_this_calls.len(),
            scan.tail_calls.len(),
            scan.data_args.len(),
            scan.frame_args.len(),
            scan.frame_copies.len(),
        );
        let stores = (scan.stores.len(), scan.result_stores.len());
        let mut loaded: BTreeSet<Register> = BTreeSet::new();
        for instr in &block.code {
            let before = scan.data_args.len();
            if let Some(target) = tail_target(f, instr) {
                pass_args(target, conv.args, (&regs.this, &regs.vals), &mut scan, true);
            }
            step(
                program, instr, bitness, conv, &mut regs, &mut scan, &mut info,
            );
            regs.follow_rax(instr, &mut info);
            for _ in scan.data_args.extract_if(before.., |(_, p, _)| {
                conv.args
                    .get(usize::from(*p))
                    .is_none_or(|r| !loaded.contains(r))
            }) {}
            track_load(instr, bitness, &mut loaded);
        }
        if first_call.is_none() && scan.first_this_call.is_some() {
            first_call = Some(k);
        }
        if stores.0 != scan.stores.len() {
            receivers.push(k);
        }
        if stores.1 != scan.result_stores.len() {
            results.push(k);
        }
        if early {
            scan.this_calls.truncate(marks.0);
            scan.calls.truncate(marks.1);
            scan.tail_this_calls.truncate(marks.2);
            scan.tail_calls.truncate(marks.3);
            scan.data_args.truncate(marks.4);
            scan.frame_args.truncate(marks.5);
            scan.frame_copies.truncate(marks.6);
        }
        for arg in &mut scan.frame_args[marks.5..] {
            arg.3 = start;
        }
        for copy in &mut scan.frame_copies[marks.6..] {
            copy.2 = start;
        }
        scan.leave(block, regs.rax);
        if propagate {
            regs.send(&block.next, &mut incoming, |_| {});
        }
    }
    check_construction(&mut scan, &blocks, entry, first_call, &receivers, &results);
    read_signature(program, f, conv, &mut scan);
    scan
}

/// Tracks which registers the current block itself loaded.
///
/// # Arguments
///
/// * `instr` - The instruction just scanned.
/// * `bitness` - 32 or 64.
/// * `loaded` - Registers loaded in this block.
fn track_load(instr: &Instruction, bitness: u32, loaded: &mut BTreeSet<Register>) {
    if instr.op0_kind() != OpKind::Register {
        return;
    }
    let dst = full_reg(instr.op0_register(), bitness);
    let loads = match (instr.mnemonic(), instr.op1_kind()) {
        (Mnemonic::Lea, OpKind::Memory) => instr.memory_base() == Register::RIP,
        (Mnemonic::Mov, OpKind::Register) => {
            loaded.contains(&full_reg(instr.op1_register(), bitness))
        }
        (Mnemonic::Mov, OpKind::Immediate64 | OpKind::Immediate32to64 | OpKind::Immediate32) => {
            true
        }
        _ => false,
    };
    if loads {
        loaded.insert(dst);
    } else {
        loaded.remove(&dst);
    }
}

/// Returns one past the highest argument position a function reads before
/// writing it, on some path from its entry.
///
/// The paths follow the blocks' successors from the entry block, so a block
/// laid out before the entry (code the function shares with another, which
/// it reaches after setting the register itself) is read in its place on
/// the path, and an instruction that reads a register it also writes
/// (`mov rcx, [rcx+10h]`) reads it first.
///
/// # Arguments
///
/// * `first` - The function's entry block index.
/// * `blocks` - Decoded control flow.
/// * `bitness` - 32 or 64.
/// * `conv` - The calling convention's registers.
/// * `info` - Register-access facts.
fn entry_reads(
    first: usize,
    blocks: &[Block],
    bitness: u32,
    conv: &Conv,
    info: &mut InstructionInfoFactory,
) -> usize {
    let bit = |r: Register| {
        conv.args
            .iter()
            .position(|a| *a == r)
            .map(|pos| (pos, 1u32 << pos))
    };
    let mut read = 0;
    let mut seen: BTreeSet<(usize, u32)> = BTreeSet::new();
    let mut work = vec![(first, 0u32)];
    while let Some((b, mut written)) = work.pop() {
        if !seen.insert((b, written)) {
            continue;
        }
        for instr in &blocks[b].code {
            let makes_room = bitness == 32
                && instr.mnemonic() == Mnemonic::Push
                && instr.op0_kind() == OpKind::Register;
            let mut written_here = 0u32;
            for ur in info.info(instr).used_registers() {
                let Some((pos, b)) = bit(full_reg(ur.register(), bitness)) else {
                    continue;
                };
                if matches!(
                    ur.access(),
                    OpAccess::Read
                        | OpAccess::CondRead
                        | OpAccess::ReadWrite
                        | OpAccess::ReadCondWrite
                ) && written & b == 0
                    && !makes_room
                {
                    read = read.max(pos + 1);
                }
                if writes(ur.access()) {
                    written_here |= b;
                }
            }
            written |= written_here;
        }
        for &next in &blocks[b].next {
            work.push((next, written));
        }
    }
    read
}

/// Reads what a function's signature says of the arguments it reads: whether
/// they show an object, and which registers hold the declared parameters.
///
/// The scan counts neither vector registers nor stack words, so a class passed
/// in them is not told from one in an integer register.
///
/// # Arguments
///
/// * `program` - Its format sizes the C types.
/// * `f` - The function.
/// * `conv` - The calling convention's registers.
/// * `scan` - Its scan, with the registers it reads and what it hands back.
fn read_signature(program: &Program, f: &Function, conv: &Conv, scan: &mut Scan) {
    let Some(sig) = &f.signature else {
        return;
    };
    let splits = conv.splits();
    let reads = if splits {
        ArgReads::SysvInts(scan.args_read)
    } else {
        ArgReads::Places(scan.args_read)
    };
    let handed = scan.hands_back.unwrap_or_default();
    scan.shows_object = reads.show_object(sig, program, handed);
    let object = sig.object_when(|| scan.shows_object);
    let elsewhere = Elsewhere::default();
    scan.placement = splits.then(|| reads.place(sig, program, object, None, elsewhere, handed));
}

/// Returns the function a jump leaves `f` for: a direct `jmp` or `jcc` to
/// one of its callees that starts none of its own blocks (a tail call,
/// which discovery records as a callee and does not follow).
///
/// # Arguments
///
/// * `f` - The function the jump belongs to.
/// * `instr` - The instruction.
///
/// # Returns
///
/// The target's entry, or `None` for any other instruction.
fn tail_target(f: &Function, instr: &Instruction) -> Option<u64> {
    if !matches!(
        instr.flow_control(),
        FlowControl::UnconditionalBranch | FlowControl::ConditionalBranch
    ) || !matches!(
        instr.op0_kind(),
        OpKind::NearBranch16 | OpKind::NearBranch32 | OpKind::NearBranch64
    ) {
        return None;
    }
    let target = instr.near_branch_target();
    (f.callees.binary_search(&target).is_ok()
        && f.blocks.binary_search_by_key(&target, |b| b.start).is_err())
    .then_some(target)
}

/// Records what the argument registers hold as a call or a tail jump to
/// `target` passes them.
///
/// `this` is recorded by position, a data address with its position
/// ([`Scan::data_args`]), a local a call hands on with its position
/// ([`Scan::frame_args`]; a tail jump leaves the frame), and any other
/// tracked value but part of a parameter's object with its position.
///
/// # Arguments
///
/// * `target` - The callee's entry.
/// * `args` - The argument registers, in order.
/// * `(this, vals)` - Registers holding `this`, and registers holding a
///   tracked value.
/// * `scan` - The facts collected so far.
/// * `tail` - A tail jump passes them, kept apart until [`settle_tails`].
fn pass_args(
    target: u64,
    args: &[Register],
    (this, vals): (&BTreeSet<Register>, &BTreeMap<Register, Tracked>),
    scan: &mut Scan,
    tail: bool,
) {
    for (p, r) in args.iter().enumerate() {
        let Ok(p) = u8::try_from(p) else {
            continue;
        };
        if this.contains(r) {
            let this_calls = if tail {
                &mut scan.tail_this_calls
            } else {
                &mut scan.this_calls
            };
            this_calls.push((target, p));
            continue;
        }
        match vals.get(r) {
            Some(Tracked::Table(addr)) => scan.data_args.push((target, p, *addr)),
            Some(Tracked::Frame(at)) => {
                if !tail {
                    scan.frame_args.push((target, p, *at, 0));
                }
            }
            Some(Tracked::Copied(..)) => {}
            Some(v) => {
                let calls = if tail {
                    &mut scan.tail_calls
                } else {
                    &mut scan.calls
                };
                calls.push((target, p, *v));
            }
            None => {}
        }
    }
}

/// Returns how many argument positions each scanned function reads.
///
/// They are the ones it reads itself before writing them
/// ([`Scan::args_read`]), and the ones it hands on untouched, by a call or
/// a tail jump, to a position its callee reads, over [`READ_LINKS_MAX`]
/// links.
///
/// A function that hands an argument on to a base method reads it as
/// surely as one that dereferences it; one that only leaves it in its
/// register while it calls something else does not.
///
/// # Arguments
///
/// * `scans` - Every scan, tail arguments not yet settled.
///
/// # Returns
///
/// One past the highest position read, by entry.
pub(super) fn read_counts(scans: &BTreeMap<u64, Scan>) -> BTreeMap<u64, usize> {
    let mut reads: BTreeMap<u64, usize> = scans.iter().map(|(e, s)| (*e, s.args_read)).collect();
    for _ in 0..READ_LINKS_MAX {
        let mut grew = false;
        for (entry, scan) in scans {
            let passed = scan
                .this_calls
                .iter()
                .chain(&scan.tail_this_calls)
                .map(|&(t, p)| (t, p, 0u8))
                .chain(scan.calls.iter().chain(&scan.tail_calls).filter_map(
                    |&(t, p, ref v)| match v {
                        Tracked::Param(n) => Some((t, p, *n)),
                        _ => None,
                    },
                ));
            let mut count = reads.get(entry).copied().unwrap_or(0);
            for (target, p, n) in passed {
                if reads.get(&target).is_some_and(|&k| usize::from(p) < k) {
                    count = count.max(usize::from(n) + 1);
                }
            }
            if reads.get(entry).is_some_and(|&k| count > k) {
                reads.insert(*entry, count);
                grew = true;
            }
        }
        if !grew {
            break;
        }
    }
    reads
}

/// Keeps the arguments a tail jump passes where its target reads them,
/// moving them in with the calls.
///
/// A call sets the registers it passes, but a tail jump hands on whatever
/// they hold, `this` included when the caller never wrote over it, so a
/// register the target never reads ([`read_counts`]) passes nothing: a
/// class's static factory reached through a `jmp` thunk would otherwise
/// take the class of whoever jumped there. A target without a scan reads
/// nothing known and keeps nothing.
///
/// # Arguments
///
/// * `scans` - Every scan so far; each one's tail arguments are settled.
/// * `reads` - How many argument positions each function reads.
pub(super) fn settle_tails(scans: &mut BTreeMap<u64, Scan>, reads: &BTreeMap<u64, usize>) {
    let reads = |target: u64, p: u8| reads.get(&target).is_some_and(|&n| usize::from(p) < n);
    for scan in scans.values_mut() {
        let this_calls = std::mem::take(&mut scan.tail_this_calls);
        scan.this_calls
            .extend(this_calls.into_iter().filter(|&(t, p)| reads(t, p)));
        let calls = std::mem::take(&mut scan.tail_calls);
        scan.calls
            .extend(calls.into_iter().filter(|&(t, p, _)| reads(t, p)));
    }
}

/// Advances the scan over one instruction.
///
/// A register copy carries `this` or a tracked value along; `lea` from
/// `rip` and a 64-bit immediate load a table address; `lea` from `this`
/// tracks the address of a field (an alias of `this` at offset 0); a word
/// load from a field of `this` tracks the field; a word store of a table register
/// through `this` with no displacement records the table; the stack pointer
/// and `lea` from it track a local, and a load through a parameter stored
/// into the frame records the local as a copy of what the parameter points
/// at; a call records the base constructor, the arguments holding `this`,
/// a call result, a field or a local, forgets the volatile registers and
/// tracks its own result in rax; any other write to a register forgets what
/// it held.
///
/// # Arguments
///
/// * `program` - Sections, to tell data addresses.
/// * `instr` - The instruction.
/// * `bitness` - 32 or 64.
/// * `conv` - The calling convention's registers.
/// * `Registers { this, vals, .. }` - The receiver and other tracked values;
///   [`Registers::follow_rax`] follows the rest.
/// * `scan` - The facts collected so far.
/// * `info` - Register-access facts.
fn step(
    program: &Program,
    instr: &Instruction,
    bitness: u32,
    conv: &Conv,
    Registers { this, vals, .. }: &mut Registers,
    scan: &mut Scan,
    info: &mut InstructionInfoFactory,
) {
    let Conv {
        this: this_reg,
        volatile,
        args,
    } = *conv;
    let word = if bitness == 64 { 8 } else { 4 };
    if matches!(instr.flow_control(), FlowControl::Return) {
        let rax = full_reg(Register::RAX, bitness);
        match vals.get(&rax) {
            Some(Tracked::TlsSlot(off)) => scan.returns_tls = Some(*off),
            Some(Tracked::Result(callee)) => scan.returns_result = Some(*callee),
            Some(Tracked::Global(addr)) => scan.returns_global = Some(*addr),
            Some(Tracked::Field(off)) => scan.returns_field = Some(*off),
            _ => {}
        }
        return;
    }
    if matches!(
        instr.flow_control(),
        FlowControl::Call | FlowControl::IndirectCall
    ) {
        let direct = matches!(
            instr.op0_kind(),
            OpKind::NearBranch16 | OpKind::NearBranch32 | OpKind::NearBranch64
        );
        if scan.stores.is_empty()
            && scan.first_this_call.is_none()
            && this.contains(&this_reg)
            && direct
        {
            scan.first_this_call = Some(instr.near_branch_target());
        }
        if direct {
            pass_args(instr.near_branch_target(), args, (this, vals), scan, false);
        }
        for r in volatile {
            this.remove(r);
            vals.remove(r);
        }
        if direct {
            let rax = full_reg(Register::RAX, bitness);
            vals.insert(rax, Tracked::Result(instr.near_branch_target()));
        }
        return;
    }
    let is_mov = instr.mnemonic() == Mnemonic::Mov;
    if is_mov
        && instr.op0_kind() == OpKind::Register
        && instr.op1_kind() == OpKind::Memory
        && instr.op0_register().size() == word
        && instr.segment_prefix() == Register::GS
        && instr.memory_base() == Register::None
        && instr.memory_index() == Register::None
        && instr.memory_displacement64() == 0x58
    {
        let dst = instr.op0_register();
        this.remove(&dst);
        vals.insert(dst, Tracked::TlsArray);
        return;
    }
    if is_mov
        && instr.op0_kind() == OpKind::Register
        && instr.op1_kind() == OpKind::Memory
        && instr.op0_register().size() == word
        && vals.get(&instr.memory_base()) == Some(&Tracked::TlsArray)
        && instr.memory_index() != Register::None
    {
        let dst = instr.op0_register();
        this.remove(&dst);
        vals.insert(dst, Tracked::TlsBlock);
        return;
    }
    if is_mov
        && instr.op0_kind() == OpKind::Register
        && instr.op1_kind() == OpKind::Memory
        && instr.op0_register().size() == word
        && vals.get(&instr.memory_base()) == Some(&Tracked::TlsBlock)
        && let Some(off) = memory_offset(instr, vals)
    {
        let dst = instr.op0_register();
        this.remove(&dst);
        vals.insert(dst, Tracked::TlsSlot(off));
        return;
    }
    if is_mov
        && instr.op0_kind() == OpKind::Memory
        && instr.op1_kind() == OpKind::Register
        && vals.get(&instr.memory_base()) == Some(&Tracked::TlsBlock)
        && let Some(off) = memory_offset(instr, vals)
    {
        if this.contains(&instr.op1_register()) {
            scan.tls_stores.push(off);
        }
        return;
    }
    if is_mov
        && instr.op0_kind() == OpKind::Memory
        && instr.op1_kind() == OpKind::Register
        && matches!(instr.memory_base(), Register::RIP | Register::None)
        && instr.memory_index() == Register::None
    {
        let target = global_target(instr);
        let src = instr.op1_register();
        if in_data(program, target) {
            if this.contains(&src) {
                scan.global_stores.push(target);
            } else if let Some(Tracked::Result(callee)) = vals.get(&src) {
                scan.global_result_stores.push((target, *callee));
            }
        }
        return;
    }
    if is_mov
        && instr.op0_kind() == OpKind::Register
        && instr.op1_kind() == OpKind::Memory
        && instr.op0_register().size() == word
        && matches!(instr.memory_base(), Register::RIP | Register::None)
        && instr.memory_index() == Register::None
        && in_data(program, global_target(instr))
    {
        let dst = instr.op0_register();
        this.remove(&dst);
        vals.insert(dst, Tracked::Global(global_target(instr)));
        return;
    }
    if is_mov
        && instr.op0_kind() == OpKind::Register
        && instr.op1_kind() == OpKind::Register
        && instr.op0_register().size() == word
    {
        let (dst, src) = (instr.op0_register(), instr.op1_register());
        if this.contains(&src) {
            this.insert(dst);
        } else {
            this.remove(&dst);
        }
        if matches!(src, Register::RSP | Register::ESP) {
            vals.insert(dst, Tracked::Frame(0));
            return;
        }
        match vals.get(&src).copied() {
            Some(v) => {
                vals.insert(dst, v);
            }
            None => {
                vals.remove(&dst);
            }
        }
        return;
    }
    if instr.mnemonic() == Mnemonic::Lea
        && instr.op0_kind() == OpKind::Register
        && instr.op0_register().size() == word
        && instr.memory_index() == Register::None
    {
        let (dst, base) = (instr.op0_register(), instr.memory_base());
        let tracked = if base == Register::RIP {
            let target = instr.ip_rel_memory_address();
            in_data(program, target).then_some(Tracked::Table(target))
        } else if this.contains(&base) {
            Some(Tracked::FieldAddr(instr.memory_displacement64()))
        } else if matches!(base, Register::RSP | Register::ESP) {
            Some(Tracked::Frame(instr.memory_displacement64()))
        } else if let Some(Tracked::Frame(at)) = vals.get(&base) {
            Some(Tracked::Frame(
                at.wrapping_add(instr.memory_displacement64()),
            ))
        } else {
            None
        };
        this.remove(&dst);
        match tracked {
            Some(Tracked::FieldAddr(0)) => {
                this.insert(dst);
                vals.remove(&dst);
            }
            Some(v) => {
                vals.insert(dst, v);
            }
            None => {
                vals.remove(&dst);
            }
        }
        return;
    }
    if is_mov
        && instr.op0_kind() == OpKind::Register
        && matches!(
            instr.op1_kind(),
            OpKind::Immediate64 | OpKind::Immediate32to64 | OpKind::Immediate32
        )
    {
        let dst = full_reg(instr.op0_register(), bitness);
        this.remove(&dst);
        let imm = instr.immediate64();
        if in_data(program, imm) {
            vals.insert(dst, Tracked::Table(imm));
        } else {
            vals.insert(dst, Tracked::Const(imm));
        }
        return;
    }
    if is_mov
        && instr.op0_kind() == OpKind::Register
        && instr.op1_kind() == OpKind::Memory
        && instr.op0_register().size() == word
        && instr.memory_index() == Register::None
        && instr.memory_base() != Register::RIP
        && this.contains(&instr.memory_base())
    {
        let dst = instr.op0_register();
        this.remove(&dst);
        vals.insert(dst, Tracked::Field(instr.memory_displacement64()));
        return;
    }
    if is_mov
        && instr.op0_kind() == OpKind::Memory
        && instr.op1_kind() == OpKind::Register
        && instr.memory_index() == Register::None
        && instr.memory_displacement64() == 0
        && this.contains(&instr.memory_base())
    {
        if let Some(Tracked::Table(p)) = vals.get(&instr.op1_register()) {
            scan.stores.push(*p);
        }
        return;
    }
    if is_mov
        && instr.op0_kind() == OpKind::Memory
        && instr.op1_kind() == OpKind::Register
        && instr.memory_index() == Register::None
        && instr.memory_displacement64() != 0
        && this.contains(&instr.memory_base())
        && let Some(Tracked::Table(p)) = vals.get(&instr.op1_register())
    {
        scan.field_stores.push((instr.memory_displacement64(), *p));
        return;
    }
    if is_mov
        && instr.op0_kind() == OpKind::Memory
        && matches!(
            instr.op1_kind(),
            OpKind::Immediate32 | OpKind::Immediate32to64
        )
        && instr.memory_index() == Register::None
        && instr.memory_displacement64() == 0
        && this.contains(&instr.memory_base())
    {
        let imm = instr.immediate64();
        if in_data(program, imm) {
            scan.stores.push(imm);
        }
        return;
    }
    if is_mov
        && instr.op0_kind() == OpKind::Memory
        && matches!(
            instr.op1_kind(),
            OpKind::Immediate32 | OpKind::Immediate32to64
        )
        && instr.memory_index() == Register::None
        && instr.memory_displacement64() != 0
        && this.contains(&instr.memory_base())
    {
        let imm = instr.immediate(1);
        if in_data(program, imm) {
            scan.field_stores.push((instr.memory_displacement64(), imm));
        }
        return;
    }
    if is_mov
        && instr.op0_kind() == OpKind::Memory
        && instr.op1_kind() == OpKind::Register
        && instr.memory_index() == Register::None
        && instr.memory_displacement64() == 0
        && matches!(vals.get(&instr.memory_base()), Some(Tracked::Result(_)))
    {
        if let Some(Tracked::Table(p)) = vals.get(&instr.op1_register()) {
            scan.result_stores.push(*p);
        }
        return;
    }
    let moves = matches!(
        instr.mnemonic(),
        Mnemonic::Mov | Mnemonic::Movaps | Mnemonic::Movups | Mnemonic::Movdqa | Mnemonic::Movdqu
    );
    if moves
        && instr.op0_kind() == OpKind::Register
        && instr.op1_kind() == OpKind::Memory
        && instr.memory_index() == Register::None
        && let Some(Tracked::Param(n)) = vals.get(&instr.memory_base()).copied()
    {
        let dst = full_reg(instr.op0_register(), bitness);
        this.remove(&dst);
        vals.insert(dst, Tracked::Copied(n, instr.memory_displacement64()));
        return;
    }
    if moves
        && instr.op0_kind() == OpKind::Memory
        && instr.op1_kind() == OpKind::Register
        && instr.memory_index() == Register::None
        && let Some(Tracked::Copied(n, from)) =
            vals.get(&full_reg(instr.op1_register(), bitness)).copied()
        && let Some(at) = match instr.memory_base() {
            Register::RSP | Register::ESP => Some(0),
            base => match vals.get(&base) {
                Some(Tracked::Frame(at)) => Some(*at),
                _ => None,
            },
        }
    {
        let local = at
            .wrapping_add(instr.memory_displacement64())
            .wrapping_sub(from);
        scan.frame_copies.push((local, n, 0));
        return;
    }
    if is_mov
        && instr.op0_kind() == OpKind::Memory
        && instr.memory_index() == Register::None
        && matches!(
            instr.memory_base().full_register(),
            Register::RSP | Register::RBP
        )
        && !this.contains(&instr.memory_base())
    {
        let table = match instr.op1_kind() {
            OpKind::Register => match vals.get(&instr.op1_register()) {
                Some(Tracked::Table(p)) => Some(*p),
                _ => None,
            },
            OpKind::Immediate32 | OpKind::Immediate32to64 => {
                Some(instr.immediate64()).filter(|&imm| in_data(program, imm))
            }
            _ => None,
        };
        if let Some(p) = table {
            scan.local_stores.push(p);
        }
        return;
    }
    if is_mov
        && instr.op0_kind() == OpKind::Memory
        && instr.op1_kind() == OpKind::Register
        && instr.memory_index() == Register::None
        && this.contains(&instr.memory_base())
        && let Some(Tracked::Result(callee)) = vals.get(&instr.op1_register())
    {
        scan.field_result_stores
            .push((instr.memory_displacement64(), *callee));
        return;
    }
    for ur in info.info(instr).used_registers() {
        if writes(ur.access()) {
            let r = full_reg(ur.register(), bitness);
            this.remove(&r);
            vals.remove(&r);
        }
    }
}

/// Returns the constant offset of a TLS-block memory operand from its base,
/// when it fits in `u32`.
///
/// Sums the displacement and an index register holding a tracked constant
/// with scale 1, or takes the displacement alone without an index.
///
/// # Arguments
///
/// * `instr` - The instruction with the memory operand.
/// * `vals` - Registers holding tracked values.
fn memory_offset(instr: &Instruction, vals: &BTreeMap<Register, Tracked>) -> Option<u64> {
    let disp = instr.memory_displacement64();
    let index = instr.memory_index();
    let off = if index == Register::None {
        Some(disp)
    } else if instr.memory_index_scale() != 1 {
        None
    } else {
        match vals.get(&index) {
            Some(Tracked::Const(c)) => Some(disp.wrapping_add(*c)),
            _ => None,
        }
    }?;
    u32::try_from(off).is_ok().then_some(off)
}

/// Returns the address a global-addressing memory operand names.
///
/// INVARIANT: with neither a base nor an index, the displacement is the
/// whole address, the only global-addressing form 32-bit code has
/// (`mov [0x403000], ecx`); 64-bit code addresses globals rip-relative.
///
/// # Arguments
///
/// * `instr` - The instruction with the memory operand.
fn global_target(instr: &Instruction) -> u64 {
    if instr.memory_base() == Register::RIP {
        instr.ip_rel_memory_address()
    } else {
        instr.memory_displacement64()
    }
}

#[cfg(test)]
mod tests {
    use super::{
        Analysis, BTreeMap, BTreeSet, HandedBack, Program, Scan, Tracked, conv_of, member_class,
        scan_function,
    };
    use crate::analysis::naming::parse_signature;
    use crate::program::{Arch, BinaryFormat, Section};

    /// Scans the entry of a raw x64 image using the discovered blocks.
    ///
    /// # Arguments
    ///
    /// * `code` - The function and its callee at the end.
    ///
    /// # Panics
    ///
    /// If analysis misses the entry function.
    fn scan(code: &[u8]) -> Scan {
        let p = Program::raw_x64(code);
        let a = Analysis::compute(&p);
        scan_function(&p, a.function(0x1000).expect("entry"), 64, &conv_of(&p, 64))
    }

    /// The second register of a class passed by value makes no member on
    /// System V, where the register past an `int` does.
    ///
    /// On Microsoft x64 every place past the declared ones does.
    ///
    /// # Panics
    ///
    /// If analysis misses the function or a verdict is another.
    #[test]
    fn a_class_by_value_makes_no_member_on_system_v() {
        let (elf, pe) = (BinaryFormat::Elf, BinaryFormat::Pe);
        let sysv = [0x8d, 0x04, 0x37, 0xc3]; // ASM: lea eax,[rdi+rsi]; ret
        let microsoft = [0x8d, 0x04, 0x11, 0xc3]; // ASM: lea eax,[rcx+rdx]; ret
        for (format, code, signature, member) in [
            (elf, sysv, "int ns::Size(ns::Text)", false),
            (elf, sysv, "int ns::Size(int)", true),
            (pe, microsoft, "int ns::Size(ns::Text)", true),
        ] {
            let mut p = Program::raw_x64(&code);
            p.format = format;
            let mut a = Analysis::compute(&p);
            let f = a.function_mut(0x1000).expect("entry");
            f.name = Some("ns::Size".to_owned());
            f.signature = parse_signature(signature);
            let scan = scan_function(&p, f, 64, &conv_of(&p, 64));
            let (renames, statics) = (BTreeMap::new(), BTreeSet::new());
            let class = member_class(f, &renames, &statics, &scan);
            assert_eq!(class, Some(("ns", member)), "{signature}");
        }
    }

    /// Returns what a function leaves in `rax` where it returns, `None` when
    /// that is not followed.
    ///
    /// # Arguments
    ///
    /// * `code` - Its code, at 0x1000.
    /// * `format` - The image's format.
    /// * `signature` - Its signature string, or a text that is none.
    ///
    /// # Panics
    ///
    /// If analysis misses the function.
    fn left(code: &[u8], format: BinaryFormat, signature: &str) -> Option<HandedBack> {
        let mut p = Program::raw_x64(code);
        p.format = format;
        let mut a = Analysis::compute(&p);
        let f = a.function_mut(0x1000).expect("entry");
        f.signature = parse_signature(signature);
        scan_function(&p, f, 64, &conv_of(&p, 64)).hands_back
    }

    /// A signature that returns a class.
    const MAKE: &str = "ns::Text ns::Make(int)";

    /// A function hands back the address it came in with where every path
    /// that returns puts it in `rax`, one that throws left out.
    ///
    /// A function without a signature and one of Microsoft x64 are not
    /// followed.
    ///
    /// # Panics
    ///
    /// If analysis misses the function or a fact is another.
    #[test]
    fn the_first_argument_is_handed_back_on_every_path() {
        let codes: [&[u8]; 4] = [
            &[
                0x48, 0x89, 0xf8, // ASM: mov rax,rdi
                0xc3, // ASM: ret
            ],
            &[
                0x53, // ASM: push rbx
                0x48, 0x89, 0xfb, // ASM: mov rbx,rdi
                0xe8, 0x05, 0x00, 0x00, 0x00, // ASM: call 0x100e
                0x48, 0x89, 0xd8, // ASM: mov rax,rbx
                0x5b, // ASM: pop rbx
                0xc3, // ASM: ret
                0xc3, // ASM: ret
            ],
            &[
                0x48, 0x89, 0xf8, // ASM: mov rax,rdi
                0xff, 0xce, // ASM: dec esi
                0x75, 0xfc, // ASM: jne 0x1003
                0xc3, // ASM: ret
            ],
            &[
                0x85, 0xf6, // ASM: test esi,esi
                0x74, 0x04, // ASM: je 0x1008
                0x48, 0x89, 0xf8, // ASM: mov rax,rdi
                0xc3, // ASM: ret
                0x0f, 0x0b, // ASM: ud2
            ],
        ];
        for code in codes {
            let got = left(code, BinaryFormat::Elf, MAKE);
            assert_eq!(got, Some(HandedBack::First), "{code:02x?}");
        }
        assert_eq!(left(codes[0], BinaryFormat::Elf, ""), None);
        assert_eq!(left(codes[0], BinaryFormat::Pe, MAKE), None);
    }

    /// One path that returns another value denies the address, and so does a
    /// `rax` narrower than one or never written.
    ///
    /// # Panics
    ///
    /// If analysis misses the function or a fact is another.
    #[test]
    fn another_value_is_told_from_the_first_argument() {
        let codes: [&[u8]; 6] = [
            &[
                0x89, 0xf8, // ASM: mov eax,edi
                0xc3, // ASM: ret
            ],
            &[
                0xf3, 0x0f, 0x58, 0xc1, // ASM: addss xmm0,xmm1
                0xc3, // ASM: ret
            ],
            &[
                0x48, 0x8d, 0x47, 0x08, // ASM: lea rax,[rdi+8]
                0xc3, // ASM: ret
            ],
            &[
                0x48, 0x89, 0xf0, // ASM: mov rax,rsi
                0xc3, // ASM: ret
            ],
            &[
                0x85, 0xf6, // ASM: test esi,esi
                0x74, 0x04, // ASM: je 0x1008
                0x48, 0x89, 0xf8, // ASM: mov rax,rdi
                0xc3, // ASM: ret
                0x31, 0xc0, // ASM: xor eax,eax
                0xc3, // ASM: ret
            ],
            &[
                0x85, 0xf6, // ASM: test esi,esi
                0x74, 0x07, // ASM: je 0x100b
                0xb8, 0x01, 0x00, 0x00, 0x00, // ASM: mov eax,1
                0xeb, 0x02, // ASM: jmp 0x100d
                0x31, 0xc0, // ASM: xor eax,eax
                0xc3, // ASM: ret
            ],
        ];
        for code in codes {
            let got = left(code, BinaryFormat::Elf, MAKE);
            assert_eq!(got, Some(HandedBack::Other), "{code:02x?}");
        }
    }

    /// A call, a load from the frame, paths that meet with two values and a
    /// jump out of the function leave it open what is handed back.
    ///
    /// # Panics
    ///
    /// If analysis misses the function or a fact is another.
    #[test]
    fn a_value_not_followed_is_not_known() {
        let codes: [&[u8]; 5] = [
            &[
                0x8d, 0x7e, 0x01, // ASM: lea edi,[rsi+1]
                0x48, 0x89, 0xf8, // ASM: mov rax,rdi
                0xc3, // ASM: ret
            ],
            &[
                0xe8, 0x01, 0x00, 0x00, 0x00, // ASM: call 0x1006
                0xc3, // ASM: ret
                0xc3, // ASM: ret
            ],
            &[
                0x48, 0x89, 0x7c, 0x24, 0xf8, // ASM: mov [rsp-8],rdi
                0x48, 0x8b, 0x44, 0x24, 0xf8, // ASM: mov rax,[rsp-8]
                0xc3, // ASM: ret
            ],
            &[
                0x85, 0xf6, // ASM: test esi,esi
                0x74, 0x05, // ASM: je 0x1009
                0x48, 0x89, 0xf8, // ASM: mov rax,rdi
                0xeb, 0x02, // ASM: jmp 0x100b
                0x31, 0xc0, // ASM: xor eax,eax
                0xc3, // ASM: ret
            ],
            &[
                0x48, 0x89, 0xf8, // ASM: mov rax,rdi
                0xff, 0x26, // ASM: jmp [rsi]
            ],
        ];
        for code in codes {
            let got = left(code, BinaryFormat::Elf, MAKE);
            assert_eq!(got, Some(HandedBack::Unknown), "{code:02x?}");
        }
    }

    /// An address computed into half of a register replaces the receiver it
    /// held, so a call after it is passed none.
    ///
    /// # Panics
    ///
    /// If the call is passed the receiver.
    #[test]
    fn a_narrow_address_replaces_the_receiver() {
        let s = scan(&[
            0x8d, 0x4a, 0x01, // ASM: lea ecx,[rdx+1]
            0xe8, 0x01, 0x00, 0x00, 0x00, // ASM: call 0x1009
            0xc3, // ASM: ret
            0xc3, // ASM: ret
        ]);
        assert!(s.this_calls.is_empty(), "{:x?}", s.this_calls);
        assert!(s.calls.contains(&(0x1009, 1, Tracked::Param(1))));
    }

    /// A sibling that returns cannot change the call's arguments.
    ///
    /// # Panics
    ///
    /// If the call inherits the returning sibling's register copies.
    #[test]
    fn a_returning_sibling_carries_no_argument_facts_to_a_call() {
        let s = scan(&[
            0x85, 0xc0, // ASM: test eax, eax
            0x74, 0x07, // ASM: je 0x100b
            0x49, 0x89, 0xc8, // ASM: mov r8, rcx
            0x49, 0x89, 0xd1, // ASM: mov r9, rdx
            0xc3, // ASM: ret
            0xe8, 1, 0, 0, 0,    // ASM: call 0x1011
            0xc3, // ASM: ret
            0xc3, // ASM: ret
        ]);
        assert_eq!(s.this_calls, [(0x1011, 0)]);
        assert!(s.calls.contains(&(0x1011, 2, Tracked::Param(2))));
        assert!(s.calls.contains(&(0x1011, 3, Tracked::Param(3))));
    }

    /// The call after a diamond receives a copy only if both arms agree.
    ///
    /// # Panics
    ///
    /// If a conflicting copy survives or an agreed copy is lost.
    #[test]
    fn only_agreed_receivers_and_values_survive_a_join() {
        for (r8, r9, agree) in [(0xc0, 0xc1, false), (0xc8, 0xd1, true)] {
            let s = scan(&[
                0x85, 0xc0, // ASM: test eax, eax
                0x74, 0x08, // ASM: je 0x100c
                0x49, 0x89, r8, // ASM: mov r8, rax or rcx
                0x49, 0x89, r9, // ASM: mov r9, rax or rdx
                0xeb, 0x06, // ASM: jmp 0x1012
                0x49, 0x89, 0xc8, // ASM: mov r8, rcx
                0x49, 0x89, 0xd1, // ASM: mov r9, rdx
                0xe8, 1, 0, 0, 0,    // ASM: call 0x1018
                0xc3, // ASM: ret
                0xc3, // ASM: ret
            ]);
            assert_eq!(s.this_calls.contains(&(0x1018, 2)), agree);
            assert_eq!(s.calls.contains(&(0x1018, 3, Tracked::Param(1))), agree);
        }
    }

    /// A later iteration can invalidate a receiver at an earlier address.
    ///
    /// # Panics
    ///
    /// If the exit call's receiver ignores the loop's effect.
    #[test]
    fn a_loop_must_preserve_the_receiver_to_pass_it_on_exit() {
        for (src, kept) in [(0xc1, false), (0xc9, true)] {
            let s = scan(&[
                0xff, 0xca, // ASM: dec edx
                0x75, 0x06, // ASM: jne 0x100a
                0xe8, 6, 0, 0, 0,    // ASM: call 0x100f
                0xc3, // ASM: ret
                0x48, 0x89, src, // ASM: mov rcx, rax or rcx
                0xeb, 0xf1, // ASM: jmp 0x1000
                0xc3, // ASM: ret
            ]);
            assert_eq!(s.this_calls.contains(&(0x100f, 0)), kept);
            assert_eq!(s.first_this_call, kept.then_some(0x100f));
        }
    }

    /// Scans a small x64 image with a read-only table section at `0x2000`.
    ///
    /// # Arguments
    ///
    /// * `bytes` - Up to 32 bytes of code at `0x1000`.
    ///
    /// # Panics
    ///
    /// If analysis misses the entry function.
    fn scan_with_data(mut bytes: Vec<u8>) -> Scan {
        bytes.resize(64, 0xcc);
        let text = Section::mapped(".text", 0x1000, 0, 32, false, true);
        let data = Section::mapped(".rdata", 0x2000, 32, 32, false, false);
        let p = Program::raw(bytes, Arch::X86_64, 0, Some(0x1000), vec![text, data]);
        let a = Analysis::compute(&p);
        let f = a.function(0x1000).expect("entry");
        scan_function(&p, f, 64, &conv_of(&p, 64))
    }

    /// Two data arguments loaded in order survive the same call.
    ///
    /// # Panics
    ///
    /// If either argument is lost or appears in the wrong position.
    #[test]
    fn data_arguments_stay_in_call_order() {
        let scan = scan_with_data(vec![
            0x48, 0x8d, 0x0d, 0xf9, 0x0f, 0, 0, // ASM: lea rcx,[rip+0xff9]
            0x48, 0x8d, 0x15, 0xfa, 0x0f, 0, 0, // ASM: lea rdx,[rip+0xffa]
            0xe8, 1, 0, 0, 0, // ASM: call 0x1014
            0xc3, 0xc3, // ASM: ret; ret
        ]);
        assert_eq!(scan.data_args, [(0x1014, 0, 0x2000), (0x1014, 1, 0x2008)]);
    }

    /// Only a call that dominates the receiver store names a base constructor.
    ///
    /// # Panics
    ///
    /// If the call or store disappears, or a bypassed call names a base.
    #[test]
    fn a_base_call_must_dominate_the_table_store() {
        for (skip, after, dst, base) in [
            (7, [0xc3, 0x90], 1, None),
            (7, [0x74, 10], 3, None),
            (17, [0x74, 10], 3, Some(0x1019)),
        ] {
            let s = scan_with_data(vec![
                0x48, 0x89, 0xcb, // ASM: mov rbx, rcx
                0x85, 0xc0, // ASM: test eax, eax
                0x74, skip, // ASM: je 0x100e or 0x1018
                0xe8, 13, 0, 0, 0, // ASM: call 0x1019
                after[0], after[1], // ASM: ret, nop or je 0x1018
                0x48, 0x8d, 0x05, 0xeb, 0x0f, 0, 0, // ASM: lea rax, [rip + 0xfeb]
                0x48, 0x89, dst,  // ASM: mov [rcx] or [rbx], rax
                0xc3, // ASM: ret
                0xc3, // ASM: ret
            ]);
            assert_eq!(s.this_calls, [(0x1019, 0)]);
            assert_eq!(s.stores, [0x2000]);
            assert_eq!(s.first_this_call, base);
        }
    }

    /// Only ordered writes establish an inlined base constructor.
    ///
    /// # Panics
    ///
    /// If unrelated stores imply inheritance or a valid sequence is lost.
    #[test]
    fn a_base_store_must_dominate_the_derived_store() {
        let tables = [(0x2000, vec![1]), (0x2008, vec![1, 2])].into();
        for (skip, after, ordered) in [(12, [0xc3, 0x90], false), (22, [0x74, 10], true)] {
            let s = scan_with_data(vec![
                0x85, 0xc0, // ASM: test eax, eax
                0x74, skip, // ASM: je 0x1010 or 0x101a
                0x48, 0x8d, 0x05, 0xf5, 0x0f, 0, 0, // ASM: lea rax, [rip + 0xff5]
                0x48, 0x89, 0x01, // ASM: mov [rcx], rax
                after[0], after[1], // ASM: ret, nop or je 0x101a
                0x48, 0x8d, 0x05, 0xf1, 0x0f, 0, 0, // ASM: lea rax, [rip + 0xff1]
                0x48, 0x89, 0x01, // ASM: mov [rcx], rax
                0xc3, // ASM: ret
            ]);
            assert_eq!(s.stores, [0x2000, 0x2008]);
            assert_eq!(s.table_vote(false), ordered.then_some(0x2008));
            assert_eq!(s.table_vote(true), ordered.then_some(0x2000));
            assert_eq!(
                s.own_and_base(&tables),
                ordered.then_some((0x2008, Some(0x2000)))
            );
        }
    }
}
