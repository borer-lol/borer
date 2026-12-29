//! The reads a function's facts point at next: at most [`NEXT_MAX`]
//! `borer://` resources with the function's address filled in, which the
//! summary and the decompile header end with.
//!
//! An agent follows a breadcrumb at the moment it is useful far more
//! reliably than it reads a catalogue: an agent rebuilt an emulator by hand
//! while `borer://emulate` was there to be read. Each rule fires on a fact
//! the analysis already has (a dispatch loop, a flattened switch, a switch
//! on an argument, a counted loop comparing a few bits of a product, a
//! compare against a telling constant, a loop that mixes and stores bytes,
//! fields read through an argument, an assert), the rules are tried
//! in a fixed order, and the first [`NEXT_MAX`] that fire are kept.

use super::*;
use crate::analysis::decompile::{EXPLODE_MAX, abi, decompile};
use crate::analysis::schema::{signature_line, signature_params};

/// Most next steps one function is given.
pub const NEXT_MAX: usize = 2;

/// The resources a next step can name, in the order the rules are tried.
pub const NEXT_RESOURCES: [&str; 9] = [
    "vm",
    "flat",
    "scenarios",
    "partial",
    "solve",
    "emulate",
    "layout",
    "asserts",
    "sources",
];

/// Fewest distinct offsets a function dereferences through one argument
/// before the argument reads as a pointer to a structure.
const LAYOUT_FIELDS_MIN: usize = 3;

/// Returns the next steps a function's facts point at, each a resource URI
/// with the function's address filled in and a few words on why.
///
/// Built once per function and overlay through [`Analysis::derived`]; the
/// decompilation the rules read is the memoized one.
///
/// # Arguments
///
/// * `p` - The loaded image.
/// * `a` - The analysis.
/// * `o` - Names in force, which the decompilation reads.
/// * `entry` - The function's entry.
///
/// # Returns
///
/// At most [`NEXT_MAX`] steps, in rule order; none for an address that is
/// no function's entry. Code that is not x86 gets the assert step alone,
/// since the other rules read x86 facts.
pub fn next_steps(p: &Program, a: &Analysis, o: &Overlay, entry: u64) -> Arc<Vec<String>> {
    a.derived.get_or_build_item(
        "next_steps",
        o.fingerprint(),
        entry,
        || {
            let text = decompile(p, a, o, entry).unwrap_or_default();
            next_steps_for(p, a, o, entry, &text)
        },
        |steps| steps.iter().map(String::capacity).sum(),
    )
}

/// Returns the next steps the rules give over a text the caller already
/// decompiled, built afresh.
///
/// [`next_steps`] memoizes the steps over the laid-out text with its fields
/// unnamed ([`decompile`]); the index reads them over the text with its
/// fields named, and the rules that read the text can then differ
/// ([`decompile_shown_all`](crate::analysis::decompile::decompile_shown_all)
/// lists how). The index renders each function once and never asks again,
/// so they are not memoized: a cell keyed by the whole text would hold
/// every text the sweep made.
///
/// # Arguments
///
/// * `p` - The loaded image.
/// * `a` - The analysis.
/// * `o` - Names in force.
/// * `entry` - The function's entry.
/// * `text` - The decompilation the rules read.
///
/// # Returns
///
/// As [`next_steps`].
pub fn next_steps_for(
    p: &Program,
    a: &Analysis,
    o: &Overlay,
    entry: u64,
    text: &str,
) -> Vec<String> {
    let Some(f) = a.function(entry) else {
        return Vec::new();
    };
    let mut steps = Vec::new();
    if let Some(bits) = p.arch.bitness() {
        let params = parameters(text);
        let rules: [&dyn Fn() -> Option<String>; 7] = [
            &|| vm_step(p, a, f),
            &|| flat_step(a, f),
            &|| switch_step(a, f, text),
            &|| partial_step(p, a, o, f),
            &|| check_step(p, a, f, bits, text, params),
            &|| loop_step(p, f, bits),
            &|| layout_step(p, f, bits, text, params),
        ];
        steps.extend(rules.iter().filter_map(|rule| rule()).take(NEXT_MAX));
    }
    if steps.len() < NEXT_MAX {
        steps.extend(assert_step(p, a, o, f, text));
    }
    steps
}

/// Points a function holding an interpreter's dispatch loop at its
/// handlers ([`vm_dispatch_tsv`]).
///
/// # Arguments
///
/// * `p` - The loaded image.
/// * `a` - The analysis.
/// * `f` - The function.
///
/// # Returns
///
/// The step, or `None` when the function holds no dispatch loop.
fn vm_step(p: &Program, a: &Analysis, f: &Function) -> Option<String> {
    let handlers = dispatch_loops_in(p, a, f)
        .iter()
        .map(|d| d.handlers.len())
        .max()?;
    Some(format!(
        "borer://vm/{:#x} (a dispatch loop of {handlers} handlers: what each does)",
        f.entry
    ))
}

/// Points a flattened function at its cases ([`flattening_tsv`]).
///
/// # Arguments
///
/// * `a` - The analysis.
/// * `f` - The function.
///
/// # Returns
///
/// The step, or `None` when no switch of the function is a flattening
/// dispatcher.
fn flat_step(a: &Analysis, f: &Function) -> Option<String> {
    let d = f
        .blocks
        .iter()
        .flat_map(|b| a.jump_tables.range(b.start..b.end))
        .find_map(|(site, cases)| flattened(a, *site, cases))?;
    Some(format!(
        "borer://flat/{:#x} (flattened: {} cases around one dispatch)",
        f.entry, d.cases
    ))
}

/// Points a function that switches on an argument at one scenario per
/// value, the default included.
///
/// # Arguments
///
/// * `a` - The analysis.
/// * `f` - The function.
/// * `text` - Its decompiled text.
///
/// # Returns
///
/// The step, or `None` when the function has no jump table or its text
/// switches on no argument.
fn switch_step(a: &Analysis, f: &Function, text: &str) -> Option<String> {
    let cases = f
        .blocks
        .iter()
        .flat_map(|b| a.jump_tables.range(b.start..b.end))
        .map(|(_, targets)| targets.len())
        .max()?;
    let slot = text.lines().find_map(|l| switched_argument(l.trim()))?;
    let to = cases.saturating_add(1).min(EXPLODE_MAX);
    Some(format!(
        "borer://scenarios/{:#x}/a{slot}=0..{to} (a switch on a{slot}: what each value runs)",
        f.entry
    ))
}

/// The argument a `switch (aN) {` line switches on.
///
/// # Arguments
///
/// * `line` - One line of pseudo-C, trimmed.
///
/// # Returns
///
/// `N`, or `None` when the line switches on anything else.
fn switched_argument(line: &str) -> Option<u32> {
    let rest = line.strip_prefix("switch (a")?;
    let digits = rest.find(|c: char| !c.is_ascii_digit())?;
    let (n, tail) = rest.split_at(digits);
    if !tail.starts_with(')') {
        return None;
    }
    n.parse().ok().filter(|n| *n > 0)
}

/// Points a counted loop that leaks a few bits of a product at the
/// hidden-number report ([`partial_tsv`]), ahead of sampling it.
///
/// # Arguments
///
/// * `p` - The loaded image.
/// * `a` - The analysis.
/// * `o` - User names.
/// * `f` - The function.
///
/// # Returns
///
/// The step, or `None` when the function has no such loop, or the
/// multiplicand was not shown to be loop-invariant.
fn partial_step(p: &Program, a: &Analysis, o: &Overlay, f: &Function) -> Option<String> {
    partial::partial_hint(p, a, o, f.entry)
}

/// Points a function that takes arguments and compares against a telling
/// constant at [`solve_tsv`].
///
/// The step names `aN` only when the compared register still holds that
/// argument of the function's convention. A value copied out of a call's
/// return register is named as a call result. Anything the scan cannot
/// place is named as not shown to be `a1`, which is not a claim that no
/// argument decides it. A `sub`, `xor` or `and` whose flags a call kills
/// is not that compare, even when the text still prints it as `==`.
///
/// # Arguments
///
/// * `p` - The loaded image.
/// * `a` - The analysis.
/// * `f` - The function.
/// * `bits` - The decoder bitness.
/// * `text` - Its decompiled text.
/// * `params` - How many parameters its signature lists.
///
/// # Returns
///
/// The step, or `None` when it takes no argument or compares against no
/// telling constant.
fn check_step(
    p: &Program,
    a: &Analysis,
    f: &Function,
    bits: u32,
    text: &str,
    params: usize,
) -> Option<String> {
    if params == 0 || f.blocks.len() > 2 * crate::analysis::decompile::replay::ANSWER_BLOCKS {
        return None;
    }
    let instrs = function_instructions(p, a, f.entry);
    let found = instrs.iter().enumerate().find_map(|(at, _)| {
        let value = compares::compare_immediate(&instrs, at)?;
        telling_constant(value).then_some((at, value))
    });
    let conv = abi::conv_at(p, f.entry, bits);
    let (value, source) = match found {
        Some((at, value)) => (value, compares::compared_source(&instrs, at, conv)),
        None => (
            compared_constant(text, &compares::undecided_immediates(&instrs))?,
            compares::Compared::Other,
        ),
    };
    let (uri, note) = match source {
        compares::Compared::Argument(n) => (
            format!("borer://solve/{:#x},a{n}", f.entry),
            format!("solve tries it as a{n}"),
        ),
        compares::Compared::CallResult => (
            format!("borer://solve/{:#x}", f.entry),
            "a call result, not an argument".to_owned(),
        ),
        compares::Compared::Other => (
            format!("borer://solve/{:#x}", f.entry),
            "not shown to be a1".to_owned(),
        ),
    };
    Some(format!("{uri} (compares against {value:#x}: {note})"))
}

/// The first telling constant a decompiled text compares with `==` or
/// `!=`.
///
/// A constant in `skip` is one the instruction scan already refused, so
/// the text printing it as `==` is not a second copy of the check.
///
/// # Arguments
///
/// * `text` - The decompiled text.
/// * `skip` - Immediates the instruction scan refused.
///
/// # Returns
///
/// The constant ([`telling_constant`]), or `None` when no compare has one.
fn compared_constant(text: &str, skip: &BTreeSet<u64>) -> Option<u64> {
    text.lines()
        .filter(|l| !l.trim_start().starts_with("//"))
        .filter(|l| l.contains(" == ") || l.contains(" != "))
        .flat_map(|l| l.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_')))
        .filter_map(|t| match t.strip_prefix("0x") {
            Some(hex) => u64::from_str_radix(hex, 16).ok(),
            None => t
                .starts_with(|c: char| c.is_ascii_digit())
                .then(|| t.parse::<u64>().ok())
                .flatten(),
        })
        .find(|v| telling_constant(*v) && !skip.contains(v))
}

/// Points a function with a loop that mixes bytes (xor, rotate) and
/// stores them at a run of it ([`emulate_tsv`]): a decoder or a checksum
/// reads plainer run than read.
///
/// Each block is decoded once ([`mixing_loop`]), and none when no block
/// goes on at or below its own start ([`Function::turns_back`]): every
/// back edge [`mixing_loop`] follows is such an edge, so it finds no loop.
///
/// # Arguments
///
/// * `p` - The loaded image.
/// * `f` - The function.
/// * `bits` - The decoder bitness.
///
/// # Returns
///
/// The step, or `None` when no loop of the function both mixes and
/// stores, or the architecture is not emulated.
fn loop_step(p: &Program, f: &Function, bits: u32) -> Option<String> {
    if p.refuses(Feature::Emulate).is_some() || !f.turns_back() {
        return None;
    }
    let mut factory = InstructionInfoFactory::new();
    let kinds: Vec<(bool, bool)> = f
        .blocks
        .iter()
        .map(|b| {
            let instrs = crate::analysis::functions::decode_block(p, bits, b);
            let stored = instrs.iter().any(|i| stores(i, &mut factory));
            (instrs.iter().any(mixes), stored)
        })
        .collect();
    mixing_loop(f.start, &f.blocks, &kinds).then(|| {
        format!(
            "borer://emulate/{:#x} (a loop that mixes bytes by xor or rotate and stores them: run it)",
            f.entry
        )
    })
}

/// Tells whether a loop holds both a block that mixes and one that stores.
///
/// A loop is the blocks from a back edge's target up to the end of the
/// block that takes it. The blocks are in address order, so each loop is a
/// run of them found by two binary searches, and the first mixing and the
/// first storing block at or after each block, found once from the end,
/// say whether the run holds one.
///
/// # Arguments
///
/// * `start` - The function's lowest address: no back edge goes below it.
/// * `blocks` - The function's blocks, sorted by start address.
/// * `kinds` - Per block, in the blocks' order, whether it mixes and
///   whether it stores; a block past its end does neither.
fn mixing_loop(start: u64, blocks: &[BasicBlock], kinds: &[(bool, bool)]) -> bool {
    let mut after: (Option<usize>, Option<usize>) = (None, None);
    let mut firsts: Vec<(Option<usize>, Option<usize>)> = blocks
        .iter()
        .zip(kinds)
        .enumerate()
        .rev()
        .map(|(i, (_, &(mix, store)))| {
            if mix {
                after.0 = Some(i);
            }
            if store {
                after.1 = Some(i);
            }
            after
        })
        .collect();
    firsts.reverse();
    blocks.iter().any(|latch| {
        let end = blocks.partition_point(|b| b.start < latch.end);
        latch
            .successors
            .iter()
            .filter(|&&head| head >= start && head <= latch.start)
            .any(|&head| {
                let from = blocks.partition_point(|b| b.start < head);
                firsts.get(from).is_some_and(|&(mixer, storer)| {
                    mixer.is_some_and(|m| m < end) && storer.is_some_and(|s| s < end)
                })
            })
    })
}

/// Whether an instruction mixes bits the way a decoder or a hash does: a
/// rotate, or an xor that is not the zeroing idiom.
///
/// # Arguments
///
/// * `i` - The instruction.
fn mixes(i: &Instruction) -> bool {
    let zeroing = i.op_count() == 2
        && i.op0_kind() == OpKind::Register
        && i.op1_kind() == OpKind::Register
        && i.op0_register() == i.op1_register();
    matches!(
        i.mnemonic(),
        Mnemonic::Rol | Mnemonic::Ror | Mnemonic::Rcl | Mnemonic::Rcr
    ) || (i.mnemonic() == Mnemonic::Xor && !zeroing)
}

/// Whether an instruction writes memory as data: a call's return address
/// and a push's slot are the stack's own traffic, not a stored result.
///
/// # Arguments
///
/// * `i` - The instruction.
/// * `factory` - The decoder's access tables, reused across calls.
fn stores(i: &Instruction, factory: &mut InstructionInfoFactory) -> bool {
    i.flow_control() == FlowControl::Next
        && i.mnemonic() != Mnemonic::Push
        && factory.info(i).used_memory().iter().any(|m| {
            matches!(
                m.access(),
                OpAccess::Write
                    | OpAccess::ReadWrite
                    | OpAccess::CondWrite
                    | OpAccess::ReadCondWrite
            )
        })
}

/// Points a function that dereferences several offsets of one argument at
/// the structure those reads propose ([`layout_tsv`]).
///
/// # Arguments
///
/// * `p` - The loaded image, for its calling convention.
/// * `f` - The function.
/// * `bits` - The decoder bitness.
/// * `text` - Its decompiled text.
/// * `params` - How many parameters its signature lists.
///
/// # Returns
///
/// The step, naming the register the argument arrives in, or `None` when
/// no register argument is dereferenced at [`LAYOUT_FIELDS_MIN`] offsets.
fn layout_step(p: &Program, f: &Function, bits: u32, text: &str, params: usize) -> Option<String> {
    let registers = abi::conv_at(p, f.entry, bits).args;
    registers
        .iter()
        .take(params)
        .enumerate()
        .find_map(|(slot, register)| {
            let n = slot + 1;
            let fields = fields_through(text, n);
            (fields >= LAYOUT_FIELDS_MIN).then(|| {
                format!(
                    "borer://layout/{:#x},{} (reads {fields} fields through a{n}: its structure)",
                    f.entry,
                    format!("{register:?}").to_lowercase()
                )
            })
        })
}

/// Points a function whose text asserts at what the binary's assertions
/// say past it: the members its class's asserts name
/// ([`asserted_fields_tsv`]) and the source file they cite
/// ([`source_tree_tsv`]).
///
/// The rule is tried last, so a function another rule already points
/// somewhere keeps those steps. The class is offered only when the
/// function's asserts spell a member of `this`, or spell one bare in a
/// function the text gives a `this` (`Registry *this`), which a local or a
/// parameter spells the same way and the step says so; a free function's
/// namespace never reads as a class. A bare one is offered only where
/// `borer://asserts` lists a bare row for it: the function's own guarded
/// assert pairs a name with a field
/// ([`crate::analysis::classes::assert_votes`]), and no assert of its
/// class spells `this->` ([`this_classes`]). It filters by its last component,
/// which is a substring of the qualified name, and a template's is left
/// out, since its brackets are no filter. The file is offered only when
/// the asserts cited it: a `// source:` line from debug information
/// carries its line (`file.cc:12`) and is not one.
///
/// # Arguments
///
/// * `p` - The loaded image, for the strings the function references.
/// * `a` - The analysis.
/// * `o` - Names in force, for the function's class.
/// * `f` - The function.
/// * `text` - Its decompiled text.
///
/// # Returns
///
/// The step, or `None` when the text asserts nothing, or names neither a
/// class nor a source file.
fn assert_step(p: &Program, a: &Analysis, o: &Overlay, f: &Function, text: &str) -> Option<String> {
    text.lines().find(|l| l.starts_with("// asserts: "))?;
    let file = text
        .lines()
        .find_map(|l| l.strip_prefix("// source: "))
        .and_then(|path| path.rsplit(['/', '\\']).next())
        .filter(|file| !file.is_empty() && !file.contains(':'))
        .map(|file| format!("borer://sources/{file} (the source file they cite)"));
    let name = name_of(a, o, f.entry);
    use crate::analysis::members::Receiver;
    let method = text.contains(" *this)") || text.contains(" *this,");
    let asserts = |r| crate::analysis::members::asserts_a_member(p, a, f.entry, r);
    let own = crate::analysis::classes::class_of(&name);
    let paired = || {
        own.is_some_and(|c| !this_classes(p, a, o).contains(c))
            && !crate::analysis::classes::assert_votes(p, a, o, f.entry, Receiver::Bare).is_empty()
    };
    let what = if asserts(Receiver::This) {
        Some("the members its class's asserts name")
    } else {
        (method && asserts(Receiver::Bare) && paired())
            .then_some("the names its class's asserts spell bare: members, locals or parameters")
    };
    let class = what
        .and(own)
        .and_then(|c| c.rsplit("::").next())
        .filter(|c| !c.is_empty() && c.chars().all(|ch| ch.is_ascii_alphanumeric() || ch == '_'))
        .zip(what)
        .map(|(c, what)| format!("borer://asserts/{c} ({what})"));
    match (class, file) {
        (Some(class), Some(file)) => Some(format!("{class}, {file}")),
        (class, file) => class.or(file),
    }
}

/// How many fields the decompiler laid out behind one argument: the
/// offsets its `// layout aN: 0x8 u32, 0x10 u64` header lists, wrapped
/// lines included.
///
/// # Arguments
///
/// * `text` - The decompiled text.
/// * `n` - The argument, counting from one.
///
/// # Returns
///
/// The count; zero when the text lays out no structure behind it.
fn fields_through(text: &str, n: usize) -> usize {
    let head = format!("// layout a{n}:");
    let mut lines = text.lines().skip_while(|l| !l.starts_with(&head));
    let Some(first) = lines.next() else {
        return 0;
    };
    std::iter::once(first)
        .chain(lines.take_while(|l| l.starts_with("//  ")))
        .map(|l| l.matches("0x").count())
        .sum()
}

/// How many parameters a decompiled text's `// signature:` line lists.
///
/// # Arguments
///
/// * `text` - The decompiled text.
///
/// # Returns
///
/// The count; zero for `(void)`, `()` or a text with no signature line.
fn parameters(text: &str) -> usize {
    signature_line(text)
        .and_then(signature_params)
        .unwrap_or_default()
        .iter()
        .filter(|p| *p != "void")
        .count()
}

#[cfg(test)]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
mod tests {
    use super::{mixing_loop, parameters};
    use crate::analysis::decompile::verify::Rng;
    use crate::analysis::{BasicBlock, BlockTerm};

    /// The parameters are counted past the parentheses of the function's
    /// name, a function pointer as one and `(void)` as none.
    #[test]
    fn a_signature_line_counts_its_parameters() {
        for (sig, count) in [
            ("void f(void)", 0),
            ("void (anonymous namespace)::f(void)", 0),
            ("void (anonymous namespace)::f(int a1, int a2)", 2),
            ("void f(uint64_t (*a1)(int, int), int a2)", 2),
        ] {
            assert_eq!(
                parameters(&format!("// signature: {sig}\n")),
                count,
                "{sig}"
            );
        }
    }

    /// Tells whether a loop mixes and stores the way [`mixing_loop`] did
    /// before it indexed the blocks: each back edge against every block.
    ///
    /// # Arguments
    ///
    /// * `start` - The function's lowest address.
    /// * `blocks` - The function's blocks.
    /// * `kinds` - Per block, whether it mixes and whether it stores.
    fn mixing_loop_by_scan(start: u64, blocks: &[BasicBlock], kinds: &[(bool, bool)]) -> bool {
        blocks.iter().any(|latch| {
            latch
                .successors
                .iter()
                .filter(|&&head| head >= start && head <= latch.start)
                .any(|&head| {
                    let body = || {
                        blocks
                            .iter()
                            .zip(kinds)
                            .filter(move |(b, _)| b.start >= head && b.start < latch.end)
                    };
                    body().any(|(_, k)| k.0) && body().any(|(_, k)| k.1)
                })
        })
    }

    /// Indexing the blocks finds the mixing loops the scan over every block
    /// found, on seeded functions with edges back, forward, below the start
    /// and into the middle of a block.
    #[test]
    fn indexed_loops_mix_where_the_scan_found_them() {
        let mut draw = Rng(0x6c6f_6f70);
        let mut pick = |n: u64| {
            let below = draw.below(usize::try_from(n).unwrap());
            u64::try_from(below).unwrap()
        };
        let mut found = 0;
        for _ in 0..20_000 {
            let n = 1 + pick(6);
            let blocks: Vec<BasicBlock> = (0..n)
                .map(|i| BasicBlock {
                    start: 0x10 * i,
                    end: 0x10 * i + 4 + 8 * pick(2),
                    term: BlockTerm::Cond,
                    successors: (0..pick(3)).map(|_| 8 * pick(2 * n + 1)).collect(),
                })
                .collect();
            let kinds: Vec<(bool, bool)> = blocks
                .iter()
                .map(|_| (pick(3) == 0, pick(3) == 0))
                .collect();
            let start = 0x10 * pick(2);
            let shaped = mixing_loop(start, &blocks, &kinds);
            assert_eq!(
                shaped,
                mixing_loop_by_scan(start, &blocks, &kinds),
                "{start:#x} {blocks:?} {kinds:?}"
            );
            found += usize::from(shaped);
        }
        assert!(
            found > 1000,
            "{found} mixing loops: the inputs test too little"
        );
    }
}
