//! The instruction sets the decompiler lifts, behind the one trait its
//! pipeline is written against.
//!
//! [`decompile_with`] runs the same pipeline for every
//! instruction set: decode the blocks, read the parameters, compute register
//! liveness, run the dataflow, structure and emit. What differs is how a
//! block's instructions are decoded and executed, which registers an
//! instruction reads and writes, how flags cross blocks and which reads are
//! parameters, and that is what [`Lifter`] names. [`X86`] hands every
//! question to the x86 functions the pipeline called before it was generic,
//! so the compiled x86 path is the same code; [`A64`] hands it to the arm64
//! lifter ([`lift_a64`]) and the arm64 procedure call standard; [`A32`]
//! and [`Rv`] to the ARM32 and RISC-V lifters likewise.

use super::*;
use crate::isa::{a32, a64, rv};

/// What the decompiler's pipeline asks of an instruction set.
///
/// The pipeline holds a function's blocks as `Vec<Vec<Self::Insn>>`, one
/// vector per block in block order, and reads them only through these
/// functions; the state between them ([`Ctx`], [`Env`], [`Live`]) is the
/// instruction set's own business only where a method says so.
pub(super) trait Lifter {
    /// One decoded instruction.
    type Insn: Copy;

    /// Decodes every block of a function, in block order.
    ///
    /// # Arguments
    ///
    /// * `ctx` - The function's context, for the image.
    /// * `f` - The function.
    ///
    /// # Returns
    ///
    /// Each block's instructions; a block stops at the first address that
    /// does not decode.
    fn decode_blocks(ctx: &Ctx<'_>, f: &Function) -> Vec<Vec<Self::Insn>>;

    /// Returns an instruction's address.
    ///
    /// # Arguments
    ///
    /// * `i` - The instruction.
    fn start(i: &Self::Insn) -> u64;

    /// Executes one block from `env` over the symbolic environment.
    ///
    /// # Arguments
    ///
    /// * `ctx` - Per-function state.
    /// * `instrs` - The block's instructions.
    /// * `prev` - The block before it in address order, where a jump
    ///   table's index may be computed.
    /// * `env` - State at the block's entry; updated to the state at its
    ///   exit.
    /// * `pass` - Record text or only compute state.
    /// * `phi` - Values the block writes out at its end, and the liveness
    ///   oracle used while doing so.
    /// * `facts` - What the block's neighbours and the function say about
    ///   it.
    ///
    /// # Returns
    ///
    /// The lines and the block's branch, jump, switch and slot facts.
    fn exec_block(
        ctx: &mut Ctx<'_>,
        instrs: &[Self::Insn],
        prev: Option<&[Self::Insn]>,
        env: &mut Env,
        pass: lift::Pass,
        phi: Option<(&lift::PhiFn<'_>, &lift::LiveFn<'_>)>,
        facts: BlockFacts<'_>,
    ) -> BlockOut;

    /// Tells whether a block reads flags before it sets any, so depends on
    /// flags a predecessor left.
    ///
    /// # Arguments
    ///
    /// * `instrs` - The block's instructions.
    fn reads_inherited_flags(instrs: &[Self::Insn]) -> bool;

    /// Returns the condition the first reader of a block's inherited flags
    /// tests.
    ///
    /// # Arguments
    ///
    /// * `instrs` - The block's instructions.
    ///
    /// # Returns
    ///
    /// The condition, or `None` when the block reads no inherited flags or
    /// reads them some other way.
    fn join_reader_cc(instrs: &[Self::Insn]) -> Option<Cc>;

    /// Returns the registers each instruction of a block reads and writes,
    /// with the lane width of each.
    ///
    /// # Arguments
    ///
    /// * `ctx` - The convention and the function's state.
    /// * `instrs` - The block's instructions.
    fn effects(ctx: &Ctx<'_>, instrs: &[Self::Insn]) -> Vec<lift::Effects>;

    /// Computes, for every instruction of a block, the registers needed
    /// while it is lifted, each at the widest lane read.
    ///
    /// Those are the registers a later instruction reads. The arm and RISC-V
    /// lifters add those the instruction reads itself, since they may write
    /// values out before they read its operands. The x86 lifter adds a call's
    /// itself, while the call writes values out.
    ///
    /// # Arguments
    ///
    /// * `effects` - What each of the block's instructions reads and writes.
    /// * `out` - Registers live at the block's exit.
    ///
    /// # Returns
    ///
    /// The needs of each instruction, indexed like `effects`.
    fn need_after(effects: &[lift::Effects], out: FxHashMap<Key, u8>) -> lift::Needs {
        lift::Needs::with_reads(effects, out)
    }

    /// Returns the first instruction of a block a call ending its
    /// predecessor returns into, for the call to see what reads its result.
    ///
    /// # Arguments
    ///
    /// * `code` - Each block's instructions.
    /// * `s` - The successor block.
    ///
    /// # Returns
    ///
    /// The x86 instruction ([`BlockFacts::after`]), `None` when the block is
    /// empty or the instruction set reads results some other way.
    fn after(code: &[Vec<Self::Insn>], s: usize) -> Option<Instruction>;

    /// Tells whether block `b` is where the prologue saves registers.
    ///
    /// # Arguments
    ///
    /// * `ctx` - The function's state, for its entry block.
    /// * `code` - Each block's instructions.
    /// * `b` - The block.
    fn prologue_block(ctx: &Ctx<'_>, code: &[Vec<Self::Insn>], b: usize) -> bool;

    /// Counts the instructions of a block that render as statements, which
    /// the structurer weighs copying a block by.
    ///
    /// # Arguments
    ///
    /// * `instrs` - The block's instructions.
    fn body_len(instrs: &[Self::Insn]) -> usize;

    /// Counts the statements a block ending in a return renders, its
    /// self-zeroing of registers that carry no result counted out, so a
    /// `-fzero-call-used-regs` epilogue is as small as its `return`.
    ///
    /// The default is [`Lifter::body_len`], for an instruction set with no
    /// such zeroing.
    ///
    /// # Arguments
    ///
    /// * `instrs` - The block's instructions.
    fn return_len(instrs: &[Self::Insn]) -> usize {
        Self::body_len(instrs)
    }

    /// Tells whether two blocks make the same test: the same instructions,
    /// ending in branches that send each outcome to the same block.
    ///
    /// # Arguments
    ///
    /// * `a` - One block's instructions.
    /// * `b` - The other's.
    fn same_test(a: &[Self::Insn], b: &[Self::Insn]) -> bool;

    /// Returns where the conditional branch closing a block goes when taken
    /// and when not.
    ///
    /// Two blocks [`Lifter::same_test`] pairs give the same two addresses,
    /// in either order, so [`twin_tests`] looks for a block's twin only
    /// among the blocks with its two.
    ///
    /// # Arguments
    ///
    /// * `instrs` - The block's instructions.
    ///
    /// # Returns
    ///
    /// The target and the fall-through, or `None` when the block ends in no
    /// branch [`Lifter::same_test`] pairs.
    fn cond_exits(instrs: &[Self::Insn]) -> Option<(u64, u64)>;

    /// Tells whether the function runs under a structured exception handler
    /// whose bookkeeping renders as nothing.
    ///
    /// # Arguments
    ///
    /// * `ctx` - Names, for a frame helper.
    /// * `code` - Each block's instructions.
    fn seh_frame(ctx: &Ctx<'_>, code: &[Vec<Self::Insn>]) -> bool;

    /// Finds a variadic prologue's guarded saves of the vector argument
    /// registers, which the text leaves out ([`lift::vector_saves`]).
    ///
    /// The default finds none, for an instruction set with no such guard.
    ///
    /// # Arguments
    ///
    /// * `ctx` - The function's convention.
    /// * `code` - Each block's instructions.
    /// * `succs` - Each block's successors.
    /// * `preds` - Each block's predecessors.
    /// * `entry` - The entry block.
    ///
    /// # Returns
    ///
    /// The guard's block and the saving block.
    fn vector_saves(
        _ctx: &Ctx<'_>,
        _code: &[Vec<Self::Insn>],
        _succs: &[Vec<usize>],
        _preds: &[Vec<usize>],
        _entry: usize,
    ) -> Option<(usize, usize)> {
        None
    }

    /// Finds a Go function's stack-growth check, which the lifter folds.
    ///
    /// # Arguments
    ///
    /// * `ctx` - The function's names.
    /// * `entry` - The function's entry.
    /// * `code` - Each block's instructions.
    /// * `idx` - Block index by start address.
    ///
    /// # Returns
    ///
    /// The check's branch and the header's note of it, or `None`.
    fn go_check(
        ctx: &Ctx<'_>,
        entry: u64,
        code: &[Vec<Self::Insn>],
        idx: &BTreeMap<u64, usize>,
    ) -> Option<(u64, String)>;

    /// Reads what the function takes, once per function and overlay where
    /// the memo has it.
    ///
    /// # Arguments
    ///
    /// * `ctx` - The function's context; its convention is set to the one
    ///   the parameters show.
    /// * `f` - The function.
    /// * `code` - Each block's instructions.
    /// * `succs` - Successor block indices per block.
    /// * `entry` - Index of the entry block.
    ///
    /// # Returns
    ///
    /// The function's parameters ([`Shape`]).
    fn shape(
        ctx: &mut Ctx<'_>,
        f: &Function,
        code: &[Vec<Self::Insn>],
        succs: &[Vec<usize>],
        entry: usize,
    ) -> std::sync::Arc<Shape>;

    /// Returns the state at the function's entry: its parameters in their
    /// registers, and what a scenario fixes.
    ///
    /// # Arguments
    ///
    /// * `ctx` - The convention, the parameters and the scenario.
    fn entry_env(ctx: &Ctx<'_>) -> Env;

    /// Tells whether an instruction other than a call writes the register a
    /// result comes back in.
    ///
    /// # Arguments
    ///
    /// * `ctx` - The function's state.
    /// * `code` - Each block's instructions.
    fn writes_result(ctx: &Ctx<'_>, code: &[Vec<Self::Insn>]) -> bool;

    /// Solves which vector registers nothing reads above a single and which
    /// only ever hold one ([`lanes::solve`]).
    ///
    /// # Arguments
    ///
    /// * `code` - Each block's instructions.
    /// * `ret_float` - The width in bits of the float the function returns,
    ///   or `None` when it returns none.
    /// * `conv` - The calling convention.
    fn lanes(code: &[Vec<Self::Insn>], ret_float: Option<u8>, conv: &Conv) -> lanes::Lanes;

    /// Returns the width in bits of the value a return hands back.
    ///
    /// # Arguments
    ///
    /// * `code` - Each block's instructions.
    /// * `succs` - Successor block indices per block.
    /// * `declared` - The signature's return type when one is known.
    /// * `analysis` - The functions a jump out of the function may enter.
    /// * `bitness` - The register width: 32 or 64.
    fn ret_lane(
        code: &[Vec<Self::Insn>],
        succs: &[Vec<usize>],
        declared: Option<&str>,
        analysis: &Analysis,
        bitness: u32,
    ) -> u8;

    /// Infers the pointer and floating-point parameters from how the body
    /// reads them.
    ///
    /// # Arguments
    ///
    /// * `ctx` - The function's state, its parameters among it.
    /// * `code` - Each block's instructions.
    /// * `succs` - Successor block indices per block.
    /// * `entry` - Index of the entry block.
    ///
    /// # Returns
    ///
    /// The C type per parameter position, for the positions the body shows
    /// a type for.
    fn param_types(
        ctx: &Ctx<'_>,
        code: &[Vec<Self::Insn>],
        succs: &[Vec<usize>],
        entry: usize,
    ) -> BTreeMap<usize, String>;

    /// Wraps a function's blocks for the check of its text ([`replay`]).
    ///
    /// # Arguments
    ///
    /// * `code` - Each block's instructions.
    fn witness(code: Vec<Vec<Self::Insn>>) -> replay::Code;

    /// Returns the registers a result and a second result come back in,
    /// which [`Names::key`] spells as the text does.
    ///
    /// # Arguments
    ///
    /// * `bitness` - The register width: 32 or 64.
    fn result_keys(bitness: u32) -> [Key; 2];
}

/// x86 and x86-64, decoded by iced-x86 and lifted by [`lift`].
pub(super) struct X86;

impl Lifter for X86 {
    type Insn = Instruction;

    fn decode_blocks(ctx: &Ctx<'_>, f: &Function) -> Vec<Vec<Instruction>> {
        decode_blocks(ctx, f)
    }

    fn start(i: &Instruction) -> u64 {
        i.ip()
    }

    fn exec_block(
        ctx: &mut Ctx<'_>,
        instrs: &[Instruction],
        prev: Option<&[Instruction]>,
        env: &mut Env,
        pass: lift::Pass,
        phi: Option<(&lift::PhiFn<'_>, &lift::LiveFn<'_>)>,
        facts: BlockFacts<'_>,
    ) -> BlockOut {
        exec_block(ctx, instrs, prev, env, pass, phi, facts)
    }

    fn reads_inherited_flags(instrs: &[Instruction]) -> bool {
        reads_inherited_flags(instrs)
    }

    fn join_reader_cc(instrs: &[Instruction]) -> Option<Cc> {
        join_reader_cc(instrs)
    }

    fn effects(ctx: &Ctx<'_>, instrs: &[Instruction]) -> Vec<lift::Effects> {
        lift::block_effects(ctx, instrs)
    }

    fn need_after(effects: &[lift::Effects], out: FxHashMap<Key, u8>) -> lift::Needs {
        lift::Needs::after(effects, out)
    }

    fn after(code: &[Vec<Instruction>], s: usize) -> Option<Instruction> {
        code.get(s)?.first().copied()
    }

    fn prologue_block(ctx: &Ctx<'_>, code: &[Vec<Instruction>], b: usize) -> bool {
        prologue_block(ctx, code, b)
    }

    fn body_len(instrs: &[Instruction]) -> usize {
        body_len(instrs)
    }

    fn return_len(instrs: &[Instruction]) -> usize {
        return_len(instrs)
    }

    fn same_test(a: &[Instruction], b: &[Instruction]) -> bool {
        same_test(a, b)
    }

    fn cond_exits(instrs: &[Instruction]) -> Option<(u64, u64)> {
        let j = instrs.last().filter(|j| j.is_jcc_short_or_near())?;
        Some((j.near_branch_target(), j.next_ip()))
    }

    fn seh_frame(ctx: &Ctx<'_>, code: &[Vec<Instruction>]) -> bool {
        seh_frame(ctx, code)
    }

    fn vector_saves(
        ctx: &Ctx<'_>,
        code: &[Vec<Instruction>],
        succs: &[Vec<usize>],
        preds: &[Vec<usize>],
        entry: usize,
    ) -> Option<(usize, usize)> {
        lift::vector_saves(ctx, code, succs, preds, entry)
    }

    fn go_check(
        ctx: &Ctx<'_>,
        entry: u64,
        code: &[Vec<Instruction>],
        idx: &BTreeMap<u64, usize>,
    ) -> Option<(u64, String)> {
        go_stack_check(ctx, entry, code, idx)
    }

    fn shape(
        ctx: &mut Ctx<'_>,
        f: &Function,
        code: &[Vec<Instruction>],
        succs: &[Vec<usize>],
        entry: usize,
    ) -> std::sync::Arc<Shape> {
        let Some(body) = callee_body(ctx, f.entry) else {
            return std::sync::Arc::new(shape_of(ctx, f, code, succs, entry));
        };
        let decoded = std::ptr::eq(body, f).then_some(code);
        abi::function::callee_with(ctx, body, decoded)
    }

    fn entry_env(ctx: &Ctx<'_>) -> Env {
        entry_env(ctx)
    }

    fn writes_result(ctx: &Ctx<'_>, code: &[Vec<Instruction>]) -> bool {
        writes_rax(ctx, code)
    }

    fn lanes(code: &[Vec<Instruction>], ret_float: Option<u8>, conv: &Conv) -> lanes::Lanes {
        lanes::solve(code, ret_float, conv)
    }

    fn ret_lane(
        code: &[Vec<Instruction>],
        succs: &[Vec<usize>],
        declared: Option<&str>,
        analysis: &Analysis,
        _bitness: u32,
    ) -> u8 {
        lift::ret_lane(code, succs, declared, analysis)
    }

    fn param_types(
        ctx: &Ctx<'_>,
        code: &[Vec<Instruction>],
        succs: &[Vec<usize>],
        entry: usize,
    ) -> BTreeMap<usize, String> {
        param_types(ctx, code, succs, entry)
    }

    fn witness(code: Vec<Vec<Instruction>>) -> replay::Code {
        replay::Code::X86(code)
    }

    fn result_keys(bitness: u32) -> [Key; 2] {
        if bitness == 64 {
            [Key::Reg(Register::RAX), Key::Reg(Register::RDX)]
        } else {
            [Key::Reg(Register::EAX), Key::Reg(Register::EDX)]
        }
    }
}

/// AArch64, decoded by [`crate::isa::a64`] and lifted by [`lift_a64`]
/// under the arm64 procedure call standard.
pub(super) struct A64;

impl Lifter for A64 {
    type Insn = a64::Insn;

    fn decode_blocks(ctx: &Ctx<'_>, f: &Function) -> Vec<Vec<a64::Insn>> {
        lift_a64::decode_blocks(ctx.program, f)
    }

    fn start(i: &a64::Insn) -> u64 {
        i.va
    }

    fn exec_block(
        ctx: &mut Ctx<'_>,
        instrs: &[a64::Insn],
        _prev: Option<&[a64::Insn]>,
        env: &mut Env,
        pass: lift::Pass,
        phi: Option<(&lift::PhiFn<'_>, &lift::LiveFn<'_>)>,
        facts: BlockFacts<'_>,
    ) -> BlockOut {
        lift_a64::exec_block_a64(ctx, instrs, env, pass, phi, facts)
    }

    fn reads_inherited_flags(instrs: &[a64::Insn]) -> bool {
        lift_a64::reads_inherited_flags(instrs)
    }

    fn join_reader_cc(_instrs: &[a64::Insn]) -> Option<Cc> {
        None
    }

    fn effects(ctx: &Ctx<'_>, instrs: &[a64::Insn]) -> Vec<lift::Effects> {
        let mut regs = a64::Registers::default();
        instrs
            .iter()
            .map(|i| lift_a64::effects(ctx, i, &mut regs))
            .collect()
    }

    fn after(_code: &[Vec<a64::Insn>], _s: usize) -> Option<Instruction> {
        None
    }

    fn prologue_block(ctx: &Ctx<'_>, _code: &[Vec<a64::Insn>], b: usize) -> bool {
        b == ctx.entry_block
    }

    fn body_len(instrs: &[a64::Insn]) -> usize {
        lift_a64::body_len(instrs)
    }

    fn same_test(_a: &[a64::Insn], _b: &[a64::Insn]) -> bool {
        false
    }

    fn cond_exits(_instrs: &[a64::Insn]) -> Option<(u64, u64)> {
        None
    }

    fn seh_frame(_ctx: &Ctx<'_>, _code: &[Vec<a64::Insn>]) -> bool {
        false
    }

    fn go_check(
        _ctx: &Ctx<'_>,
        _entry: u64,
        _code: &[Vec<a64::Insn>],
        _idx: &BTreeMap<u64, usize>,
    ) -> Option<(u64, String)> {
        None
    }

    fn shape(
        ctx: &mut Ctx<'_>,
        f: &Function,
        code: &[Vec<a64::Insn>],
        succs: &[Vec<usize>],
        entry: usize,
    ) -> std::sync::Arc<Shape> {
        lift_a64::callee_shape(ctx, f.entry)
            .unwrap_or_else(|| std::sync::Arc::new(lift_a64::shape(ctx, f, code, succs, entry)))
    }

    fn entry_env(ctx: &Ctx<'_>) -> Env {
        lift_a64::entry_env(ctx)
    }

    fn writes_result(ctx: &Ctx<'_>, code: &[Vec<a64::Insn>]) -> bool {
        lift_a64::writes_result(ctx, code)
    }

    fn lanes(_code: &[Vec<a64::Insn>], _ret_float: Option<u8>, _conv: &Conv) -> lanes::Lanes {
        lanes::Lanes::default()
    }

    fn ret_lane(
        code: &[Vec<a64::Insn>],
        succs: &[Vec<usize>],
        declared: Option<&str>,
        _analysis: &Analysis,
        _bitness: u32,
    ) -> u8 {
        lift_a64::ret_lane(code, succs, declared)
    }

    fn param_types(
        ctx: &Ctx<'_>,
        code: &[Vec<a64::Insn>],
        _succs: &[Vec<usize>],
        entry: usize,
    ) -> BTreeMap<usize, String> {
        lift_a64::param_types(ctx, code, entry)
    }

    fn witness(code: Vec<Vec<a64::Insn>>) -> replay::Code {
        replay::Code::A64(code)
    }

    fn result_keys(_bitness: u32) -> [Key; 2] {
        [Key::A64(a64::Reg::X(0)), Key::A64(a64::Reg::X(1))]
    }
}

/// ARM32 (A32 and T32), decoded by [`crate::isa::a32`] and lifted by
/// [`lift_a32`] under the ARM32 procedure call standard.
pub(super) struct A32;

impl Lifter for A32 {
    type Insn = a32::Insn;

    fn decode_blocks(ctx: &Ctx<'_>, f: &Function) -> Vec<Vec<a32::Insn>> {
        lift_a32::decode_blocks(ctx.program, f)
    }

    fn start(i: &a32::Insn) -> u64 {
        i.va
    }

    fn exec_block(
        ctx: &mut Ctx<'_>,
        instrs: &[a32::Insn],
        _prev: Option<&[a32::Insn]>,
        env: &mut Env,
        pass: lift::Pass,
        phi: Option<(&lift::PhiFn<'_>, &lift::LiveFn<'_>)>,
        facts: BlockFacts<'_>,
    ) -> BlockOut {
        lift_a32::exec_block_a32(ctx, instrs, env, pass, phi, facts)
    }

    fn reads_inherited_flags(instrs: &[a32::Insn]) -> bool {
        lift_a32::reads_inherited_flags(instrs)
    }

    fn join_reader_cc(_instrs: &[a32::Insn]) -> Option<Cc> {
        None
    }

    fn effects(ctx: &Ctx<'_>, instrs: &[a32::Insn]) -> Vec<lift::Effects> {
        instrs.iter().map(|i| lift_a32::effects(ctx, i)).collect()
    }

    fn after(_code: &[Vec<a32::Insn>], _s: usize) -> Option<Instruction> {
        None
    }

    fn prologue_block(ctx: &Ctx<'_>, _code: &[Vec<a32::Insn>], b: usize) -> bool {
        b == ctx.entry_block
    }

    fn body_len(instrs: &[a32::Insn]) -> usize {
        lift_a32::body_len(instrs)
    }

    fn same_test(a: &[a32::Insn], b: &[a32::Insn]) -> bool {
        lift_a32::same_test(a, b)
    }

    fn cond_exits(instrs: &[a32::Insn]) -> Option<(u64, u64)> {
        let j = instrs
            .last()
            .filter(|j| j.va & a32::SKIP == 0 && j.flow() == a32::Flow::CondJump)?;
        Some((j.target()?, j.next() & !a32::SKIP))
    }

    fn seh_frame(_ctx: &Ctx<'_>, _code: &[Vec<a32::Insn>]) -> bool {
        false
    }

    fn go_check(
        _ctx: &Ctx<'_>,
        _entry: u64,
        _code: &[Vec<a32::Insn>],
        _idx: &BTreeMap<u64, usize>,
    ) -> Option<(u64, String)> {
        None
    }

    fn shape(
        ctx: &mut Ctx<'_>,
        f: &Function,
        code: &[Vec<a32::Insn>],
        succs: &[Vec<usize>],
        entry: usize,
    ) -> std::sync::Arc<Shape> {
        lift_a32::callee_shape(ctx, f.entry)
            .unwrap_or_else(|| std::sync::Arc::new(lift_a32::shape(ctx, f, code, succs, entry)))
    }

    fn entry_env(ctx: &Ctx<'_>) -> Env {
        lift_a32::entry_env(ctx)
    }

    fn writes_result(ctx: &Ctx<'_>, code: &[Vec<a32::Insn>]) -> bool {
        lift_a32::writes_result(ctx, code)
    }

    fn lanes(_code: &[Vec<a32::Insn>], _ret_float: Option<u8>, _conv: &Conv) -> lanes::Lanes {
        lanes::Lanes::default()
    }

    fn ret_lane(
        code: &[Vec<a32::Insn>],
        _succs: &[Vec<usize>],
        declared: Option<&str>,
        _analysis: &Analysis,
        _bitness: u32,
    ) -> u8 {
        lift_a32::ret_lane(code, declared)
    }

    fn param_types(
        ctx: &Ctx<'_>,
        code: &[Vec<a32::Insn>],
        _succs: &[Vec<usize>],
        entry: usize,
    ) -> BTreeMap<usize, String> {
        lift_a32::param_types(ctx, code, entry)
    }

    fn witness(code: Vec<Vec<a32::Insn>>) -> replay::Code {
        replay::Code::A32(code)
    }

    fn result_keys(_bitness: u32) -> [Key; 2] {
        [Key::A32(a32::Reg::R(0)), Key::A32(a32::Reg::R(1))]
    }
}

/// RISC-V (RV32 and RV64), decoded by [`crate::isa::rv`] and lifted by
/// [`lift_rv`] under the RISC-V calling convention.
pub(super) struct Rv;

impl Lifter for Rv {
    type Insn = rv::Insn;

    fn decode_blocks(ctx: &Ctx<'_>, f: &Function) -> Vec<Vec<rv::Insn>> {
        lift_rv::decode_blocks(ctx.program, f)
    }

    fn start(i: &rv::Insn) -> u64 {
        i.va
    }

    fn exec_block(
        ctx: &mut Ctx<'_>,
        instrs: &[rv::Insn],
        _prev: Option<&[rv::Insn]>,
        env: &mut Env,
        pass: lift::Pass,
        phi: Option<(&lift::PhiFn<'_>, &lift::LiveFn<'_>)>,
        facts: BlockFacts<'_>,
    ) -> BlockOut {
        lift_rv::exec_block_rv(ctx, instrs, env, pass, phi, facts)
    }

    fn reads_inherited_flags(_instrs: &[rv::Insn]) -> bool {
        false
    }

    fn join_reader_cc(_instrs: &[rv::Insn]) -> Option<Cc> {
        None
    }

    fn effects(ctx: &Ctx<'_>, instrs: &[rv::Insn]) -> Vec<lift::Effects> {
        instrs.iter().map(|i| lift_rv::effects(ctx, i)).collect()
    }

    fn after(_code: &[Vec<rv::Insn>], _s: usize) -> Option<Instruction> {
        None
    }

    fn prologue_block(ctx: &Ctx<'_>, _code: &[Vec<rv::Insn>], b: usize) -> bool {
        b == ctx.entry_block
    }

    fn body_len(instrs: &[rv::Insn]) -> usize {
        lift_rv::body_len(instrs)
    }

    fn same_test(a: &[rv::Insn], b: &[rv::Insn]) -> bool {
        lift_rv::same_test(a, b)
    }

    fn cond_exits(instrs: &[rv::Insn]) -> Option<(u64, u64)> {
        let j = instrs.last()?;
        let rv::Op::Branch { target, .. } = j.op else {
            return None;
        };
        Some((target, j.next()))
    }

    fn seh_frame(_ctx: &Ctx<'_>, _code: &[Vec<rv::Insn>]) -> bool {
        false
    }

    fn go_check(
        _ctx: &Ctx<'_>,
        _entry: u64,
        _code: &[Vec<rv::Insn>],
        _idx: &BTreeMap<u64, usize>,
    ) -> Option<(u64, String)> {
        None
    }

    fn shape(
        ctx: &mut Ctx<'_>,
        f: &Function,
        code: &[Vec<rv::Insn>],
        succs: &[Vec<usize>],
        entry: usize,
    ) -> std::sync::Arc<Shape> {
        lift_rv::callee_shape(ctx, f.entry)
            .unwrap_or_else(|| std::sync::Arc::new(lift_rv::shape(ctx, f, code, succs, entry)))
    }

    fn entry_env(ctx: &Ctx<'_>) -> Env {
        lift_rv::entry_env(ctx)
    }

    fn writes_result(ctx: &Ctx<'_>, code: &[Vec<rv::Insn>]) -> bool {
        lift_rv::writes_result(ctx, code)
    }

    fn lanes(_code: &[Vec<rv::Insn>], _ret_float: Option<u8>, _conv: &Conv) -> lanes::Lanes {
        lanes::Lanes::default()
    }

    fn ret_lane(
        _code: &[Vec<rv::Insn>],
        _succs: &[Vec<usize>],
        declared: Option<&str>,
        _analysis: &Analysis,
        bitness: u32,
    ) -> u8 {
        lift_rv::ret_lane(declared, bitness)
    }

    fn param_types(
        ctx: &Ctx<'_>,
        code: &[Vec<rv::Insn>],
        _succs: &[Vec<usize>],
        entry: usize,
    ) -> BTreeMap<usize, String> {
        lift_rv::param_types(ctx, code, entry)
    }

    fn witness(code: Vec<Vec<rv::Insn>>) -> replay::Code {
        replay::Code::Rv(code)
    }

    fn result_keys(_bitness: u32) -> [Key; 2] {
        [Key::Rv(rv::Reg::X(10)), Key::Rv(rv::Reg::X(11))]
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::analysis::decompile::verify_testing::{AT, on_a_worker};

    /// A cold decompile decodes once and prints the same text as one
    /// whose shape was built independently before lifting.
    ///
    /// # Panics
    ///
    /// When the routine is missing, a decode is repeated or the text differs.
    #[test]
    fn x86_reuses_the_lifts_decode_for_its_own_shape() {
        let p = Program::raw_x64(&[
            0x85, 0xc9, // ASM: test ecx, ecx
            0x74, 0x03, // ASM: je zero
            0x89, 0xd0, // ASM: mov eax, edx
            0xc3, // ASM: ret
            0x31, 0xc0, // ASM: zero: xor eax, eax
            0xc3, // ASM: ret
        ]);
        let overlay = Overlay::default();
        let run = |prime: bool| {
            let a = Analysis::compute(&p);
            on_a_worker(|| {
                let f = a.function(AT).expect("the entry is a function");
                DECODES.set(0);
                if prime {
                    let shape = abi::own_shape(&p, &a, &overlay, f);
                    assert_eq!(shape.params, [Register::RCX, Register::RDX]);
                }
                let d = decompile_plain_full(&p, &a, &overlay, AT).expect("decompiles");
                (DECODES.get(), d.text)
            })
        };
        let (cold, text) = run(false);
        let (primed, reference) = run(true);
        assert_eq!(cold, 1);
        assert_eq!(primed, 2);
        assert_eq!(text, reference);
    }

    /// A different block list at the same entry cannot supply the shared shape.
    ///
    /// # Panics
    ///
    /// When the entry is missing or the shape did not read the discovered blocks.
    #[test]
    fn x86_rejects_a_different_body_at_the_same_entry() {
        let p = Program::raw_x64(&[
            0x48, 0x89, 0xc8, // ASM: mov rax, rcx
            0xc3, // ASM: ret
        ]);
        let a = Analysis::compute(&p);
        let overlay = Overlay::default();
        let mut other = a.function(AT).expect("the entry is a function").clone();
        other.blocks.clear();
        let mut ctx = verify::function_ctx(&p, &a, &overlay, &other);
        DECODES.set(0);
        let shape = X86::shape(&mut ctx, &other, &[], &[], 0);
        assert_eq!(DECODES.get(), 1);
        assert_eq!(shape.params, [Register::RCX]);
    }
}
