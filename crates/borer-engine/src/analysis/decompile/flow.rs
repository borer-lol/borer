//! One function lifted over its whole graph: its blocks decoded, its
//! parameters and result read, and the state at each block's entry, which
//! the text is then laid out from.

use super::*;

/// A function's graph and what the dataflow found on it.
pub(super) struct Flow<'a, L: Lifter> {
    /// The function.
    pub(super) f: &'a Function,
    /// Its per-function state, as the second round left it.
    pub(super) ctx: Ctx<'a>,
    /// Its blocks by the address they start at.
    pub(super) idx: BTreeMap<u64, usize>,
    /// The blocks that only repeat another's test, each with the block that
    /// stands for it ([`twin_tests`]).
    pub(super) twins: BTreeMap<usize, usize>,
    /// Its instructions, by block.
    pub(super) code: Vec<Vec<L::Insn>>,
    /// Successor block indices per block.
    pub(super) succs: Vec<Vec<usize>>,
    /// Predecessor block indices per block.
    pub(super) preds: Vec<Vec<usize>>,
    /// What it takes.
    pub(super) shape: std::sync::Arc<Shape>,
    /// What its stated prototype returns, and what that or its library
    /// prototype returns ([`header::returns`]).
    pub(super) returns: (Option<lift::Returns>, Option<lift::Returns>),
    /// Its parameters' types.
    pub(super) params: header::Params,
    /// Its guarded regions.
    pub(super) plan: guarded::Plan,
    /// Register and slot liveness.
    pub(super) live: Live,
    /// What the second round of the dataflow found.
    pub(super) round: Round,
}

/// An edge of a table jump that discovery did not record.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct Join {
    /// The jump's block, by index.
    pub(super) from: usize,
    /// The case that takes it, when the index folded to one.
    pub(super) case: Option<usize>,
    /// Where it goes: the start of a block of the function.
    pub(super) target: u64,
}

impl<L: Lifter> Flow<'_, L> {
    /// Returns the edges the graph lacks ([`Round::missed`]).
    fn missed(&self) -> Vec<Join> {
        let at = |va: &u64| block_at(&self.idx, &self.twins, va);
        self.round
            .missed(self.ctx.analysis, &self.f.blocks, &self.succs, at)
    }

    /// Notes what the text cannot say of the table jumps with edges
    /// discovery did not record.
    ///
    /// Where a joined edge leaves the index unknown, the text switches on
    /// it: the switch gets the case that takes the edge
    /// ([`Ctx::past_tables`]), and the header says that the table was not
    /// read past its list. An edge that is not joined is named there too.
    ///
    /// # Arguments
    ///
    /// * `joined` - The edges the lift took in.
    /// * `missed` - Those it did not.
    fn note(&mut self, joined: &[Join], missed: &[Join]) {
        for join in joined {
            let (analysis, block) = (self.ctx.analysis, &self.f.blocks[join.from]);
            let at = |va: &u64| block_at(&self.idx, &self.twins, va);
            let folded = self.round.recorded[join.from].lands(analysis, block, at);
            let Some((site, listed)) = analysis.block_table(block).filter(|_| folded.is_none())
            else {
                continue;
            };
            let past = self.ctx.past_tables.entry(site).or_default();
            past.extend(join.case.map(|case| (case, join.target)));
            let note = format!(
                "the table jump at {site:#x} was read for {} cases and also goes to {:#x}; its \
                 other cases past those are not in this text",
                listed.len(),
                join.target
            );
            self.ctx.short_tables.insert(site, note);
        }
        for join in missed {
            let block = &self.f.blocks[join.from];
            let Some((site, _)) = self.ctx.analysis.block_table(block) else {
                continue;
            };
            let note = format!(
                "the table jump at {site:#x} also goes to {:#x}, a way in that is not joined; \
                 the values there may be wrong",
                join.target
            );
            self.ctx.short_tables.insert(site, note);
        }
    }
}

/// Returns the block an address starts, a twin test standing for the block
/// it repeats.
///
/// # Arguments
///
/// * `idx` - The blocks by address.
/// * `twins` - [`Flow::twins`].
/// * `va` - The address.
pub(super) fn block_at(
    idx: &BTreeMap<u64, usize>,
    twins: &BTreeMap<usize, usize>,
    va: &u64,
) -> Option<usize> {
    idx.get(va).map(|i| *twins.get(i).unwrap_or(i))
}

/// Returns each block's successors, by index: those discovery found and the
/// edges joined to them.
///
/// # Arguments
///
/// * `f` - The function.
/// * `idx` - Its blocks by address.
/// * `joins` - The edges to add.
pub(super) fn successors(
    f: &Function,
    idx: &BTreeMap<u64, usize>,
    joins: &[Join],
) -> Vec<Vec<usize>> {
    let mut succs = lift::successors(f, idx);
    for join in joins {
        succs[join.from].extend(idx.get(&join.target));
    }
    succs
}

/// Returns the edges a function's folded jumps take past its tables, found
/// once per function and overlay through [`Analysis::derived`].
///
/// The function's own text, its header and every call to it are read over
/// these, so the three state the same parameters.
///
/// PERF: finding them takes a lift, at most [`LIFTS_MAX`] of them, so only
/// a function that jumps through a table read to a guessed end pays
/// ([`Analysis::open_tables`]); any other costs one look at a set.
///
/// # Arguments
///
/// * `run` - The loaded image, its discovery results, the user names and
///   comments, and the function's entry address.
///
/// # Returns
///
/// The edges, or `None` when there are none.
pub(super) fn joins(run: Subject<'_>) -> Option<std::sync::Arc<Vec<Join>>> {
    let (program, analysis, overlay, entry) = run;
    if !analysis.open_tables.contains(&entry) {
        return None;
    }
    let find = || {
        let Some(crate::isa::Isa::X86 { bits }) = program.arch.isa() else {
            return None;
        };
        settled::<arch::X86>(run, bits, &[], false, abi::Edges::Discovered)
            .map(|(_, joined)| joined)
    };
    let found = analysis.derived.get_or_build_item(
        "joined_edges",
        overlay.fingerprint(),
        entry,
        || stack::roomy(find).unwrap_or_default(),
        |joins| joins.capacity() * size_of::<Join>(),
    );
    (!found.is_empty()).then_some(found)
}

/// Most times [`settled`] lifts one function.
///
/// Each lift past the first needs an index that is one constant only on an
/// edge the lift before found, so code a compiler wrote takes two, and a
/// file made to chain more costs this many lifts and no more.
const LIFTS_MAX: usize = 8;

/// Lifts a function until its folded jumps go nowhere its graph lacks.
///
/// A table jump whose target folds to a block discovery gave it no edge to
/// ([`Round::missed`]) enters that block with values the dataflow never
/// joined, so the function is lifted again with the edge. The values that
/// come in over it can make another jump's index a constant (`cmp ecx, 3;
/// je` on a counter that was 0 on the one way in), so this goes on until no
/// edge is new, at most [`LIFTS_MAX`] times.
///
/// # Arguments
///
/// * `run` - The loaded image, its discovery results, the user names and
///   comments, and the function's entry address.
/// * `bitness` - The register width in bits: 32 or 64.
/// * `assume` - Parameter slots a scenario fixes, and their values.
/// * `traced` - Whether to keep which block spells each statement.
/// * `edges` - [`Joined`](abi::Edges::Joined) starts from the edges
///   [`joins`] found, which took its lifts already, so without a scenario
///   one more is enough. [`Discovered`](abi::Edges::Discovered) finds them.
///
/// # Returns
///
/// The last lift and the edges it took in, or `None` as [`lifted`].
pub(super) fn settled<'a, L: Lifter>(
    run: Subject<'a>,
    bitness: u32,
    assume: &[(u8, u64)],
    traced: bool,
    edges: abi::Edges,
) -> Option<(Flow<'a, L>, Vec<Join>)> {
    let known = match edges {
        abi::Edges::Discovered => None,
        abi::Edges::Joined => joins(run),
    };
    let done = known.is_some() && assume.is_empty();
    let mut lifts = if done { LIFTS_MAX } else { 1 };
    let mut joined = known.map_or_default(|known| known.to_vec());
    loop {
        let mut flow = lifted::<L>(run, bitness, assume, (traced, edges), &joined)?;
        let missed = flow.missed();
        if missed.is_empty() || lifts == LIFTS_MAX {
            flow.note(&joined, &missed);
            return Some((flow, joined));
        }
        joined.extend(missed);
        lifts += 1;
    }
}

/// Lifts a function: both rounds of the dataflow over its graph.
///
/// # Arguments
///
/// * `run` - The loaded image, its discovery results, the user names and
///   comments, and the function's entry address.
/// * `bitness` - The register width in bits: 32 or 64.
/// * `assume` - Parameter slots a scenario fixes, and their values.
/// * `(traced, edges)` - Whether to keep which block spells each statement,
///   and the edges the shapes it asks for are read over.
/// * `joined` - The edges to add to those discovery found.
///
/// # Returns
///
/// The lift, or `None` when there is no such function or the caller's
/// cancel flag was raised in the register liveness or by the end.
fn lifted<'a, L: Lifter>(
    run: Subject<'a>,
    bitness: u32,
    assume: &[(u8, u64)],
    (traced, edges): (bool, abi::Edges),
    joined: &[Join],
) -> Option<Flow<'a, L>> {
    let (program, analysis, overlay, entry) = run;
    let mut lap = crate::timing::Lap::new();
    let f = analysis.function(entry)?;
    let idx = lift::block_starts(f);
    let mut succs = successors(f, &idx, joined);
    let mut preds: Vec<Vec<usize>> = vec![Vec::new(); succs.len()];
    for (i, ss) in succs.iter().enumerate() {
        for &s in ss {
            preds[s].push(i);
        }
    }
    let mut ctx = new_ctx(
        program,
        analysis,
        overlay,
        f,
        bitness,
        idx.keys().copied().collect(),
        assume,
    );
    ctx.edges = edges;
    ctx.spelled = traced.then(Spelled::new);
    let code = L::decode_blocks(&ctx, f);
    let twins = twin_tests::<L>(&code, &preds);
    for (&d, &o) in &twins {
        for p in std::mem::take(&mut preds[d]) {
            for s in &mut succs[p] {
                if *s == d {
                    *s = o;
                }
            }
            preds[o].push(p);
        }
    }
    ctx.seh_frame = L::seh_frame(&ctx, &code);
    ctx.go_check = L::go_check(&ctx, f.entry, &code, &idx);
    let entry_block = ctx.entry_block;
    let shape = L::shape(&mut ctx, f, &code, &succs, entry_block);
    ctx.conv = shape.conv;
    ctx.params.clone_from(&shape.params);
    ctx.variadic = shape.variadic;
    ctx.this_param = shape.this_param;
    ctx.result_param = shape.result_param;
    ctx.stack_params = shape.stack;
    ctx.arg_count = shape.count;
    ctx.arg_floats = shape.floats();
    let returns = read_returns::<L>(&mut ctx, f, &shape, &code, &succs);
    read_param_classes(&mut ctx, f, &shape);
    let plan = guarded::plan(program, analysis, overlay, f, &succs, ctx.entry_block);
    ctx.eh_roots = plan.roots.as_slice().into();
    ctx.flag_readers = flag_readers::<L>(&code);
    ctx.rebase_flags = std::sync::Arc::new(vec![None; code.len()]);
    let mut live = Live::of::<L>(&ctx, &code, &succs)?;
    lap.end(crate::timing::Step::Decode);
    let (mut first, lifts) = dataflow::<L>(&mut ctx, &code, &succs, &preds, &live, &[], None);
    let params = header::params::<L>(&ctx, f, &shape, &code, &succs);
    ctx.float_params = params.floats.clone();
    ctx.frame.solve(&ctx.overlay.choices);
    ctx.sites.extend(ctx.frame.floats().map(Site::Slot));
    settle_slots(&mut ctx, &mut live, &mut first.recorded, &succs, &plan)?;
    let edges = block_assumptions::<L>(&ctx, &code, &preds, &first.recorded);
    let earlier = Some((first, lifts));
    let (round, _) = dataflow::<L>(&mut ctx, &code, &succs, &preds, &live, &edges, earlier);
    lap.end(crate::timing::Step::Lift);
    (!crate::cancel::Cancel::raised()).then_some(Flow {
        f,
        ctx,
        idx,
        twins,
        code,
        succs,
        preds,
        shape,
        returns,
        params,
        plan,
        live,
        round,
    })
}

/// Reads what a function hands back into its state: whether it returns a
/// value, in which register and how wide.
///
/// # Arguments
///
/// * `ctx` - The function's state, its shape known.
/// * `f` - The function.
/// * `shape` - What it takes.
/// * `code` - Its instructions, by block.
/// * `succs` - Successor block indices per block.
///
/// # Returns
///
/// What its prototypes return, as [`header::returns`].
fn read_returns<L: Lifter>(
    ctx: &mut Ctx<'_>,
    f: &Function,
    shape: &Shape,
    code: &[Vec<L::Insn>],
    succs: &[Vec<usize>],
) -> (Option<lift::Returns>, Option<lift::Returns>) {
    let (program, analysis, bitness) = (ctx.program, ctx.analysis, ctx.bitness);
    let (stated_returns, declared_returns) = header::returns(ctx, f, shape);
    ctx.rax_written = L::writes_result(ctx, code)
        || matches!(
            ctx.library.as_ref().map(|l| l.returns),
            Some(lift::Returns::Int(_))
        );
    ctx.ret_lane = match stated_returns {
        Some(lift::Returns::Int(bits @ (8 | 16))) => bits,
        Some(_) => 64,
        None => L::ret_lane(
            code,
            succs,
            f.signature.as_ref().map(|s| s.ret.as_str()),
            analysis,
            bitness,
        ),
    };
    ctx.ret_float = match declared_returns {
        Some(r) => matches!(r, lift::Returns::Float(_)),
        None => f
            .signature
            .as_ref()
            .map_or(f.ret_float.is_some(), |s| float_return(&s.ret)),
    };
    ctx.ret_sse = bitness == 32
        && matches!(program.arch.isa(), Some(crate::isa::Isa::X86 { .. }))
        && ctx.stated.is_none()
        && f.signature.is_none()
        && f.ret_float.is_none()
        && ctx.library.is_none()
        && lift::sse_callee(ctx, Some(f.entry)).returns;
    if ctx.ret_sse {
        ctx.ret_float = true;
        ctx.unused_result = false;
    }
    ctx.rax_written |= ctx.ret_float && (bitness == 64 || ctx.ret_sse);
    let ret_width = match declared_returns {
        Some(lift::Returns::Float(w)) => Some(w),
        Some(lift::Returns::Nothing | lift::Returns::Int(_)) => None,
        None => ctx.ret_float.then(|| {
            let single = f.signature.as_ref().is_some_and(|s| s.ret == "float");
            f.ret_float.unwrap_or(if single { 32 } else { 64 })
        }),
    }
    .filter(|_| bitness == 64 || ctx.ret_sse);
    ctx.lanes = L::lanes(code, ret_width, ctx.conv);
    ctx.ret_rdx = bitness == 64 && f.hands_back_rdx && ctx.stated.is_none();
    (stated_returns, declared_returns)
}

/// Reads the classes a function's parameters point at into its state, from
/// its signature and from what its callers pass.
///
/// # Arguments
///
/// * `ctx` - The function's state, its shape known.
/// * `f` - The function.
/// * `shape` - What it takes.
fn read_param_classes(ctx: &mut Ctx<'_>, f: &Function, shape: &Shape) {
    if let Some(sig) = &f.signature {
        let hidden = usize::from(ctx.stated.is_none() && shape.placement.lists_result());
        let stated = header::stated_lead(ctx.overlay, f);
        if (ctx.this_param || stated.is_some())
            && let Some(c) = classes::class_of(&sig.name)
        {
            ctx.param_class.insert(0, c.to_owned());
        }
        let lead = stated.unwrap_or(usize::from(ctx.this_param) + hidden);
        for (j, ty) in shape.placement.types(sig) {
            if let (Some(c), Ok(i)) = (pointee_class(ty), u8::try_from(lead + j)) {
                ctx.param_class.insert(i, c.to_owned());
            }
        }
    }
    for (i, c) in &f.param_hints {
        ctx.param_class.entry(*i).or_insert_with(|| c.clone());
    }
}
