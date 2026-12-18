//! Candidate targets of an unresolved call, each admitted by a rule over
//! facts the analysis already holds; a candidate is never a caller.

use super::*;

/// Most bytes of code the stored-slot rule decodes for one census, over
/// every slot; stores past it are not read and admit no candidate.
const STORE_CODE_MAX: usize = 1 << 20;

/// Most instructions before a store searched for the one loading the
/// address it writes.
const STORE_WINDOW: usize = 16;

/// Fills each site's candidates and their total, kept to
/// [`CANDIDATES_MAX`] in address order.
///
/// A vtable slot's candidates are the functions every recovered class
/// holds in that slot; a global slot's are the
/// functions whose address a store into exactly that slot writes.
///
/// # Arguments
///
/// * `p` - The loaded image.
/// * `a` - The analysis.
/// * `sites` - The census's sites.
///
/// # Returns
///
/// Whether any global slot was only partially scanned.
pub(super) fn fill(p: &Program, a: &Analysis, sites: &mut [Site]) -> bool {
    let slots: BTreeMap<usize, Admitted> = by_slot(a, sites)
        .into_iter()
        .map(|(slot, m)| {
            let rule = |class: &Arc<str>| Rule::VtableSlot {
                class: Arc::clone(class),
            };
            (slot, (m.len(), kept(&m, rule)))
        })
        .collect();
    let mut stored: BTreeMap<u64, Admitted> = BTreeMap::new();
    let mut scan = StoreScan {
        fuel: STORE_CODE_MAX,
        blocks: BTreeMap::new(),
    };
    let mut truncated = false;
    for site in sites.iter_mut() {
        let admitted = match site.form {
            Form::VtableSlot { slot } => slots.get(&slot),
            Form::Global { slot } => Some(&*stored.entry(slot).or_insert_with(|| {
                let (m, partial) = stores_into(p, a, slot, &mut scan);
                truncated |= partial;
                (m.len(), kept(&m, |&store| Rule::StoredSlot { store }))
            })),
            Form::Register
            | Form::Field { .. }
            | Form::Memory
            | Form::IntoTrampoline { .. }
            | Form::Jump => None,
        };
        if let Some((total, kept)) = admitted {
            site.candidates_total = *total;
            site.candidates = Arc::clone(kept);
        }
    }
    truncated
}

/// How many targets a rule admits at one slot, and the first
/// [`CANDIDATES_MAX`] of them, one list shared by every site calling
/// through that slot.
type Admitted = (usize, Arc<[Candidate]>);

/// Returns the first [`CANDIDATES_MAX`] targets a rule admitted, in
/// address order, each with its rule.
///
/// # Arguments
///
/// * `admitted` - Each target with what admitted it.
/// * `rule` - Spells what admitted a target as its rule.
fn kept<T>(admitted: &BTreeMap<u64, T>, rule: impl Fn(&T) -> Rule) -> Arc<[Candidate]> {
    admitted
        .iter()
        .take(CANDIDATES_MAX)
        .map(|(&target, why)| Candidate {
            target,
            rule: rule(why),
        })
        .collect()
}

/// Returns, for each vtable slot a site calls through, the functions the
/// recovered classes hold there, each with the first class by name that
/// holds it.
///
/// Each class's name is allocated once, however many sites name it.
///
/// # Arguments
///
/// * `a` - The analysis, for its classes and functions.
/// * `sites` - The census's sites.
fn by_slot(a: &Analysis, sites: &[Site]) -> BTreeMap<usize, BTreeMap<u64, Arc<str>>> {
    let wanted: BTreeSet<usize> = sites
        .iter()
        .filter_map(|s| match s.form {
            Form::VtableSlot { slot } => Some(slot),
            Form::Register
            | Form::Field { .. }
            | Form::Global { .. }
            | Form::Memory
            | Form::IntoTrampoline { .. }
            | Form::Jump => None,
        })
        .collect();
    let mut out: BTreeMap<usize, BTreeMap<u64, Arc<str>>> = BTreeMap::new();
    if wanted.is_empty() {
        return out;
    }
    for (class, info) in &a.classes.by_name {
        let mut name: Option<Arc<str>> = None;
        for (slot, &entry) in info.slots.iter().enumerate() {
            if wanted.contains(&slot) && a.function(entry).is_some() {
                out.entry(slot)
                    .or_default()
                    .entry(entry)
                    .or_insert_with(|| {
                        Arc::clone(name.get_or_insert_with(|| class.as_str().into()))
                    });
            }
        }
    }
    out
}

/// A store's instruction address, destination slot and function address.
type CandidateStore = (u64, u64, u64);

/// A census charges each block once, retaining only its candidate stores.
struct StoreScan {
    /// Bytes of code remaining.
    fuel: usize,
    /// Candidate stores by block extent.
    blocks: BTreeMap<(u64, u64), Vec<CandidateStore>>,
}

/// Returns the functions whose address a store into exactly `slot`
/// writes, each with its first store, and whether the scan was cut short.
///
/// A store counts when its own block loads the address it writes, within
/// [`STORE_WINDOW`] instructions: `lea r, [f]` or `mov r, f` before `mov
/// [slot], r`, or `mov [slot], f` itself. Only x86 stores are read, each
/// block once per census while the code budget lasts.
///
/// # Arguments
///
/// * `p` - The loaded image.
/// * `a` - The analysis.
/// * `slot` - The slot's address.
/// * `scan` - Shared code budget and stores from blocks already read.
fn stores_into(
    p: &Program,
    a: &Analysis,
    slot: u64,
    scan: &mut StoreScan,
) -> (BTreeMap<u64, u64>, bool) {
    let mut out = BTreeMap::new();
    let Some(crate::isa::Isa::X86 { bits }) = p.arch.isa() else {
        return (out, false);
    };
    let mut at: Vec<(u64, u64)> = a
        .xrefs
        .get(&slot)
        .map_or(&[][..], Vec::as_slice)
        .iter()
        .filter(|s| s.kind == RefKind::Data)
        .filter_map(|s| Some((a.block_at(s.va)?.1.start, s.va)))
        .collect();
    at.sort_unstable();
    let mut partial = false;
    for run in at.chunk_by(|x, y| x.0 == y.0) {
        let Some((_, b)) = run.first().and_then(|&(_, va)| a.block_at(va)) else {
            continue;
        };
        let stores = match scan.blocks.entry((b.start, b.end)) {
            std::collections::btree_map::Entry::Occupied(e) => e.into_mut(),
            std::collections::btree_map::Entry::Vacant(e) => {
                let len = usize::try_from(b.end.saturating_sub(b.start)).unwrap_or(usize::MAX);
                let Some(left) = scan.fuel.checked_sub(len) else {
                    partial = true;
                    continue;
                };
                scan.fuel = left;
                let insns = crate::analysis::functions::decode_block(p, bits, b);
                let stores = insns
                    .iter()
                    .enumerate()
                    .filter_map(|(i, insn)| {
                        let before = &insns[i.saturating_sub(STORE_WINDOW)..i];
                        let (slot, f) = stored(before, insn)?;
                        a.function(f).map(|_| (insn.ip(), slot, f))
                    })
                    .collect();
                e.insert(stores)
            }
        };
        for &(_, va) in run {
            if let Ok(i) = stores.binary_search_by_key(&va, |s| s.0)
                && stores[i].1 == slot
            {
                out.entry(stores[i].2).or_insert(va);
            }
        }
    }
    (out, partial)
}

/// Distinguishes an empty scan from one that could not inspect the last block.
///
/// # Panics
///
/// When the scan omits a block silently or reports truncation on an exact fit.
#[test]
fn stored_slot_scans_report_a_short_budget() {
    let p = Program::raw_x64(&[0xc3]);
    let mut a = Analysis::compute(&p);
    a.xrefs.insert(
        0x2000,
        vec![RefSite {
            va: 0x1000,
            kind: RefKind::Data,
            from_entry: Some(0x1000),
        }],
    );
    for bytes in [0, 1] {
        let expected = bytes == 0;
        let mut scan = StoreScan {
            fuel: bytes,
            blocks: BTreeMap::new(),
        };
        let (found, partial) = stores_into(&p, &a, 0x2000, &mut scan);
        assert!(found.is_empty());
        assert_eq!(partial, expected);
    }
}

/// Two distinct slots in one block consume a single block of fuel.
///
/// # Panics
///
/// If reusing a block prevents the second slot from being checked.
#[test]
fn a_second_slot_can_reuse_a_fully_charged_block() {
    let p = Program::raw_x64(&[
        0xc7, 5, 0xf6, 0x0f, 0, 0, 0, 0x10, 0, 0, // ASM: mov dword ptr [rip+0xff6],0x1000
        0xc7, 5, 0xf4, 0x0f, 0, 0, 0, 0x10, 0, 0, // ASM: mov dword ptr [rip+0xff4],0x1000
        0xc3,
    ]);
    let mut a = Analysis::compute(&p);
    let mut scan = StoreScan {
        fuel: 21,
        blocks: BTreeMap::new(),
    };
    for (slot, va) in [(0x2000, 0x1000), (0x2008, 0x100a)] {
        a.xrefs.insert(
            slot,
            vec![RefSite {
                va,
                kind: RefKind::Data,
                from_entry: Some(0x1000),
            }],
        );
        let (found, partial) = stores_into(&p, &a, slot, &mut scan);
        assert!(!partial);
        assert_eq!(found.get(&0x1000), Some(&va));
        assert_eq!(scan.fuel, 0);
    }
}

/// Returns the global slot and address an x86 store writes, when its block
/// shows them.
///
/// # Arguments
///
/// * `before` - The instructions before the store in its block, in order.
/// * `i` - The store.
///
/// # Returns
///
/// The slot and stored address, or `None` if either value is unknown.
fn stored(before: &[Instruction], i: &Instruction) -> Option<(u64, u64)> {
    if i.mnemonic() != Mnemonic::Mov
        || i.op0_kind() != OpKind::Memory
        || i.memory_index() != Register::None
    {
        return None;
    }
    let slot = if i.is_ip_rel_memory_operand() {
        i.ip_rel_memory_address()
    } else if i.memory_base() == Register::None {
        i.memory_displacement64()
    } else {
        return None;
    };
    if crate::analysis::is_imm(i.op1_kind()) {
        return Some((slot, i.immediate(1)));
    }
    if i.op1_kind() != OpKind::Register {
        return None;
    }
    let r = i.op1_register().full_register();
    let mut factory = InstructionInfoFactory::new();
    let w = before.iter().rfind(|n| reg_touch(&mut factory, n, r).1)?;
    match (w.mnemonic(), w.op1_kind()) {
        (Mnemonic::Lea, OpKind::Memory) if w.is_ip_rel_memory_operand() => {
            Some(w.ip_rel_memory_address())
        }
        (Mnemonic::Lea, OpKind::Memory)
            if w.memory_base() == Register::None && w.memory_index() == Register::None =>
        {
            Some(w.memory_displacement64())
        }
        (Mnemonic::Mov, kind) if crate::analysis::is_imm(kind) => Some(w.immediate(1)),
        _ => None,
    }
    .map(|value| (slot, value))
}
