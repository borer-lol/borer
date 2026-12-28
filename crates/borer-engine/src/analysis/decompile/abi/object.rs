//! What a signature string leaves open about a function's registers:
//! whether its first argument is an object, and which positions the types it
//! declares stand at.

use std::collections::BTreeSet;
use std::sync::Arc;

use super::super::{Ctx, Shape, header, name_of};
use super::SYSV_X64;
use super::function::{ResultAt, result_at, shape};
use crate::analysis::members::{Receiver::This, asserts_a_member};
use crate::analysis::typelib::{Pass, pass_of};
use crate::analysis::vtables::object_type;
use crate::analysis::{
    Analysis, Function, HandedBack, ObjectClaim, Overlay, Signature, bare_name, classes,
};
use crate::isa::Isa;
use crate::program::{BinaryFormat, Program};

/// The most integer registers any standard here passes arguments in.
const INT_REGS: usize = 8;

/// The most integer registers a class passed by value is split over.
const CLASS_REGS: usize = 2;

/// The argument registers a function's code reads, by how its convention
/// hands them out.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::analysis) enum ArgReads {
    /// Every parameter takes one place, a float and a class too: how many
    /// places.
    Places(usize),
    /// System V x64 splits a small class over two integer registers and
    /// counts floats apart: how many integer registers.
    SysvInts(usize),
    /// arm64 does the same, and starts a 16-byte aligned value at an even
    /// register: how many integer registers, a skipped one included.
    Arm64Ints(usize),
}

/// The argument registers and words a function's code reads beside the
/// integer registers.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(in crate::analysis) struct Elsewhere {
    /// One past the last vector register.
    pub(in crate::analysis) vectors: usize,
    /// One past the last word of the caller's stack it loads, not counting one
    /// whose address alone it takes.
    pub(in crate::analysis) stack: u32,
    /// Whether it reads arm64's `x8`, which holds the address of a result.
    pub(in crate::analysis) x8: bool,
}

/// What the reads show of a class passed by value outside the integer
/// registers.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Outside {
    /// One stands in vector registers alone.
    Vectors,
    /// One stands in a vector register, alone or with an integer one.
    Mixed,
    /// One stands on the stack.
    Stack,
}

impl Outside {
    /// Tells whether the class moves the floats declared after it to later
    /// vector registers, by a count nothing tells.
    fn moves_floats(self) -> bool {
        match self {
            Self::Vectors | Self::Mixed => true,
            Self::Stack => false,
        }
    }

    /// Tells whether the class may fill one integer register too.
    fn may_take_one(self) -> bool {
        match self {
            Self::Mixed => true,
            Self::Vectors | Self::Stack => false,
        }
    }
}

/// Added to a register of a reading once a class stood outside the integer
/// registers ([`Outside`]).
const APART: usize = 2 * INT_REGS;

/// The header slots the declared parameters can take in register order.
const SLOTS: usize = 2 * INT_REGS;

/// The bit of a set of argument registers that says none holds the whole
/// value.
const ABSENT: u16 = 1 << 15;

/// Where the parameters a signature declares stand among the positions a
/// function's header lists.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::analysis) struct Placement {
    /// The positions before the first declared parameter: the object and the
    /// address of the result, as far as they are known.
    lead: usize,
    /// The address of the result is one of them.
    result: bool,
    /// How the declared parameters follow.
    order: Order,
}

/// The order the declared parameters follow the object and the result in.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Order {
    /// The declared one.
    Declared,
    /// The registers', the integer ones before the floating ones.
    Registers {
        /// The index of the parameter at each slot, where one is known.
        held: [Option<u8>; SLOTS],
        /// The slot of the first float.
        floats: usize,
    },
}

impl Placement {
    /// Returns the placement of parameters that stand in the declared order.
    ///
    /// # Arguments
    ///
    /// * `lead` - The positions before the first.
    /// * `result` - The address of the result is one of them.
    fn in_order(lead: usize, result: bool) -> Self {
        Self {
            lead,
            result,
            order: Order::Declared,
        }
    }

    /// Tells whether the address of the result stands before the declared
    /// parameters.
    pub(in crate::analysis) fn lists_result(self) -> bool {
        self.result
    }

    /// Tells whether the declared parameters stand in the declared order.
    pub(in crate::analysis) fn is_in_order(self) -> bool {
        self.order == Order::Declared
    }

    /// Returns the index of the declared parameter at a slot, a position
    /// counted from the first one after the object and the result.
    ///
    /// # Arguments
    ///
    /// * `slot` - The slot.
    ///
    /// # Returns
    ///
    /// The index, or `None` where it is open which one stands there.
    pub(in crate::analysis) fn at_slot(self, slot: usize) -> Option<usize> {
        match self.order {
            Order::Declared => Some(slot),
            Order::Registers { held, .. } => held.get(slot)?.map(usize::from),
        }
    }

    /// Returns the index of the declared parameter an argument register
    /// holds, as [`Placement::at_slot`] does.
    ///
    /// # Arguments
    ///
    /// * `position` - The register's position.
    pub(in crate::analysis) fn at(self, position: usize) -> Option<usize> {
        self.at_slot(position.checked_sub(self.lead)?)
    }

    /// Returns the slot of each declared parameter whose place is known, and
    /// its index.
    ///
    /// # Arguments
    ///
    /// * `sig` - The function's signature.
    fn stands(self, sig: &Signature) -> impl Iterator<Item = (usize, usize)> {
        let slots = match self.order {
            Order::Declared => sig.params.len(),
            Order::Registers { .. } => SLOTS,
        };
        (0..slots).filter_map(move |slot| Some((slot, self.at_slot(slot)?)))
    }

    /// Returns the declared types with the slot each stands at, the ones
    /// whose place is open left out.
    ///
    /// # Arguments
    ///
    /// * `sig` - The function's signature.
    pub(in crate::analysis) fn types(self, sig: &Signature) -> impl Iterator<Item = (usize, &str)> {
        let stands = self.stands(sig);
        stands.filter_map(|(slot, at)| Some((slot, sig.params.get(at)?.as_str())))
    }

    /// Returns the positions that hold floats, a bit each, on a target whose
    /// header follows the declared order.
    ///
    /// # Arguments
    ///
    /// * `declared` - The bits of the positions in the declared order.
    pub(in crate::analysis::decompile) fn float_mask(self, declared: u8) -> u8 {
        match self.order {
            Order::Declared => declared,
            Order::Registers { floats, .. } => {
                let bits = (0..8u8).filter(|p| declared & (1 << p) != 0);
                bits.zip(self.lead + floats..8)
                    .fold(0, |mask, (_, at)| mask | (1 << at))
            }
        }
    }
}

impl ArgReads {
    /// Tells whether the reads show an object before the parameters a
    /// signature declares.
    ///
    /// Where every parameter takes a place, one place too many is the
    /// object ([`Signature::takes_object`]). Where a class is split, it is
    /// one register past the most the declared parameters fill; two or more
    /// say the string does not describe the code. Where one of them may have
    /// skipped a register, that one shows nothing.
    ///
    /// # Arguments
    ///
    /// * `sig` - The signature.
    /// * `program` - The loaded image, whose format sizes the C types.
    /// * `handed` - What the function hands back.
    pub(in crate::analysis) fn show_object(
        self,
        sig: &Signature,
        program: &Program,
        handed: HandedBack,
    ) -> bool {
        let fills = |ty: &String| int_regs_max(ty, program.format);
        let hidden = usize::from(hides_result(sig, program, handed));
        let one_past = hidden + sig.params.iter().map(fills).sum::<usize>() + 1;
        match self {
            Self::Places(places) => sig.takes_object(places),
            Self::SysvInts(ints) => ints == one_past,
            Self::Arm64Ints(ints) => {
                let fills: Vec<usize> = sig.params.iter().map(fills).collect();
                ints == one_past && ints > self.most(&fills, hidden)
            }
        }
    }

    /// Counts the registers a function's arguments fill at most.
    ///
    /// # Arguments
    ///
    /// * `fills` - The most each declared parameter fills ([`int_regs_max`]).
    /// * `lead` - The registers before the first.
    fn most(self, fills: &[usize], lead: usize) -> usize {
        fills.iter().fold(lead, |at, &regs| {
            let skips = self.aligns() && regs == CLASS_REGS && !at.is_multiple_of(CLASS_REGS);
            at + usize::from(skips) + regs
        })
    }

    /// Returns how many integer registers the convention passes arguments in.
    fn limit(self) -> usize {
        match self {
            Self::Places(places) => places,
            Self::SysvInts(_) => SYSV_X64.args.len(),
            Self::Arm64Ints(_) => INT_REGS,
        }
    }

    /// Tells whether a 16-byte aligned value starts at an even register.
    fn aligns(self) -> bool {
        match self {
            Self::Places(_) | Self::SysvInts(_) => false,
            Self::Arm64Ints(_) => true,
        }
    }

    /// Tells whether a signature's object stands before its declared
    /// parameters.
    ///
    /// GCC and Clang write `static` out, so in an ELF or a Mach-O a qualifier
    /// known to be a class says it where the reads do not
    /// ([`ArgReads::show_object`]).
    ///
    /// After the address of a result, which the function hands back, the class
    /// says it only where a register is left for the object. A method that
    /// never reads its own shows no other than the result's.
    ///
    /// # Arguments
    ///
    /// * `sig` - The signature.
    /// * `program` - The loaded image.
    /// * `handed` - What the function hands back.
    /// * `known` - Tells whether a name is a class.
    fn takes_object(
        self,
        sig: &Signature,
        program: &Program,
        handed: HandedBack,
        known: impl FnOnce(&str) -> bool,
    ) -> bool {
        let writes_static = matches!(program.format, BinaryFormat::Elf | BinaryFormat::MachO);
        let class_tells = match self {
            Self::Places(_) => false,
            Self::SysvInts(ints) if shows_result(sig, program, handed) => {
                let fills = |ty: &&String| int_regs_max(ty, program.format) > 0;
                writes_static && ints > 1 + sig.params.iter().filter(fills).count()
            }
            Self::SysvInts(_) | Self::Arm64Ints(_) => writes_static,
        };
        sig.object_when(|| {
            self.show_object(sig, program, handed)
                || (class_tells && sig.class().is_some_and(known))
        })
    }

    /// Returns the ways an argument is passed: the bit of the register it is
    /// in, or [`ABSENT`], and the register the next one starts at.
    ///
    /// A type only the program defines is an enum or a class. It fills one
    /// register or two, after one arm64 skips to align it, or none: System V
    /// passes a large class on the stack, and arm64 one that no longer fits,
    /// which leaves the rest of the registers unused.
    ///
    /// # Arguments
    ///
    /// * `at` - The first free register.
    /// * `most` - The most registers its type fills ([`int_regs_max`]).
    fn ways(self, at: usize, most: usize) -> impl Iterator<Item = (u16, usize)> {
        let limit = self.limit();
        let past = |regs: usize| Some(at + regs).filter(|next| *next <= limit);
        let none = Some((ABSENT, at));
        let one = past(1).map(|next| (1 << at, next));
        let ways = match most {
            0 => [none, None, None, None],
            1 => [one.or(none), None, None, None],
            _ => {
                let full = self.aligns().then_some(limit);
                let two = past(CLASS_REGS).or(full);
                let skips = self.aligns() && !at.is_multiple_of(CLASS_REGS);
                let aligned = past(CLASS_REGS + 1).filter(|_| skips);
                let split = |next| (ABSENT, next);
                [none, one, two.map(split), aligned.map(split)]
            }
        };
        ways.into_iter().flatten()
    }

    /// Finds a class passed outside the integer registers.
    ///
    /// Vector registers read past the declared floats show one, and so do
    /// stack words no other argument explains.
    ///
    /// System V passes a class of a pointer and a `double` in a register of
    /// each kind, so there only more vector registers than classes show one
    /// in them alone.
    ///
    /// # Arguments
    ///
    /// * `ints` - How many integer registers the code reads. Once all are,
    ///   any argument may be on the stack.
    /// * `fills` - The most each declared parameter fills ([`int_regs_max`]).
    /// * `elsewhere` - What it reads beside them.
    ///
    /// # Returns
    ///
    /// What the reads show, or `None` where they show no such class, which
    /// one the code never reads does not either.
    fn outside(self, ints: usize, fills: &[usize], elsewhere: Elsewhere) -> Option<Outside> {
        let floats = fills.iter().filter(|regs| **regs == 0).count();
        let classes = fills.iter().filter(|regs| **regs > 1).count();
        let spare = elsewhere.vectors.saturating_sub(floats);
        let mixed = if self.aligns() { 0 } else { classes };
        let spilled = floats.saturating_sub(SYSV_X64.float_args.len());
        let stacked = usize::try_from(elsewhere.stack).is_ok_and(|words| words > spilled);
        if classes == 0 {
            None
        } else if spare > mixed {
            Some(Outside::Vectors)
        } else if spare > 0 {
            Some(Outside::Mixed)
        } else {
            (stacked && ints < self.limit()).then_some(Outside::Stack)
        }
    }

    /// Finds every reading of a function's registers that ends at the last
    /// one it reads.
    ///
    /// # Arguments
    ///
    /// * `ints` - How many integer registers it reads.
    /// * `fills` - The most each declared parameter fills ([`int_regs_max`]).
    /// * `leads` - The registers that may stand before the first, and whether
    ///   the address of the result is one of them.
    /// * `outside` - The class the reads show outside the integer registers;
    ///   only readings with such a class count then.
    ///
    /// # Returns
    ///
    /// The registers each parameter may stand in, a bit each, and whether
    /// some reading passes no address of a result.
    fn readings(
        self,
        ints: usize,
        fills: &[usize],
        leads: impl Iterator<Item = (usize, bool)>,
        outside: Option<Outside>,
    ) -> (Vec<u16>, bool) {
        let limit = self.limit();
        let has = |set: u32, at: usize| set & (1 << at) != 0;
        let mixes = outside.is_some_and(Outside::may_take_one);
        let steps = |from: usize, most: usize| {
            let (apart, at) = (from & APART, from % APART);
            self.ways(at, most).map(move |(place, next)| {
                let shown = next == at || mixes && place != ABSENT;
                (place, next + if most > 1 && shown { APART } else { apart })
            })
        };
        let all = || (0..=limit).chain(APART..=APART + limit);
        let mut last = 1u32 << ints;
        if self.aligns() && ints + 1 == limit {
            last |= 1 << limit;
        }
        let ends = (last << APART) | if outside.is_none() { last } else { 0 };
        let mut fits = vec![ends; fills.len() + 1];
        for (i, &most) in fills.iter().enumerate().rev() {
            let after = fits[i + 1];
            let fit = |at: &usize| steps(*at, most).any(|(_, next)| has(after, next));
            fits[i] = all().filter(fit).fold(0, |set, at| set | (1 << at));
        }
        let mut places = vec![0; fills.len()];
        let mut without_result = false;
        for (lead, result) in leads.filter(|(lead, _)| has(fits[0], *lead)) {
            without_result |= !result;
            let mut starts = 1u32 << lead;
            for (i, &most) in fills.iter().enumerate() {
                let from = all().filter(|at| has(starts, *at));
                let ways = from.flat_map(|at| steps(at, most));
                let fitting = ways.filter(|(_, next)| has(fits[i + 1], *next));
                starts = fitting.fold(0, |nexts, (place, next)| {
                    places[i] |= place;
                    nexts | (1 << next)
                });
            }
        }
        (places, without_result)
    }

    /// Returns the register of each parameter, as [`ArgReads::readings`]
    /// does, when every one fills one register in turn.
    ///
    /// # Arguments
    ///
    /// * `fills` - The most each declared parameter fills ([`int_regs_max`]).
    /// * `first` - The registers before the first.
    fn in_turn(self, fills: &[usize], first: usize) -> Vec<u16> {
        let mut next = first;
        let place = |regs: &usize| {
            let at = next;
            next += usize::from(*regs > 0);
            let holds = *regs > 0 && at < self.limit();
            if holds { 1 << at } else { ABSENT }
        };
        fills.iter().map(place).collect()
    }

    /// Places the parameters a signature declares by the registers read.
    ///
    /// Every declared one is taken for read. Where they and the object fill
    /// one register each and explain the count, they stand in order, and so
    /// they do after the address of a result that explains one more. Any
    /// other count is explained by all the readings it allows, a class in two
    /// registers, on the stack, an object nothing shows or a hidden result,
    /// and only what they agree on is placed. A count below the declared
    /// parameters may leave the last ones unread, which is one more reading.
    /// Where the reads show a class outside the integer registers, the count
    /// alone explains nothing, and the readings are those that pass one so.
    ///
    /// A function that hands back its first argument was passed the address of
    /// its result there, so a declared parameter the count lacks is one it
    /// never reads. One that hands back something else was passed none
    /// ([`hides_result`]). Where neither is known, a count the declared ones
    /// explain is taken for theirs: a small class a call hands on is far more
    /// common than a result whose address the code does not visibly return.
    ///
    /// A one-word class made of the first argument itself reads as such an
    /// address too, and the argument is then listed as the result.
    ///
    /// # Arguments
    ///
    /// * `sig` - The signature.
    /// * `program` - The loaded image.
    /// * `object` - The first argument is an object.
    /// * `stated` - The positions a stated prototype that names `this` lists
    ///   before the declared ones ([`header::stated_lead`]).
    /// * `elsewhere` - What the code reads beside the integer registers.
    /// * `handed` - What the function hands back.
    pub(in crate::analysis) fn place(
        self,
        sig: &Signature,
        program: &Program,
        object: bool,
        stated: Option<usize>,
        elsewhere: Elsewhere,
        handed: HandedBack,
    ) -> Placement {
        let takes_place = header::lists_result(program, sig);
        let ints = match self {
            Self::Places(_) => {
                let lead = usize::from(object) + usize::from(takes_place);
                return Placement::in_order(stated.unwrap_or(lead), takes_place);
            }
            Self::SysvInts(ints) | Self::Arm64Ints(ints) => ints,
        };
        let own = usize::from(object || stated.is_some());
        let listed = stated.map(|lead| lead > own);
        let hides = hides_result(sig, program, handed);
        let taken = takes_place && listed.unwrap_or(hides);
        let hidden = hides || taken;
        let named = sig.params.iter().take_while(|ty| *ty != "...");
        let fills: Vec<usize> = named.map(|ty| int_regs_max(ty, program.format)).collect();
        let outside = self
            .outside(ints, &fills, elsewhere)
            .filter(|_| fills.len() == sig.params.len());
        let count = fills.iter().filter(|regs| **regs > 0).count();
        let all = own + usize::from(taken) + count;
        let stays = if stated.is_some() {
            taken
        } else {
            shows_result(sig, program, handed)
        };
        let in_turn = if outside.is_some() {
            None
        } else if ints == own + count && !stays {
            Some(false)
        } else if taken && ints == all || ints < all && fills.iter().all(|regs| *regs <= 1) {
            Some(taken)
        } else {
            None
        };
        let (taken, places) = if let Some(taken) = in_turn {
            (taken, self.in_turn(&fills, own + usize::from(taken)))
        } else {
            let objects = own..=usize::from(own > 0 || sig.may_take_object());
            let leads = objects.flat_map(|object| [(object, false), (object + 1, true)]);
            let leads = leads.filter(|(_, result)| if *result { hidden } else { !stays });
            let (mut places, without_result) = self.readings(ints, &fills, leads, outside);
            if ints < all {
                let unread = self.in_turn(&fills, own + usize::from(taken));
                for (place, turn) in places.iter_mut().zip(unread) {
                    *place |= turn;
                }
            }
            (taken && !without_result, places)
        };
        let result = listed.unwrap_or(taken);
        let lead = own + usize::from(result);
        let floats_last = fills.is_sorted_by_key(|regs| *regs == 0);
        if in_turn.is_some() && (self.aligns() || floats_last) {
            return Placement::in_order(lead, result);
        }
        let first = own + usize::from(taken);
        let floats = ints.max(first + count) - first;
        Placement {
            lead,
            result,
            order: Order::by_registers(&places, &fills, first, floats, outside),
        }
    }
}

impl Order {
    /// Returns the order of parameters that stand in the registers given.
    ///
    /// # Arguments
    ///
    /// * `places` - The registers each may stand in ([`ArgReads::readings`]).
    /// * `fills` - The most each fills, none for a float.
    /// * `first` - The registers before the first.
    /// * `floats` - The slot of the first float.
    /// * `outside` - The class the reads show outside the integer registers.
    fn by_registers(
        places: &[u16],
        fills: &[usize],
        first: usize,
        floats: usize,
        outside: Option<Outside>,
    ) -> Self {
        let mut held = [None; SLOTS];
        let mut float = floats;
        let moves = outside.is_some_and(Outside::moves_floats);
        let mut moved = false;
        for (index, (&place, &regs)) in places.iter().zip(fills).enumerate() {
            moved |= moves && regs > 1;
            let slot = if regs == 0 {
                float += 1;
                (!moved).then_some(float - 1)
            } else {
                let known = place.is_power_of_two() && place != ABSENT;
                let at = usize::try_from(place.trailing_zeros()).ok();
                at.filter(|_| known).and_then(|at| at.checked_sub(first))
            };
            if let Some(at) = slot.and_then(|slot| held.get_mut(slot)) {
                *at = u8::try_from(index).ok();
            }
        }
        Self::Registers { held, floats }
    }
}

/// Tells whether an argument register may hold the address of the class a
/// function returns.
///
/// Its signature, its target and what it hands back may each deny it.
///
/// # Arguments
///
/// * `sig` - The signature.
/// * `program` - The loaded image.
/// * `handed` - What the function hands back.
fn hides_result(sig: &Signature, program: &Program, handed: HandedBack) -> bool {
    let denied = match handed {
        HandedBack::Other => true,
        HandedBack::Unknown | HandedBack::First => false,
    };
    !denied && result_at(program).may_take_place() && int_regs_max(&sig.ret, program.format) > 1
}

/// Tells whether what a function hands back shows that it was passed the
/// address of the class it returns.
///
/// # Arguments
///
/// * `sig` - The signature.
/// * `program` - The loaded image.
/// * `handed` - What the function hands back.
fn shows_result(sig: &Signature, program: &Program, handed: HandedBack) -> bool {
    match handed {
        HandedBack::First => hides_result(sig, program, handed),
        HandedBack::Unknown | HandedBack::Other => false,
    }
}

/// Counts the integer registers a value of a declared type fills at most on
/// System V x64 and arm64.
///
/// A name only the program defines is an enum, which fills one, or a class,
/// which fills up to two; a variable list may fill every one. The C names
/// C++ repeats in `std` are the plain ones.
///
/// # Arguments
///
/// * `ty` - The type as the signature spells it.
/// * `format` - The binary's format, which sizes the C types.
fn int_regs_max(ty: &str, format: BinaryFormat) -> usize {
    if ty == "..." {
        return INT_REGS;
    }
    if ty.ends_with(['*', '&']) {
        return 1;
    }
    if ty.contains('<') {
        return CLASS_REGS;
    }
    let plain = ty.strip_prefix("std::").unwrap_or(ty);
    match pass_of(plain, 64, format) {
        Some(Pass::Void | Pass::Float(_)) => 0,
        Some(Pass::Int { .. } | Pass::Pointer) => 1,
        None => CLASS_REGS,
    }
}

/// Tells whether a function's header lists its object as `this`, apart from
/// the parameters its signature declares.
///
/// An ARM32 or RISC-V header prints the declared parameters from the first
/// place on, where a method's object stands.
///
/// # Arguments
///
/// * `program` - The loaded image.
pub(in crate::analysis) fn tells_this(program: &Program) -> bool {
    match program.arch.isa() {
        Some(Isa::X86 { .. } | Isa::A64) => true,
        Some(Isa::A32 | Isa::Rv(_)) | None => false,
    }
}

/// Returns the names only signatures show to be types, never a mere
/// qualifier, which may be a namespace.
///
/// They are the types the functions' signatures spell and the classes of
/// the functions whose signatures say they are methods. The classes the
/// analysis found by a constructor, a vtable or RTTI
/// ([`Analysis::classes`]) are left out, as they are known without this.
///
/// # Arguments
///
/// * `analysis` - Discovery results.
fn spelled_types(analysis: &Analysis) -> Arc<BTreeSet<String>> {
    analysis.derived.get_or_build("spelled_types", (), || {
        let signatures = analysis
            .functions
            .iter()
            .filter_map(|f| f.signature.as_ref());
        let names: BTreeSet<&str> = signatures
            .flat_map(|sig| {
                let method = match sig.object {
                    ObjectClaim::Virtual | ObjectClaim::Method => sig.class(),
                    ObjectClaim::Static | ObjectClaim::Unsaid => None,
                };
                let spelled = sig.params.iter().chain([&sig.ret]);
                spelled.map(|ty| object_type(ty)).chain(method)
            })
            .filter(|name| !analysis.classes.by_name.contains_key(*name))
            .collect();
        names.into_iter().map(str::to_owned).collect()
    })
}

/// Returns what a function hands back, as the scan of its code found it.
///
/// # Arguments
///
/// * `analysis` - Discovery results.
/// * `f` - The function.
fn handed_back(analysis: &Analysis, f: &Function) -> HandedBack {
    let handed = analysis.classes.hands_back.get(&f.entry);
    handed.copied().unwrap_or_default()
}

/// Tells whether a function takes an object before its declared parameters.
///
/// A stated prototype lists every parameter, so there is none beside it.
/// Else the signature's own words decide, then what the code reads
/// ([`ArgReads::takes_object`]), then an assert that spells `this->`. A class
/// is known by the analysis or by another signature ([`spelled_types`]).
/// Without that fact the object of a method taking an enum by value, spelled
/// as a class of two words is, is missed, not guessed, and so is one whose
/// parameters fill every register. A function without a signature takes one
/// when its first parameter was found to be of the class that qualifies its
/// name.
///
/// # Arguments
///
/// * `ctx` - The function's context.
/// * `f` - The function.
/// * `reads` - The argument registers its code reads.
pub(in crate::analysis::decompile) fn takes_this(
    ctx: &Ctx<'_>,
    f: &Function,
    reads: ArgReads,
) -> bool {
    let (program, analysis) = (ctx.program, ctx.analysis);
    if ctx.overlay.prototypes.contains_key(&f.entry) {
        return false;
    }
    let Some(sig) = &f.signature else {
        let full = name_of(analysis, ctx.overlay, f.entry);
        let own = classes::class_of(bare_name(&full));
        return own.is_some() && own == f.param_hints.get(&0).map(String::as_str);
    };
    let known = |class: &str| {
        analysis.classes.by_name.contains_key(class) || spelled_types(analysis).contains(class)
    };
    reads.takes_object(sig, program, handed_back(analysis, f), known)
        || sig.object_when(|| asserts_a_member(program, analysis, f.entry, This))
}

/// Places a function's declared parameters ([`ArgReads::place`]).
///
/// # Arguments
///
/// * `ctx` - The function's context.
/// * `f` - The function.
/// * `reads` - The argument registers its code reads.
/// * `elsewhere` - What it reads beside the integer ones.
/// * `this` - Its first parameter is `this`.
pub(in crate::analysis::decompile) fn placement(
    ctx: &Ctx<'_>,
    f: &Function,
    reads: ArgReads,
    elsewhere: Elsewhere,
    this: bool,
) -> Placement {
    let stated = header::stated_lead(ctx.program, ctx.overlay, f, elsewhere.x8);
    f.signature.as_ref().map_or_else(
        || Placement::in_order(usize::from(this), false),
        |sig| {
            let handed = handed_back(ctx.analysis, f);
            reads.place(sig, ctx.program, this, stated, elsewhere, handed)
        },
    )
}

/// Places the declared parameters of a function whose convention gives each
/// one place and whose shape tells no object.
///
/// # Arguments
///
/// * `ctx` - The function's context.
/// * `f` - The function.
/// * `places` - How many places its code reads.
pub(in crate::analysis::decompile) fn plain_placement(
    ctx: &Ctx<'_>,
    f: &Function,
    places: usize,
) -> Placement {
    let reads = ArgReads::Places(places);
    placement(ctx, f, reads, Elsewhere::default(), false)
}

/// Tells whether a function hands back the address of a class its signature
/// returns by value, which it was passed.
///
/// Only System V code may show that the result took no register
/// ([`ArgReads::place`]).
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `analysis` - Discovery results.
/// * `overlay` - User names and prototypes.
/// * `key` - The overlay's fingerprint, which a caller that asks of many
///   functions takes once.
/// * `f` - The function.
pub(in crate::analysis) fn returns_address(
    program: &Program,
    analysis: &Analysis,
    overlay: &Overlay,
    key: u64,
    f: &Function,
) -> bool {
    f.signature.as_ref().is_some_and(|sig| sig.by_pointer)
        && match result_at(program) {
            ResultAt::BeforeObject => {
                let bitness = program.arch.bitness().unwrap_or(64);
                let shape = shape(program, analysis, overlay, key, f, bitness);
                shape.placement.lists_result()
            }
            ResultAt::AfterObject | ResultAt::OwnRegister | ResultAt::OwnRegisterOrPlace => true,
        }
}

/// What a callee's signature says of the arguments a call passes it, placed
/// as the callee's own header places them.
#[derive(Debug, Clone, Copy)]
pub(in crate::analysis) struct Passed<'a> {
    /// The callee's signature.
    sig: &'a Signature,
    /// The first argument is its object.
    object: bool,
    /// The address of its result comes next.
    result: bool,
    /// Where the callee's own code places the declared parameters, when its
    /// body can say ([`ArgReads::place`]).
    placement: Option<Placement>,
}

/// One argument a call passes, as the callee's signature tells it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::analysis) enum Arg<'a> {
    /// The object a method of this class is called on.
    Object(&'a str),
    /// A value of a declared type, or the address of the result of one.
    Typed(&'a str),
}

impl<'a> Passed<'a> {
    /// Reads what a callee's signature says of a call's arguments.
    ///
    /// The callee's [`Shape`] tells its object, so a call and the callee's
    /// header agree. Where it cannot, since the function has no body to
    /// read, a prototype states its parameters or its header tells no
    /// `this` ([`tells_this`]), the call's own count of arguments does
    /// ([`Signature::takes_object`]), unless its registers explain it. It
    /// does on 32-bit x86 too, where a function that reads `ecx` alone takes
    /// the shape of a method, declared `__fastcall` or not.
    ///
    /// # Arguments
    ///
    /// * `program` - The loaded image.
    /// * `overlay` - The stated prototypes.
    /// * `f` - The callee.
    /// * `shape` - What it takes, when its body can say.
    /// * `count` - How many arguments the call passes.
    ///
    /// # Returns
    ///
    /// The places, or `None` for a callee without a signature.
    pub(in crate::analysis::decompile) fn of(
        program: &Program,
        overlay: &Overlay,
        f: &'a Function,
        shape: Option<&Shape>,
        count: usize,
    ) -> Option<Self> {
        let sig = f.signature.as_ref()?;
        let placement = shape.map(|s| s.placement);
        let stated = overlay.prototypes.contains_key(&f.entry);
        let told = shape.filter(|_| tells_this(program) && !stated);
        let object = if program.arch.bitness() == Some(32) {
            sig.takes_object(count)
        } else {
            header::lists_this(overlay, f.entry, false)
                || sig.object_when(|| match told {
                    Some(shape) => shape.this_param,
                    None => placement.is_none_or(Placement::is_in_order) && sig.takes_object(count),
                })
        };
        let result = match result_at(program) {
            ResultAt::AfterObject => sig.by_pointer,
            ResultAt::BeforeObject => placement.map_or(sig.by_pointer, Placement::lists_result),
            ResultAt::OwnRegister | ResultAt::OwnRegisterOrPlace => {
                shape.is_some_and(|s| s.result_param.is_some())
            }
        };
        Some(Self {
            sig,
            object,
            result,
            placement,
        })
    }

    /// Reads what a callee's signature says of a call the text of another
    /// function shows, outside a lift.
    ///
    /// # Arguments
    ///
    /// * `program` - The loaded image.
    /// * `analysis` - Discovery results.
    /// * `overlay` - User names and prototypes.
    /// * `key` - The overlay's fingerprint, which a caller that asks of
    ///   many calls takes once.
    /// * `f` - The callee.
    /// * `count` - How many arguments the call passes.
    ///
    /// # Returns
    ///
    /// The places, or `None` for a callee without a signature.
    pub(in crate::analysis) fn in_text(
        program: &Program,
        analysis: &Analysis,
        overlay: &Overlay,
        key: u64,
        f: &'a Function,
        count: usize,
    ) -> Option<Self> {
        let bitness = program.arch.bitness().unwrap_or(64);
        let read = f.signature.is_some() && f.thunk.is_none() && f.instr_count > 1;
        let shape = read.then(|| shape(program, analysis, overlay, key, f, bitness));
        Self::of(program, overlay, f, shape.as_deref(), count)
    }

    /// Returns what the signature says of one argument.
    ///
    /// Half of a split class is no address of one, so nothing is said of a
    /// parameter whose place is open ([`Placement`]).
    ///
    /// # Arguments
    ///
    /// * `position` - The argument's position in the call.
    pub(in crate::analysis) fn arg(&self, position: usize) -> Option<Arg<'a>> {
        let Some(past) = position.checked_sub(usize::from(self.object)) else {
            return classes::class_of(&self.sig.name).map(Arg::Object);
        };
        let Some(declared) = past.checked_sub(usize::from(self.result)) else {
            return Some(Arg::Typed(&self.sig.ret));
        };
        let at = match self.placement {
            Some(placement) => placement.at_slot(declared)?,
            None => declared,
        };
        self.sig.params.get(at).map(|ty| Arg::Typed(ty))
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use super::{ArgReads, Elsewhere, Placement};
    use crate::analysis::classes::class_layout;
    use crate::analysis::decompile::header::declared_objects;
    use crate::analysis::naming::parse_signature;
    use crate::analysis::protos::Proto;
    use crate::analysis::{Analysis, HandedBack, Overlay, Signature};
    use crate::num::from_usize;
    use crate::program::{Arch, BinaryFormat, Program, Section};

    /// Returns an image of the code at 0x1000 and its analysis, with names and
    /// signatures given to its functions.
    ///
    /// # Arguments
    ///
    /// * `arch` - The instruction set.
    /// * `code` - The code.
    /// * `functions` - Each function's address, name and signature.
    fn analyzed(arch: Arch, code: Vec<u8>, functions: &[(u64, &str, &str)]) -> (Program, Analysis) {
        let text = Section::mapped(".text", 0x1000, 0, from_usize(code.len()), false, true);
        let p = Program::raw(code, arch, 0, Some(0x1000), vec![text]);
        let mut a = Analysis::compute(&p);
        for &(entry, name, signature) in functions {
            if let Some(f) = a.function_mut(entry) {
                f.name = Some(name.to_owned());
                f.signature = parse_signature(signature);
            }
        }
        (p, a)
    }

    /// Returns the types a class layout gives the fields at 0x10 and 0x20.
    ///
    /// # Arguments
    ///
    /// * `arch` - The instruction set.
    /// * `code` - The code at 0x1000, a method of `ns::Page`.
    /// * `callee` - The function it calls: its address, name and signature.
    /// * `o` - The stated prototypes.
    fn field_types(
        arch: Arch,
        code: Vec<u8>,
        callee: (u64, &str, &str),
        o: &Overlay,
    ) -> [Vec<String>; 2] {
        let page = (0x1000, "ns::Page::Paint", "void ns::Page::Paint()");
        let (p, a) = analyzed(arch, code, &[page, callee]);
        let layout = class_layout(&p, &a, o, "ns::Page");
        let fields = layout.map_or_default(|l| l.fields);
        [0x10, 0x20].map(|off| {
            let types = fields.get(&off).into_iter().flat_map(|f| &f.types);
            types.cloned().collect()
        })
    }

    /// A call on arm64 types the object first and the result after it, once
    /// a prototype states the callee's `this` too.
    ///
    /// Beside an address in `x8`, a `result` stated after `this` is a declared
    /// parameter like the one after it.
    ///
    /// # Panics
    ///
    /// If a prototype does not parse or a field has another type.
    #[test]
    fn a_stated_this_keeps_its_place_before_the_result() {
        let code = [
            0xa9bf_7bfd_u32, // ASM: stp x29, x30, [sp, #-0x10]!
            0x9100_8008,     // ASM: add x8, x0, #0x20
            0x9100_4000,     // ASM: add x0, x0, #0x10
            0x9400_0003,     // ASM: bl 0x1018
            0xa8c1_7bfd,     // ASM: ldp x29, x30, [sp], #0x10
            0xd65f_03c0,     // ASM: ret
            0xb940_0809,     // ASM: ldr w9, [x0, #0x8]
            0xb900_0109,     // ASM: str w9, [x8]
            0xd65f_03c0,     // ASM: ret
        ];
        let code: Vec<u8> = code.iter().flat_map(|w| w.to_le_bytes()).collect();
        let bounds = "ns::Rect ns::Grid::Bounds() const";
        let callee = (0x1018, "ns::Grid::Bounds", bounds);
        let mut o = Overlay::default();
        for stated in [None, Some("ns::Rect (GridS *this)")] {
            if let Some(stated) = stated {
                let proto = Proto::parse(stated).expect("a prototype");
                o.prototypes.insert(0x1018, proto);
            }
            let types = field_types(Arch::Arm64, code.clone(), callee, &o);
            assert_eq!(types, [["ns::Grid"], ["ns::Rect"]], "{stated:?}");
        }
        let code = [
            0xb940_0029_u32, // ASM: ldr w9, [x1]
            0xb940_004a,     // ASM: ldr w10, [x2]
            0x0b0a_0129,     // ASM: add w9, w9, w10
            0xb900_0109,     // ASM: str w9, [x8]
            0xd65f_03c0,     // ASM: ret
        ];
        let code: Vec<u8> = code.iter().flat_map(|w| w.to_le_bytes()).collect();
        let place = "class ns::Big ns::Grid::Place(class ns::Foo *, class ns::Bar *)";
        let (p, a) = analyzed(Arch::Arm64, code, &[(0x1000, "ns::Grid::Place", place)]);
        let stated = "ns::Big (ns::Grid *this, ns::Foo *result, ns::Bar *next)";
        let proto = Proto::parse(stated).expect("a prototype");
        let mut o = Overlay::default();
        o.prototypes.insert(0x1000, proto);
        let f = a.function(0x1000).expect("the method");
        let objects = declared_objects(&p, &a, &o, f, true);
        for (name, class) in [("a2", "ns::Foo"), ("a3", "ns::Bar")] {
            let object = (name.to_owned(), class.to_owned());
            assert!(objects.contains(&object), "{objects:?}");
        }
    }

    /// A 32-bit `__fastcall` function that reads `ecx` alone is passed its
    /// declared parameter there, not an object.
    ///
    /// # Panics
    ///
    /// If the field passed has another type.
    #[test]
    fn a_fastcall_parameter_in_ecx_is_no_object() {
        let code = vec![
            0x83, 0xc1, 0x10, // ASM: add ecx,0x10
            0xe8, 0x08, 0x00, 0x00, 0x00, // ASM: call 0x1010
            0xc3, // ASM: ret
            0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, // ASM: int3 x7
            0xc7, 0x41, 0x04, 0x01, 0x00, 0x00, 0x00, // ASM: mov dword [ecx+4],1
            0xc3, // ASM: ret
        ];
        let draw = "void __fastcall ns::Draw(class ns::Box *)";
        let callee = (0x1010, "ns::Draw", draw);
        let [types, _] = field_types(Arch::X86, code, callee, &Overlay::default());
        assert_eq!(types, ["ns::Box"]);
    }

    /// Tells whether reads show an object of a function an ELF declares, or
    /// nothing for a string that is no signature.
    ///
    /// # Arguments
    ///
    /// * `reads` - What its code reads.
    /// * `signature` - Its signature string.
    fn shown(reads: ArgReads, signature: &str) -> Option<bool> {
        let mut p = Program::raw_x64(&[0xc3]); // ASM: ret
        p.format = BinaryFormat::Elf;
        p.arch = match reads {
            ArgReads::Places(_) | ArgReads::SysvInts(_) => Arch::X86_64,
            ArgReads::Arm64Ints(_) => Arch::Arm64,
        };
        Some(reads.show_object(&parse_signature(signature)?, &p, HandedBack::Unknown))
    }

    /// A type GCC spells with `int` last fills one register, so the one
    /// after it is the object's.
    ///
    /// # Panics
    ///
    /// If an answer is another.
    #[test]
    fn a_gcc_integer_leaves_the_object_its_register() {
        let set = "void ns::Grid::SetId(long unsigned int)";
        assert_eq!(shown(ArgReads::SysvInts(2), set), Some(true));
        assert_eq!(shown(ArgReads::SysvInts(1), set), Some(false));
        assert_eq!(shown(ArgReads::SysvInts(3), set), Some(false));
    }

    /// An integer spelled with `std::` fills one register, and a class of
    /// that namespace two.
    ///
    /// # Panics
    ///
    /// If an answer is another.
    #[test]
    fn a_standard_integer_leaves_the_object_its_register() {
        for ty in ["std::size_t", "std::uint32_t", "std::ptrdiff_t"] {
            let resize = format!("void ns::Grid::Resize({ty})");
            assert_eq!(shown(ArgReads::SysvInts(2), &resize), Some(true), "{ty}");
        }
        let name = "void ns::Grid::Rename(std::string_view)";
        assert_eq!(shown(ArgReads::SysvInts(2), name), Some(false));
        assert_eq!(shown(ArgReads::SysvInts(3), name), Some(true));
    }

    /// The register a 16-byte value skips on arm64 is no object's, and the
    /// address of a result, in `x8` there, takes none of those read.
    ///
    /// # Panics
    ///
    /// If an answer is another.
    #[test]
    fn an_arm64_register_a_pair_skips_is_no_object() {
        let put = "void ns::Put(int, __int128)";
        assert_eq!(shown(ArgReads::Arm64Ints(4), put), Some(false));
        let add = "void ns::Text::Add(ns::Text, int)";
        assert_eq!(shown(ArgReads::Arm64Ints(4), add), Some(true));
        let name = "ns::Text ns::Grid::Name(int)";
        assert_eq!(shown(ArgReads::Arm64Ints(2), name), Some(true));
        assert_eq!(shown(ArgReads::Arm64Ints(3), name), Some(false));
        assert_eq!(shown(ArgReads::SysvInts(2), name), Some(false));
        assert_eq!(shown(ArgReads::SysvInts(3), name), Some(true));
    }

    /// Tells whether a function lists the address of its result, and the
    /// slots its declared types stand at.
    ///
    /// A string that is no signature gives neither.
    ///
    /// # Arguments
    ///
    /// * `arch` - The instruction set.
    /// * `reads` - What its code reads.
    /// * `elsewhere` - What it reads beside the integer registers.
    /// * `handed` - What it hands back.
    /// * `signature` - Its signature string.
    fn placed(
        arch: Arch,
        reads: ArgReads,
        elsewhere: Elsewhere,
        handed: HandedBack,
        signature: &str,
    ) -> (bool, Vec<usize>) {
        let mut p = Program::raw_x64(&[0xc3]); // ASM: ret
        p.format = BinaryFormat::Elf;
        p.arch = arch;
        let sig = parse_signature(signature);
        sig.map_or_default(|sig| {
            let placement = reads.place(&sig, &p, false, None, elsewhere, handed);
            let slots = placement.types(&sig).map(|(slot, _)| slot).collect();
            (placement.lists_result(), slots)
        })
    }

    /// Returns the slots a function's declared types stand at ([`placed`])
    /// when it reads integer registers only.
    ///
    /// # Arguments
    ///
    /// * `arch` - The instruction set.
    /// * `reads` - What its code reads.
    /// * `signature` - Its signature string.
    fn slots(arch: Arch, reads: ArgReads, signature: &str) -> Vec<usize> {
        placed(
            arch,
            reads,
            Elsewhere::default(),
            HandedBack::Unknown,
            signature,
        )
        .1
    }

    /// A class in vector registers takes no integer one, so the one read is
    /// the result's, and nothing after the class is placed by the count.
    ///
    /// A vector register a declared float explains shows no class.
    ///
    /// # Panics
    ///
    /// If a result or a slot is another.
    #[test]
    fn a_class_in_vector_registers_takes_no_integer_register() {
        let translate = "static ns::Mat4 ns::Mat4::Translate(ns::Vec3)";
        let split = "static void ns::Put(ns::Vec3, ns::Text)";
        let float = "static void ns::Put(ns::Vec3, ns::Out *, float)";
        let mode = "static void ns::Put(ns::Mode, float)";
        for (arch, reads, vectors, signature, expected) in [
            (
                Arch::X86_64,
                ArgReads::SysvInts(1),
                2,
                translate,
                (true, vec![]),
            ),
            (
                Arch::Arm64,
                ArgReads::Arm64Ints(2),
                3,
                split,
                (false, vec![]),
            ),
            (
                Arch::Arm64,
                ArgReads::Arm64Ints(1),
                4,
                float,
                (false, vec![]),
            ),
            (
                Arch::X86_64,
                ArgReads::SysvInts(1),
                1,
                mode,
                (false, vec![0, 1]),
            ),
        ] {
            let elsewhere = Elsewhere {
                vectors,
                ..Elsewhere::default()
            };
            let got = placed(arch, reads, elsewhere, HandedBack::Unknown, signature);
            assert_eq!(got, expected, "{signature}");
        }
    }

    /// A class of a pointer and a `double` stands in one register of each
    /// kind, so its vector register does not deny it an integer one.
    ///
    /// Where the callee may be a method, the first register may be its
    /// object's and the class may stand in a vector register alone.
    ///
    /// # Panics
    ///
    /// If a slot is another.
    #[test]
    fn a_class_in_both_kinds_of_register_keeps_its_place() {
        let elsewhere = Elsewhere {
            vectors: 1,
            ..Elsewhere::default()
        };
        for (ints, signature, slots) in [
            (
                3,
                "void ns::Grid::Fill(ns::Out *, std::optional<double>)",
                vec![1, 2],
            ),
            (
                2,
                "static void ns::Fill(ns::Out *, std::optional<double>)",
                vec![0, 1],
            ),
            (2, "void ns::Fill(ns::Out *, std::optional<double>)", vec![]),
        ] {
            let reads = ArgReads::SysvInts(ints);
            let got = placed(
                Arch::X86_64,
                reads,
                elsewhere,
                HandedBack::Unknown,
                signature,
            );
            assert_eq!(got, (false, slots), "{signature}");
        }
    }

    /// A class over 16 bytes on the stack takes no integer register, so the
    /// first one read is the result's.
    ///
    /// # Panics
    ///
    /// If a result or a slot is another.
    #[test]
    fn a_class_on_the_stack_takes_no_integer_register() {
        let elsewhere = Elsewhere {
            stack: 3,
            ..Elsewhere::default()
        };
        for (ints, signature, slots) in [
            (1, "static ns::Big ns::Make(ns::Big)", vec![]),
            (2, "static ns::Big ns::Make(int, ns::Big)", vec![0]),
        ] {
            let reads = ArgReads::SysvInts(ints);
            let got = placed(
                Arch::X86_64,
                reads,
                elsewhere,
                HandedBack::Unknown,
                signature,
            );
            assert_eq!(got, (true, slots), "{signature}");
        }
    }

    /// What a System V function hands back tells whether the first register
    /// holds the address of its result, where the count alone does not.
    ///
    /// A reference handed back hides no result. A class made of the first
    /// argument alone is taken for one, since the code is the same.
    ///
    /// # Panics
    ///
    /// If a result or a slot is another.
    #[test]
    fn what_is_handed_back_tells_the_result_from_a_parameter() {
        let make = "static ns::Big ns::Factory::Make(int)";
        let tag = "static ns::Tag ns::Make(ns::Out *)";
        let set = "ns::Grid &ns::Grid::Set(int)";
        let split = "static ns::Mode ns::Parse(ns::Text)";
        let (first, other) = (HandedBack::First, HandedBack::Other);
        for (ints, handed, signature, expected) in [
            (1, first, make, (true, vec![0])),
            (1, other, make, (false, vec![0])),
            (1, HandedBack::Unknown, make, (false, vec![0])),
            (1, first, "static Text ns::Make(int)", (false, vec![])),
            (1, first, tag, (true, vec![0])),
            (1, other, tag, (false, vec![0])),
            (2, first, set, (false, vec![1])),
            (2, first, split, (true, vec![0])),
            (2, other, split, (false, vec![])),
        ] {
            let reads = ArgReads::SysvInts(ints);
            let got = placed(Arch::X86_64, reads, Elsewhere::default(), handed, signature);
            assert_eq!(got, expected, "{signature} {handed:?}");
        }
    }

    /// The registers read past the declared ones place what follows a class,
    /// a register arm64 skips before it included.
    ///
    /// Reads that fill every register say nothing when more may be passed.
    ///
    /// # Panics
    ///
    /// If a slot is another.
    #[test]
    fn extra_registers_place_what_follows_a_class() {
        let put = "void ns::Put(ns::Out *, __int128, int)";
        for (ints, placed) in [(3, vec![0, 1, 2]), (4, vec![3]), (5, vec![4]), (7, vec![])] {
            assert_eq!(slots(Arch::Arm64, ArgReads::Arm64Ints(ints), put), placed);
        }
        let one = "void ns::Put(ns::Text, int, int, int, int)";
        let two = "void ns::Put(ns::Text, ns::Text, int, int, int)";
        for (signature, ints, placed) in [
            (one, 6, vec![]),
            (two, 6, vec![]),
            (
                "static void ns::Put(ns::Text, int, int, int, int)",
                6,
                vec![2, 3, 4, 5],
            ),
            (
                "static void ns::Put(ns::Text, float, ns::Out *)",
                3,
                vec![2, 3],
            ),
            ("void ns::Grid::Put(const ns::Box *, ns::Mode)", 3, vec![]),
            (
                "static void ns::Put(ns::Text, ns::Out *, float)",
                3,
                vec![2, 3],
            ),
        ] {
            assert_eq!(
                slots(Arch::X86_64, ArgReads::SysvInts(ints), signature),
                placed
            );
        }
    }

    /// What a type of the enumeration is, which its spelling does not tell.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    enum Kind {
        /// No value.
        Void,
        /// `int`.
        Int,
        /// A pointer to a class.
        Pointer,
        /// An enum, spelled as a class is.
        Enum,
        /// A class of one register.
        OneWord,
        /// A class of two registers.
        TwoWords,
        /// A class too large for registers.
        Large,
        /// A class of three floats.
        Vectors,
        /// A class of two floats.
        Pair,
        /// A class of a pointer and a `double`.
        Mixed,
        /// A class with a destructor, which only a result is.
        Owner,
        /// `float`.
        Float,
    }

    /// The kinds a parameter is enumerated over.
    const PARAMS: [Kind; 10] = [
        Kind::Int,
        Kind::Pointer,
        Kind::Enum,
        Kind::OneWord,
        Kind::TwoWords,
        Kind::Large,
        Kind::Vectors,
        Kind::Pair,
        Kind::Mixed,
        Kind::Float,
    ];

    /// The kinds a result is enumerated over.
    const RESULTS: [Kind; 6] = [
        Kind::Void,
        Kind::Int,
        Kind::Enum,
        Kind::TwoWords,
        Kind::Large,
        Kind::Owner,
    ];

    impl Kind {
        /// Returns the type as a signature string spells it.
        fn spelled(self) -> &'static str {
            match self {
                Self::Void => "void",
                Self::Int => "int",
                Self::Pointer => "const ns::Box *",
                Self::Enum => "ns::Mode",
                Self::OneWord => "ns::Tag",
                Self::TwoWords => "ns::Text",
                Self::Large => "ns::Big",
                Self::Vectors => "ns::Vec3",
                Self::Pair => "ns::Vec2",
                Self::Mixed => "ns::Span",
                Self::Owner => "ns::Owner",
                Self::Float => "float",
            }
        }

        /// Tells whether the type is a class.
        fn is_class(self) -> bool {
            match self {
                Self::Void | Self::Int | Self::Pointer | Self::Enum | Self::Float => false,
                Self::OneWord
                | Self::TwoWords
                | Self::Large
                | Self::Vectors
                | Self::Pair
                | Self::Mixed
                | Self::Owner => true,
            }
        }

        /// Counts the integer and the vector registers a value fills, none
        /// of either on the stack.
        ///
        /// System V packs two floats in one and judges each half of a class
        /// apart. arm64 passes a class of floats and another in integer
        /// registers, and the address of a large class.
        ///
        /// # Arguments
        ///
        /// * `standard` - The target.
        fn fills(self, standard: Standard) -> (usize, usize) {
            let packs = standard == Standard::SystemV;
            match self {
                Self::Void => (0, 0),
                Self::Int | Self::Pointer | Self::Enum | Self::OneWord | Self::Owner => (1, 0),
                Self::TwoWords => (2, 0),
                Self::Mixed => {
                    if packs {
                        (1, 1)
                    } else {
                        (2, 0)
                    }
                }
                Self::Large => (usize::from(!packs), 0),
                Self::Vectors => (0, if packs { 2 } else { 3 }),
                Self::Pair => (0, if packs { 1 } else { 2 }),
                Self::Float => (0, 1),
            }
        }
    }

    /// A target of the enumeration.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    enum Standard {
        /// System V x64.
        SystemV,
        /// The arm64 standard, in an ELF.
        Arm64,
        /// Its Microsoft variant.
        Arm64Pe,
    }

    /// An argument register.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    enum Held {
        /// The integer one of this number.
        Int(usize),
        /// The vector one of this number.
        Vector(usize),
    }

    /// The registers a function's arguments stand in by its target's ABI
    /// document.
    struct Truth {
        /// The object's integer one.
        object: Option<usize>,
        /// The result address's, when it takes an argument register.
        result: Option<usize>,
        /// Each parameter's first.
        params: Vec<Option<Held>>,
        /// One past the last integer one read.
        ints: usize,
        /// What a shape reads beside them.
        elsewhere: Elsewhere,
        /// What a System V function hands back.
        handed: HandedBack,
    }

    /// Assigns registers as the ABI documents do.
    ///
    /// System V passes the address of a result in memory in `rdi`, before the
    /// object, and a class over 16 bytes on the stack. arm64 passes a pointer
    /// to such a class, and the result's address in `x8`. Its Microsoft variant
    /// passes the address of any class a method returns after its object, and
    /// of one with a destructor in `x0` where there is none. A class whose registers are not all free goes to the stack,
    /// where on arm64 the rest follow, whose words no shape there counts.
    ///
    /// # Arguments
    ///
    /// * `standard` - The target.
    /// * `ret` - The result.
    /// * `object` - The function is a method.
    /// * `params` - The declared parameters.
    /// * `unread` - The argument its code never reads.
    fn assigned(
        standard: Standard,
        ret: Kind,
        object: bool,
        params: &[Kind],
        unread: Unread,
    ) -> Truth {
        let (hidden, this, result, limit) = match standard {
            Standard::SystemV => {
                let hidden = matches!(ret, Kind::Large | Kind::Owner);
                (hidden, usize::from(hidden), 0, 6)
            }
            Standard::Arm64 => (false, 0, 0, 8),
            Standard::Arm64Pe if object => (ret.is_class(), 0, 1, 8),
            Standard::Arm64Pe => (ret == Kind::Owner, 0, 0, 8),
        };
        let mut next = usize::from(hidden) + usize::from(object);
        let reads_object = object && unread != Unread::Object;
        let mut ints = [(hidden, result), (reads_object, this)]
            .into_iter()
            .filter(|(read, _)| *read)
            .map(|(_, at)| at + 1)
            .max()
            .unwrap_or(0);
        let mut elsewhere = Elsewhere::default();
        let mut lane = 0;
        let mut word = 0;
        let mut take = |(index, kind): (usize, &Kind)| {
            let (words, lanes) = kind.fills(standard);
            let read = unread != Unread::Param(index);
            if words + lanes > 0 && next + words <= limit && lane + lanes <= 8 {
                let at = lane;
                lane += lanes;
                next += words;
                if read && lanes > 0 {
                    elsewhere.vectors = lane;
                }
                if words == 0 {
                    return Some(Held::Vector(at));
                }
                if read {
                    ints = next;
                }
                return Some(Held::Int(next - words));
            }
            if standard == Standard::SystemV {
                word += 1;
                if read {
                    elsewhere.stack = word;
                }
            } else if words > 0 {
                next = limit;
            }
            None
        };
        let params = params.iter().enumerate().map(&mut take).collect();
        Truth {
            object: object.then_some(this),
            result: hidden.then_some(result),
            params,
            ints,
            elsewhere,
            handed: match standard {
                Standard::SystemV if hidden => HandedBack::First,
                Standard::SystemV => HandedBack::Other,
                Standard::Arm64 | Standard::Arm64Pe => HandedBack::Unknown,
            },
        }
    }

    /// An argument the code never reads.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    enum Unread {
        /// It reads them all.
        Nothing,
        /// The object.
        Object,
        /// The declared parameter of this index.
        Param(usize),
    }

    /// Returns every list of up to three parameters.
    fn parameter_lists() -> Vec<Vec<Kind>> {
        let mut lists = vec![Vec::new()];
        let mut from = 0;
        for _ in 0..3 {
            let longer = |list: &Vec<Kind>| PARAMS.map(|kind| [list.as_slice(), &[kind]].concat());
            let grown: Vec<Vec<Kind>> = lists[from..].iter().flat_map(longer).collect();
            from = lists.len();
            lists.extend(grown);
        }
        lists
    }

    /// Returns the register a header position stands for.
    ///
    /// # Arguments
    ///
    /// * `standard` - The target.
    /// * `place` - The placement.
    /// * `ints` - How many integer registers the code reads.
    /// * `params` - The declared parameters.
    /// * `position` - The position.
    fn register(
        standard: Standard,
        place: Placement,
        ints: usize,
        params: &[Kind],
        position: usize,
    ) -> Held {
        let floats = params.iter().filter(|kind| **kind == Kind::Float).count();
        let mask = match standard {
            Standard::SystemV => {
                let base = ints.max(place.lead + params.len() - floats);
                (base..base + floats).fold(0u8, |mask, at| mask | (1 << at))
            }
            Standard::Arm64 | Standard::Arm64Pe => {
                let declared = params.iter().zip(place.lead..);
                let declared = declared.filter(|(kind, _)| **kind == Kind::Float);
                place.float_mask(declared.fold(0u8, |mask, (_, at)| mask | (1 << at)))
            }
        };
        let floating = |at: &usize| mask & (1 << at) != 0;
        let before = (0..position).filter(floating).count();
        if floating(&position) {
            Held::Vector(before)
        } else {
            Held::Int(position - before)
        }
    }

    /// The object of a System V method follows the address of its result,
    /// where a header lists it first.
    const SWAPPED: &str = "an object after a result";

    /// One register more is the address of a class returned.
    ///
    /// A parameter of two registers reads the same, and to doubt it would
    /// leave every function that returns a class and takes an enum without its
    /// result.
    const SPLIT: &str = "a class in two registers";

    /// The same register is the object of a class nothing shows to be one.
    ///
    /// To doubt it would leave every namespace's function that returns a class
    /// without its result.
    const MISSED: &str = "an object of an unknown class";

    /// An argument the code never reads leaves the count one that other
    /// arguments explain.
    const UNREAD: &str = "an argument never read";

    /// How the enumeration calls each signature.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    enum Calls {
        /// The code reads every argument.
        AllRead,
        /// The code never reads one of them.
        OneUnread,
    }

    /// Returns a signature of the enumeration without its parameters.
    ///
    /// # Arguments
    ///
    /// * `standard` - The target.
    /// * `ret` - The result.
    /// * `stated` - The string says there is no object, where one may.
    ///
    /// # Panics
    ///
    /// If the string is no signature.
    fn head(standard: Standard, ret: Kind, stated: bool) -> Signature {
        let ty = ret.spelled();
        let string = match standard {
            Standard::Arm64Pe if ret.is_class() => {
                format!("class {ty} __cdecl ns::Grid::Put(int)")
            }
            Standard::Arm64Pe => format!("{ty} __cdecl ns::Grid::Put(int)"),
            Standard::SystemV | Standard::Arm64 if stated => {
                format!("static {ty} ns::Grid::Put(int)")
            }
            Standard::SystemV | Standard::Arm64 => format!("{ty} ns::Grid::Put(int)"),
        };
        parse_signature(&string).expect("a signature")
    }

    /// What the placements of an enumeration came to.
    #[derive(Debug, Default, PartialEq, Eq)]
    struct Tally {
        /// How many are wrong, by cause.
        wrong: BTreeMap<&'static str, usize>,
        /// How many leave an argument of one register open.
        open: usize,
    }

    impl Tally {
        /// Judges one placement against the registers the arguments stand in.
        ///
        /// # Arguments
        ///
        /// * `standard` - The target.
        /// * `params` - The declared parameters.
        /// * `truth` - The registers.
        /// * `(this, place)` - The object is told, and the placement.
        /// * `sig` - The signature.
        /// * `unread` - The argument the code never reads.
        ///
        /// # Panics
        ///
        /// If the placement is wrong with no exception.
        fn judge(
            &mut self,
            standard: Standard,
            params: &[Kind],
            truth: &Truth,
            (this, place): (bool, Placement),
            sig: &Signature,
            unread: Unread,
        ) {
            let case = || format!("{standard:?} {sig:?} {params:?} {unread:?} {place:?}");
            let object = truth.object.is_some();
            assert!(object || !this, "{}", case());
            if this && truth.object != Some(0) {
                assert!(standard == Standard::SystemV, "{}", case());
                *self.wrong.entry(SWAPPED).or_default() += 1;
            }
            let mut placed = vec![false; params.len()];
            let mut untrue = place.lists_result() && truth.result.is_none();
            for (slot, at) in place.stands(sig) {
                let held = register(standard, place, truth.ints, params, place.lead + slot);
                untrue |= Some(held) != truth.params[at];
                placed[at] = true;
            }
            if untrue {
                let cause = if unread != Unread::Nothing {
                    UNREAD
                } else if params.contains(&Kind::TwoWords) {
                    SPLIT
                } else {
                    assert!(object && !this, "{}", case());
                    MISSED
                };
                let excused = cause == UNREAD || standard == Standard::SystemV;
                assert!(excused, "{}", case());
                *self.wrong.entry(cause).or_default() += 1;
            }
            let untold = standard == Standard::SystemV && truth.result.is_some();
            let mut each = params.iter().zip(&truth.params).zip(&placed);
            self.open += usize::from(
                object && !this
                    || untold && !place.lists_result()
                    || each.any(|((kind, at), placed)| {
                        let (words, lanes) = kind.fills(standard);
                        words + lanes == 1 && at.is_some() && !placed
                    }),
            );
        }
    }

    /// Judges the placements of every signature of an enumeration.
    ///
    /// # Arguments
    ///
    /// * `standard` - The target.
    /// * `follows` - What the function hands back is known.
    /// * `calls` - Which arguments the code reads. One left unread is
    ///   enumerated over lists of up to two parameters.
    ///
    /// # Panics
    ///
    /// If a placement is wrong with no exception.
    fn tally(standard: Standard, follows: bool, calls: Calls) -> Tally {
        let mut p = Program::raw_x64(&[0xc3]); // ASM: ret
        (p.arch, p.format) = match standard {
            Standard::SystemV => (Arch::X86_64, BinaryFormat::Elf),
            Standard::Arm64 => (Arch::Arm64, BinaryFormat::Elf),
            Standard::Arm64Pe => (Arch::Arm64, BinaryFormat::Pe),
        };
        let lists = parameter_lists();
        let mut tally = Tally::default();
        for (ret, object, known) in RESULTS.into_iter().flat_map(|ret| {
            [(false, false), (false, true), (true, false), (true, true)]
                .map(|(object, known)| (ret, object, known))
        }) {
            let head = head(standard, ret, known && !object);
            for params in &lists {
                let sig = Signature {
                    params: params.iter().map(|k| k.spelled().to_owned()).collect(),
                    ..head.clone()
                };
                let unread: Vec<Unread> = match calls {
                    Calls::AllRead => vec![Unread::Nothing],
                    Calls::OneUnread if params.len() > 2 => continue,
                    Calls::OneUnread => {
                        let object = object.then_some(Unread::Object);
                        let params = (0..params.len()).map(Unread::Param);
                        object.into_iter().chain(params).collect()
                    }
                };
                for unread in unread {
                    let truth = assigned(standard, ret, object, params, unread);
                    let reads = match standard {
                        Standard::SystemV => ArgReads::SysvInts(truth.ints),
                        Standard::Arm64 | Standard::Arm64Pe => ArgReads::Arm64Ints(truth.ints),
                    };
                    let handed = if follows {
                        truth.handed
                    } else {
                        HandedBack::Unknown
                    };
                    let this = reads.takes_object(&sig, &p, handed, |_| known);
                    let place = reads.place(&sig, &p, this, None, truth.elsewhere, handed);
                    tally.judge(standard, params, &truth, (this, place), &sig, unread);
                }
            }
        }
        tally
    }

    /// What a placement says of any signature of up to three parameters is
    /// what the ABI documents say.
    ///
    /// Where the count cannot tell, it is open, save for the exceptions named
    /// above. Both are counted, so that neither grows. What a System V
    /// function hands back leaves the header's order as the one exception.
    ///
    /// # Panics
    ///
    /// If a placement is wrong with no exception, or a count is another.
    #[test]
    fn a_placement_is_true_or_open_for_every_signature() {
        let guessed = [(SPLIT, 516), (MISSED, 312), (SWAPPED, 2378)];
        for (standard, follows, wrong, open) in [
            (Standard::SystemV, true, &[(SWAPPED, 1202)][..], 19518),
            (Standard::SystemV, false, &guessed[..], 20418),
            (Standard::Arm64, false, &[][..], 17022),
            (Standard::Arm64Pe, false, &[][..], 20690),
        ] {
            let wrong = wrong.iter().copied().collect();
            let got = tally(standard, follows, Calls::AllRead);
            assert_eq!(got, Tally { wrong, open }, "{standard:?} {follows}");
        }
    }

    /// An argument the code never reads makes a count that others explain,
    /// which is counted, so that it does not grow.
    ///
    /// # Panics
    ///
    /// If a function that takes no object is given one, or a count is
    /// another.
    #[test]
    fn an_unread_argument_misplaces_no_more_than_counted() {
        for (standard, follows, swapped, unread, open) in [
            (Standard::SystemV, true, Some(318), 1180, 3712),
            (Standard::SystemV, false, Some(714), 1676, 4092),
            (Standard::Arm64, false, None, 1128, 3288),
            (Standard::Arm64Pe, false, None, 1172, 4450),
        ] {
            let swapped = swapped.map(|count| (SWAPPED, count));
            let wrong = swapped.into_iter().chain([(UNREAD, unread)]).collect();
            let got = tally(standard, follows, Calls::OneUnread);
            assert_eq!(got, Tally { wrong, open }, "{standard:?} {follows}");
        }
    }
}
