//! The check of one retyped line against the line before it.
//!
//! The two are compared part by part ([`Bench::check`]). A load, a call and a
//! field are values neither line computes, so each becomes one more parameter,
//! and its address or its arguments are a part of their own. What is left of a
//! part is one expression of parameters, which [`Script`] runs.
//!
//! Two things a later pass settles are no difference. A sum on a retyped
//! pointer parameter counts bytes until
//! [`byte_arithmetic`](super::super::types::byte_arithmetic) writes its cast,
//! so the pointer runs as a word. A target some later pass narrows is
//! compared at the type it ends with.
//!
//! The image the parts run on is 64-bit whatever the file is: a 32-bit
//! file's pointers and words are compared at 32 bits.

use std::collections::BTreeSet;

use super::super::ctext::{Ast, Base, Bin, CTy, Tok, Un, closing, expression, float_bits, tokens};
use super::super::expr::{Ty, signed_ty};
use super::super::helper::Helper;
use super::super::interp::{End, Script, header};
use super::super::line::is_param_name;
use super::{RESULT, Retyped, Types};
use crate::analysis::render::runs::vectors::{EDGES, FLOAT_EDGES, cut};
use crate::analysis::{Analysis, Overlay, typelib};
use crate::program::Program;

/// What a register holds above a narrow value.
const JUNK: u64 = 0x5a5a_5a5a_5a5a_5a5a;

/// Values a 64-bit name may hold beside [`EDGES`]: a small low half under a
/// high half that is not zero, which a cast to 32 bits drops.
const HIGH: [u64; 2] = [0x1_0000_0000, 0x5a5a_5a5a_0000_0001];

/// How many constants of an expression its names take as a low half.
const CONSTANTS_MAX: usize = 4;

/// What a load through a name's address is called when the name is narrower.
const PAST: &str = "a load past its object";

/// The steps one run may take.
const BUDGET: usize = 1_000;

/// What the value of an expression is for.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Role {
    /// A value, which may never have bits above its type.
    Value,
    /// An address or a callee, which needs every bit.
    Address,
}

/// An expression a line reads: the type it is read at, what for, and itself.
#[derive(Debug, Clone)]
struct Read(CTy, Role, Ast);

/// One expression both lines hold, as each reads it.
type Part = (Read, Read);

/// A value an expression takes and does not compute: what it is, its type and
/// the expressions it is taken with.
type Taken = (String, CTy, Vec<Read>);

/// What the check of a line found, from best to worst.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Verdict {
    /// Both lines compute the same.
    Agrees,
    /// The place or the result that keeps a value got too narrow for it, which
    /// is right when nothing reads the bits lost.
    CutValue,
    /// They differ only when the old word holds more than the new type, which
    /// a value may never do.
    Above,
    /// The lines do not read or run.
    Unknown,
    /// The body has another length, so its lines have no line before them.
    Regrown,
    /// The line needs bits a name lost when a value was cut to fit it, unless
    /// another write of the name comes between, which the check does not see.
    CutRead,
    /// An address or a callee loses what the old word holds above the new
    /// type.
    Cut,
    /// A store writes another number of bytes, or the address of a name that
    /// got narrower is taken, and not to load the name.
    Escapes,
    /// They differ: the first values they differ on, and what each computes.
    Differs(String),
}

/// Returns a type's spelling, which a signature reads back.
///
/// # Arguments
///
/// * `ty` - The type.
fn type_name(ty: CTy) -> String {
    let base = match ty.base {
        Base::Int(bits, true) => signed_ty(bits),
        Base::Int(bits, false) => Ty::from_bits(bits).name(),
        Base::Float(32) => Ty::F32.name(),
        Base::Float(_) => Ty::F64.name(),
        Base::Void => "void",
        Base::Opaque => "opaque_t",
        Base::Wide => Ty::U128.name(),
    };
    format!("{base} {}", "*".repeat(usize::from(ty.ptr)))
}

/// One line's reading of a part.
#[derive(Debug)]
struct Side<'t> {
    /// The line.
    line: &'t Retyped,
    /// The types in force.
    types: &'t Types,
    /// The values taken so far, in the order the text has them.
    taken: Vec<Taken>,
    /// The constants read so far.
    constants: Vec<u64>,
    /// The name the line sets.
    target: Option<String>,
}

impl<'t> Side<'t> {
    /// Starts reading a side of a line.
    ///
    /// # Arguments
    ///
    /// * `line` - The line.
    /// * `types` - Its types before, after or after the last pass.
    fn of(line: &'t Retyped, types: &'t Types) -> Self {
        Self {
            line,
            types,
            taken: Vec::new(),
            constants: Vec::new(),
            target: None,
        }
    }

    /// Returns the type of a name, a place, a cast or a pointer sum, `None`
    /// when neither the header nor a global's name gives it.
    ///
    /// # Arguments
    ///
    /// * `e` - The expression.
    fn typed(&self, e: &Ast) -> Option<CTy> {
        match e {
            Ast::Cast(ty, _) => Some(*ty),
            Ast::Name(n) => {
                let spelled = || header::global_name(n).map(|(_, ty)| ty);
                self.types.get(n).copied().or_else(spelled)
            }
            Ast::Arrow(_, field) if field == "vtable" => Some(CTy::of(Base::Void).to().to()),
            Ast::Arrow(base, field) => {
                let Ast::Name(base) = &**base else {
                    return None;
                };
                self.types.get(&format!("{base}->{field}")).copied()
            }
            Ast::Un(Un::Addr, x) => self.typed(x).map(CTy::to),
            Ast::Un(Un::Deref, x) | Ast::Index(x, _) => self.typed(x)?.pointee(),
            Ast::Bin(Bin::Add | Bin::Sub, l, r) => {
                let mut types = [l, r].into_iter().filter_map(|x| self.typed(x));
                types.find(|ty| ty.is_ptr())
            }
            Ast::Int(..)
            | Ast::Float(..)
            | Ast::Str(_)
            | Ast::Un(..)
            | Ast::Bin(..)
            | Ast::Logic(..)
            | Ast::Pick(..)
            | Ast::Call(..)
            | Ast::Assign(..)
            | Ast::Step(..) => None,
        }
    }

    /// Returns an expression with every name and every value it takes as a
    /// parameter, `n0` for the first, a name the same one each time, or `None`
    /// when it assigns or takes a value of no known type.
    ///
    /// # Arguments
    ///
    /// * `e` - The expression.
    fn lifted(&mut self, e: &Ast) -> Option<Ast> {
        let word = CTy::int(self.line.word, false);
        let address = |x: &Ast| Read(word, Role::Address, x.clone());
        let mut lift = |x: &Ast| self.lifted(x).map(Box::new);
        let (what, ty, operands) = match e {
            Ast::Int(v, _) => {
                self.constants.push(*v);
                return Some(e.clone());
            }
            Ast::Float(..) => return Some(e.clone()),
            Ast::Un(op @ (Un::Neg | Un::Plus | Un::Not | Un::LogNot | Un::Bitcast(_)), x) => {
                return Some(Ast::Un(*op, lift(x)?));
            }
            Ast::Cast(ty, x) => return Some(Ast::Cast(*ty, lift(x)?)),
            Ast::Bin(op, l, r) => return Some(Ast::Bin(*op, lift(l)?, lift(r)?)),
            Ast::Logic(and, l, r) => return Some(Ast::Logic(*and, lift(l)?, lift(r)?)),
            Ast::Pick(c, Some(a), b) => {
                return Some(Ast::Pick(lift(c)?, Some(lift(a)?), lift(b)?));
            }
            Ast::Pick(_, None, _) | Ast::Assign(..) | Ast::Step(..) => return None,
            Ast::Name(n) => {
                if let Some(k) = self.taken.iter().position(|(what, ..)| what == n) {
                    return Some(Ast::Name(format!("n{k}")));
                }
                (n.clone(), self.typed(e).unwrap_or(word), Vec::new())
            }
            Ast::Str(_) => (format!("{e:?}"), CTy::int(8, true).to(), Vec::new()),
            Ast::Un(Un::Addr, x) => {
                let mut of = Side::of(self.line, self.types);
                let Ast::Name(_) = of.lifted(x)? else {
                    return None;
                };
                let (what, ty, operands) = of.taken.pop()?;
                (format!("&{what}"), ty.to(), operands)
            }
            Ast::Un(Un::Deref, x) | Ast::Index(x, _) => {
                let ty = self.typed(e)?;
                let mut operands = vec![address(x)];
                if let Ast::Index(_, at) = e {
                    let signed = CTy::int(self.line.word, true);
                    operands.push(Read(signed, Role::Address, (**at).clone()));
                }
                let mut through = &**x;
                while let Ast::Cast(_, x) = through {
                    through = x;
                }
                let size = |ty: CTy| ty.size(self.line.word);
                let named =
                    matches!(through, Ast::Un(Un::Addr, name) if matches!(**name, Ast::Name(_)));
                let past = matches!(through, Ast::Un(Un::Addr, name)
                    if named && self.typed(name).and_then(size).is_some_and(|n| Some(n) < size(ty)));
                let mut what = if past { PAST } else { "*" }.to_owned();
                if let Ast::Un(Un::Addr, name) = through
                    && let Ast::Name(name) = &**name
                    && matches!(e, Ast::Un(..))
                {
                    operands.clear();
                    what = format!("{what} &{name}");
                }
                (what, ty, operands)
            }
            Ast::Arrow(base, field) => (format!("->{field}"), self.typed(e)?, vec![address(base)]),
            Ast::Call(f, args) => {
                let mut through = &**f;
                while let Ast::Un(Un::Deref, x) = through {
                    through = x;
                }
                let name = if let Ast::Name(n) = through {
                    n.as_str()
                } else {
                    "()"
                };
                if name == "abs" || Helper::parse(name).is_some() {
                    let args = args.iter().map(|a| self.lifted(a));
                    return Some(Ast::Call(f.clone(), args.collect::<Option<_>>()?));
                }
                let args = args.iter().enumerate();
                let mut operands: Vec<Read> = args
                    .map(|(k, x)| Read(self.passed(name, k), Role::Value, x.clone()))
                    .collect();
                if name == "()" || self.types.contains_key(name) {
                    operands.push(address(through));
                }
                (name.to_owned(), word, operands)
            }
        };
        self.taken.push((what, ty, operands));
        Some(Ast::Name(format!("n{}", self.taken.len() - 1)))
    }

    /// Returns the type a callee reads an argument at: the width an atomic's
    /// name ends with, the library's declaration, or a word.
    ///
    /// # Arguments
    ///
    /// * `callee` - The callee's name.
    /// * `k` - The argument, from zero.
    fn passed(&self, callee: &str, k: usize) -> CTy {
        let format = self.line.format;
        let atomic = ["cmpxchg", "xadd", "atomic_"];
        let width = callee.trim_start_matches(|c: char| !c.is_ascii_digit());
        if atomic.iter().any(|name| callee.starts_with(name))
            && let Ok(bits) = width.parse()
        {
            return CTy::int(bits, false);
        }
        let pass = typelib::declared(callee, format).and_then(|d| {
            let param = d.params.get(k)?;
            typelib::pass_of(param.ty, self.line.word, format)
        });
        match pass {
            Some(typelib::Pass::Int { bits, signed }) => CTy::int(bits, signed),
            Some(typelib::Pass::Float(bits)) => CTy::of(Base::Float(bits)),
            Some(typelib::Pass::Void | typelib::Pass::Pointer) | None => {
                CTy::int(self.line.word, false)
            }
        }
    }

    /// Returns the expressions a line reads itself, the blocks it opens left
    /// out.
    ///
    /// An assignment's value is read at its target's type: a wider one before
    /// the pass, else the one the target ends with. The address of a target
    /// that is no name is read too. `None` for a line that reads none, one
    /// whose target has no known type, a `for`, and one with a remark inside.
    ///
    /// # Arguments
    ///
    /// * `line` - The line.
    fn reads(&mut self, line: &str) -> Option<Vec<Read>> {
        let word = CTy::int(self.line.word, false);
        let is_value = |n: &str| self.types.contains_key(n) || is_param_name(n);
        let read = |toks: &[Tok]| expression(toks, &is_value, self.line.word).ok();
        let toks = tokens(line).ok().filter(|_| !line.contains("/*"))?;
        let close = |t: &&Tok| **t == Tok::Punct("}") || **t == Tok::Name("else".to_owned());
        let mut rest = toks.get(toks.iter().take_while(close).count()..)?;
        let mut all = Vec::new();
        if let [Tok::Name(n), Tok::Punct("("), ..] = rest
            && matches!(n.as_str(), "if" | "while" | "switch")
        {
            let close = closing(rest, 1)?;
            let value = read(rest.get(2..close)?)?;
            all.push(if n == "switch" {
                Read(word, Role::Value, value)
            } else {
                let not = |x: Ast| Ast::Un(Un::LogNot, Box::new(x));
                Read(CTy::int(8, false), Role::Value, not(not(value)))
            });
            rest = rest.get(close + 1..)?;
        }
        match rest {
            [] | [Tok::Punct("{" | ";")] => {}
            [Tok::Name(n), ..] if matches!(n.as_str(), "goto" | "break" | "continue") => {}
            [Tok::Name(n), Tok::Punct(";")] if n == "return" => {}
            [Tok::Name(n), value @ .., Tok::Punct(";")] if n == "return" => {
                let ty = self.types.get(RESULT).unwrap_or(&word);
                all.push(Read(*ty, Role::Value, read(value)?));
            }
            [statement @ .., Tok::Punct(";")] => {
                let e = read(statement)?;
                let Ast::Assign(op, place, value) = e else {
                    all.push(Read(word, Role::Value, e));
                    return Some(all);
                };
                let by = |types: &Types| Side::of(self.line, types).typed(&place);
                let now = by(&self.line.now)?;
                let last = by(&self.line.last).filter(|last| {
                    matches!(*place, Ast::Name(_) | Ast::Arrow(..))
                        && matches!((last.ptr, last.base), (0, Base::Int(..)))
                        && last.bits(64) < now.bits(64)
                });
                let wider = self.typed(&place);
                let wider = wider.filter(|own| own.bits(64) > now.bits(64));
                let ty = wider.or(last).unwrap_or(now);
                let value = match op {
                    Some(op) => Ast::Bin(op, place.clone(), value),
                    None => *value,
                };
                all.push(Read(ty, Role::Value, value));
                if let Ast::Name(name) = *place {
                    self.target = Some(name);
                } else {
                    all.push(Read(word, Role::Address, Ast::Un(Un::Addr, place)));
                }
            }
            _ => return None,
        }
        (!all.is_empty()).then_some(all)
    }
}

/// Returns the words that hold a value both types have: a clean one, and one
/// with [`JUNK`] above the new type's bits when the old is wider.
///
/// # Arguments
///
/// * `types` - The types before and after.
/// * `edge` - The value of an integer.
/// * `k` - The place of a float's value in [`FLOAT_EDGES`].
fn words(types: [CTy; 2], edge: u64, k: usize) -> (u64, u64) {
    let [was, now] = types.map(|ty| ty.bits(64).unwrap_or(64));
    let narrow = types[usize::from(now <= was)];
    let bits = was.min(now);
    let v = narrow.float().map_or(edge, |bits| {
        float_bits(FLOAT_EDGES[k % FLOAT_EDGES.len()], bits)
    });
    let clean = cut(v, bits, narrow.signed());
    let kept = cut(u64::MAX, bits, false);
    let dirty = (clean & kept) | (JUNK & !kept);
    (clean, if was > now { dirty } else { clean })
}

/// The image the parts run on: one `ret`, an analysis that finds nothing,
/// and no names.
pub(super) struct Bench(pub(super) Program, pub(super) Analysis, Overlay);

impl Bench {
    /// Builds the image.
    pub(super) fn new() -> Self {
        let program = Program::raw_x64(&[0xc3]);
        Self(program, Analysis::default(), Overlay::default())
    }

    /// Compares one expression of the two lines and leaves its operands for
    /// later, `None` when it cannot be compared.
    ///
    /// Both run on the same values: every pair for two parameters, a fixed
    /// rotation of the values for more. A run that gives the old one no value
    /// (a division by zero) says nothing, one that gives only the new one none
    /// is a difference.
    ///
    /// # Arguments
    ///
    /// * `(was, now)` - The expression before and after, whose reading is the
    ///   one that counts.
    /// * `(line, target)` - The line it is of and the name it sets.
    /// * `lossy` - The names a value was cut to fit, which receives the target
    ///   when its value is.
    /// * `todo` - Receives the operands of what the expression takes.
    fn compare(
        &self,
        (was, now): &Part,
        (line, target): (&Retyped, Option<&str>),
        lossy: &mut BTreeSet<String>,
        todo: &mut Vec<Part>,
    ) -> Option<Verdict> {
        let (mut before, mut after) = (Side::of(line, &line.was), Side::of(line, &line.now));
        let (old, new) = (before.lifted(&was.2)?, after.lifted(&now.2)?);
        let word = CTy::int(line.word, false);
        let scalar = |ty: CTy| if ty.is_ptr() { word } else { ty };
        let mut slots: Vec<(String, [CTy; 2])> = Vec::new();
        for ((what, was, old), (other, now, new)) in paired(before.taken, after.taken)? {
            if what != other {
                return other.contains(PAST).then_some(Verdict::Differs(other));
            }
            todo.extend(paired(old, new)?);
            let size = |ty: CTy| ty.pointee().and_then(|ty| ty.size(line.word));
            let narrowed = size(now).is_some_and(|now| size(was) > Some(now));
            if what.starts_with('&') && narrowed || what.starts_with("&*") && size(was) != size(now)
            {
                return Some(Verdict::Escapes);
            }
            let bytes = what.starts_with('&') || is_param_name(&what);
            let kept = |ty: CTy| if bytes { scalar(ty) } else { ty };
            slots.push((what, [was, now].map(kept)));
        }
        let (own, kept) = (scalar(was.0), scalar(now.0));
        let cuts = matches!((own.base, kept.base), (Base::Int(a, _), Base::Int(b, _)) if a > b);
        let wide = if cuts { own } else { kept };
        let sized = |ty: &CTy| ty.bits(64).is_some();
        if !sized(&kept) || !slots.iter().flat_map(|(_, types)| types).all(sized) {
            return None;
        }
        if old == new && wide == kept && slots.iter().all(|(_, [was, now])| was == now) {
            return Some(Verdict::Agrees);
        }
        let script = |side: usize, result: CTy, value: Ast| {
            let params = slots.iter().enumerate();
            let params: Vec<String> = params
                .map(|(k, (_, types))| format!("{}n{k}", type_name(types[side])))
                .collect();
            let (result, params) = (type_name(result), params.join(", "));
            let text = format!("// signature: {result}f({params})\n\nreturn 0;\n");
            let read = Script::read(&self.0, &self.1, &self.2, 0x1000, &text);
            Some(read.ok()?.returning(value))
        };
        let (old, new) = (script(0, wide, old)?, script(1, kept, new)?);
        let run = |script: &Script<'_>, args: &[u64], bits| {
            let end = script.run(args, &[], BUDGET).map(|r| r.end);
            if let Some(End::Returned(Some(value))) = end {
                return Ok(cut(value, bits, false));
            }
            Err(format!("{end:?}"))
        };
        let [bits, all] = [kept, wide].map(|ty| ty.bits(64).unwrap_or(64));
        let mut constants = after.constants;
        constants.truncate(CONSTANTS_MAX);
        let constants = constants.iter().map(|k| (JUNK << 32) | cut(*k, 32, false));
        let edges: Vec<u64> = EDGES.into_iter().chain(HIGH).chain(constants).collect();
        let n = edges.len();
        let mut found = None;
        for k in 0..n.pow(u32::try_from(slots.len().min(2)).unwrap_or(2)) {
            let at = |i: usize| match i {
                0 => k % n,
                _ => (k / n + (i - 1) * (k % n)) % n,
            };
            let drawn = slots.iter().enumerate();
            let (clean, dirty): (Vec<u64>, Vec<u64>) = drawn
                .map(|(i, (_, types))| words(*types, edges[at(i)], at(i)))
                .unzip();
            let Ok(whole) = run(&old, &clean, all) else {
                continue;
            };
            let was = cut(whole, bits, false);
            let value = run(&new, &clean, bits);
            if value != Ok(was) {
                let became = value.map_or_else(|end| end, |v| format!("{v:#x}"));
                let named = slots.iter().zip(&clean);
                let values = named.map(|((what, _), v)| format!("{what} = {v:#x}"));
                let became = format!("{was:#x} became {became}");
                let values: Vec<String> = values.chain([became]).collect();
                return Some(Verdict::Differs(values.join(", ")));
            }
            let lost = dirty != clean && run(&old, &dirty, bits) != Ok(was);
            let held = slots.iter().zip(clean.iter().zip(&dirty));
            let held =
                held.map(|((what, _), (v, high))| if lossy.contains(what) { *high } else { *v });
            let held = run(&old, &held.collect::<Vec<_>>(), all);
            let fits = |v: u64| cut(cut(v, bits, kept.signed()), all, false) == v;
            let cuts = !fits(whole) || held.as_ref().is_ok_and(|v| !fits(*v));
            if cuts && let Some(name) = target {
                lossy.insert(name.to_owned());
            }
            let misread = held.map(|v| cut(v, bits, false)) != Ok(was);
            let verdict = match now.1 {
                Role::Address if lost => Verdict::Cut,
                Role::Value if misread => Verdict::CutRead,
                Role::Value if lost => Verdict::Above,
                Role::Value if cuts => Verdict::CutValue,
                Role::Value | Role::Address => Verdict::Agrees,
            };
            found = found.max(Some(verdict));
        }
        found
    }

    /// Checks a retyped line against the line before it and returns the
    /// worst verdict of its parts.
    ///
    /// # Arguments
    ///
    /// * `line` - The line.
    /// * `lossy` - The names a value was cut to fit in the function's lines so
    ///   far, which receives the one this line sets.
    pub(super) fn check(&self, line: &Retyped, lossy: &mut BTreeSet<String>) -> Verdict {
        let Some(new) = &line.new else {
            return Verdict::Regrown;
        };
        let old = Side::of(line, &line.was).reads(&line.old);
        let mut after = Side::of(line, &line.now);
        let new = after.reads(new);
        let of = (line, after.target.as_deref());
        let Some(mut todo) = old.zip(new).and_then(|(old, new)| paired(old, new)) else {
            return Verdict::Unknown;
        };
        let mut worst = Verdict::Agrees;
        while let Some(part) = todo.pop() {
            let found = self.compare(&part, of, lossy, &mut todo);
            worst = worst.max(found.unwrap_or(Verdict::Unknown));
        }
        worst
    }
}

/// Pairs what two lines hold, `None` when one holds more.
///
/// # Arguments
///
/// * `old` - That of the line before.
/// * `new` - That of the line after.
fn paired<T>(old: Vec<T>, new: Vec<T>) -> Option<Vec<(T, T)>> {
    (old.len() == new.len()).then(|| old.into_iter().zip(new).collect())
}
