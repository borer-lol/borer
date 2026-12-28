//! Whether a line keeps its value when a mask or a cast of it goes.
//!
//! The text computes on `a1 & 0xffffffff` in the machine's 64 bits, where C
//! computes on a `uint32_t a1` in 32. The line is read once and valued both
//! ways at the same time ([`Both`]), by the rules of
//! [`conversions`](super::conversions). Where a reader takes more bits than
//! the two agree on, the value is cast. That reader is a target, a result, an
//! argument, an address, a `>>`, a quotient or a compare.

use std::cell::{LazyCell, OnceCell};
use std::ops::Range;

use super::callees::Callees;
use super::conversions::{
    ALL_BITS, COUNT_BITS, INT, INT_BITS, Typed, UINT, agreeing, computed_in, exact, moved,
    overflows, result, type_of,
};
use super::ctext::{Ast, Base, Bin, CTy, Clause, Tok, Un, clauses, expression, split_top, tokens};
use super::data_model::DataModel;
use super::expr::mask_bits;
use super::helper::{Helper, Operands, Yields};
use super::interp::header::{self, RESULT, Types};
use super::line::{is_ident, is_ident_char, is_param_name, opening_paren, word_positions};
use super::masks::{is_argument, level_open, whole_value};
use super::signature::{parameter, printed};
use super::types::{is_declaration, needs_parens};
use super::vars::is_var_name;

/// The longest line read, in bytes: each mask of one values it again.
pub(super) const LINE_MAX: usize = 4096;
/// The most masks and casts of a line that are decided.
const CUTS_MAX: usize = 64;

/// The types a function's text gives its names, its header read when the first
/// one is asked for: most functions hold no line that asks.
#[derive(Debug)]
pub(super) struct Declared<'p> {
    /// The machine word in bits.
    pub(super) word: u8,
    /// What the names of the types mean.
    model: DataModel<'p>,
    /// The header, a blank line last.
    head: String,
    /// The names retyped before the header was read, each with its type.
    retyped: Vec<(String, String)>,
    /// What the header gives.
    given: OnceCell<Given>,
    /// Whether the header reads, found without its types where it is plain.
    reads: OnceCell<bool>,
}

/// The types a header gives, and those its names took since.
#[derive(Debug)]
struct Given {
    /// The types, a `long` one of 32 bits; `None` where the header does not
    /// read.
    types: Option<Types>,
    /// The types of 64 bits that 64-bit text may have instead: a `long`'s, for
    /// Windows has the narrow one and every other system the wide one, and those
    /// of a parameter and a result whose width the file does not settle.
    long: Types,
}

/// Returns a declaration with each `long` in it spelled as one of 64 bits, or
/// `None` where it has none or the machine word is narrower.
///
/// # Arguments
///
/// * `text` - The declaration, or a whole header.
/// * `word` - The machine word in bits.
fn with_wide_long(text: &str, word: u8) -> Option<String> {
    let longs = word_positions(text, "long");
    if word < ALL_BITS || longs.is_empty() {
        return None;
    }
    let mut wide = text.to_owned();
    for at in longs.into_iter().rev() {
        wide.insert_str(at, "long ");
    }
    Some(wide)
}

impl<'p> Declared<'p> {
    /// Takes a function's header: the lines before the first blank one, or in
    /// a text without one its leading notes and declarations.
    ///
    /// # Arguments
    ///
    /// * `lines` - The function, header first.
    /// * `model` - What the names of the types mean.
    pub(super) fn read(lines: &[String], model: DataModel<'p>) -> Self {
        let leads = |l: &&String| l.starts_with("//") || is_declaration(l);
        let end = lines.iter().position(|l| l.trim().is_empty());
        let end = end.unwrap_or_else(|| lines.iter().take_while(leads).count());
        let head = lines.get(..end).unwrap_or_default();
        Self {
            word: model.word,
            model,
            head: head.join("\n") + "\n\n",
            retyped: Vec::new(),
            given: OnceCell::new(),
            reads: OnceCell::new(),
        }
    }

    /// Tells whether the header reads.
    ///
    /// It does not where a declaration holds a character no token starts with,
    /// or a literal that does not read. One of names, `*`, `,`, `;` and short
    /// decimal array lengths alone holds neither, so a header of these is not
    /// read for the answer.
    fn reads(&self) -> bool {
        let plain = |line: &str| {
            let code = line.split_once("//").map_or(line, |(code, _)| code);
            code.split([' ', ',', ';', '*', '[', ']']).all(|word| {
                let number = word.starts_with(|c: char| c.is_ascii_digit());
                word.is_empty() || is_ident(word) && !number || is_short_decimal(word)
            })
        };
        let read = || self.head.lines().all(plain) || self.given().types.is_some();
        *self.reads.get_or_init(read)
    }

    /// Returns the types, reading the header the first time.
    fn given(&self) -> &Given {
        self.given.get_or_init(|| {
            let mut given = Given::read(&self.head, self.model);
            for (name, ty) in &self.retyped {
                given.retype(name, ty, self.word);
            }
            given
        })
    }

    /// Takes the type the text gives a name from here on.
    ///
    /// # Arguments
    ///
    /// * `name` - The name.
    /// * `ty` - Its type.
    pub(super) fn retype(&mut self, name: &str, ty: &str) {
        match self.given.get_mut() {
            Some(given) => given.retype(name, ty, self.word),
            None => self.retyped.push((name.to_owned(), ty.to_owned())),
        }
    }

    /// Returns the type the text states for a name, or `None` when it states
    /// none.
    ///
    /// # Arguments
    ///
    /// * `name` - The name.
    /// * `long` - The bits a `long` has.
    fn stated(&self, name: &str, long: u8) -> Option<CTy> {
        let given = self.given();
        let wide = given.long.get(name).filter(|_| long == ALL_BITS);
        wide.or_else(|| given.types.as_ref()?.get(name)).copied()
    }

    /// Returns the type of a name, of a `base->field` or of the result, or
    /// `None` when the text gives none. A parameter it does not declare is a
    /// machine word.
    ///
    /// # Arguments
    ///
    /// * `name` - The name.
    /// * `long` - The bits a `long` has.
    pub(super) fn of(&self, name: &str, long: u8) -> Option<CTy> {
        let global = || header::global_name(name).map(|(_, ty)| ty);
        let word = || is_param_name(name).then(|| CTy::int(self.word, false));
        self.stated(name, long).or_else(global).or_else(word)
    }

    /// Returns the type C gives an expression of the text ([`type_of`]).
    ///
    /// # Arguments
    ///
    /// * `e` - The expression.
    /// * `long` - The bits a `long` has.
    fn typed(&self, e: &Ast, long: u8) -> Option<CTy> {
        let named = |name: &str, field: Option<&str>| match field {
            Some(field) => self.of(&format!("{name}->{field}"), long),
            None => self.of(name, long),
        };
        type_of(e, self.word, &named)
    }

    /// Returns the integer type of at most 32 bits C may give an expression, or
    /// `None` for any other type and one the text does not say.
    ///
    /// A type whose width the file does not settle is taken as the narrow one.
    ///
    /// # Arguments
    ///
    /// * `e` - The expression.
    pub(super) fn narrow_type(&self, e: &Ast) -> Option<CTy> {
        self.typed(e, 32).filter(|ty| is_narrow(*ty))
    }

    /// Reads an expression, or returns `None` when it does not read.
    ///
    /// # Arguments
    ///
    /// * `text` - The expression.
    pub(super) fn expression(&self, text: &str) -> Option<Ast> {
        let is_value = |n: &str| self.of(n, ALL_BITS).is_some();
        expression(&tokens(text).ok()?, &is_value, self.word).ok()
    }

    /// Tells whether the text declares a name an integer of at most 32 bits on
    /// every system ([`Declared::fits`]).
    ///
    /// # Arguments
    ///
    /// * `name` - The name.
    pub(super) fn narrow(&self, name: &str) -> bool {
        self.fits(name, 32)
    }

    /// Tells whether the text declares a name, or [`RESULT`], an integer of at
    /// most some bits on every system: a `long` of 64-bit text has 64.
    ///
    /// # Arguments
    ///
    /// * `name` - The name.
    /// * `most` - The bits.
    pub(super) fn fits(&self, name: &str, most: u8) -> bool {
        let ty = self.stated(name, ALL_BITS);
        ty.is_some_and(|ty| is_integer_within(ty, most))
    }

    /// Tells whether the text declares a name a `uint32_t`, a pointer to one or
    /// an array of them.
    ///
    /// # Arguments
    ///
    /// * `name` - The name.
    pub(super) fn holds_uint(&self, name: &str) -> bool {
        let ty = self.stated(name, ALL_BITS);
        ty.is_some_and(|ty| ty.base == UINT.base)
    }

    /// Returns the signed integer type the text states for a name, or `None`
    /// for any other and for a `long` whose width the system decides.
    ///
    /// # Arguments
    ///
    /// * `name` - The name.
    pub(super) fn signed(&self, name: &str) -> Option<CTy> {
        let ty = self.stated(name, ALL_BITS)?;
        (ty.signed() && self.stated(name, INT_BITS) == Some(ty)).then_some(ty)
    }
}

impl Given {
    /// Reads the types off a header, a parameter's and the result's by the
    /// file's typedefs and data model where they settle it, and at both widths
    /// where they do not, as a run reads them at the wide one
    /// ([`DataModel::run_type`]).
    ///
    /// # Arguments
    ///
    /// * `head` - The header, a blank line last.
    /// * `model` - What the names of the types mean.
    fn read(head: &str, model: DataModel<'_>) -> Self {
        let types = header::types(head, model).ok();
        let long = types.as_ref().and_then(|types| {
            let mut long = header::types(&with_wide_long(head, model.word)?, model).ok()?;
            long.retain(|name, ty| types.get(name) != Some(&*ty));
            Some(long)
        });
        let mut long = long.unwrap_or_default();
        if let (Some(types), Ok(signature)) = (&types, printed(head, model.word)) {
            let run = signature.run_by(head, model);
            let ret = run.ret.map(|ty| (RESULT.to_owned(), ty));
            for (name, ty) in run.params.into_iter().chain(ret) {
                if types.get(&name) == Some(&ty) {
                    long.remove(&name);
                } else {
                    long.insert(name, ty);
                }
            }
        }
        Self { types, long }
    }

    /// Takes the type the text gives a name from here on.
    ///
    /// # Arguments
    ///
    /// * `name` - The name.
    /// * `ty` - Its type.
    /// * `word` - The machine word in bits.
    fn retype(&mut self, name: &str, ty: &str, word: u8) {
        let read = |text: &str| {
            let toks = tokens(text).unwrap_or_default();
            parameter(&toks, word).map(|(_, ty)| (name.to_owned(), ty))
        };
        let declaration = format!("{ty} {name}");
        self.long.remove(name);
        if let Some(types) = &mut self.types {
            types.extend(read(&declaration));
            let wide = with_wide_long(&declaration, word);
            self.long.extend(wide.and_then(|text| read(&text)));
        }
    }
}

/// Tells whether a type is an integer of at most 32 bits.
///
/// # Arguments
///
/// * `ty` - The type.
pub(super) fn is_narrow(ty: CTy) -> bool {
    is_integer_within(ty, 32)
}

/// Tells whether a type is an integer of at most some bits.
///
/// # Arguments
///
/// * `ty` - The type.
/// * `most` - The bits.
fn is_integer_within(ty: CTy, most: u8) -> bool {
    !ty.is_ptr() && matches!(ty.base, Base::Int(bits, _) if bits <= most)
}

/// Tells whether a word is a decimal number that fits 64 bits whatever its
/// digits, without the leading zero of an octal one.
///
/// # Arguments
///
/// * `word` - The word.
fn is_short_decimal(word: &str) -> bool {
    const DIGITS_MAX: usize = 18;
    let digits = word.bytes().all(|b| b.is_ascii_digit());
    digits && (1..=DIGITS_MAX).contains(&word.len()) && (word == "0" || !word.starts_with('0'))
}

/// Returns the name a text ends in, empty when it ends in none.
///
/// # Arguments
///
/// * `text` - The text.
fn last_name(text: &str) -> &str {
    let mut words = text.rsplit(|c: char| !is_ident_char(c));
    words.next().unwrap_or("")
}

/// A type a [`Cut`] is cast back to.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Wide {
    /// `uint8_t`.
    Uint8,
    /// `uint16_t`.
    Uint16,
    /// `int32_t`.
    Int,
    /// `uint32_t`.
    Uint,
    /// `int64_t`.
    Int64,
    /// `uint64_t`.
    Uint64,
}

impl Wide {
    /// Returns the unsigned type of a machine word, `uint32_t` for one of 16
    /// bits.
    ///
    /// # Arguments
    ///
    /// * `bits` - The word in bits.
    pub(super) fn word(bits: u8) -> Self {
        if bits == ALL_BITS {
            Self::Uint64
        } else {
            Self::Uint
        }
    }

    /// Returns the unsigned type of a width.
    ///
    /// # Arguments
    ///
    /// * `bits` - 8, 16, 32 or 64.
    pub(super) fn unsigned(bits: u8) -> Self {
        match bits {
            8 => Self::Uint8,
            16 => Self::Uint16,
            _ => Self::word(bits),
        }
    }

    /// Returns the type.
    pub(super) fn ty(self) -> CTy {
        match self {
            Self::Uint8 => CTy::int(8, false),
            Self::Uint16 => CTy::int(16, false),
            Self::Int => INT,
            Self::Uint => UINT,
            Self::Int64 => CTy::int(ALL_BITS, true),
            Self::Uint64 => CTy::int(ALL_BITS, false),
        }
    }

    /// Returns the cast to it as the text spells it.
    pub(super) fn cast(self) -> &'static str {
        match self {
            Self::Uint8 => "(uint8_t)",
            Self::Uint16 => "(uint16_t)",
            Self::Int => "(int32_t)",
            Self::Uint => "(uint32_t)",
            Self::Int64 => "(int64_t)",
            Self::Uint64 => "(uint64_t)",
        }
    }
}

/// What a [`Cut`] is of.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Operand<'t> {
    /// A name, with the mask or the cast it loses if it has one.
    Name {
        /// The name.
        name: &'t str,
        /// Its narrow type.
        ty: CTy,
        /// The type the text reads it at: the one its mask or its cast gives,
        /// or the wider one the text took the name for.
        was: Wide,
    },
    /// A 32-bit mask of the value before it, which names something narrow the
    /// text took for a word.
    Group,
    /// A 32-bit mask of a value the text computed from the start in the type C
    /// gives it: where that is `unsigned int`, the mask changes nothing.
    Settled,
}

/// A read of a line that a narrow type may change: a mask or a cast that goes,
/// or a name that was a word.
#[derive(Debug, Clone)]
pub(super) struct Cut<'t> {
    /// The bytes it takes in the line: with the name for one of a name, and
    /// the mask alone for a 32-bit one of a group.
    pub(super) span: Range<usize>,
    /// What it is of.
    pub(super) operand: Operand<'t>,
}

impl Cut<'_> {
    /// Returns the cast its operand takes where C computes on it too narrowly.
    fn cast(&self) -> &'static str {
        match self.operand {
            Operand::Name { was, .. } => was.cast(),
            Operand::Group => Wide::Uint64.cast(),
            Operand::Settled => Wide::Uint.cast(),
        }
    }

    /// Tells whether C fills the bits a reader takes with the sign of a name
    /// the text reads as a narrower unsigned value.
    ///
    /// # Arguments
    ///
    /// * `taken` - The bits: the machine word, and those of an `int` for an
    ///   argument of a callee, which reads a parameter of its own width.
    fn widens(&self, taken: u8) -> bool {
        let Operand::Name { ty, was, .. } = self.operand else {
            return false;
        };
        let was = was.ty();
        ty.signed() && !was.signed() && was.bits(taken) < Some(taken)
    }
}

/// What becomes of a mask or a cast.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct Fate {
    /// The cast its operand takes, if a reader needs one.
    pub(super) cast: Option<&'static str>,
    /// The mask of a group stays: C does not compute the group as an
    /// `unsigned int`.
    pub(super) stays: bool,
}

/// Decides what becomes of the masks and casts of a line: [`judged`], or
/// [`unread`] where the line does not read.
///
/// Both leave every name that is [`handed_on`] without a cast, and the first
/// every one that is [`plainly_read`], so a line of such names is not read.
///
/// # Arguments
///
/// * `line` - The line.
/// * `cuts` - The masks and casts, in the line's order.
/// * `declared` - The function's types.
///
/// # Returns
///
/// One answer for each.
pub(super) fn fates(line: &str, cuts: &[Cut<'_>], declared: &Declared<'_>) -> Vec<Fate> {
    let bounded = cuts.len() <= CUTS_MAX && line.len() <= LINE_MAX;
    let callees = declared.model.callees;
    let handed = || {
        cuts.iter()
            .all(|cut| handed_on(line, cut, declared.word, callees))
    };
    if bounded && (handed() || plainly_read(line, cuts, declared)) {
        let bare = Fate {
            cast: None,
            stays: false,
        };
        return vec![bare; cuts.len()];
    }
    judged(line, cuts, declared).unwrap_or_else(|| unread(line, cuts, declared.word, callees))
}

/// Tells whether a line only hands a name on whole, which takes no cast
/// whether the line reads or not: an index, an argument, or the value of the
/// statement's `=`.
///
/// An index and a helper's argument are read as a machine word, and the two
/// values are the same in one unless C fills it with a sign ([`Cut::widens`]).
/// So is any other argument of less than 32 bits, and one of 32 is read as
/// that. An assignment may take more of a signed name: a float its sign, and in
/// 32-bit text a `uint64_t` the bits past the word. So there the name must be
/// read with the sign it has. The first argument of a helper may choose the
/// helper, and the operand of `return` is read at the result's type: neither
/// counts.
///
/// Parentheses open an argument list behind a name, a `]` or a group that is
/// neither a cast's type nor a name in more parentheses. A quote or a `/`
/// inside them may hide a bracket.
///
/// # Arguments
///
/// * `line` - The line.
/// * `cut` - The mask, the cast or the read.
/// * `word` - The machine word in bits.
/// * `callees` - The callees no declaration converts for ([`extended_for`]).
fn handed_on(line: &str, cut: &Cut<'_>, word: u8, callees: Option<&Callees>) -> bool {
    let Range { start, end } = cut.span;
    let head = line.get(..start).unwrap_or("");
    let tail = line.get(end..).unwrap_or("");
    let Operand::Name { ty, was, .. } = cut.operand else {
        return false;
    };
    if tail == ";" {
        let text = line.get(start..end).unwrap_or("");
        let signs = !ty.signed() || was.ty().signed();
        return signs && head.ends_with(" = ") && whole_value(line, start, text);
    }
    if head.ends_with('[') && tail.starts_with(']') {
        return !cut.widens(word);
    }
    if !is_argument(head, tail) || cut.widens(INT_BITS) {
        return false;
    }
    let Some((callee, before)) =
        level_open(line, start).and_then(|open| head.split_at_checked(open))
    else {
        return false;
    };
    if !before.starts_with('(') || before.contains(['"', '\'', '/']) {
        return false;
    }
    let name = last_name(callee);
    let read = || head.ends_with('(') || cut.widens(word);
    if name == "return" || read() && Helper::parse(name).is_some() {
        return false;
    }
    if extended_for(cut, name, callees) {
        return false;
    }
    let computed = |group: &str| {
        group.starts_with('*') || group.starts_with('(') && !group.trim_end().ends_with(')')
    };
    let called = |lead: &str| {
        let open = opening_paren(callee, lead.len());
        let group = open.and_then(|open| lead.get(open + 1..));
        group.is_some_and(computed) && needs_parens(callee)
    };
    !name.is_empty() || callee.ends_with(']') || callee.strip_suffix(')').is_some_and(called)
}

/// Tells whether a call hands a sign extension of a name to a callee that no
/// declaration converts for: without the cast C passes the narrow name.
///
/// # Arguments
///
/// * `cut` - The mask, the cast or the read, an argument of the call.
/// * `callee` - The callee's last name.
/// * `callees` - The callees no declaration converts for.
fn extended_for(cut: &Cut<'_>, callee: &str, callees: Option<&Callees>) -> bool {
    let Operand::Name { ty, was, .. } = cut.operand else {
        return false;
    };
    let extended = ty.signed() && was == Wide::Int64;
    extended && callees.is_some_and(|callees| callees.lists(callee))
}

/// Tells whether a line that reads takes no cast because all it does with the
/// names is `return` one, or test them and compare them with a literal.
///
/// A `return` takes a name whole when its sign is the one the text read it
/// with. A test takes nothing past a name's own bits. In a compare the text's
/// type and C's both hold an unsigned name and the literal, so the two order
/// and match alike. A signed name below zero matches no literal of at most 31
/// bits in either, and is ordered alike where both types are signed.
///
/// # Arguments
///
/// * `line` - The line.
/// * `cuts` - The masks and casts, in the line's order, at least one.
/// * `declared` - The function's types.
fn plainly_read(line: &str, cuts: &[Cut<'_>], declared: &Declared<'_>) -> bool {
    let returned = || {
        let [cut] = cuts else {
            return false;
        };
        let Operand::Name { name, ty, was } = cut.operand else {
            return false;
        };
        is_variable(name)
            && line.get(cut.span.end..) == Some(";")
            && (line.get(..cut.span.start)).is_some_and(|head| head.trim_start() == "return ")
            && (!ty.signed() || was.ty().signed())
    };
    (returned() || only_tested(line, cuts)) && declared.reads()
}

/// Tells whether a line is one `if` or `while` whose test joins names and
/// compares of a name with a literal, which C decides as the text did
/// ([`plainly_read`]).
///
/// # Arguments
///
/// * `line` - The line.
/// * `cuts` - The masks and casts, in the line's order.
fn only_tested(line: &str, cuts: &[Cut<'_>]) -> bool {
    const LEADS: [&str; 5] = ["if (", "while (", "} while (", "else if (", "} else if ("];
    let code = line.trim_start();
    let test = LEADS.iter().find_map(|lead| code.strip_prefix(lead));
    let Some(test) =
        test.and_then(|test| test.strip_suffix(") {").or_else(|| test.strip_suffix(");")))
    else {
        return false;
    };
    let mut at = line.len() - code.len() + code.find('(').map_or(0, |open| open + 1);
    let mut cuts = cuts.iter().peekable();
    for part in test.split(" && ").flat_map(|part| part.split(" || ")) {
        let (from, to) = (at, at + part.len());
        at = to + " && ".len();
        let Some(cut) = cuts.next_if(|cut| cut.span.start < to) else {
            let (name, compare) = part.split_at(part.find(' ').unwrap_or(part.len()));
            if is_variable(name) && (compare.is_empty() || literal_compared(compare).is_some()) {
                continue;
            }
            return false;
        };
        let Range { start, end } = cut.span;
        let held = line.get(from..start) == Some("(");
        let tail = line.get(end..to);
        let compare = if held {
            tail.and_then(|tail| tail.strip_prefix(')'))
        } else {
            tail
        };
        let whole = held || start == from;
        if !whole || !compare.is_some_and(|compare| alike(cut, compare)) {
            return false;
        }
    }
    cuts.next().is_none()
}

/// Tells whether C decides a test of a name as the text did, alone or in a
/// compare with a literal ([`plainly_read`]).
///
/// A signed name read as a `uint32_t` is one of 32 bits, or 32 are the machine
/// word, so no literal of an `int` tells the two apart. One read as a
/// `uint8_t` or a `uint16_t` may be such a literal in one of them alone.
///
/// # Arguments
///
/// * `cut` - The mask, the cast or the read of the name.
/// * `compare` - What follows the name: nothing, or ` == 0x5`.
fn alike(cut: &Cut<'_>, compare: &str) -> bool {
    let Operand::Name { name, ty, was } = cut.operand else {
        return false;
    };
    let compared = literal_compared(compare);
    let agrees = match compared {
        None => compare.is_empty(),
        Some((op, literal)) => {
            let ordered = !matches!(op, "==" | "!=");
            let short = matches!(was, Wide::Uint8 | Wide::Uint16);
            !ty.signed() || literal == INT && !short && (!ordered || was.ty().signed())
        }
    };
    agrees && is_variable(name)
}

/// Returns the operator and the literal's type of ` op literal`, or `None` for
/// any other text.
///
/// # Arguments
///
/// * `text` - The text after the left operand.
fn literal_compared(text: &str) -> Option<(&str, CTy)> {
    let (op, literal) = text.strip_prefix(' ')?.split_once(' ')?;
    let digits = literal.starts_with(|c: char| c.is_ascii_digit())
        && literal.bytes().all(|b| b.is_ascii_alphanumeric());
    if !digits || !matches!(op, "==" | "!=" | "<" | "<=" | ">" | ">=") {
        return None;
    }
    match tokens(literal).ok()?.as_slice() {
        [Tok::Int(_, ty)] => Some((op, *ty)),
        _ => None,
    }
}

/// Tells whether a word is a name the text gives a parameter, a register's
/// variable or a stack slot, which spells no type and no keyword.
///
/// # Arguments
///
/// * `word` - The word.
fn is_variable(word: &str) -> bool {
    is_param_name(word) || is_var_name(word) || word.starts_with("local_") && is_ident(word)
}

/// Decides what becomes of the masks and casts of a line that does not read.
///
/// A group is left as it is, and a name is cast unless it is handed on whole,
/// to a call, a target or an index, or C promotes it to the type it was read
/// at. A helper's first argument is always cast: its type may choose the helper.
/// So is a sign extension no declaration converts for ([`extended_for`]), and a
/// name whose sign would fill what reads it ([`Cut::widens`]).
///
/// # Arguments
///
/// * `line` - The line, of any length: it is scanned once.
/// * `cuts` - The masks and casts, in the line's order.
/// * `word` - The machine word in bits.
/// * `callees` - The callees no declaration converts for.
///
/// # Returns
///
/// One answer for each.
fn unread(line: &str, cuts: &[Cut<'_>], word: u8, callees: Option<&Callees>) -> Vec<Fate> {
    let mut levels: Vec<(usize, Option<bool>)> = Vec::new();
    let mut from = 0;
    let fate = |cut: &Cut<'_>| {
        let Range { start, end } = cut.span;
        for (at, c) in line.get(from..start).unwrap_or("").char_indices() {
            match c {
                '(' | '[' => levels.push((from + at, None)),
                ')' | ']' => {
                    levels.pop();
                }
                _ => {}
            }
        }
        from = from.max(start);
        let head = line.get(..start).unwrap_or("");
        let tail = line.get(end..).unwrap_or("");
        let callee = levels.last().and_then(|&(open, _)| line.get(..open));
        let callee = callee.map_or("", last_name);
        let extended = extended_for(cut, callee, callees);
        let helper = Helper::parse(callee).is_some();
        let taken = if is_argument(head, tail) && !helper {
            INT_BITS
        } else {
            word
        };
        let mut whole = || {
            if head.ends_with('[') && tail.starts_with(']') {
                return true;
            }
            if !is_argument(head, tail) {
                return tail == ";" && whole_value(line, start, line.get(start..end).unwrap_or(""));
            }
            levels.last_mut().is_some_and(|(open, called)| {
                *called.get_or_insert_with(|| line.get(..*open).is_some_and(needs_parens))
            })
        };
        let chooses = helper && head.ends_with('(');
        let cast = match cut.operand {
            Operand::Name { was, .. } => {
                chooses || extended || cut.widens(taken) || was != Wide::Int && !whole()
            }
            Operand::Group | Operand::Settled => false,
        };
        Fate {
            cast: cast.then(|| cut.cast()),
            stays: matches!(cut.operand, Operand::Group | Operand::Settled),
        }
    };
    cuts.iter().map(fate).collect()
}

/// Judges the masks and casts of a line by what its readers take.
///
/// The fewest that must be cast are, a group before the names in it and the
/// first of the line before the others. A reader no cast helps asks for none. A
/// `long` result is read at 64 bits, which misses all that 32 would. A `switch`
/// promotes its value before it compares it with the labels.
///
/// # Arguments
///
/// * `line` - The line.
/// * `cuts` - The masks and casts, in the line's order.
/// * `declared` - The function's types.
///
/// # Returns
///
/// One answer for each, or `None` when the line or the header does not read.
fn judged(line: &str, cuts: &[Cut<'_>], declared: &Declared<'_>) -> Option<Vec<Fate>> {
    let read = (1..=CUTS_MAX).contains(&cuts.len()) && line.len() <= LINE_MAX;
    if !read || declared.given().types.is_none() {
        return None;
    }
    let is_value = |n: &str| declared.of(n, ALL_BITS).is_some();
    let toks = marked_tokens(line, cuts)?;
    let returned = declared.of(RESULT, ALL_BITS);
    let returned = returned.unwrap_or(CTy::int(declared.word, false));
    let mut parts = Vec::new();
    for clause in clauses(&toks)? {
        let (test, reader, pieces) = match clause {
            Clause::Group(keyword, group) => (Some(keyword), None, split_top(group, ";")),
            Clause::Statement([Tok::Name(word), value @ ..]) if word == "return" => {
                (None, Some(returned), vec![value])
            }
            Clause::Statement(statement) => (None, None, vec![statement]),
        };
        for part in pieces.into_iter().flat_map(|piece| split_top(piece, ",")) {
            if (part.iter()).any(|t| matches!(t, Tok::Name(n) if marked(n).is_some())) {
                let e = expression(part, &is_value, declared.word).ok()?;
                let e = if test == Some("switch") {
                    Ast::Bin(Bin::Or, Box::new(e), Box::new(Ast::Int(0, INT)))
                } else {
                    e
                };
                let e = if test.is_some() {
                    Ast::Un(Un::LogNot, Box::new(e))
                } else {
                    e
                };
                parts.push((reader, e));
            }
        }
    }
    let mut cast = vec![false; cuts.len()];
    let mut line = Line {
        cuts,
        declared,
        bits: 32,
        result: UINT,
        masked: false,
        open: false,
        cast: Vec::new(),
        stays: cast.clone(),
        lost: Vec::new(),
    };
    let lost = line.losses(&parts, &cast);
    if lost.contains(&true) {
        let all = vec![true; cuts.len()];
        let least = line.losses(&parts, &all);
        let worse = |lost: &[bool]| {
            let mut both = lost.iter().zip(&least);
            both.any(|(lost, least)| *lost && !*least)
        };
        if worse(&lost) {
            cast = all;
            let mut order: Vec<usize> = (0..cuts.len()).rev().collect();
            order.sort_by_key(|&k| cuts.get(k).map(|cut| cut.operand == Operand::Group));
            for k in order {
                let mut fewer = cast.clone();
                if let Some(cast) = fewer.get_mut(k) {
                    *cast = false;
                }
                if !worse(&line.losses(&parts, &fewer)) {
                    cast = fewer;
                }
            }
        }
        line.losses(&parts, &cast);
    }
    let fate = |((cast, stays), cut): ((bool, bool), &Cut<'_>)| Fate {
        cast: cast.then(|| cut.cast()),
        stays,
    };
    Some(
        cast.into_iter()
            .zip(line.stays)
            .zip(cuts)
            .map(fate)
            .collect(),
    )
}

/// Returns the tokens of a line with each mask and cast being decided as an
/// `&` with its place among them ([`marked`]).
///
/// # Arguments
///
/// * `line` - The line.
/// * `cuts` - The masks and casts, in the line's order.
fn marked_tokens(line: &str, cuts: &[Cut<'_>]) -> Option<Vec<Tok>> {
    let mut toks = Vec::new();
    let mut from = 0;
    for (k, cut) in cuts.iter().enumerate() {
        toks.extend(tokens(line.get(from..cut.span.start)?).ok()?);
        let masked = [Tok::Punct("&"), Tok::Name(k.to_string())];
        match cut.operand {
            Operand::Name { name, .. } => {
                toks.extend([Tok::Punct("("), Tok::Name(name.to_owned())]);
                toks.extend(masked);
                toks.push(Tok::Punct(")"));
            }
            Operand::Group | Operand::Settled => toks.extend(masked),
        }
        from = cut.span.end;
    }
    toks.extend(tokens(line.get(from..)?).ok()?);
    Some(toks)
}

/// Returns the place among the cuts of the one a name stands for: no name of
/// the text starts with a digit.
///
/// # Arguments
///
/// * `name` - The name.
fn marked(name: &str) -> Option<usize> {
    name.parse().ok()
}

/// A value of a line as the text with its masks gives it, and as C gives it
/// without them.
#[derive(Debug, Clone, Copy)]
struct Both {
    /// The type of the first.
    was: CTy,
    /// The second.
    now: Typed,
    /// On how many low bits the two are the same: [`ALL_BITS`] when they
    /// extend to the same 64 bits, 0 when nothing is known.
    same: u8,
    /// The second in the range it has before any type wraps it.
    exact: Typed,
}

impl Both {
    /// Returns a value no mask is part of.
    ///
    /// # Arguments
    ///
    /// * `value` - The value.
    fn of(value: Typed) -> Self {
        Self {
            was: value.ty,
            now: value,
            same: ALL_BITS,
            exact: value,
        }
    }

    /// Tells whether both are the same number, as a float takes them.
    fn equal(self) -> bool {
        self.same == ALL_BITS && (!self.now.negative || self.was.signed())
    }

    /// Tells whether the text sign-extends the value to 64 bits where C now
    /// takes an `int`.
    fn extended(self) -> bool {
        self.was == Wide::Int64.ty() && self.now.ty.promote(ALL_BITS) == INT
    }

    /// Tells whether the text reads any value of a signed type as the unsigned
    /// one of its width.
    ///
    /// # Arguments
    ///
    /// * `bits` - The width.
    fn unsigned(self, bits: u8) -> bool {
        self.was == CTy::int(bits, false) && self.now == Typed::whole(CTy::int(bits, true))
    }

    /// Tells whether this value equals the other exactly where it does in the
    /// text: the other is below the sign bit this one is read unsigned past.
    ///
    /// # Arguments
    ///
    /// * `other` - The other operand.
    fn matches(self, other: Self) -> bool {
        let below = |bits: u8| self.unsigned(bits) && !other.now.past(bits - 1);
        other.same == ALL_BITS && [8, 16, 32, ALL_BITS].into_iter().any(below)
    }

    /// Tells whether an `&` with this value takes only bits the other operand
    /// has the same both ways.
    ///
    /// # Arguments
    ///
    /// * `other` - The other operand.
    fn covers(self, other: Self) -> bool {
        self.same == ALL_BITS && !self.now.past(other.same)
    }
}

/// A line whose masks and casts are being decided.
#[derive(Debug)]
struct Line<'t> {
    /// The masks and casts.
    cuts: &'t [Cut<'t>],
    /// The function's types.
    declared: &'t Declared<'t>,
    /// The bits this reading takes for a `long` and for a value the text does
    /// not type.
    bits: u8,
    /// The type it takes for what an unknown callee returns, and under a mask
    /// for any value the text does not type.
    result: CTy,
    /// Whether the value being read is under a 32-bit mask.
    masked: bool,
    /// Whether it took either: one that did not is the same as any other.
    open: bool,
    /// Whether each mask or cast becomes a cast in this reading.
    cast: Vec<bool>,
    /// Whether each mask had to stay in this reading.
    stays: Vec<bool>,
    /// Whether each reader so far takes a bit the two values differ in.
    lost: Vec<bool>,
}

impl Line<'_> {
    /// Returns whether each reader of the line misses the value it took.
    ///
    /// A call, a field without a layout line, an undeclared name and a `long`
    /// may have 32 bits or 64, so 64-bit text is read at both. A callee may
    /// return a signed type of either width too, and so may a masked field have
    /// one. A line with none of these gives the same answer in every reading, so
    /// one is enough. Whether it has one does not depend on `cast`, so all calls
    /// note the same readers.
    ///
    /// # Arguments
    ///
    /// * `parts` - The line's expressions, each with the type it is read at if
    ///   something beside the expression itself reads it.
    /// * `cast` - Whether each mask or cast becomes a cast.
    fn losses(&mut self, parts: &[(Option<CTy>, Ast)], cast: &[bool]) -> Vec<bool> {
        cast.clone_into(&mut self.cast);
        let word = self.declared.word;
        self.stays.fill(false);
        self.open = false;
        let wide = |signed: bool| (ALL_BITS, CTy::int(ALL_BITS, signed));
        let readings = [(32, UINT), (32, INT), wide(false), wide(true)];
        for (bits, result) in readings.into_iter().filter(|&(bits, _)| bits <= word) {
            self.bits = bits;
            self.result = result;
            for (reader, e) in parts {
                let value = self.value(e);
                if let Some(ty) = reader {
                    self.take(value, *ty);
                }
            }
            if !self.open {
                break;
            }
        }
        std::mem::take(&mut self.lost)
    }

    /// Returns the unsigned machine word.
    fn word(&self) -> CTy {
        CTy::int(self.declared.word, false)
    }

    /// Returns any value of the type C gives an expression.
    ///
    /// One the text does not type may be signed: `a1->kind` reads an `enum` or
    /// a `LONG` that only a declaration elsewhere types. That matters under a
    /// mask, which has to stay over an `int`. Anywhere else the text read it as
    /// unsigned, with the masks and without them.
    ///
    /// # Arguments
    ///
    /// * `e` - The expression.
    fn typed(&mut self, e: &Ast) -> Typed {
        let ty = self.declared.typed(e, self.bits).map(|ty| self.known(ty));
        self.open |= ty.is_none() || !self.declared.given().long.is_empty();
        let untyped = if self.masked {
            self.result
        } else {
            CTy::int(self.bits, false)
        };
        Typed::whole(ty.unwrap_or(untyped))
    }

    /// Returns the type a value of a type the text spells is read at.
    ///
    /// Of a type this reader does not know (`off64_t`, `ssize_t`) it has the
    /// name alone. That may be signed, or have 64 bits in 32-bit text too, so
    /// under a mask it is an `int64_t`, over which the mask stays.
    ///
    /// # Arguments
    ///
    /// * `ty` - The type.
    fn known(&self, ty: CTy) -> CTy {
        if self.masked && !ty.is_ptr() && ty.base == Base::Opaque {
            Wide::Int64.ty()
        } else {
            ty
        }
    }

    /// Returns how many low bits an operation in a type reads of its
    /// operands: those of the wider type, on a 32-bit machine 32 unless C
    /// computes on more, and all where the text extends a sign.
    ///
    /// # Arguments
    ///
    /// * `was` - The type the text with the masks computes in.
    /// * `now` - The type C computes in.
    fn reads(&self, was: CTy, now: CTy) -> u8 {
        let narrow = now.bits(32).is_some_and(|bits| bits <= 32);
        if !narrow || was.signed() {
            return ALL_BITS;
        }
        let word = self.declared.word;
        let wider = was.bits(word).max(now.bits(word)).unwrap_or(ALL_BITS);
        wider.min(word.max(INT_BITS))
    }

    /// Reads an expression at a type, and returns its value.
    ///
    /// # Arguments
    ///
    /// * `e` - The expression.
    /// * `ty` - The type.
    fn read(&mut self, e: &Ast, ty: CTy) -> Both {
        let value = self.value(e);
        self.take(value, ty);
        value
    }

    /// Notes a reader that takes a value at a type.
    ///
    /// # Arguments
    ///
    /// * `value` - The value.
    /// * `ty` - The type.
    fn take(&mut self, value: Both, ty: CTy) {
        let taken = self.converted(value, ty);
        self.lost.push(taken.same < ALL_BITS);
    }

    /// Reads an expression as a condition, and returns its value.
    ///
    /// # Arguments
    ///
    /// * `e` - The expression.
    fn tested(&mut self, e: &Ast) -> Both {
        let value = self.value(e);
        let read = self.reads(value.was, value.now.ty);
        self.lost.push(value.same < read);
        value
    }

    /// Returns a value converted to a type.
    ///
    /// # Arguments
    ///
    /// * `value` - The value.
    /// * `ty` - The type.
    fn converted(&self, value: Both, ty: CTy) -> Both {
        let bits = ty.bits(self.declared.word).unwrap_or(ALL_BITS);
        let same = match ty.float() {
            Some(_) if !value.equal() => 0,
            None if value.same < bits => value.same,
            Some(_) | None => ALL_BITS,
        };
        let now = value.now.convert(ty);
        Both {
            was: ty,
            now,
            same,
            exact: if bits == ALL_BITS { value.exact } else { now },
        }
    }

    /// Returns the value of an expression, and notes the readers inside it.
    ///
    /// # Arguments
    ///
    /// * `e` - The expression.
    fn value(&mut self, e: &Ast) -> Both {
        let truth = Both::of(Typed::ranged(INT, 1, false));
        match e {
            Ast::Int(v, ty) => Both::of(Typed::literal(*v, *ty)),
            Ast::Float(..) | Ast::Str(_) | Ast::Name(_) => Both::of(self.typed(e)),
            Ast::Bin(op, l, r) => {
                if let Ast::Name(name) = &**r
                    && let Some(k) = marked(name)
                {
                    return self.cut(k, l);
                }
                let (l, r) = (self.value(l), self.value(r));
                self.computed(*op, l, r)
            }
            Ast::Un(Un::Plus, x) => self.value(x),
            Ast::Un(Un::Neg, x) => {
                let zero = Both::of(Typed::literal(0, INT));
                let x = self.value(x);
                self.computed(Bin::Sub, zero, x)
            }
            Ast::Un(Un::Not, x) => {
                let ones = Both::of(Typed::ranged(INT, 0, true));
                let x = self.value(x);
                self.computed(Bin::Xor, x, ones)
            }
            Ast::Un(Un::LogNot, x) => {
                self.tested(x);
                truth
            }
            Ast::Logic(_, l, r) => {
                self.tested(l);
                self.tested(r);
                truth
            }
            Ast::Pick(test, then, other) => {
                let test = self.tested(test);
                let then = then.as_deref().map_or(test, |then| self.value(then));
                let other = self.value(other);
                self.computed(Bin::Or, then, other)
            }
            Ast::Cast(ty, x) => {
                let x = self.value(x);
                self.converted(x, self.known(*ty))
            }
            Ast::Un(Un::Bitcast(_), x) => {
                let x = self.value(x);
                self.lost.push(x.same < ALL_BITS);
                Both::of(self.typed(e))
            }
            Ast::Un(Un::Deref | Un::Addr, x) | Ast::Arrow(x, _) | Ast::Step(_, _, x) => {
                self.read(x, self.word());
                Both::of(self.typed(e))
            }
            Ast::Index(base, at) => {
                self.read(base, self.word());
                self.read(at, self.word());
                Both::of(self.typed(e))
            }
            Ast::Call(callee, args) => self.called(callee, args),
            Ast::Assign(op, place, x) => {
                self.value(place);
                let target = self.typed(place);
                let mut x = self.value(x);
                if let Some(op) = op {
                    x = self.computed(*op, Both::of(target), x);
                }
                self.take(x, target.ty);
                Both::of(target)
            }
        }
    }

    /// Returns what a call gives: a helper what [`Helper::yields`] says, any
    /// other callee a value the text does not type.
    ///
    /// A helper that takes its operand raw, or gives its argument's type, is
    /// chosen by that type, so the argument must keep it, beside its value. One
    /// that counts the same bits of a value at any width needs the value alone.
    /// An argument of 32 bits to any other callee takes no cast, though a
    /// variadic one or one without a prototype may read 64 bits of it, but for a
    /// sign extension to one that no declaration converts for ([`Callees`]).
    ///
    /// # Arguments
    ///
    /// * `callee` - The callee.
    /// * `args` - The arguments.
    fn called(&mut self, callee: &Ast, args: &[Ast]) -> Both {
        let word = self.word();
        let name = if let Ast::Name(name) = callee {
            name.as_str()
        } else {
            self.read(callee, word);
            ""
        };
        let helper = Helper::parse(name);
        let mut first = None;
        let open = self.declared.model.callees;
        let reads = LazyCell::new(|| open?.call(name, |at| args.get(at)));
        let taken = |place| {
            let reads = reads.as_ref();
            reads.is_none_or(|reads| reads.of(place).taken())
        };
        for (place, x) in args.iter().enumerate() {
            let x = self.value(x);
            let int = helper.is_none() && x.unsigned(INT_BITS);
            self.take(x, if int { UINT } else { word });
            self.lost
                .push(x.extended() && x.now.negative && !taken(place));
            first = first.or(Some(x));
        }
        let Some(helper) = helper else {
            self.open = true;
            return Both::of(Typed::whole(self.result));
        };
        let yields = helper.yields();
        let chosen = yields == Yields::Arg || helper.operands() == Operands::Raw;
        let Some(x) = first.filter(|_| chosen) else {
            return Both::of(Typed::whole(yields.ty(self.declared.word, || None)));
        };
        let was = match x.was.base {
            Base::Int(ALL_BITS, signed) if self.declared.word == 32 => CTy::int(32, signed),
            _ => x.was,
        };
        if matches!(helper, Helper::Popcnt | Helper::Bsf | Helper::Bsr) {
            self.lost.push(was != x.now.ty && x.now.negative);
            return Both {
                was,
                ..Both::of(Typed::ranged(x.now.ty, COUNT_BITS, false))
            };
        }
        self.lost.push(was != x.now.ty);
        let ty = yields.ty(self.declared.word, || Some(x.now.ty));
        Both::of(Typed::whole(ty))
    }

    /// Returns the value of one of the masks and casts being decided.
    ///
    /// The text took a name as a word, cut by its mask or cast if it has one,
    /// and a group as a word its mask cut, or as C computes it where nothing in
    /// it was a word. A group C computes in another type than `unsigned int`
    /// keeps its mask.
    ///
    /// # Arguments
    ///
    /// * `k` - Its place.
    /// * `x` - What it cuts.
    fn cut(&mut self, k: usize, x: &Ast) -> Both {
        let Some(cut) = self.cuts.get(k) else {
            return self.value(x);
        };
        let (was, now, same) = match cut.operand {
            Operand::Name { ty, was, .. } => {
                let was = was.ty();
                let same = if ty.signed() && !was.signed() {
                    was.bits(self.declared.word).unwrap_or(ALL_BITS)
                } else {
                    ALL_BITS
                };
                (was, Typed::whole(ty), same)
            }
            Operand::Group => self.group(k, x),
            Operand::Settled => {
                let (_, now, same) = self.group(k, x);
                (now.ty, now, same)
            }
        };
        let cast = was != now.ty && self.cast.get(k) == Some(&true);
        let (now, same) = match cut.operand {
            Operand::Name { .. } if cast => (now.convert(was), ALL_BITS),
            Operand::Group if cast => (now.convert(was), same),
            Operand::Name { .. } | Operand::Group | Operand::Settled => (now, same),
        };
        Both {
            was,
            now,
            same,
            exact: now,
        }
    }

    /// Returns the type the text gives a group under its 32-bit mask, the value
    /// C gives it, and on how many low bits the two are the same.
    ///
    /// # Arguments
    ///
    /// * `k` - The mask's place among the cuts.
    /// * `x` - The group.
    fn group(&mut self, k: usize, x: &Ast) -> (CTy, Typed, u8) {
        let outer = std::mem::replace(&mut self.masked, true);
        let x = self.value(x);
        self.masked = outer;
        let mut now = x.now;
        if now.ty != UINT {
            let mask = Typed::literal(mask_bits(32), UINT);
            now = result(Bin::And, now, mask, self.declared.word);
            if let Some(stays) = self.stays.get_mut(k) {
                *stays = true;
            }
        }
        let was = if matches!(now.ty.base, Base::Int(bits, _) if bits < ALL_BITS) {
            CTy::int(ALL_BITS, false)
        } else {
            now.ty
        };
        (was, now, self.converted(x, UINT).same)
    }

    /// Returns the value of `l op r`, the arms of a `?:` as those of `|`.
    ///
    /// Signed overflow the text with its masks does not have leaves nothing
    /// known. With an operand that is any `int` the low 32 bits still agree
    /// where `int` wraps, as all 64 do with any `int64_t` the text reads
    /// unsigned, unless the text sign-extends an operand to compute
    /// on more. Then a result C computes in an unsigned type is judged in
    /// `int` too where the other operand's exact range fits one: the masks in
    /// it may go next and leave two of them.
    ///
    /// # Arguments
    ///
    /// * `op` - The operator.
    /// * `l` - The left operand.
    /// * `r` - The right operand.
    fn computed(&self, op: Bin, l: Both, r: Both) -> Both {
        let word = self.declared.word;
        if let Some(ty) = moved(op, Some(l.now.ty), Some(r.now.ty), word) {
            let [l, r] = [l, r].map(|side| self.converted(side, self.word()).same);
            return Both {
                same: l.min(r),
                ..Both::of(Typed::whole(ty))
            };
        }
        let now = result(op, l.now, r.now, word);
        let was = computed_in(op, Typed::whole(l.was), Typed::whole(r.was), word);
        let ty = computed_in(op, l.now, r.now, word);
        let read = self.reads(was, ty);
        let whole = l.same.min(r.same) >= read;
        let agrees = |was: CTy| agreeing(op, was, l.now, r.now, word);
        let extended = l.extended() || (op != Bin::Shl && r.extended());
        let source = !extended
            && ([l.now, r.now].contains(&Typed::whole(INT))
                || l.unsigned(ALL_BITS)
                || r.unsigned(ALL_BITS));
        let next = extended && !ty.signed() && l.exact.bits.max(r.exact.bits) < INT_BITS;
        let undefined = (ty != was && !source && overflows(op, ty, l.now, r.now))
            || (next && overflows(op, INT, l.exact, r.exact));
        let when = |known: bool, same: u8| if known { same } else { 0 };
        let same = match op {
            _ if ty.float().is_some() => when(l.equal() && r.equal(), ALL_BITS),
            Bin::Add | Bin::Sub | Bin::Mul | Bin::Shl if undefined => 0,
            Bin::And if l.covers(r) || r.covers(l) => ALL_BITS,
            Bin::Eq | Bin::Ne if l.matches(r) || r.matches(l) => ALL_BITS,
            Bin::Add | Bin::Sub | Bin::Mul | Bin::And | Bin::Or | Bin::Xor => {
                l.same.min(r.same).min(agrees(was))
            }
            Bin::Shl => when(r.same >= read, l.same.min(agrees(was))),
            Bin::Shr => when(whole, agrees(was)),
            Bin::Div | Bin::Rem | Bin::Lt | Bin::Le | Bin::Gt | Bin::Ge | Bin::Eq | Bin::Ne => {
                when(whole, agrees(if read == 32 { UINT } else { was }))
            }
        };
        let (bits, negative) = exact(op, l.exact, r.exact);
        Both {
            was: if op.compares() { INT } else { was },
            now,
            same,
            exact: Typed {
                bits: bits.min(ALL_BITS),
                negative,
                ..now
            },
        }
    }
}

#[cfg(test)]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
mod tests {
    use super::{
        ALL_BITS, CTy, Cut, DataModel, Declared, Operand, Wide, handed_on, judged, plainly_read,
        unread,
    };
    use crate::analysis::decompile::line::word_positions;
    use crate::analysis::decompile::verify::Rng;

    /// A line that only hands its names on takes no cast by either full
    /// answer, on drawn lines of bare names and of casts that go.
    #[test]
    fn a_name_handed_on_whole_takes_no_cast() {
        const FRAGMENTS: [&str; 27] = [
            "a1",
            "a1",
            "a1",
            "f(",
            "popcnt(",
            "(*a2)(",
            "((popcnt))(",
            "(int32_t)(",
            "((uint64_t (*)(uint64_t))a2)(",
            "a2[",
            "(",
            ")",
            ")",
            "]",
            ", ",
            " = ",
            " += ",
            " + ",
            " << 4",
            " * ",
            "a3",
            "d1",
            "\"(\"",
            "return ",
            "return(",
            "if (",
            ";",
        ];
        let mut draw = Rng(0xda94_2042_e4dd_58b5);
        let (mut handed, mut dropped) = (0, 0);
        for word in [32, 64] {
            for (ty, narrow, cast, cast_was) in [
                ("uint32_t", CTy::int(32, false), "", Wide::word(word)),
                (
                    "int32_t",
                    CTy::int(32, true),
                    "(int64_t)(int32_t)",
                    Wide::Int64,
                ),
                ("uint8_t", CTy::int(8, false), "(int32_t)", Wide::Int),
            ] {
                let head = [
                    format!("// signature: double f({ty} a1, uint64_t a2, uint64_t a3)"),
                    "double d1;".to_owned(),
                    String::new(),
                ];
                let types = Declared::read(&head, DataModel::unknown(word));
                for _ in 0..20_000 {
                    let mut line = String::new();
                    for _ in 0..1 + draw.below(8) {
                        let fragment = draw.pick(&FRAGMENTS);
                        if fragment == "a1" && draw.below(2) == 0 {
                            line.push_str(cast);
                        }
                        line.push_str(fragment);
                    }
                    line.push(';');
                    let cut = |at: usize| {
                        let (start, was) = if line[..at].ends_with(cast) {
                            (at - cast.len(), cast_was)
                        } else {
                            (at, Wide::word(word))
                        };
                        let name = "a1";
                        Cut {
                            span: start..at + name.len(),
                            operand: Operand::Name {
                                name,
                                ty: narrow,
                                was,
                            },
                        }
                    };
                    let cuts: Vec<Cut<'_>> =
                        word_positions(&line, "a1").into_iter().map(cut).collect();
                    let held = |cut| handed_on(&line, cut, word, None);
                    if cuts.is_empty() || !cuts.iter().all(held) {
                        continue;
                    }
                    handed += 1;
                    dropped += usize::from(cuts.iter().any(|cut| cut.span.len() > 2));
                    let read = judged(&line, &cuts, &types).unwrap_or_default();
                    let mut fates = read.into_iter().chain(unread(&line, &cuts, word, None));
                    assert!(fates.all(|f| f.cast.is_none() && !f.stays), "{line}");
                }
            }
        }
        assert!(handed > 100 && dropped > 10, "{handed} {dropped}");
    }

    /// A line that only returns or tests its names takes no cast by the full
    /// answer, on drawn lines, for every type a name is read at.
    #[test]
    fn a_name_only_returned_or_tested_takes_no_cast() {
        const LEADS: [&str; 5] = ["if (", "  while (", "} while (", "} else if (", "return "];
        const TAILS: [&str; 3] = [") {", ");", ";"];
        const TESTS: [&str; 5] = ["a1", "a1", "(a1)", "a2", "var1"];
        const COMPARES: [&str; 16] = [
            "",
            "",
            " == 0",
            " != 0x5",
            " == 0x7fffffff",
            " != 0x80000000",
            " == 0xffffffff",
            " != 5u",
            " == 5ll",
            " < 0",
            " >= 0x10",
            " > 0x80000000",
            " <= 0x7fffffffffffffff",
            " < 0xffffffffffffffff",
            " + 1",
            " == a2",
        ];
        let mut draw = Rng(0x1f83_d9ab_fb41_bd6b);
        let (mut returned, mut tested, mut signed) = (0, 0, 0);
        for word in [32, 64] {
            for (ty, was) in [(8, false), (16, true), (32, false), (32, true)]
                .into_iter()
                .flat_map(|ty| {
                    [Wide::word(word), Wide::Uint64, Wide::Int64, Wide::Int].map(|was| (ty, was))
                })
            {
                let ty = CTy::int(ty.0, ty.1);
                let head = [
                    "// signature: float f(uint64_t a1, uint64_t a2)".to_owned(),
                    "int64_t var1, local_8[4];".to_owned(),
                    String::new(),
                ];
                let types = Declared::read(&head, DataModel::unknown(word));
                for _ in 0..4_000 {
                    let mut line = draw.pick(&LEADS).to_owned();
                    for k in 0..1 + draw.below(3) {
                        if k > 0 {
                            line.push_str(draw.pick(&[" && ", " || "]));
                        }
                        line.push_str(draw.pick(&TESTS));
                        line.push_str(draw.pick(&COMPARES));
                    }
                    line.push_str(draw.pick(&TAILS));
                    let cut = |at: usize| Cut {
                        span: at..at + "a1".len(),
                        operand: Operand::Name {
                            name: "a1",
                            ty,
                            was,
                        },
                    };
                    let cuts: Vec<Cut<'_>> =
                        word_positions(&line, "a1").into_iter().map(cut).collect();
                    if cuts.is_empty() || !plainly_read(&line, &cuts, &types) {
                        continue;
                    }
                    if line.starts_with("return") {
                        returned += 1;
                    } else {
                        tested += 1;
                    }
                    signed += usize::from(ty.signed());
                    let fates = judged(&line, &cuts, &types).expect("a line that reads");
                    let bare = fates.iter().all(|f| f.cast.is_none() && !f.stays);
                    assert!(bare, "{line} {ty:?} {was:?} {word}");
                }
            }
        }
        assert!(
            returned > 10 && tested > 1_000 && signed > 100,
            "{returned} {tested} {signed}"
        );
    }

    /// A header is told to read exactly where its types do, and a line under
    /// one that does not is no plain one.
    #[test]
    fn a_header_reads_where_its_types_do() {
        let signature = "// signature: uint64_t f(uint32_t a1)";
        for (declaration, reads) in [
            ("uint64_t var1, *var2;", true),
            ("uint32_t local_28[8];", true),
            ("uint32_t local_28[0x8];", true),
            ("uint32_t g32_d68; // @ 0xd68", true),
            ("char const text[3] = \"a@\";", true),
            ("struct s { @ };", true),
            ("uint64_t var@;", false),
            ("uint64_t var1[08];", false),
            ("uint64_t var1[0x];", false),
            ("uint64_t var1[99999999999999999999];", false),
            ("char text = \"a;", false),
        ] {
            let head = [signature, declaration, ""].map(str::to_owned);
            let types = Declared::read(&head, DataModel::unknown(64));
            assert_eq!(types.reads(), reads, "{declaration}");
            let read = Declared::read(&head, DataModel::unknown(64));
            assert_eq!(read.given().types.is_some(), reads, "{declaration}");
            let cut = Cut {
                span: 4..6,
                operand: Operand::Name {
                    name: "a1",
                    ty: CTy::int(32, false),
                    was: Wide::Uint64,
                },
            };
            assert_eq!(
                plainly_read("if (a1 == 0) {", &[cut], &types),
                reads,
                "{declaration}"
            );
        }
    }

    /// A name takes the same type whether it is retyped before the header is
    /// read or after it.
    #[test]
    fn a_name_retyped_before_the_header_is_read_keeps_its_type() {
        let head = [
            "// signature: uint64_t f(uint64_t a1, long a2, uint64_t a3)",
            "uint64_t var1;",
            "",
        ]
        .map(str::to_owned);
        let mut before = Declared::read(&head, DataModel::unknown(64));
        let mut after = Declared::read(&head, DataModel::unknown(64));
        assert!(!after.narrow("a1"));
        for types in [&mut before, &mut after] {
            types.retype("a1", "uint32_t");
            types.retype("a3", "long");
            types.retype("a3", "int32_t");
        }
        for name in ["a1", "a2", "a3", "var1", "return"] {
            for long in [32, ALL_BITS] {
                assert_eq!(before.of(name, long), after.of(name, long), "{name}");
            }
        }
        assert!(before.narrow("a1") && before.narrow("a3") && !before.narrow("a2"));
    }
}
