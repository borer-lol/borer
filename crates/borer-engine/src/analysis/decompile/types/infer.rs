//! What the uses of a variable show its type to be: the casts and masks
//! the text applies to it, the stores and returns it fills, and the
//! declared parameters of the calls it is passed to whole.

use std::cell::LazyCell;

use super::super::evidence::{argument_of, whole_read};
use super::super::kept::Wide;
use super::super::lexer::{Lex, Line};
use super::*;
use crate::analysis::typelib::{self, Pass};
use crate::program::BinaryFormat;

mod casts;
mod locals;
mod pointers;
mod sole;

use super::super::signature::drop_high_halves;
pub(in crate::analysis::decompile) use casts::Casts;
use pointers::{copies, for_init_copies, pointed_at};
use sole::Text;

pub(in crate::analysis::decompile) use locals::refine_locals;

/// The assignments a reader follows from a use to the value it holds. A
/// step may count 2, so a reader stops at the cap or past it.
const FOLLOW_MAX: u8 = 4;

/// Types a parameter by how the body uses it, and drops the casts a
/// declared type makes redundant.
///
/// A parameter the header declares `uint64_t` whose every use is a
/// sign-extension from one width (`(int64_t)(int32_t)a2`, `(int32_t)a2`)
/// or a mask to one width (`a3 & 0xff`) was that narrower type in the
/// source: the header says so (`int32_t a2`, `uint8_t a3`) and the casts
/// and masks go, as C promotes the declared type the same way. A parameter
/// the header already declares narrow (`int a2` from an assert, `bool a3`)
/// keeps its type and loses the casts and masks that agree with it
/// ([`narrow_type`]), a stack of them (`(int32_t)(int64_t)(int8_t)a3`) too, and so does one the debug information names
/// (`int total_stored`, `uInt len`) when the file's typedefs and data model
/// make it a narrow integer ([`DataModel::narrow`]). One left the 64-bit word loses its `(uint64_t)` casts,
/// which name the type it has. One the declared calls it is passed to agree is a pointer
/// to a named type is that ([`api_pointer`]): `strlen(a1)` makes a word
/// or a byte pointer a `char *`. An operand whose format, or the
/// `gettext` call that format was assigned from, reads as a string is
/// one too. A `gettext` of a parameter takes the type the callers' string
/// literals agree on for that operand, and says nothing when they do not.
/// One the body loads or stores through is
/// a pointer ([`pointed_at`]), and a `void *` is a byte pointer when that
/// rule finds bytes walked through it. On a 32-bit target the word after a
/// `double` is the double's high half, not a parameter ([`drop_high_halves`]).
///
/// A parameter the code showed to be a whole 64-bit word ([`wide_params`])
/// gets no narrower type from a narrow use: it keeps the word and its
/// casts, and only a pointer type can replace it.
///
/// The lines are indexed once for all the parameters. What is written for one
/// adds and takes away types, casts, masks and `field_0x0`, never the name of
/// a variable nor what is a declaration, so the index holds for the next
/// ([`IndexedLines::kept`]).
///
/// # Arguments
///
/// * `text` - A decompiled function, header lines first.
/// * `model` - What the file's type names mean. The unsigned type of its word
///   is the one a parameter has when nothing declared one: it means "unknown"
///   rather than "declared this wide".
/// * `wide` - The places, from zero, of the signature's parameters the code
///   showed to be a whole word, as the header lists them before any high
///   half of a 32-bit `double` is dropped from it.
///
/// # Returns
///
/// The text with the parameters typed.
pub(in crate::analysis::decompile) fn type_parameters(
    text: &str,
    model: DataModel<'_>,
    wide: &BTreeSet<usize>,
) -> String {
    let word = word_type(u32::from(model.word));
    let mut lines: Vec<String> = text.lines().map(str::to_owned).collect();
    let Some(sig) = lines.iter().position(|l| l.starts_with("// signature: ")) else {
        return text.to_owned();
    };
    let places = signature_places(&lines[sig]);
    if word == "uint32_t" {
        drop_high_halves(&mut lines, sig);
    }
    let shown_wide = |name: &str| {
        wide.iter().any(|&k| {
            places
                .get(k)
                .and_then(Option::as_ref)
                .is_some_and(|(n, _)| n == name)
        })
    };
    let mut types = Declared::read(&lines, model);
    let params: Vec<(String, String, bool)> = lines[sig]
        .split(['(', ',', ')'])
        .skip(1)
        .filter_map(|p| {
            let (ty, name) = p.trim().rsplit_once(' ')?;
            let (ty, name) = match name.strip_prefix('*') {
                Some(n) => (format!("{} *", ty.trim()), n),
                None => (ty.trim().to_owned(), name),
            };
            let named_type = || {
                let narrow = model.narrow(&ty).or_else(|| model.defined_narrow(&ty));
                narrow.is_some_and(|narrow| narrow != word)
                    || signed_word(&types, model, &ty, name).is_some()
            };
            let named = is_param_name(name) || is_ident(name) && named_type();
            named.then(|| (ty, name.to_owned(), shown_wide(name)))
        })
        .collect();
    let originals: Vec<&str> = if params.is_empty() {
        Vec::new()
    } else {
        text.lines().collect()
    };
    let words = WordLines::of(&originals);
    let mut params = params.into_iter();
    #[cfg(test)]
    retyped::enter(super::super::Pass::TypeParameters, text);
    loop {
        let found = {
            let casts = Casts::on(IndexedLines::kept(&lines, &words));
            params.by_ref().find_map(|(declared, param, shown_wide)| {
                let typing = parameter_typing(&casts, model, &declared, &param, shown_wide);
                let signed =
                    || signed_word(&types, model, &declared, &param).map(Typing::ReadUnsigned);
                let typing = typing.or_else(signed)?;
                if let Some(ty) = typing.declares(&declared) {
                    types.retype(&param, model.narrow(ty).unwrap_or(ty));
                }
                let text = &casts.text.indexed;
                let changed = rewrites(text, sig, word, &declared, &param, &typing, &types);
                (!changed.is_empty()).then_some(changed)
            })
        };
        let Some(changed) = found else {
            break;
        };
        for (k, line) in changed {
            if let Some(old) = lines.get_mut(k) {
                *old = line;
            }
        }
    }
    drop(words);
    drop(originals);
    #[cfg(test)]
    retyped::note(&[], &lines);
    lines.retain(|l| !l.starts_with("// formats ") && !l.starts_with("// callee "));
    let mut out = lines.join("\n");
    out.push('\n');
    out
}

/// What the reads of one parameter decide to write.
#[derive(Debug)]
enum Typing {
    /// The signature declares the parameter this pointer type.
    Retyped(String),
    /// Every `param->field_0x0` becomes `*param` ([`dereferenced`]), and
    /// the signature declares the pointer type the field held.
    Dereferenced(&'static str),
    /// The parameter's casts to the 64-bit word go, since that is the type
    /// it has. A 32-bit word's parameter keeps them.
    WordCastsDropped,
    /// The parameter is a narrow integer, and the casts and masks that makes
    /// redundant go ([`strip_width`]).
    Narrowed {
        /// The type the signature declares.
        declared: String,
        /// The fixed-width type it is.
        narrow: &'static str,
    },
    /// The file leaves the parameter's type open and the text defines it as this
    /// narrow integer, so a read that needs the whole word is cast to it
    /// ([`widen_reads`]).
    Widened(&'static str),
    /// The signature keeps this signed type, as wide as the word, and a read
    /// that shows the sign is cast ([`strips::read_unsigned`]).
    ReadUnsigned(CTy),
}

/// Returns the type of a parameter declared a signed integer as wide as the
/// machine word that is no narrow one ([`DataModel::narrow`]), or `None` for any
/// other.
///
/// PERF: the function's types are read only for a spelling that may be one.
///
/// # Arguments
///
/// * `types` - The function's types.
/// * `model` - What the file's type names mean.
/// * `declared` - The type the signature declares the parameter.
/// * `param` - The parameter name.
fn signed_word(
    types: &Declared<'_>,
    model: DataModel<'_>,
    declared: &str,
    param: &str,
) -> Option<CTy> {
    let other = declared.ends_with(['*', '&'])
        || matches!(declared, "uint64_t" | "float" | "double")
        || model.narrow(declared).is_some();
    if other {
        return None;
    }
    let ty = types.signed(param)?;
    (ty.bits(types.word) == Some(types.word)).then_some(ty)
}

impl Typing {
    /// Returns a line of the body as this typing writes it.
    ///
    /// # Arguments
    ///
    /// * `line` - A line of the body, not a comment.
    /// * `param` - The parameter name.
    /// * `word` - The machine word's type.
    /// * `types` - The function's types.
    ///
    /// # Returns
    ///
    /// The line written, or `None` when this typing writes no line of the
    /// body. A line it leaves as it was may come back unchanged.
    fn body_line(
        &self,
        line: &str,
        param: &str,
        word: &str,
        types: &Declared<'_>,
    ) -> Option<String> {
        let strip = |ty, was| Narrow {
            name: param,
            ty,
            was,
        };
        match self {
            Self::Retyped(_) => None,
            Self::Dereferenced(_) => Some(dereferenced(line, param)),
            Self::WordCastsDropped => (word == "uint64_t" && line.contains("(uint64_t)"))
                .then(|| strip_casts(line, &[strip(word, None)], types).into_owned()),
            Self::Narrowed { narrow, .. } => {
                let was = Some(Wide::word(types.word));
                Some(strip_width(line, &[strip(narrow, was)], types))
            }
            Self::Widened(narrow) => Some(widen_reads(line, param, narrow, types)),
            Self::ReadUnsigned(ty) => {
                let signed = BTreeMap::from([(param, *ty)]);
                Some(strips::read_unsigned(line, &signed, types).into_owned())
            }
        }
    }

    /// Returns the type the signature declares the parameter after this
    /// typing, or `None` when it keeps the one it has.
    ///
    /// # Arguments
    ///
    /// * `declared` - The type it has.
    fn declares(&self, declared: &str) -> Option<&str> {
        let ty: &str = match self {
            Self::Retyped(to) | Self::Narrowed { declared: to, .. } => to,
            Self::Dereferenced(ty) => ty,
            Self::WordCastsDropped | Self::Widened(_) | Self::ReadUnsigned(_) => return None,
        };
        (ty != declared).then_some(ty)
    }
}

/// Returns what [`type_parameters`] writes for one parameter.
///
/// It reads and never writes, so the parameters before it that wrote
/// nothing share its reading of the text.
///
/// # Arguments
///
/// * `casts` - The function as it stands, header lines included.
/// * `model` - What the file's type names mean.
/// * `declared` - The type the signature declares the parameter.
/// * `param` - The parameter name.
/// * `shown_wide` - The code showed the parameter to be a whole word.
///
/// # Returns
///
/// The typing, or `None` when the parameter keeps its type and every
/// cast of it.
fn parameter_typing(
    casts: &Casts<'_>,
    model: DataModel<'_>,
    declared: &str,
    param: &str,
    shown_wide: bool,
) -> Option<Typing> {
    let narrowed = |ty: &str| {
        let narrow = model.narrow(ty)?;
        Some(Typing::Narrowed {
            declared: ty.to_owned(),
            narrow,
        })
    };
    if let Some(narrow) = model.defined_narrow(declared) {
        return Some(Typing::Widened(narrow));
    }
    if !is_param_name(param) {
        return narrowed(declared);
    }
    let word = word_type(u32::from(model.word));
    let text = &casts.text.indexed;
    let bytes = matches!(declared, "void *" | "uint8_t *");
    let untyped_word = declared == word || declared == "uint32_t";
    let pointer = (bytes || untyped_word)
        .then(|| api_pointer(&casts.text, param))
        .flatten()
        .filter(|p| !bytes || matches!(p.as_str(), "char *" | "char **"));
    if let Some(to) = pointer {
        return Some(Typing::Retyped(to));
    }
    let stack_copy_ptr = declared != word
        && untyped_word
        && copies(text, param).iter().any(|c| c.starts_with("local_"));
    if let Some(typing) = pointer_typing(text, declared, param, stack_copy_ptr) {
        return Some(typing);
    }
    let inferred = (!shown_wide)
        .then(|| inferred_type_on(casts, text.naming(param), param))
        .flatten();
    let narrow_copy = inferred.filter(|t| {
        declared == "uint32_t"
            && matches!(*t, "uint8_t" | "uint16_t" | "int8_t" | "int16_t")
            && !copies(text, param).is_empty()
    });
    let signed_word =
        inferred.filter(|&t| declared == "uint32_t" && word == "uint64_t" && t == "int32_t");
    let ty = if let Some(narrow) = narrow_copy.or(signed_word) {
        narrow
    } else if declared != word {
        declared
    } else if let Some(found) = inferred.filter(|&t| t != word) {
        found
    } else if let Some(pointer) = pointed_at(text, param) {
        return Some(Typing::Retyped(pointer.to_owned()));
    } else if let Some(found) = inferred {
        found
    } else {
        return Some(Typing::WordCastsDropped);
    };
    narrowed(ty)
}

/// Returns the lines that what [`parameter_typing`] decided for one
/// parameter changes, each with its index and its new text.
///
/// Only the lines that name the parameter and the signature can change,
/// so only those are read. A line the typing leaves as it was is not
/// among them, so an empty list means the text stays as it stands.
///
/// # Arguments
///
/// * `text` - The function, header lines included.
/// * `sig` - The index of the `// signature:` line.
/// * `word` - The machine word's type.
/// * `declared` - The type the signature declares the parameter.
/// * `param` - The parameter name.
/// * `typing` - What to write.
/// * `types` - The function's types.
fn rewrites(
    text: &IndexedLines<'_>,
    sig: usize,
    word: &str,
    declared: &str,
    param: &str,
    typing: &Typing,
    types: &Declared<'_>,
) -> Vec<(usize, String)> {
    let mut changed: Vec<(usize, String)> = text
        .naming_at(param)
        .filter(|(_, l)| !l.starts_with("//"))
        .filter_map(|(k, l)| {
            let written = typing.body_line(l, param, word, types)?;
            (written != *l).then_some((k, written))
        })
        .collect();
    if let Some(ty) = typing.declares(declared)
        && let Some(line) = text.lines().get(sig)
    {
        let mut retyped = line.clone();
        retype(&mut retyped, declared, param, ty);
        if retyped != *line {
            changed.push((sig, retyped));
        }
    }
    changed
}

/// Returns the pointer type a `void *` or stack-copied word parameter
/// takes: `uint8_t *`, `uint32_t *`, `char **`, `float *`, `double *` or
/// `void *`.
///
/// # Arguments
///
/// * `text` - The function, header lines included.
/// * `declared` - The type the signature declares the parameter.
/// * `param` - The parameter name.
/// * `stack_copy_ptr` - The parameter is a word with a stack copy.
fn pointer_typing(
    text: &IndexedLines<'_>,
    declared: &str,
    param: &str,
    stack_copy_ptr: bool,
) -> Option<Typing> {
    let lines = text.lines();
    if matches!(declared, "void *" | "uint64_t" | "uint32_t") {
        if locals::single_field_int_ptr(lines, param) {
            return Some(Typing::Dereferenced("uint32_t *"));
        }
        if locals::single_field_char_ptr_ptr(lines, param) {
            return Some(Typing::Dereferenced("char **"));
        }
    }
    let to = if declared == "void *" && pointed_at(text, param) == Some("uint8_t *") {
        Some("uint8_t *")
    } else if stack_copy_ptr {
        pointed_at(text, param)
            .filter(|&p| matches!(p, "uint8_t *" | "float *" | "double *" | "void *"))
    } else {
        None
    }?;
    Some(Typing::Retyped(to.to_owned()))
}

/// Returns a line with every `param->field_0x0` written as `*param`.
///
/// # Arguments
///
/// * `line` - The line.
/// * `param` - The parameter name.
fn dereferenced(line: &str, param: &str) -> String {
    let field = format!("{param}->field_0x0");
    let deref = format!("*{param}");
    let mut line = line.to_owned();
    let positions: Vec<usize> = word_positions(&line, param)
        .into_iter()
        .filter(|&at| {
            line.get(at..)
                .and_then(|s| s.strip_prefix(&field))
                .is_some_and(|r| !r.starts_with(is_ident_char))
        })
        .collect();
    for at in positions.into_iter().rev() {
        line.replace_range(at..at + field.len(), &deref);
    }
    line
}

/// Rewrites a parameter's type in the signature line from the one it is
/// declared with to `ty`.
///
/// # Arguments
///
/// * `sig` - The `// signature:` line.
/// * `word` - The type the parameter is declared with, the machine word
///   or a pointer.
/// * `param` - The parameter name.
/// * `ty` - Its type; a pointer type takes the name without a space.
fn retype(sig: &mut String, word: &str, param: &str, ty: &str) {
    let spaced = |t: &str| if t.ends_with('*') { "" } else { " " };
    let sep = spaced(ty);
    for suffix in [",", ")"] {
        let old = format!("{word}{}{param}{suffix}", spaced(word));
        if sig.contains(&old) {
            *sig = sig.replace(&old, &format!("{ty}{sep}{param}{suffix}"));
        }
    }
}

/// The narrow type every use of a `uint64_t` variable agrees on, if any.
///
/// A variable's own assignment says nothing about its width, since the value
/// is truncated to whatever the variable is declared as, so it is skipped.
/// Storing it through a typed pointer, or assigning it whole to a variable
/// declared narrow, is that width; returning it from a function whose
/// result is a narrow integer is that result's width; passing it whole as
/// a declared API's narrow integer parameter, or as the value a `printf`
/// conversion reads, is that parameter's type ([`slot_at`]). A use as an
/// address ([`address_use`]) reads the variable whole, whatever cast or
/// mask the value read there takes, so it says the variable is no narrow
/// integer. An address taken (`*(uint32_t*)&v & 0xff`) reads as many bytes
/// as its pointer says, so a mask over it says nothing narrower.
///
/// Uses of one width that disagree on the sign agree on the signed type:
/// every cast and mask of the other sign stays where it is, and says the
/// same of the low bits.
///
/// # Arguments
///
/// * `casts` - The function, header lines included ([`Casts::of`]).
/// * `uses` - The lines of the function to read, in order: every line
///   that names `param` must be among them.
/// * `param` - The variable's name.
///
/// # Returns
///
/// The type every use agrees on, `None` when they disagree or say none.
pub(in crate::analysis::decompile) fn inferred_type_on<'a>(
    casts: &Casts<'_>,
    uses: impl Iterator<Item = &'a String>,
    param: &str,
) -> Option<&'static str> {
    let lines = casts.text.indexed.lines();
    let has_cast32 = casts.narrows(param);
    let mut ty: Option<&'static str> = None;
    for line in uses.filter(|l| !l.starts_with("//")) {
        let l = LazyCell::new(|| Line::of(line));
        for at in word_positions(line, param) {
            let head = line.get(..at).unwrap_or("");
            let tail = line.get(at + param.len()..).unwrap_or("");
            if head.trim().is_empty() && tail.starts_with(" = ") {
                continue;
            }
            if reads_through(tail) {
                return None;
            }
            let t = if let Some(cast) = cast_before(head) {
                cast
            } else if let Some(stored) = stored_width(head, tail) {
                stored
            } else if head.trim() == "return" && tail.trim_start().starts_with(';') {
                scalar_width(signature_result(lines)?)?
            } else if let Some(width) = assigned_width(casts, head, tail) {
                width
            } else if address_use(head, tail) {
                return None;
            } else if let Some(bits) = mask_width(tail).or_else(|| offset_mask_width(head, tail)) {
                if has_cast32
                    && bits < 32
                    && head.ends_with('(')
                    && (tail.contains(") == ") || tail.contains(") != "))
                {
                    continue;
                }
                match bits {
                    8 => "uint8_t",
                    16 => "uint16_t",
                    _ => "uint32_t",
                }
            } else if has_cast32
                && tail
                    .strip_prefix(" & ")
                    .and_then(|r| parse_const(r.split([')', ';', ' ', ',']).next()?))
                    .is_some_and(|c| c > 0 && c < 0xffff_ffff)
            {
                continue;
            } else {
                match l.token_at(at).and_then(|k| slot_at(&l, k))? {
                    Slot::Narrow(t) => t,
                    Slot::Pointer(_) | Slot::Other => return None,
                }
            };
            ty = match ty {
                Some(prev) if prev != t => Some(same_width(prev, t)?),
                _ => Some(t),
            };
        }
    }
    ty
}

/// Returns the `uint64_t` registers and variables whose uses agree on a
/// narrower type ([`inferred_type_on`]), with that type.
///
/// The declarations are no uses, so each is an empty line while the uses are
/// read.
///
/// # Arguments
///
/// * `lines` - A decompiled function, headers and declarations included, the
///   same after the call.
///
/// # Returns
///
/// Each such name in the order the declarations list it.
pub(super) fn narrowed_words(lines: &mut [String]) -> Vec<(String, &'static str)> {
    let names = uint64_names(lines);
    if names.is_empty() {
        return Vec::new();
    }
    let declarations: Vec<(usize, String)> = (lines.iter_mut().enumerate())
        .filter(|(_, line)| is_declaration(line))
        .map(|(k, line)| (k, std::mem::take(line)))
        .collect();
    let typed = {
        let body = &*lines;
        let uses = WordLines::of_words(body, &names);
        let casts = Casts::of(body);
        let narrowed = names.into_iter().filter_map(|name| {
            let on = uses.on(&name).iter().filter_map(|k| body.get(*k));
            inferred_type_on(&casts, on, &name).map(|ty| (name, ty))
        });
        narrowed.collect()
    };
    for (k, declaration) in declarations {
        if let Some(line) = lines.get_mut(k) {
            *line = declaration;
        }
    }
    typed
}

/// The mask width of `(name + k) & mask` or `(name - k) & mask`.
///
/// Addition and subtraction by a constant propagate carries only from low
/// bits to high bits, so the masked sum depends only on the low `mask`
/// bits of `name`. The mask is over the sum only where nothing but an integer
/// cast binds the parentheses first ([`starts_operand`]): `f(name + k) & mask`
/// cuts what the call returns.
///
/// # Arguments
///
/// * `head` - The line up to `name`.
/// * `tail` - The line after `name`.
fn offset_mask_width(head: &str, tail: &str) -> Option<u8> {
    head.strip_suffix('(')
        .filter(|before| starts_operand(before) || cast_before(before).is_some())?;
    let rest = tail
        .strip_prefix(" + ")
        .or_else(|| tail.strip_prefix(" - "))?;
    let (k, after) = rest.split_once(')')?;
    parse_const(k)?;
    mask_width(after)
}

/// The narrow integer cast the text ends with, as [`inferred_type_on`] spells
/// it.
///
/// # Arguments
///
/// * `head` - The line up to a name.
fn cast_before(head: &str) -> Option<&'static str> {
    const CASTS: [(&str, &str); 6] = [
        ("(int32_t)", "int32_t"),
        ("(int16_t)", "int16_t"),
        ("(int8_t)", "int8_t"),
        ("(uint32_t)", "uint32_t"),
        ("(uint16_t)", "uint16_t"),
        ("(uint8_t)", "uint8_t"),
    ];
    CASTS
        .into_iter()
        .find_map(|(cast, ty)| head.ends_with(cast).then_some(ty))
}

/// The one of two integer types of the same width that is signed.
///
/// # Arguments
///
/// * `a` - One type, as [`inferred_type_on`] spells it.
/// * `b` - The other.
///
/// # Returns
///
/// The signed type, or `None` when the widths differ.
fn same_width(a: &'static str, b: &'static str) -> Option<&'static str> {
    (integer_bits(a)? == integer_bits(b)?).then(|| if a.starts_with('u') { b } else { a })
}

/// The integer width a store of a name writes.
///
/// `*(uint32_t*)p = name` uses the low 32 bits and nothing above them.
/// A byte store of `name ± k` uses only the low 8 bits of `name`, since
/// addition and subtraction propagate carries only toward high bits.
///
/// # Arguments
///
/// * `head` - The line up to the name.
/// * `tail` - The line after the name.
fn stored_width(head: &str, tail: &str) -> Option<&'static str> {
    let h = head.trim_end();
    let (dest, paren) = if let Some(d) = h.strip_suffix(" = (") {
        (d.trim(), true)
    } else {
        (h.strip_suffix(" =")?.trim(), false)
    };
    let after = dest.strip_prefix("*(")?;
    let ty = scalar_width(after.split_once("*)")?.0.trim())?;
    if !paren && tail.trim_start().starts_with(';') {
        return Some(ty);
    }
    if matches!(ty, "uint8_t" | "int8_t") && is_offset_stmt_tail(tail, paren) {
        return Some("uint8_t");
    }
    None
}

/// Tells whether `tail` completes `name` or `(name ± k) & 0xffffffff` at the
/// end of a statement.
///
/// # Arguments
///
/// * `tail` - The line after the name.
/// * `paren` - Whether `(` immediately preceded the name.
fn is_offset_stmt_tail(tail: &str, paren: bool) -> bool {
    let t = tail.trim_end();
    if !paren {
        if t == ";" || t == " & 0xffffffff;" {
            return true;
        }
        let Some(rest) = t.strip_prefix(" + ").or_else(|| t.strip_prefix(" - ")) else {
            return false;
        };
        return rest
            .strip_suffix(';')
            .is_some_and(|k| parse_const(k).is_some());
    }
    let Some(rest) = t.strip_prefix(" + ").or_else(|| t.strip_prefix(" - ")) else {
        return false;
    };
    let Some((k, after)) = rest.split_once(')') else {
        return false;
    };
    parse_const(k).is_some() && matches!(after.trim(), ";" | "& 0xffffffff;")
}

/// The integer width an assignment of a name to a variable the text declares
/// narrow, or to a register local whose every read narrows it to a byte,
/// keeps: `g32_c72c = a1;` stores the low 32 bits.
///
/// # Arguments
///
/// * `casts` - The casts of the function ([`Casts::of`]).
/// * `head` - The line up to the name.
/// * `tail` - The line after the name.
fn assigned_width(casts: &Casts<'_>, head: &str, tail: &str) -> Option<&'static str> {
    let h = head.trim();
    let (dest, paren) = if let Some(d) = h.strip_suffix(" = (") {
        (d.trim(), true)
    } else {
        (h.strip_suffix(" =")?.trim(), false)
    };
    if !is_ident(dest) {
        return None;
    }
    if vars::is_var_name(dest)
        && is_offset_stmt_tail(tail, paren)
        && (var_reads_are_byte(casts, dest, BYTE_COPY_HOPS) || is_byte_xor_accum(casts, dest))
    {
        return Some("uint8_t");
    }
    if ((!paren && tail.trim_start().starts_with(';'))
        || (is_offset_stmt_tail(tail, paren) && casts.text.globals().contains(dest)))
        && let Some(&w) = casts.words().scalars.get(dest)
    {
        return Some(w);
    }
    None
}

/// Tells whether `dest` is an 8-bit XOR accumulator (`dest ^= *(uint8_t*)...`)
/// whose only other occurrence past its initialization is `return dest;`.
///
/// Every line the scan reads names `dest`, so it reads only those.
///
/// # Arguments
///
/// * `casts` - The casts of the function ([`Casts::of`]).
/// * `dest` - A `varN` local name.
fn is_byte_xor_accum(casts: &Casts<'_>, dest: &str) -> bool {
    let lines = casts.text.indexed.lines();
    if !matches!(
        signature_result(lines).and_then(scalar_width),
        Some("uint8_t" | "int8_t")
    ) {
        return false;
    }
    let xor_compound = format!("{dest} ^= *(uint8_t*)");
    let xor_plain = format!("{dest} = {dest} ^ *(uint8_t*)");
    let ret_stmt = format!("return {dest};");
    let mut has_xor = false;
    let mut has_ret = false;
    let indexed = &casts.text.indexed;
    for (_, line) in (indexed.naming_at(dest))
        .filter(|&(k, l)| !l.starts_with("//") && !indexed.words().declares(k))
    {
        let t = line.trim();
        if t.starts_with(&xor_compound) || t.starts_with(&xor_plain) {
            has_xor = true;
            continue;
        }
        if t.strip_prefix(dest).is_some_and(|r| r.starts_with(" = ")) {
            continue;
        }
        if word_positions(line, dest).is_empty() {
            continue;
        }
        if t == ret_stmt {
            has_ret = true;
        } else {
            return false;
        }
    }
    has_xor && has_ret
}

/// The copies [`var_reads_are_byte`] follows from a variable to the
/// variables it is stored into.
const BYTE_COPY_HOPS: u8 = 1;

/// Tells whether `dest` is read at least once and every read of `dest`
/// uses only its low 8 bits.
///
/// The reads are on the lines that name `dest` as a word, so only those
/// are read, in order.
///
/// # Arguments
///
/// * `casts` - The casts of the function ([`Casts::of`]).
/// * `dest` - A `varN` local name.
/// * `depth` - Remaining copy hops to follow.
fn var_reads_are_byte(casts: &Casts<'_>, dest: &str, depth: u8) -> bool {
    let mut reads = 0usize;
    let indexed = &casts.text.indexed;
    for (_, line) in (indexed.naming_at(dest))
        .filter(|&(k, l)| !l.starts_with("//") && !indexed.words().declares(k))
    {
        for at in word_positions(line, dest) {
            let head = line.get(..at).unwrap_or("");
            let tail = line.get(at + dest.len()..).unwrap_or("");
            if head.trim().is_empty() && tail.starts_with(" = ") {
                continue;
            }
            reads += 1;
            let byte_use = matches!(cast_before(head), Some("uint8_t" | "int8_t"))
                || matches!(stored_width(head, tail), Some("uint8_t" | "int8_t"))
                || mask_width(tail) == Some(8)
                || offset_mask_width(head, tail) == Some(8)
                || (depth > 0
                    && head.trim().strip_suffix(" =").is_some_and(|d| {
                        is_offset_stmt_tail(tail, false)
                            && (matches!(
                                casts.words().scalars.get(d),
                                Some(&("uint8_t" | "int8_t"))
                            ) || (vars::is_var_name(d)
                                && var_reads_are_byte(casts, d, depth - 1)))
                    }));
            if !byte_use || address_use(head, tail) {
                return false;
            }
        }
    }
    reads > 0
}

/// The narrow integer a declaration line gives a variable, as
/// [`inferred_type_on`] spells it.
///
/// # Arguments
///
/// * `lines` - The function, declarations included.
/// * `name` - The variable.
fn declared_scalar(lines: &[String], name: &str) -> Option<&'static str> {
    lines.iter().find_map(|l| {
        let (ty, mut names) = declaration(l)?;
        names.any(|n| n == name).then(|| scalar_width(ty)).flatten()
    })
}

/// The type and names of a declaration line with no initializer, call or
/// pointer: `uint8_t a, b;`.
///
/// # Arguments
///
/// * `line` - A line of the function.
pub(super) fn declaration(line: &str) -> Option<(&str, impl Iterator<Item = &str>)> {
    let code = line
        .split(" //")
        .next()
        .unwrap_or(line)
        .trim()
        .strip_suffix(';')?;
    if code.contains(['=', '(', '*']) {
        return None;
    }
    let mut names = code.split(", ");
    let (ty, first) = names.next()?.rsplit_once(' ')?;
    Some((ty.trim(), std::iter::once(first).chain(names)))
}

/// The narrow integer a C type name denotes, as [`inferred_type_on`] spells it.
///
/// # Arguments
///
/// * `ty` - A type as a signature or a cast spells it.
pub(in crate::analysis::decompile) fn scalar_width(ty: &str) -> Option<&'static str> {
    match ty {
        "int32_t" | "int" | "long" | "INT" | "LONG" | "HRESULT" => Some("int32_t"),
        "int16_t" | "short" | "SHORT" => Some("int16_t"),
        "int8_t" | "char" | "signed char" => Some("int8_t"),
        "uint8_t" | "bool" | "unsigned char" | "BYTE" | "BOOLEAN" => Some("uint8_t"),
        "uint16_t" | "unsigned short" | "WORD" | "wchar_t" => Some("uint16_t"),
        "uint32_t" | "unsigned int" | "unsigned" | "DWORD" | "unsigned long" | "ULONG" | "UINT" => {
            Some("uint32_t")
        }
        _ => None,
    }
}

/// The result type on the `// signature:` line.
///
/// # Arguments
///
/// * `lines` - The function, header lines included.
pub(in crate::analysis::decompile) fn signature_result(lines: &[String]) -> Option<&str> {
    let sig = lines.iter().find(|l| l.starts_with("// signature: "))?;
    let rest = sig.get("// signature: ".len()..)?.trim();
    let ty = crate::analysis::schema::result_type(rest)?.trim_end_matches(['*', '&', ' ']);
    (!ty.is_empty()).then_some(ty)
}

/// What the declared parameter a whole argument fills says of the value.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(in crate::analysis::decompile) enum Slot {
    /// An integer of 32 bits or fewer, spelled as [`inferred_type_on`] spells
    /// it.
    Narrow(&'static str),
    /// A pointer to a named type, spelled as a declaration writes it
    /// (`char *`, `FILE *`), its qualifiers dropped.
    Pointer(String),
    /// Anything else: a wider integer, a float, a pointer to `void`, or a
    /// type only one platform's rows size.
    Other,
}

/// Returns what the declared parameter token `k` of `l` is passed as says
/// of it.
///
/// The callee is a function the type library declares, a POSIX row before
/// a Windows one, and the name its whole argument. A fixed parameter says
/// its type; a variadic argument of a `printf`-like function (one whose
/// last fixed parameter is its `format`) says what the conversion the
/// format literal gives it reads ([`conversion_slot`]). An integer type
/// that the two platforms size differently (`long`) says nothing, and so
/// does a parameter the two declare with different types (`connect`
/// takes an `int` socket on POSIX and a pointer-wide `SOCKET` on
/// Windows): the text does not say which platform it is.
///
/// # Arguments
///
/// * `l` - The line.
/// * `k` - The name's token.
///
/// # Returns
///
/// The slot, or `None` when the name is no whole argument of a declared
/// call.
pub(in crate::analysis::decompile) fn slot_at(l: &Line<'_>, k: usize) -> Option<Slot> {
    let (callee, index, open) = argument_of(l, k)?;
    let posix = typelib::declared(callee, BinaryFormat::Elf);
    let windows = typelib::declared(callee, BinaryFormat::Pe);
    let decl = posix.or(windows)?;
    if let Some(p) = decl.params.get(index) {
        let other = posix.and(windows).and_then(|w| w.params.get(index));
        return other.is_none_or(|o| o.ty == p.ty).then(|| slot_of(p.ty));
    }
    let format = decl.params.len().checked_sub(1)?;
    if !decl.variadic || decl.params.get(format)?.name != "format" || callee.contains("scanf") {
        return None;
    }
    let literal = argument_token(l, open, format)?;
    conversion_slot(l.word(literal), index - decl.params.len())
}

/// What a declared parameter's C type says of the value passed as it.
///
/// # Arguments
///
/// * `ty` - The type as the library spells it (`const char *`, `int`).
fn slot_of(ty: &str) -> Slot {
    let words: Vec<&str> = ty
        .split(|c: char| c == '*' || c.is_whitespace())
        .filter(|w| !w.is_empty() && !matches!(*w, "const" | "volatile" | "restrict"))
        .collect();
    let stars = ty.matches('*').count();
    if ty.contains('(') || words.is_empty() {
        return Slot::Other;
    }
    if stars > 0 {
        if words == ["void"] && stars == 1 {
            return Slot::Other;
        }
        return Slot::Pointer(format!("{} {}", words.join(" "), "*".repeat(stars)));
    }
    let passes = [BinaryFormat::Elf, BinaryFormat::Pe].map(|f| typelib::pass_of(ty, 64, f));
    match passes {
        [Some(Pass::Int { bits, signed }), other] if bits <= 32 && other == passes[0] => {
            Slot::Narrow(int_name(bits, signed))
        }
        _ => Slot::Other,
    }
}

/// The fixed-width name of an integer type, as [`inferred_type_on`] spells
/// it.
///
/// # Arguments
///
/// * `bits` - 8, 16 or 32.
/// * `signed` - Whether it is signed.
fn int_name(bits: u8, signed: bool) -> &'static str {
    match (bits, signed) {
        (8, true) => "int8_t",
        (8, false) => "uint8_t",
        (16, true) => "int16_t",
        (16, false) => "uint16_t",
        (_, true) => "int32_t",
        (_, false) => "uint32_t",
    }
}

/// The token of argument `index` of the call whose `(` is token `open`,
/// when that argument is exactly one string literal.
///
/// # Arguments
///
/// * `l` - The line.
/// * `open` - The call's `(` token.
/// * `index` - The argument, from zero.
fn argument_token(l: &Line<'_>, open: usize, index: usize) -> Option<usize> {
    let (mut depth, mut commas) = (0usize, 0usize);
    let mut start = Some(open + 1);
    for k in open + 1..l.toks.len() {
        if l.is(k, "(") || l.is(k, "[") {
            depth += 1;
        } else if l.is(k, ")") || l.is(k, "]") {
            if depth == 0 {
                break;
            }
            depth -= 1;
        } else if depth == 0 && l.is(k, ",") {
            commas += 1;
            start = Some(k + 1);
            continue;
        }
        if commas == index && start == Some(k) {
            let single = l.is(k + 1, ",") || l.is(k + 1, ")");
            return (single && l.toks.get(k)?.lex == Lex::Literal).then_some(k);
        }
    }
    None
}

/// What the conversion that reads variadic argument `index` of a `printf`
/// format says of it.
///
/// A `*` width or precision reads an `int` of its own. Without a length
/// modifier an integer conversion reads 32 bits (`%d` an `int`, `%u`,
/// `%x` and `%c` an `unsigned int`), `hh` a `char` and `h` a `short`; `%s`
/// reads a `char *`. Any other conversion (`%p`, `%f`, one with `l`, `z`
/// or `j`) reads a word, a float or something this does not size. glibc's
/// `%m` reads none. A positional argument (`%2$s`) or a conversion this
/// does not know says nothing, since the arguments after it can no longer
/// be counted.
///
/// # Arguments
///
/// * `literal` - The format, as the text spells the literal.
/// * `index` - The variadic argument, from zero.
///
/// # Returns
///
/// The slot, or `None` when the format has no conversion for it.
fn conversion_slot(literal: &str, index: usize) -> Option<Slot> {
    let body = literal.strip_prefix('"')?.strip_suffix('"')?;
    let mut chars = body.chars().peekable();
    let mut n = 0usize;
    let mut take = |slot: Slot| {
        let hit = (n == index).then_some(slot);
        n += 1;
        hit
    };
    while let Some(c) = chars.next() {
        if c != '%' {
            continue;
        }
        if chars.peek() == Some(&'%') {
            chars.next();
            continue;
        }
        let mut length = String::new();
        while let Some(&c) = chars.peek() {
            if c == '*' {
                if let Some(hit) = take(Slot::Narrow("int32_t")) {
                    return Some(hit);
                }
            } else if "hlLqjzt".contains(c) {
                length.push(c);
            } else if c == '$' {
                return None;
            } else if !"-+ #0123456789.'".contains(c) {
                break;
            }
            chars.next();
        }
        let conv = chars.next()?;
        if conv == 'm' {
            continue;
        }
        if !"diouxXcsfFeEgGaApn".contains(conv) {
            return None;
        }
        let signed = matches!(conv, 'd' | 'i');
        let slot = match (conv, length.as_str()) {
            ('d' | 'i' | 'u' | 'x' | 'X' | 'o' | 'c', "") => Slot::Narrow(int_name(32, signed)),
            ('d' | 'i' | 'u' | 'x' | 'X' | 'o', "h") => Slot::Narrow(int_name(16, signed)),
            ('d' | 'i' | 'u' | 'x' | 'X' | 'o', "hh") => Slot::Narrow(int_name(8, signed)),
            ('s', "") => Slot::Pointer("char *".to_owned()),
            _ => Slot::Other,
        };
        if let Some(hit) = take(slot) {
            return Some(hit);
        }
    }
    None
}

/// Tells whether token `k` is an operand of an operator C allows only of
/// an integer: `|`, `^`, `<<`, `>>`, `/`, `%` or `~` on either side, or a
/// binary `&` or `*` after it.
///
/// # Arguments
///
/// * `l` - The line.
/// * `k` - The token.
fn bit_operand(l: &Line<'_>, k: usize) -> bool {
    let text = |j: usize| {
        l.toks
            .get(j)
            .and_then(|t| l.text.get(t.at..t.end))
            .unwrap_or("")
    };
    let integer = |op: &str| {
        matches!(
            op.trim_end_matches('='),
            "|" | "^" | "<<" | ">>" | "/" | "%"
        )
    };
    let before = k.checked_sub(1).map_or("", text);
    let after = text(k + 1);
    integer(before)
        || before == "~"
        || integer(after)
        || matches!(after.trim_end_matches('='), "&" | "*")
}

/// A printf format recovered from the call, or from the `gettext` the
/// format variable was assigned.
enum Resolved {
    /// A string literal, quotes included, as [`conversion_slot`] reads it.
    Literal(String),
    /// `gettext` of a value. The message text is the expression it was called on.
    Message(String),
}

/// The source of argument `index` of the call whose `(` is token `open`.
///
/// # Arguments
///
/// * `l` - The line.
/// * `open` - The call's `(` token.
/// * `index` - The argument, from zero.
///
/// # Returns
///
/// The argument text, or `None` when the call has no such argument.
fn argument_text<'a>(l: &Line<'a>, open: usize, index: usize) -> Option<&'a str> {
    let (mut depth, mut commas) = (0usize, 0usize);
    let mut start = None;
    for k in open + 1..l.toks.len() {
        if l.is(k, "(") || l.is(k, "[") {
            depth += 1;
        } else if l.is(k, ")") || l.is(k, "]") {
            if depth == 0 {
                return (commas == index).then(|| {
                    let end = l.toks.get(k).map_or(l.text.len(), |t| t.at);
                    l.text.get(start.unwrap_or(end)..end).unwrap_or("").trim()
                });
            }
            depth -= 1;
        } else if depth == 0 && l.is(k, ",") {
            if commas == index {
                let end = l.toks.get(k).map_or(l.text.len(), |t| t.at);
                return Some(l.text.get(start.unwrap_or(end)..end).unwrap_or("").trim());
            }
            commas += 1;
            start = None;
            continue;
        }
        if depth == 0 && commas == index && start.is_none() {
            start = Some(l.toks.get(k)?.at);
        }
    }
    None
}

/// The message a `gettext`, `dgettext`, `dcgettext` or `_` call formats.
///
/// # Arguments
///
/// * `expr` - The call, as the text spells it.
///
/// # Returns
///
/// The literal message, [`Resolved::Message`] carrying the message
/// expression when it is a value, or `None` when `expr` is not one of
/// those calls. The call has to be the whole expression: `gettext("%s") + 3`
/// starts at a different conversion, so it says nothing.
fn message_format(expr: &str) -> Option<Resolved> {
    let l = Line::of(expr);
    if l.toks.len() < 3 || !l.is(1, "(") || l.toks.first()?.lex != Lex::Name {
        return None;
    }
    let name = l.word(0);
    let index = match name {
        "gettext" | "_" => 0,
        "dgettext" | "dcgettext" => 1,
        _ => return None,
    };
    if !call_is_whole(&l) {
        return None;
    }
    let msgid = argument_text(&l, 1, index)?;
    if msgid.starts_with('"') {
        Some(Resolved::Literal(msgid.to_owned()))
    } else {
        Some(Resolved::Message(msgid.to_owned()))
    }
}

/// Tells whether `l` is a call and nothing follows it.
///
/// # Arguments
///
/// * `l` - An expression whose second token is `(`.
///
/// # Returns
///
/// Whether the `)` that closes that call is the last token.
fn call_is_whole(l: &Line<'_>) -> bool {
    let mut depth = 0usize;
    for k in 1..l.toks.len() {
        if l.is(k, "(") {
            depth += 1;
        } else if l.is(k, ")") {
            let Some(next) = depth.checked_sub(1) else {
                return false;
            };
            depth = next;
            if depth == 0 {
                return k + 1 == l.toks.len();
            }
        }
    }
    false
}

/// The words before a line's `// @` address comment, `None` when it has
/// none.
///
/// # Arguments
///
/// * `line` - A line of the function.
fn global_words(line: &str) -> Option<impl Iterator<Item = &str>> {
    let (code, note) = line.split_once("//")?;
    note.contains('@')
        .then(|| code.split(|c: char| !c.is_ascii_alphanumeric() && c != '_'))
}

/// The format string `expr` prints, following one assignment of a name.
///
/// # Arguments
///
/// * `text` - The function, header lines included.
/// * `expr` - A format argument: a literal, a `gettext` call, or a name.
/// * `depth` - Assignments already followed. Stops at [`FOLLOW_MAX`].
/// * `before` - The line index of the use. Only an earlier assignment counts.
///
/// # Returns
///
/// The format, or `None` when `expr` is not one of those.
fn resolved_format(text: &Text<'_>, expr: &str, depth: u8, before: usize) -> Option<Resolved> {
    if depth >= FOLLOW_MAX {
        return None;
    }
    let expr = expr.trim();
    if expr.starts_with('"') && expr.ends_with('"') {
        return Some(Resolved::Literal(expr.to_owned()));
    }
    if let Some(got) = message_format(expr) {
        return Some(got);
    }
    if !is_ident(expr) {
        return None;
    }
    resolved_format(text, text.sole_rhs(expr, before)?, depth + 1, before)
}

/// What a variadic format argument is, when the format is not itself a
/// literal on the call.
///
/// The format may be a `gettext` of a literal, or a variable assigned
/// once from one: the conversion then says the operand's type, as
/// [`slot_at`] does for a literal written on the call. A `gettext` of a
/// parameter takes the type the callers' literals agree on
/// ([`agreed_slot`]) and says nothing when that message is unknown.
///
/// # Arguments
///
/// * `text` - The function, header lines included.
/// * `l` - The line.
/// * `k` - The operand's token.
/// * `before` - The index of the line. Only an earlier assignment of the format counts.
///
/// # Returns
///
/// The slot, or `None` when the call shows none.
fn format_slot(text: &Text<'_>, l: &Line<'_>, k: usize, before: usize) -> Option<Slot> {
    let (callee, index, open) = argument_of(l, k)?;
    if callee.contains("scanf") {
        return None;
    }
    let posix = typelib::declared(callee, BinaryFormat::Elf);
    let windows = typelib::declared(callee, BinaryFormat::Pe);
    let decl = posix.or(windows)?;
    if posix
        .zip(windows)
        .is_some_and(|(p, w)| p.variadic != w.variadic || p.params.len() != w.params.len())
    {
        return None;
    }
    let format = decl.params.len().checked_sub(1)?;
    if !decl.variadic || decl.params.get(format)?.name != "format" || index < decl.params.len() {
        return None;
    }
    let expr = argument_text(l, open, format)?;
    let variadic = index - decl.params.len();
    match resolved_format(text, expr, 0, before)? {
        Resolved::Literal(lit) => conversion_slot(&lit, variadic),
        Resolved::Message(msgid) => agreed_slot(text.indexed.lines(), msgid.trim(), variadic),
    }
}

/// The pointer type the caller literals of `msgid` agree on for variadic
/// argument `index`.
///
/// A literal with no conversion at `index` says nothing. A positional
/// conversion (`%2$s`), a conversion this cannot read (`%I64u`), two
/// pointers that disagree, or a message the body assigns refuses the
/// operand. An integer conversion is returned, not dropped: another call
/// in the same function must not type that operand as a pointer. An
/// unknown message is not guessed. An assignment moves the text the
/// callers passed (`a1 += 3` makes `"%s %lu"` read `%lu`).
///
/// # Arguments
///
/// * `lines` - The function, header lines included.
/// * `msgid` - The message expression, a parameter name when the callers
///   are what shows the text.
/// * `index` - The variadic argument, from zero.
///
/// # Returns
///
/// The pointer slot, or `None` when the notes do not agree on one.
fn agreed_slot(lines: &[String], msgid: &str, index: usize) -> Option<Slot> {
    if !is_ident(msgid) || assigned_values(lines, msgid) > 0 {
        return None;
    }
    let mut found = None;
    for lit in quoted(header_note(lines, &format!("// formats {msgid}:"))?)? {
        if lit.contains('$') || !caller_format_readable(&lit) {
            return None;
        }
        match conversion_slot(&lit, index) {
            None => {}
            Some(Slot::Pointer(ty)) => {
                if found.as_ref().is_some_and(|have| have != &ty) {
                    return None;
                }
                found = Some(ty);
            }
            Some(slot @ (Slot::Narrow(_) | Slot::Other)) => return Some(slot),
        }
    }
    found.map(Slot::Pointer)
}

/// Whether every conversion in `literal` is one [`conversion_slot`] can count.
///
/// A caller note is evidence only when the whole format can be read. An
/// unknown conversion (`%I64u`) is not "no argument": the arguments after
/// it cannot be counted, so one readable sibling must not type the operand.
///
/// # Arguments
///
/// * `literal` - The format, quotes included, as the note spells it.
///
/// # Returns
///
/// `false` when a conversion is positional, truncated, or not in the set
/// [`conversion_slot`] sizes. A format with no conversion is readable.
fn caller_format_readable(literal: &str) -> bool {
    let Some(body) = literal.strip_prefix('"').and_then(|s| s.strip_suffix('"')) else {
        return false;
    };
    let mut chars = body.chars().peekable();
    while let Some(c) = chars.next() {
        if c != '%' {
            continue;
        }
        if chars.peek() == Some(&'%') {
            chars.next();
            continue;
        }
        while let Some(&c) = chars.peek() {
            if c == '*' || "hlLqjzt".contains(c) || "-+ #0123456789.'".contains(c) {
                chars.next();
                continue;
            }
            if c == '$' {
                return false;
            }
            break;
        }
        let Some(conv) = chars.next() else {
            return false;
        };
        if conv == 'm' {
            continue;
        }
        if !"diouxXcsfFeEgGaApn".contains(conv) {
            return false;
        }
    }
    true
}

/// The quoted literals on a `// formats` note.
///
/// # Arguments
///
/// * `rest` - The note after its prefix, quotes included.
///
/// # Returns
///
/// The literals as [`conversion_slot`] reads them, or `None` when a quote
/// does not close.
fn quoted(rest: &str) -> Option<Vec<String>> {
    let bytes = rest.as_bytes();
    let mut out = Vec::new();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b' ' {
            i += 1;
            continue;
        }
        if bytes[i] != b'"' {
            return None;
        }
        let start = i;
        let before = out.len();
        i += 1;
        while i < bytes.len() {
            if bytes[i] == b'\\' {
                i = i.checked_add(2)?;
                continue;
            }
            if bytes[i] == b'"' {
                i += 1;
                out.push(rest.get(start..i)?.to_owned());
                break;
            }
            i += 1;
        }
        if out.len() == before {
            return None;
        }
    }
    Some(out)
}

/// Returns what follows `prefix` on the header line that starts with it.
///
/// The notes for this pass stand under the signature, so the body is not
/// searched: every read of a local asks for one.
///
/// # Arguments
///
/// * `lines` - The function, header lines first.
/// * `prefix` - What the note starts with, `// callee sub_1000: `.
fn header_note<'l>(lines: &'l [String], prefix: &str) -> Option<&'l str> {
    lines
        .iter()
        .take_while(|l| l.starts_with("//"))
        .find_map(|l| l.strip_prefix(prefix))
}

/// [`slot_at`], the callee notes ([`callee_slot`]), and the format a
/// `gettext` hides from it.
///
/// # Arguments
///
/// * `text` - The function, header lines included.
/// * `l` - The line.
/// * `k` - The name's token.
/// * `before` - The index of the line.
///
/// # Returns
///
/// The slot, or `None` when the name is not a whole argument of a
/// declared call.
fn known_slot(text: &Text<'_>, l: &Line<'_>, k: usize, before: usize) -> Option<Slot> {
    slot_at(l, k)
        .or_else(|| callee_slot(text.indexed.lines(), l, k))
        .or_else(|| format_slot(text, l, k, before))
}

/// Returns what a `// callee` note says of token `k` of `l`: the pointer
/// type the function it is passed to whole gives that parameter in its
/// own text.
///
/// # Arguments
///
/// * `lines` - The function, header lines and notes included.
/// * `l` - The line.
/// * `k` - The name's token.
///
/// # Returns
///
/// The slot, or `None` when the name is no whole argument of a call a
/// note names, or the note gives that parameter no type.
fn callee_slot(lines: &[String], l: &Line<'_>, k: usize) -> Option<Slot> {
    let (callee, index, _) = argument_of(l, k)?;
    let types = header_note(lines, &format!("// callee {callee}: "))?;
    let ty = types.split('|').nth(index)?;
    (ty != "-").then(|| slot_of(ty))
}

/// The pointer type the declared calls a parameter is passed to whole
/// agree it is, when nothing else in the body says otherwise.
///
/// Every call that passes the parameter whole as a pointer must name the
/// same type ([`slot_at`], or [`format_slot`] when a `gettext` holds the
/// format), none as an integer, and the parameter is never
/// assigned or cast to a narrow integer. A `char *` takes any other use,
/// since its arithmetic counts bytes as the text's does; any other type
/// takes it only when every use hands the value on whole ([`whole_read`]),
/// so no arithmetic or load reads it as something it is not. No type takes
/// a value some use masks, shifts, multiplies or divides ([`bit_operand`]),
/// which C allows of no pointer. A call
/// passing a copy of the parameter that only steps from it ([`copies`])
/// says the same of the parameter. Every use is on a line that names the
/// parameter or a copy as a word, so only those lines are read. A call
/// needs a `(` ([`argument_of`]). Check once per line so a long chain of
/// assignments is not tokenized again for each copy it makes.
///
/// # Arguments
///
/// * `text` - The function, header lines included.
/// * `param` - The parameter name.
///
/// # Returns
///
/// The type as a declaration spells it (`char *`), or `None`.
fn api_pointer(text: &Text<'_>, param: &str) -> Option<String> {
    let indexed = &text.indexed;
    let lines = indexed.lines();
    if assigned_values(indexed.naming(param), param) > 0 {
        return None;
    }
    let mut found: Option<String> = None;
    let mut whole = true;
    for (before, line) in indexed
        .naming_at(param)
        .filter(|(_, l)| !l.starts_with("//"))
    {
        let l = Line::of(line);
        for at in word_positions(line, param) {
            let u64_deref = line
                .get(..at)
                .is_some_and(|h| h.ends_with("*(uint64_t*)") || h.ends_with("((uint64_t*)"));
            if !u64_deref && cast_before(line.get(..at).unwrap_or("")).is_some() {
                return None;
            }
            let field_zero = line
                .get(at + param.len()..)
                .is_some_and(|r| r.starts_with("->field_0x0"));
            let elem_deref = u64_deref || field_zero;
            let k = l.token_at(at);
            let cut = k.filter(|_| field_zero).map(|k| without_field_zero(&l, k));
            match k.and_then(|k| known_slot(text, cut.as_ref().unwrap_or(&l), k, before)) {
                Some(Slot::Narrow(_)) => return None,
                Some(Slot::Pointer(mut t)) => {
                    if elem_deref && t == "char *" {
                        t = "char **".to_owned();
                    }
                    found = Some(agreed(found.as_deref(), t)?);
                }
                Some(Slot::Other) | None => {
                    if k.is_some_and(|k| bit_operand(&l, k)) {
                        return None;
                    }
                    whole &= k.is_some_and(|k| whole_read(&l, k)) || elem_deref;
                }
            }
        }
    }
    let mut calls = BTreeMap::new();
    for copy in copies(indexed, param)
        .into_iter()
        .chain(for_init_copies(indexed, param))
    {
        for (before, line) in indexed
            .naming_at(&copy)
            .filter(|(_, l)| !l.starts_with("//") && l.contains('('))
        {
            let l = calls.entry(before).or_insert_with(|| Line::of(line));
            for at in word_positions(line, &copy) {
                let elem_deref = line
                    .get(..at)
                    .is_some_and(|h| h.ends_with("*(uint64_t*)") || h.ends_with("((uint64_t*)"));
                match l.token_at(at).and_then(|k| known_slot(text, l, k, before)) {
                    Some(Slot::Narrow(_)) => return None,
                    Some(Slot::Pointer(mut t)) => {
                        if elem_deref && t == "char *" {
                            t = "char **".to_owned();
                        }
                        found = Some(agreed(found.as_deref(), t)?);
                    }
                    Some(Slot::Other) | None => {}
                }
            }
        }
    }
    match found {
        Some(t) => (t == "char *"
            || whole
            || (t == "char **" && locals::string_pointer_array(lines, param)))
        .then_some(t),
        None => locals::string_pointer_array(lines, param).then(|| "char **".to_owned()),
    }
}

/// Returns `l` read as if the `->field_0x0` after token `k` were not
/// written, so an element of a pointer array reads as its array.
///
/// The `->` and the field are the two tokens after `k`. Cutting them from
/// the text instead joins the name with any word bytes after the field,
/// but no reader of a slot reads token `k`'s own text, and the lexer
/// starts each token afresh, so every other token is the same: the
/// answer is the one the cut text gives.
///
/// # Arguments
///
/// * `l` - The line.
/// * `k` - The token the field follows.
fn without_field_zero<'t>(l: &Line<'t>, k: usize) -> Line<'t> {
    Line {
        text: l.text,
        toks: l
            .toks
            .iter()
            .take(k + 1)
            .chain(l.toks.iter().skip(k + 3))
            .copied()
            .collect(),
    }
}

/// Returns the pointer type two pieces of evidence agree on: the same
/// type, or `char *` where the other is a byte pointer (`uint8_t *`),
/// which reads the same bytes.
///
/// # Arguments
///
/// * `found` - The type the earlier evidence gave, if any.
/// * `t` - The type this evidence gives.
///
/// # Returns
///
/// The agreed type, or `None` when the two disagree.
fn agreed(found: Option<&str>, t: String) -> Option<String> {
    match found {
        None => Some(t),
        Some(f) if f == t => Some(t),
        Some("uint8_t *") if t == "char *" => Some(t),
        Some("char *") if t == "uint8_t *" => Some("char *".to_owned()),
        Some(_) => None,
    }
}

#[cfg(test)]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
mod tests;
