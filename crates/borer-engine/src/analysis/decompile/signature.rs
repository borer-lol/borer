//! How a decompiled function is called: the convention its code shows and
//! the signature its text prints.
//!
//! A run passes its arguments where the decompiler reads them (the
//! registers of the function's convention, then the stack past the return
//! address and any shadow space), and types each one by the signature the
//! reader sees, so a run and the text agree on what `a2` is.

use crate::isa::x86::Register;

use super::abi;
use super::ctext::{Base, CTy, Tok, leading_type, split_top, tokens};
use super::data_model::DataModel;
use super::line::{is_ident, is_ident_char, is_param_name, word_positions};
use crate::analysis::{Analysis, Overlay};
use crate::emulate::Emulator;
use crate::num::from_usize;
use crate::program::Program;

/// How a function takes its arguments: the registers in order, then the
/// stack from a frame offset.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Passing {
    /// The convention: its integer and floating argument registers.
    pub(crate) conv: abi::Conv,
    /// Frame offset of the first stack-passed argument, past the return
    /// address and any shadow space.
    pub(crate) first_stack: u64,
    /// The stack word in bytes.
    pub(crate) word: u64,
}

impl Passing {
    /// Puts arguments where a callee entered with the stack pointer at
    /// `sp` reads them.
    ///
    /// # Arguments
    ///
    /// * `emu` - The machine.
    /// * `sp` - The stack pointer the callee is entered with.
    /// * `args` - The argument values, in order; a floating one is its bits.
    /// * `floats` - A bit per argument position that is floating
    ///   ([`float_mask`]).
    pub(crate) fn place(&self, emu: &mut Emulator<'_>, sp: u64, args: &[u64], floats: u8) {
        for (i, v) in args.iter().enumerate() {
            self.place_arg(emu, sp, i, *v, floats);
        }
    }

    /// Puts one argument where a callee entered with the stack pointer at
    /// `sp` reads it, leaving the others as they are.
    ///
    /// # Arguments
    ///
    /// * `emu` - The machine.
    /// * `sp` - The stack pointer the callee is entered with.
    /// * `i` - The argument's position from zero: `a1` is 0.
    /// * `v` - The value; a floating one is its bits.
    /// * `floats` - A bit per argument position that is floating.
    pub(crate) fn place_arg(&self, emu: &mut Emulator<'_>, sp: u64, i: usize, v: u64, floats: u8) {
        match self.conv.arg_reg(i, floats) {
            Some(r) if r.is_xmm() => emu.set_xmm(r.number(), u128::from(v)),
            Some(r) => {
                emu.set_register(register_name(r), v);
            }
            None => {
                let at = sp.wrapping_add(self.stack_offset(i));
                poke_word(emu, at, v, self.word);
            }
        }
    }

    /// Checks that a run can pass parameters of these kinds.
    ///
    /// # Arguments
    ///
    /// * `kinds` - The parameters' kinds, in order.
    ///
    /// # Errors
    ///
    /// When one is floating and some parameter has no register of the
    /// convention: a run passes floats in registers only.
    pub(crate) fn carries(&self, kinds: &[Kind]) -> Result<(), String> {
        let floats = float_mask(kinds.iter().map(|k| matches!(k, Kind::Float(_))));
        match self.stacked(kinds.len(), floats) {
            Some(i) => Err(format!(
                "a{} is passed on the stack, and a run passes floating parameters only where every parameter has a register",
                i + 1
            )),
            None => Ok(()),
        }
    }

    /// The first of a call's arguments the convention puts on the stack,
    /// when one of them is floating: where [`Passing::place`] cannot put
    /// it, since it lays the stack out for integers alone.
    ///
    /// # Arguments
    ///
    /// * `count` - How many arguments.
    /// * `floats` - A bit per argument position that is floating.
    pub(crate) fn stacked(&self, count: usize, floats: u8) -> Option<usize> {
        (0..count).find(|&i| floats != 0 && self.conv.arg_reg(i, floats).is_none())
    }

    /// The frame offset of a stack-passed argument.
    ///
    /// # Arguments
    ///
    /// * `i` - The argument's position from zero, past the registers.
    pub(super) fn stack_offset(&self, i: usize) -> u64 {
        let past = from_usize(i.saturating_sub(self.conv.args.len()));
        self.first_stack.wrapping_add(past.wrapping_mul(self.word))
    }
}

/// How a function takes its arguments, as its decompilation reads them.
///
/// The convention is the function's own [`super::Shape`], read through the
/// memo its callers' decompilations read it from.
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `analysis` - Its functions.
/// * `overlay` - User names.
/// * `entry` - The function's entry; an address no function starts at
///   (an import's stub) takes the target's default convention.
///
/// # Returns
///
/// The registers and the stack layout its arguments use.
pub(crate) fn passing(
    program: &Program,
    analysis: &Analysis,
    overlay: &Overlay,
    entry: u64,
) -> Passing {
    let bitness = program.arch.bitness().unwrap_or(64);
    let conv = match analysis.function(entry).filter(|f| f.entry == entry) {
        Some(f) => {
            abi::shape(
                program,
                analysis,
                overlay,
                overlay.fingerprint(),
                f,
                bitness,
            )
            .conv
        }
        None => abi::conv(program, bitness),
    };
    let word = conv.word.unsigned_abs();
    Passing {
        conv: *conv,
        first_stack: word.wrapping_add(conv.shadow.unsigned_abs()),
        word,
    }
}

/// The emulator's name of a general register.
///
/// # Arguments
///
/// * `r` - The register, any width.
fn register_name(r: Register) -> &'static str {
    match r.full_register() {
        Register::RAX => "rax",
        Register::RBX => "rbx",
        Register::RCX => "rcx",
        Register::RDX => "rdx",
        Register::RSI => "rsi",
        Register::RDI => "rdi",
        Register::RBP => "rbp",
        Register::RSP => "rsp",
        Register::R8 => "r8",
        Register::R9 => "r9",
        Register::R10 => "r10",
        Register::R11 => "r11",
        Register::R12 => "r12",
        Register::R13 => "r13",
        Register::R14 => "r14",
        _ => "r15",
    }
}

/// Writes the low `n` bytes of a value, little-endian.
///
/// # Arguments
///
/// * `emu` - The machine.
/// * `at` - The first address.
/// * `v` - The value.
/// * `n` - How many bytes, at most 8.
pub(super) fn poke_word(emu: &mut Emulator<'_>, at: u64, v: u64, n: u64) {
    for k in 0..n.min(8) {
        emu.poke(at.wrapping_add(k), crate::num::lo8(v >> (k * 8)));
    }
}

/// How a parameter's declared type reads, for typing an input.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Kind {
    /// An integer of this many bits, and whether it is signed.
    Int(u8, bool),
    /// A pointer.
    Pointer,
    /// A floating value of this many bits.
    Float(u8),
    /// A type this does not compute with.
    Other,
}

impl Kind {
    /// How a type reads.
    ///
    /// # Arguments
    ///
    /// * `ty` - The type.
    pub(super) fn of(ty: CTy) -> Self {
        if ty.is_ptr() {
            return Self::Pointer;
        }
        match ty.base {
            Base::Int(bits, signed) => Self::Int(bits, signed),
            Base::Float(bits) => Self::Float(bits),
            Base::Void | Base::Opaque | Base::Wide => Self::Other,
        }
    }
}

/// Reads one parameter of a signature: its type and its name.
///
/// A function pointer (`uint64_t (*a1)(uint64_t)`) is named inside its
/// parentheses and read as `void *`, a pointer to the code it calls.
///
/// # Arguments
///
/// * `toks` - The parameter's tokens.
/// * `word` - The machine word in bits.
pub(super) fn parameter(toks: &[Tok], word: u8) -> Option<(String, CTy)> {
    if let Some(k) = toks.iter().position(|t| *t == Tok::Punct("("))
        && let (Some(Tok::Punct("*")), Some(Tok::Name(n)), Some(Tok::Punct(")"))) =
            (toks.get(k + 1), toks.get(k + 2), toks.get(k + 3))
    {
        return Some((n.clone(), CTy::of(Base::Void).to()));
    }
    let (name_at, name) = toks.iter().enumerate().rev().find_map(|(k, t)| match t {
        Tok::Name(n) => Some((k, n.clone())),
        _ => None,
    })?;
    let ty_toks = toks.get(..name_at)?;
    let ty = leading_type(ty_toks, word).map_or(CTy::int(word, false), |(t, used)| {
        let stars = ty_toks
            .get(used..)
            .unwrap_or(&[])
            .iter()
            .filter(|t| matches!(t, Tok::Punct("*" | "&")))
            .count();
        (0..stars).fold(t, |t, _| t.to())
    });
    Some((name, ty))
}

/// The signature a decompiled function's text prints.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Signature {
    /// The line as printed, after `// signature: `.
    pub(crate) text: String,
    /// The parameters in order, with their types.
    pub(super) params: Vec<(String, CTy)>,
    /// The return type, `None` for `void`.
    pub(super) ret: Option<CTy>,
    /// The return type's words as printed, empty for a pointer.
    pub(super) ret_words: String,
    /// The machine word in bits.
    word: u8,
    /// The list ends in `...`: the function reads arguments past these.
    variadic: bool,
}

impl Signature {
    /// How the parameters read, in order.
    pub(crate) fn parameter_kinds(&self) -> Vec<Kind> {
        self.params.iter().map(|(_, ty)| Kind::of(*ty)).collect()
    }

    /// How the parameters read, for a run that draws its inputs from them.
    ///
    /// # Errors
    ///
    /// When the function is variadic: a run passes only the listed
    /// parameters, and the arguments past them, which the binary reads
    /// from the registers its prologue saves, are none the text can read.
    pub(crate) fn drawn_kinds(&self) -> Result<Vec<Kind>, String> {
        if self.variadic {
            return Err("its variable arguments are not passed by a run".to_owned());
        }
        Ok(self.parameter_kinds())
    }

    /// A bit per parameter position that is floating ([`float_mask`]).
    pub(crate) fn floats(&self) -> u8 {
        float_mask(
            self.parameter_kinds()
                .iter()
                .map(|k| matches!(k, Kind::Float(_))),
        )
    }

    /// How the return type reads and its width, `None` for `void`.
    pub(crate) fn return_kind(&self) -> Option<(Kind, u8)> {
        let ty = self.ret?;
        Some((Kind::of(ty), ty.bits(self.word).unwrap_or(self.word)))
    }
}

/// Reads the signature a decompiled function's text prints on its
/// `// signature:` line.
///
/// # Arguments
///
/// * `text` - The function's text, header first.
/// * `word` - The machine word in bits.
///
/// # Errors
///
/// When the text has no signature line, or it does not read.
pub(crate) fn printed(text: &str, word: u8) -> Result<Signature, String> {
    let line = text
        .lines()
        .take_while(|l| !l.trim().is_empty())
        .find_map(|l| l.trim().strip_prefix("// signature: "))
        .ok_or("the text has no signature line")?;
    let toks = tokens(line)?;
    let close = toks
        .iter()
        .rposition(|t| *t == Tok::Punct(")"))
        .ok_or("a signature without parameters")?;
    let mut depth = 0usize;
    let open = (toks.iter().take(close + 1))
        .rposition(|t| {
            match t {
                Tok::Punct(")") => depth += 1,
                Tok::Punct("(") => depth = depth.saturating_sub(1),
                _ => {}
            }
            depth == 0
        })
        .ok_or("a signature without parameters")?;
    let lead = toks.get(..open).unwrap_or(&[]);
    let ret_toks = lead.get(..lead.len().saturating_sub(1)).unwrap_or(&[]);
    let ret = parameter(&[ret_toks, &[Tok::Name("r".to_owned())]].concat(), word)
        .map(|(_, ty)| ty)
        .filter(|ty| *ty != CTy::of(Base::Void));
    let pointer = ret_toks.iter().any(|t| matches!(t, Tok::Punct("*" | "&")));
    let used = leading_type(ret_toks, word).map_or(0, |(_, used)| used);
    let ret_words: Vec<&str> = (ret_toks.iter().take(if pointer { 0 } else { used }))
        .filter_map(|t| match t {
            Tok::Name(n) => Some(n.as_str()),
            _ => None,
        })
        .collect();
    let ret_words = ret_words.join(" ");
    let mut params = Vec::new();
    let mut variadic = false;
    for p in split_top(toks.get(open + 1..close).unwrap_or(&[]), ",") {
        variadic |= p == [Tok::Punct("...")];
        if p.is_empty() || p == [Tok::Punct("...")] || p == [Tok::Name("void".to_owned())] {
            continue;
        }
        params.push(parameter(p, word).ok_or("a parameter that does not read")?);
    }
    Ok(Signature {
        text: line.to_owned(),
        params,
        ret,
        ret_words,
        word,
        variadic,
    })
}

impl Signature {
    /// Returns the signature with its integer parameters and result as a run
    /// reads them ([`DataModel::run_type`]).
    ///
    /// # Arguments
    ///
    /// * `text` - The text that prints it.
    /// * `model` - What the names of the types mean.
    pub(super) fn run_by(mut self, text: &str, model: DataModel<'_>) -> Self {
        let ret = self.ret;
        self.ret = ret.map(|printed| model.run_type(&self.ret_words, printed));
        for (name, spelled) in signature_params(text) {
            let mut declared = self.params.iter_mut();
            if let Some((_, ty)) = declared.find(|(param, _)| *param == name) {
                *ty = model.run_type(&spelled, *ty);
            }
        }
        self
    }
}

/// Reads the signature a function's text prints ([`printed`]), its integer
/// parameters and result by the typedefs and the data model of the file
/// ([`DataModel::run_type`]).
///
/// # Arguments
///
/// * `text` - The function's text, header first.
/// * `program` - The file.
/// * `overlay` - The user's types.
///
/// # Errors
///
/// As [`printed`].
pub(crate) fn printed_in(
    text: &str,
    program: &Program,
    overlay: &Overlay,
) -> Result<Signature, String> {
    let signature = printed(text, program.arch.word_bits())?;
    Ok(signature.run_by(text, DataModel::of(program, overlay)))
}

/// A bit per argument position that is floating, as
/// [`Conv::arg_reg`](abi::Conv::arg_reg) reads them: the first eight.
///
/// # Arguments
///
/// * `floating` - Per position, in order, whether it is floating.
pub(crate) fn float_mask(floating: impl Iterator<Item = bool>) -> u8 {
    floating
        .take(8)
        .enumerate()
        .filter(|(_, f)| *f)
        .fold(0, |m, (i, _)| m | (1 << i))
}

/// Drops from a 32-bit signature the word after each `double` parameter
/// when the body never names it.
///
/// A `double` on a 32-bit stack is two words, and the second is its high
/// half, which every caller pushes as part of it: listed on its own, the
/// header claims an argument no caller passes. A body that reads the half
/// by itself (to test the sign or the exponent) keeps it.
///
/// # Arguments
///
/// * `lines` - The function, header lines included.
/// * `sig` - Index of the `// signature:` line.
pub(super) fn drop_high_halves(lines: &mut [String], sig: usize) {
    let number = |name: &str| name.strip_prefix('a')?.parse::<u32>().ok();
    let params: Vec<(String, String)> = lines[sig]
        .split(['(', ',', ')'])
        .filter_map(|p| {
            let (ty, name) = p.trim().rsplit_once(' ')?;
            is_param_name(name).then(|| (ty.trim().to_owned(), name.to_owned()))
        })
        .collect();
    for pair in params.windows(2) {
        let [(ty, name), (next_ty, next)] = pair else {
            continue;
        };
        let follows = number(name)
            .zip(number(next))
            .is_some_and(|(n, m)| n.checked_add(1) == Some(m));
        let named = lines
            .iter()
            .any(|l| !l.starts_with("//") && !word_positions(l, next).is_empty());
        if ty != "double" || next_ty != "uint32_t" || !follows || named {
            continue;
        }
        for end in [",", ")"] {
            lines[sig] = lines[sig].replace(&format!(", uint32_t {next}{end}"), end);
        }
    }
}

/// The parameters the signature declares, by name, with their declared
/// types.
///
/// # Arguments
///
/// * `text` - A decompiled function, header lines first.
///
/// # Returns
///
/// `(name, type)` per parameter, in order; empty without a signature.
pub(super) fn signature_params(text: &str) -> Vec<(String, String)> {
    signature_places(text).into_iter().flatten().collect()
}

/// Returns the parameters the signature declares with an integer type the file
/// settles, each with that type ([`DataModel::integer`]).
///
/// # Arguments
///
/// * `text` - A decompiled function, header lines first.
/// * `model` - What the file's type names mean.
pub(super) fn integer_params(
    text: &str,
    model: DataModel<'_>,
) -> impl Iterator<Item = (String, CTy)> {
    (signature_params(text).into_iter())
        .filter_map(move |(name, ty)| Some((name, model.integer(&ty)?)))
}

/// Finds the parameter list in a generated signature, excluding its parentheses.
///
/// # Arguments
///
/// * `line` - A header line.
///
/// # Returns
///
/// The byte range of the parameters, or `None` without a complete signature.
pub(super) fn parameter_range(line: &str) -> Option<std::ops::Range<usize>> {
    if !line.starts_with("// signature: ") {
        return None;
    }
    let body = line
        .strip_suffix(" const")
        .unwrap_or(line)
        .strip_suffix(')')?;
    let mut depth = 0usize;
    let open = body.char_indices().rev().find_map(|(i, c)| {
        match c {
            ')' | '>' => depth += 1,
            '(' if depth == 0 => return Some(i),
            '(' | '<' => depth = depth.saturating_sub(1),
            _ => {}
        }
        None
    })?;
    Some(open + 1..body.len())
}

/// The signature's parameter places, in order, nesting in the function's
/// name (`Pair<int, int>::f`) and in the types (`int (*)(int, int)`)
/// tracked.
///
/// # Arguments
///
/// * `text` - A decompiled function, header lines first.
///
/// # Returns
///
/// `(name, type)` per place, `None` for one with no plain name (`...`, a
/// function pointer spelled around its name); empty without a signature.
pub(super) fn signature_places(text: &str) -> Vec<Option<(String, String)>> {
    let Some(params) = text
        .lines()
        .find(|l| l.starts_with("// signature: "))
        .and_then(|l| l.get(parameter_range(l)?))
    else {
        return Vec::new();
    };
    let mut parts: Vec<&str> = Vec::new();
    let (mut depth, mut start) = (0usize, 0);
    for (i, c) in params.char_indices() {
        match c {
            '(' | '<' => depth += 1,
            ')' | '>' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                parts.push(&params[start..i]);
                start = i + 1;
            }
            _ => {}
        }
    }
    parts.push(&params[start..]);
    parts
        .into_iter()
        .map(|p| {
            let p = p.trim();
            let name_at = p.rfind(|c: char| !is_ident_char(c))? + 1;
            let (ty, name) = (p.get(..name_at)?.trim(), p.get(name_at..)?);
            is_ident(name).then(|| (name.to_owned(), ty.to_owned()))
        })
        .collect()
}

#[cfg(test)]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
mod tests {
    use super::{Kind, printed_in};
    use crate::analysis::Overlay;
    use crate::program::{Arch, BinaryFormat, Program};

    /// A result is as wide as the file has its type, so a run compares all of
    /// an ELF's `long` and the low half of a Windows one.
    #[test]
    fn a_result_is_as_wide_as_the_file_has_its_type() {
        let int = |bits, signed| Some((Kind::Int(bits, signed), bits));
        for (ty, on_pe, on_elf) in [
            ("long", int(32, true), int(64, true)),
            ("const unsigned long", int(32, false), int(64, false)),
            ("uLong", int(32, false), int(64, false)),
            ("long long", int(64, true), int(64, true)),
            ("int", int(32, true), int(32, true)),
            (
                "long *",
                Some((Kind::Pointer, 64)),
                Some((Kind::Pointer, 64)),
            ),
            (
                "double",
                Some((Kind::Float(64), 64)),
                Some((Kind::Float(64), 64)),
            ),
            ("void", None, None),
        ] {
            for (format, expected) in [(BinaryFormat::Pe, on_pe), (BinaryFormat::Elf, on_elf)] {
                let mut p = Program::raw(vec![0xc3], Arch::X86_64, 0, None, Vec::new());
                p.format = format;
                p.debug_typedefs
                    .state("uLong", Some("unsigned long".to_owned()));
                let text = format!("// signature: {ty} f(uint64_t a1)\nreturn a1;\n");
                let signature = printed_in(&text, &p, &Overlay::default()).expect("it reads");
                assert_eq!(signature.return_kind(), expected, "{ty} in {format:?}");
            }
        }
    }

    /// A result and a parameter whose width the file does not settle are read
    /// at the word, as the lifting reads them, and one it settles stays narrow.
    #[test]
    fn a_type_of_no_certain_width_is_read_at_the_word() {
        let (pe, elf, raw) = (BinaryFormat::Pe, BinaryFormat::Elf, BinaryFormat::Raw);
        let macho = BinaryFormat::MachO;
        for (ty, format, expected) in [
            ("long", raw, Kind::Int(64, true)),
            ("DWORD", raw, Kind::Int(64, false)),
            ("DWORD", elf, Kind::Int(64, false)),
            ("const ULONG", elf, Kind::Int(64, false)),
            ("wchar_t", elf, Kind::Int(64, false)),
            ("LONG", elf, Kind::Int(64, true)),
            ("DWORD", pe, Kind::Int(32, false)),
            ("wchar_t", pe, Kind::Int(16, false)),
            ("int", raw, Kind::Int(32, true)),
            ("DWORD *", elf, Kind::Pointer),
            ("u_long", macho, Kind::Int(64, false)),
            ("clock_t", macho, Kind::Int(64, true)),
            ("RVA", elf, Kind::Int(64, false)),
            ("u_int", elf, Kind::Int(32, false)),
            ("u_long *", macho, Kind::Pointer),
            ("Player", elf, Kind::Other),
        ] {
            let mut p = Program::raw(vec![0xc3], Arch::X86_64, 0, None, Vec::new());
            p.format = format;
            let text = format!("// signature: {ty} f({ty} a1)\nreturn a1;\n");
            let signature = printed_in(&text, &p, &Overlay::default()).expect("it reads");
            let result = signature.return_kind().map(|(kind, _)| kind);
            assert_eq!(result, Some(expected), "{ty} in {format:?}");
            assert_eq!(
                signature.parameter_kinds(),
                [expected],
                "{ty} in {format:?}"
            );
        }
    }
}
