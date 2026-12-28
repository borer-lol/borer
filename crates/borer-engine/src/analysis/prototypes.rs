//! Declared prototypes for imports whose arity the code cannot show.
//!
//! A call to an import reaches a thunk or an address table, never a body, so
//! the scan that counts the argument registers a callee reads has nothing to
//! read. Without a declaration the renderer can pass only the registers the
//! caller set, which drops a parameter the caller passes on untouched, every
//! stack argument (`BCryptCreateHash` takes seven, `CreateFileW` seven) and
//! the `double` `sin` takes in `xmm0`.
//!
//! The table ([`TABLE`], `prototypes.tsv`) holds facts about the published
//! prototypes and nothing of their text: per function, what each declared
//! parameter is to the 64-bit convention (a pointer, an integer, a float),
//! the stack words the parameters take on a 32-bit target, whether the
//! 32-bit convention is `__stdcall`, and whether the list is variadic. It
//! was extracted with clang from the Windows SDK 10.0.26100 and UCRT headers
//! (`windows.h`, `winternl.h`, the shell, COM, Winsock, `d3d9.h` and the C
//! runtime), compiler intrinsics left out, plus the `WinINet` calls those
//! headers do not declare.
//!
//! It is a passive reference covering the whole surface a target might call
//! so any binary decompiles cleanly: the entries name APIs, nothing here
//! invokes them. Sensitive-looking names (`CreateRemoteThread`,
//! `CreateProcessW`) sit beside `CreateFileW` for that reason.
//!
//! A C++ import needs no table: its mangled name states the parameter list
//! and the calling convention, and [`msvc_prototype`] reads both.

use std::sync::LazyLock;

use msvc_demangler::{CallingConv, FuncClass, StorageClass, Type};

/// Who pops a call's stack arguments on return.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Pops {
    /// The caller pops them: `__cdecl`, and every variadic function.
    Caller,
    /// The callee pops them: `__stdcall`, `__thiscall`, `__fastcall`.
    Callee,
    /// Nothing states it: a prototype stated without a convention, so the
    /// code after the call decides.
    Unstated,
}

/// What a call must supply, and who cleans up after it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Prototype {
    /// Declared parameters, `this` excluded; a variadic tail is not counted.
    /// On a 32-bit target, the words they take: a `double` or a
    /// `LARGE_INTEGER` passed by value takes two.
    pub params: u8,
    /// The callee takes `this` first: in `ecx` on a 32-bit `__thiscall`, in
    /// the first argument register of a 64-bit method.
    pub this: bool,
    /// How many of the declared parameters a 32-bit `__fastcall` takes in
    /// `ecx` and `edx`, `this` not counted.
    pub registers: u8,
    /// Whether the stack words of a 32-bit call are certain: no class passes
    /// or comes back by value, whose size nothing here states.
    pub sized: bool,
    /// Who pops its stack arguments on return.
    pub pops: Pops,
    /// The callee returns a class by value, through a pointer the caller
    /// passes as a hidden first stack argument on a 32-bit target and the
    /// callee pops with the rest: `QString QVariant::toString()` takes one
    /// word its mangled name does not list.
    pub hidden_return: bool,
    /// The callee takes a variable argument list past the declared ones.
    pub variadic: bool,
    /// A bit per declared parameter, `this` not counted, of the first eight,
    /// that a 64-bit call passes in a vector register: a `float` or a
    /// `double`.
    pub floats: u8,
    /// The ones of [`Prototype::floats`] known to be a `float`; the SDK table
    /// does not tell one from a `double`.
    pub singles: u8,
}

impl Prototype {
    /// Words the call passes on a 32-bit stack: the declared parameters no
    /// register takes and the hidden return pointer.
    #[must_use]
    pub fn stack_params(&self) -> u8 {
        self.params
            .saturating_sub(self.registers)
            .saturating_add(u8::from(self.hidden_return))
    }

    /// Argument registers a 32-bit call fills, `ecx` then `edx`: `this` and
    /// the parameters of a `__fastcall`.
    #[must_use]
    pub fn register_params(&self) -> usize {
        usize::from(self.this) + usize::from(self.registers)
    }

    /// Arguments a call passes: `this`, the declared parameters, and on a
    /// 32-bit target the hidden return pointer.
    ///
    /// # Arguments
    ///
    /// * `bitness` - 32 or 64.
    #[must_use]
    pub fn arguments(&self, bitness: u32) -> u8 {
        self.params
            .saturating_add(u8::from(self.this))
            .saturating_add(u8::from(self.hidden_return && bitness == 32))
    }

    /// Positions a 64-bit call fills, `this` first when the callee takes
    /// one, and a bit per one of the first eight that is floating point.
    #[must_use]
    pub fn positions(&self) -> (usize, u8) {
        let floats = self.floats.checked_shl(u32::from(self.this)).unwrap_or(0);
        (usize::from(self.params) + usize::from(self.this), floats)
    }
}

/// Counts the parameters a 32-bit `__fastcall` takes in `ecx` and `edx`: the
/// first two of one word that are no float, `this` among them.
///
/// # Arguments
///
/// * `fits` - Per declared parameter in order, whether it is such a word.
/// * `this` - Whether `this` takes `ecx`.
pub(crate) fn fastcall_registers(fits: impl Iterator<Item = bool>, this: bool) -> u8 {
    let free = if this { 1 } else { 2 };
    fits.filter(|fits| *fits).take(free).map(|_| 1u8).sum()
}

/// Reads an import's prototype from its MSVC-mangled name.
///
/// A callee that pops a class passed by value pops [`Pops::Unstated`] words,
/// since the name does not say how many the class takes.
///
/// # Arguments
///
/// * `name` - The bare import name, without its `dll!` prefix.
/// * `bitness` - 32 or 64: what [`Prototype::params`] counts.
///
/// # Returns
///
/// The prototype, or `None` when the name is not an MSVC-mangled function.
pub fn msvc_prototype(name: &str, bitness: u32) -> Option<Prototype> {
    if !name.starts_with('?') {
        return None;
    }
    let parsed = msvc_demangler::parse(name).ok()?;
    let (conv, params, ret, this) = match parsed.symbol_type {
        Type::MemberFunction(class, conv, params, this, ret) => {
            let own = !class.contains(FuncClass::STATIC);
            let this = conv == CallingConv::Thiscall
                || own && (conv == CallingConv::Fastcall || this.contains(StorageClass::PTR64));
            (conv, params, ret, this)
        }
        Type::NonMemberFunction(conv, params, _, ret) => (conv, params, ret, false),
        _ => return None,
    };
    let hidden_return = matches!(*ret, Type::Class(..) | Type::Struct(..) | Type::Union(..));
    let fixed: Vec<&Type<'_>> = params
        .types
        .iter()
        .filter(|t| !matches!(t, Type::Void(_) | Type::VarArgs | Type::EmptyParameterPack))
        .collect();
    let by_value = |t: &Type<'_>| {
        matches!(
            t,
            Type::Class(..) | Type::Struct(..) | Type::Union(..) | Type::Alias(..)
        )
    };
    let two_words = |t: &Type<'_>| {
        matches!(
            t,
            Type::Int64(_) | Type::Uint64(_) | Type::Double(_) | Type::Ldouble(_)
        )
    };
    let unsized_class = fixed.iter().any(|t| by_value(t));
    let registers = if conv == CallingConv::Fastcall {
        let fits = |t: &&Type<'_>| !by_value(t) && !two_words(t) && !matches!(t, Type::Float(_));
        fastcall_registers(fixed.iter().map(fits), this)
    } else {
        0
    };
    let mask = |of: fn(&Type<'_>) -> bool| {
        (0..8)
            .zip(&fixed)
            .filter(|(_, t)| of(t))
            .fold(0u8, |m, (i, _)| m | (1 << i))
    };
    let singles = mask(|t| matches!(t, Type::Float(_)));
    let floats = singles | mask(|t| matches!(t, Type::Double(_) | Type::Ldouble(_)));
    let second_words = fixed.iter().filter(|t| bitness == 32 && two_words(t));
    let words = fixed.len() + second_words.count();
    Some(Prototype {
        params: u8::try_from(words).unwrap_or(u8::MAX),
        this,
        registers,
        sized: !hidden_return && !unsized_class,
        pops: if matches!(
            conv,
            CallingConv::Thiscall
                | CallingConv::Stdcall
                | CallingConv::Fastcall
                | CallingConv::Pascal
        ) {
            if unsized_class {
                Pops::Unstated
            } else {
                Pops::Callee
            }
        } else {
            Pops::Caller
        },
        hidden_return,
        variadic: params.types.iter().any(|t| matches!(t, Type::VarArgs)),
        floats,
        singles,
    })
}

/// Tells whether a library is a C runtime, whose exports are `__cdecl`.
///
/// Every other library a 32-bit Windows program imports from is taken as
/// `__stdcall`, which is what `WINAPI` means and what the Win32 surface is
/// declared as without exception.
///
/// # Arguments
///
/// * `dll` - The library name as the import table spells it.
pub fn is_c_runtime(dll: &str) -> bool {
    /// Prefixes of the runtimes whose exports the caller cleans up after.
    const RUNTIMES: [&str; 7] = [
        "msvcr",
        "msvcrt",
        "ucrtbase",
        "api-ms-win-crt",
        "vcruntime",
        "cygwin",
        "msys",
    ];
    let lower = dll.to_ascii_lowercase();
    RUNTIMES.iter().any(|p| lower.starts_with(p))
}

/// Returns the stack words a 32-bit call to an import leaves for the
/// callee to pop: the declared parameters of a `__stdcall` function.
///
/// # Arguments
///
/// * `name` - The import name without its `dll!` prefix, case-sensitive as
///   the export table spells it. An `A`/`W` suffix is matched as written.
///
/// # Returns
///
/// The words, or `None` when the import is not in the table, is `__cdecl`
/// (its caller pops) or takes a structure of unknown size by value.
pub fn arity(name: &str) -> Option<u8> {
    declared(name, 32).and_then(|p| match p.pops {
        Pops::Callee => Some(p.params),
        Pops::Caller | Pops::Unstated => None,
    })
}

/// Returns the prototype the Windows SDK or the C runtime declares for a
/// function, by its bare name, as a call on a target of `bitness` passes it.
///
/// # Arguments
///
/// * `name` - The function name without its `dll!` prefix, matched exactly.
/// * `bitness` - 32 or 64: a 32-bit prototype counts the stack words the
///   parameters take and says whether the callee pops them; a 64-bit one
///   counts the parameters and marks the ones passed in vector registers.
///
/// # Returns
///
/// The prototype, or `None` when the table has no such function, or none
/// for that target.
pub fn declared(name: &str, bitness: u32) -> Option<Prototype> {
    let i = TABLE.binary_search_by_key(&name, |row| row.0).ok()?;
    let mut cols = TABLE.get(i)?.1.split('\t');
    let (kinds, words, flags) = (cols.next()?, cols.next()?, cols.next()?);
    let variadic = flags.ends_with('v');
    let (params, pops) = if bitness == 32 {
        let pops = match flags.chars().next()? {
            's' if !variadic => Pops::Callee,
            's' | 'c' => Pops::Caller,
            _ => return None,
        };
        (words.parse::<u8>().ok()?, pops)
    } else {
        (
            u8::try_from(kinds.len()).ok().filter(|_| kinds != "-")?,
            Pops::Caller,
        )
    };
    let floats = kinds
        .bytes()
        .take(8)
        .enumerate()
        .filter(|(_, k)| *k == b'f')
        .fold(0u8, |m, (i, _)| m | (1 << i));
    Some(Prototype {
        params,
        this: false,
        registers: 0,
        sized: true,
        pops,
        hidden_return: false,
        variadic,
        floats,
        singles: 0,
    })
}

/// The SDK prototype table, sorted by name. Keep the remaining columns
/// together and split only the selected row on lookup.
///
/// Per function: one letter per
/// declared parameter as the 64-bit convention passes it (`p` a pointer,
/// `i` an integer or a small structure in a general register, `f` a float
/// or a double in a vector register; `-` when the 64-bit headers do not
/// declare it), the stack words the parameters take on a 32-bit target
/// (`-` when a structure of unknown size is passed by value or the 32-bit
/// headers do not declare it), and the flags: the 32-bit convention (`s`
/// `__stdcall`, `c` `__cdecl`, `f` `__fastcall`, `-` undeclared), then `v`
/// for a variadic list.
static TABLE: LazyLock<Vec<(&str, &str)>> = LazyLock::new(|| {
    include_str!("prototypes.tsv")
        .lines()
        .filter_map(|line| line.split_once('\t'))
        .collect()
});

#[cfg(test)]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
mod tests {
    use super::{Pops, Prototype, TABLE, arity, declared, is_c_runtime, msvc_prototype};

    /// The table is sorted and every row is well formed: a name, the 64-bit
    /// kinds, the 32-bit words and the flags.
    #[test]
    fn the_table_is_sorted_and_well_formed() {
        assert!(TABLE.len() > 8000, "{}", TABLE.len());
        assert!(
            TABLE.windows(2).all(|w| w[0].0 < w[1].0),
            "prototype table is not sorted by name"
        );
        assert_eq!(TABLE.len(), include_str!("prototypes.tsv").lines().count());
        for &(name, row) in TABLE.iter() {
            let columns = row.split('\t').collect::<Vec<_>>();
            let [kinds, words, flags] = columns.as_slice() else {
                panic!("unexpected columns for {name}");
            };
            assert!(!name.is_empty(), "{name}");
            assert!(
                *kinds == "-" || kinds.bytes().all(|k| b"pif".contains(&k)),
                "{name}"
            );
            assert!(*words == "-" || words.parse::<u8>().is_ok(), "{name}");
            assert!(
                ["s", "c", "f", "-"].contains(&flags.trim_end_matches('v')),
                "{name}"
            );
        }
    }

    /// The binary search answers what a scan of the table would.
    ///
    /// Every entry is found by its own name, and each decorated spelling of
    /// it is matched no more than the scan matches it: a name is matched
    /// exactly as the export table spells it, and stripping a `dll!` prefix
    /// is the caller's job.
    #[test]
    fn the_lookup_agrees_with_a_scan_of_the_table() {
        let scan = |name: &str| TABLE.iter().any(|row| row.0 == name);
        for (name, row) in TABLE.iter().step_by(7) {
            let kinds = row.split('\t').next().unwrap_or_default();
            assert_eq!(declared(name, 64).is_some(), kinds != "-", "{name}");
            let decorated = [
                format!("_{name}@{}", kinds.len() * 4),
                format!("__imp_{name}"),
                format!("KERNEL32.dll!{name}"),
                name.to_ascii_lowercase(),
                name.to_ascii_uppercase(),
                format!("{name}A"),
                format!("{name}W"),
                name.trim_end_matches(['A', 'W']).to_owned(),
                format!(" {name}"),
            ];
            for d in &decorated {
                if !scan(d) {
                    assert_eq!(declared(d, 64), None, "{d}");
                }
            }
        }
    }

    /// Known imports report what each target passes; unknown ones nothing.
    ///
    /// A `LARGE_INTEGER` by value is one 64-bit argument and two 32-bit
    /// words, `sin` takes its `double` in a vector register, a `__cdecl`
    /// function leaves its words to the caller, and a variadic one says so.
    #[test]
    fn prototypes_are_looked_up_by_bare_name() {
        let params = |name, bits| declared(name, bits).map(|p| p.params);
        assert_eq!(params("BCryptCreateHash", 64), Some(7));
        assert_eq!(params("BCryptDecrypt", 64), Some(10));
        assert_eq!(params("memset", 64), Some(3));
        assert_eq!(params("SetFilePointerEx", 64), Some(4));
        assert_eq!(params("SetFilePointerEx", 32), Some(5));
        assert_eq!(arity("SetFilePointerEx"), Some(5));
        assert_eq!(arity("ExitProcess"), Some(1));
        assert_eq!(arity("memset"), None);
        assert_eq!(declared("sin", 64).map(|p| p.floats), Some(1));
        assert_eq!(declared("CreateFileW", 64).map(|p| p.floats), Some(0));
        let printf = declared("wsprintfA", 32);
        assert_eq!(
            printf.map(|p| (p.params, p.variadic, p.pops)),
            Some((2, true, Pops::Caller))
        );
        assert_eq!(declared("NotAnImport", 64), None);
        assert_eq!(declared("bcrypt.dll!BCryptDecrypt", 64), None);
    }

    /// A mangled name states its parameters, who pops them, and whether a
    /// class comes back by value through a hidden pointer; a 64-bit method
    /// takes `this` first though its convention is `__cdecl`.
    #[test]
    fn mangled_names_state_their_prototype() {
        let proto = |p, t, c, h: bool| {
            Some(Prototype {
                params: p,
                this: t,
                registers: 0,
                sized: !h,
                pops: if c { Pops::Callee } else { Pops::Caller },
                hidden_return: h,
                variadic: false,
                floats: 0,
                singles: 0,
            })
        };
        assert_eq!(
            msvc_prototype("?m@C@@QEAAXN@Z", 64).map(|p| (p.params, p.this, p.floats)),
            Some((1, true, 1))
        );
        assert_eq!(
            msvc_prototype("?m@C@@QEAAXNM@Z", 64).map(|p| (p.floats, p.singles)),
            Some((0b11, 0b10))
        );
        assert_eq!(
            msvc_prototype("?f@@YAXHZZ", 32).map(|p| (p.params, p.variadic)),
            Some((1, true))
        );
        assert_eq!(
            msvc_prototype("?bar@@YGXHH@Z", 32),
            proto(2, false, true, false)
        );
        assert_eq!(
            msvc_prototype("?bar@@YAXHH@Z", 32),
            proto(2, false, false, false)
        );
        assert_eq!(
            msvc_prototype("?m@C@@QAEXH@Z", 32),
            proto(1, true, true, false)
        );
        assert_eq!(
            msvc_prototype("??0QString@@QAE@XZ", 32),
            proto(0, true, true, false)
        );
        assert_eq!(
            msvc_prototype("?toString@QVariant@@QBE?AVQString@@XZ", 32),
            proto(0, true, true, true)
        );
        assert_eq!(
            msvc_prototype("?data@QString@@QAEPAVQChar@@XZ", 32),
            proto(0, true, true, false)
        );
        assert_eq!(
            msvc_prototype("?toString@QVariant@@QBE?AVQString@@XZ", 32).map(|p| p.stack_params()),
            Some(1)
        );
        assert_eq!(msvc_prototype("?x@@3HA", 32), None);
        assert_eq!(msvc_prototype("CreateFileW", 32), None);
    }

    /// A 32-bit `__fastcall` takes its first two parameters of one word in
    /// `ecx` and `edx`, `this` before them, and the rest on the stack.
    #[test]
    fn a_fastcall_leaves_its_register_parameters_off_the_stack() {
        for (name, registers, stack, arguments) in [
            ("?baz@@YIHH@Z", 1, 0, 1),
            ("?baz@@YIHHHH@Z", 2, 1, 3),
            ("?baz@@YIHMHH@Z", 2, 1, 3),
            ("?baz@@YIH_JH@Z", 1, 2, 3),
            ("?m@C@@QAIHHH@Z", 2, 1, 3),
            ("?bar@@YGHHH@Z", 0, 2, 2),
        ] {
            let p = msvc_prototype(name, 32).expect(name);
            let counted = (p.register_params(), p.stack_params(), p.arguments(32));
            assert_eq!(counted, (registers, stack, arguments), "{name}");
        }
    }

    /// The stack words of a class by value, given or returned, are not certain,
    /// and what a callee pops of one it is given is not stated.
    #[test]
    fn a_mangled_name_tells_whether_its_stack_words_are_certain() {
        for (name, sized, pops) in [
            ("?bar@@YGHHH@Z", true, Pops::Callee),
            ("?bar@@YGHHPAUtag@@@Z", true, Pops::Callee),
            ("?bar@@YGHHUtag@@@Z", false, Pops::Unstated),
            ("?bar@@YAHHUtag@@@Z", false, Pops::Caller),
            ("?get@@YG?AUP@@H@Z", false, Pops::Callee),
            ("?bar@@YGHN@Z", true, Pops::Callee),
        ] {
            let p = msvc_prototype(name, 32).expect(name);
            assert_eq!((p.sized, p.pops), (sized, pops), "{name}");
        }
    }

    /// A 64-bit integer and a `double` take two stack words on a 32-bit target
    /// and one position on a 64-bit one.
    #[test]
    fn a_mangled_name_counts_two_words_for_eight_bytes() {
        for name in [
            "?bar@@YGHN@Z",
            "?bar@@YGHO@Z",
            "?bar@@YGH_J@Z",
            "?bar@@YGH_K@Z",
        ] {
            let params = |bitness| msvc_prototype(name, bitness).map(|p| p.params);
            assert_eq!((params(32), params(64)), (Some(2), Some(1)), "{name}");
        }
    }

    /// The C runtimes are `__cdecl`; the rest of Windows is not.
    #[test]
    fn runtimes_are_told_from_the_win32_surface() {
        assert!(is_c_runtime("MSVCR100.dll"));
        assert!(is_c_runtime("api-ms-win-crt-string-l1-1-0.dll"));
        assert!(!is_c_runtime("KERNEL32.dll"));
        assert!(!is_c_runtime("Qt5Core.dll"));
    }
}
