//! Runs of a text that hands a callee an argument in 32 bits, where the binary
//! sets 64.

use super::held::Fault;
use super::stopped_tests::{ran, ran_as};
use super::{Arg, Verdict};
use crate::analysis::Overlay;
use crate::analysis::protos::Proto;
use crate::num::from_usize;
use crate::program::{Arch, BinaryFormat, Program, Section, Symbol, SymbolKind};

/// Where the function calls, in each text: past its signature and a blank line.
const LINE: usize = 3;

/// Builds a Windows image of code at `0x1000`, read-only data at `0x2000` and
/// an import through the data's first word.
///
/// # Arguments
///
/// * `import` - The import's library and name.
/// * `code` - The code.
/// * `format` - The format at `0x2010`, without its terminator.
fn importing(import: &str, code: &[u8], format: &str) -> Program {
    const PAGE: usize = 0x1000;
    let mut bytes = vec![0; 2 * PAGE];
    bytes[..code.len()].copy_from_slice(code);
    bytes[PAGE + 0x10..][..format.len()].copy_from_slice(format.as_bytes());
    let size = from_usize(PAGE);
    let sections = vec![
        Section::mapped(".text", 0x1000, 0, size, false, true),
        Section::mapped(".rdata", 0x2000, size, size, false, false),
    ];
    let mut p = Program::raw(bytes, Arch::X86_64, 0, Some(0x1000), sections);
    p.format = BinaryFormat::Pe;
    p.symbols.push(Symbol {
        name: import.to_owned(),
        addr: 0x2000,
        kind: SymbolKind::Import,
    });
    p
}

/// A value C hands `printf` in 32 bits is a difference where the format reads
/// 64, unchecked where the format is no literal, and nothing where it reads 32.
///
/// The difference is told as the text's own fault.
///
/// # Panics
///
/// When a verdict is another.
#[test]
fn a_format_that_reads_more_than_c_hands_over_is_a_difference() {
    let code = [
        0x48, 0x83, 0xec, 0x28, // ASM: sub rsp,28h
        0x89, 0xca, // ASM: mov edx,ecx
        0x48, 0x8d, 0x0d, 0x03, 0x10, 0x00, 0x00, // ASM: lea rcx,[0x2010]
        0xff, 0x15, 0xed, 0x0f, 0x00, 0x00, // ASM: call [0x2000]
        0x48, 0x83, 0xc4, 0x28, 0xc3, // ASM: add rsp,28h; ret
    ];
    let told = "argument 2 of printf is handed over in 32 bits at line 3, and";
    let differs = Verdict::Differs(LINE, format!("as ISO C, {told} the format reads 64"));
    let unchecked = Verdict::Unchecked(
        Some(LINE),
        format!("{told} nothing says whether it reads 64"),
    );
    for (format, passed, argument, verdict) in [
        ("%llu", "\"%llu\"", "a1", differs),
        ("%llu", "\"%llu\"", "(uint64_t)a1", Verdict::Agrees),
        ("%d", "\"%d\"", "a1", Verdict::Agrees),
        ("%lu", "\"%lu\"", "a1", Verdict::Agrees),
        ("%s", "\"%s\"", "nullptr", Verdict::Agrees),
        ("%d", "(char*)0x2010", "a1", unchecked),
        ("%d", "(char*)0x2010", "(uint64_t)a1", Verdict::Agrees),
    ] {
        let p = importing("msvcrt.dll!printf", &code, format);
        let text = format!("// signature: void f(uint32_t a1)\n\nprintf({passed}, {argument});\n");
        let run = ran(&p, &Overlay::default(), &text, &[Arg::Int(7)]);
        let faults: &[Fault] = match verdict {
            Verdict::Differs(..) => &[Fault::Argument],
            Verdict::Agrees | Verdict::Unchecked(..) => &[],
        };
        assert_eq!((run.verdict, &*run.faults), (verdict, faults), "{text}");
    }
}

/// A `long` the text declares or casts to has the width the file's system gives
/// it, so `...` gets all of it on Linux and half of it on Windows.
///
/// # Panics
///
/// When a verdict is another.
#[test]
fn a_long_is_handed_over_as_wide_as_the_system_has_it() {
    let linux = (
        BinaryFormat::Elf,
        [0x48, 0x63, 0xf6], // ASM: movsxd rsi,esi
        [0x48, 0x89, 0xf0], // ASM: mov rax,rsi
    );
    let windows = (
        BinaryFormat::Pe,
        [0x48, 0x63, 0xd2], // ASM: movsxd rdx,edx
        [0x48, 0x89, 0xd0], // ASM: mov rax,rdx
    );
    let minus_five = u64::from(5_u32.wrapping_neg());
    for ((format, extend, hand_back), agrees) in [(linux, true), (windows, false)] {
        let mut code = vec![0x48, 0x83, 0xec, 0x28]; // ASM: sub rsp,28h
        code.extend(extend);
        code.extend([0xe8, 0x34, 0x00, 0x00, 0x00]); // ASM: call 0x1040
        code.extend([0x48, 0x83, 0xc4, 0x28, 0xc3]); // ASM: add rsp,28h; ret
        code.resize(0x40, 0xcc); // ASM: int3
        code.extend(hand_back);
        code.push(0xc3); // ASM: ret
        let mut p = Program::raw_x64(&code);
        p.format = format;
        let mut o = Overlay::default();
        for (entry, proto) in [
            (0x1000, "int64_t f(int a1, int a2)"),
            (0x1040, "int64_t g(int a1, ...)"),
        ] {
            o.prototypes.insert(entry, Proto::parse(proto).unwrap());
        }
        for (declared, body) in [
            ("long x;\n", "x = a2;\nreturn sub_1040(a1, x);"),
            ("", "return sub_1040(a1, (long)a2);"),
        ] {
            let text = format!("// signature: int64_t f(int a1, int a2)\n{declared}\n{body}\n");
            let run = ran(&p, &o, &text, &[Arg::Int(1), Arg::Int(minus_five)]);
            let same = run.verdict == Verdict::Agrees;
            assert_eq!(same, agrees, "{format:?}: {text}{:?}", run.verdict);
        }
    }
}

/// A constant handed to an import nothing states agrees, and the outcome says
/// that its width is open.
///
/// # Panics
///
/// When a verdict or what it leaves open is another.
#[test]
fn a_constant_handed_to_an_unstated_import_agrees_with_a_note() {
    let code = [
        0x48, 0x83, 0xec, 0x28, // ASM: sub rsp,28h
        0xb9, 0x10, 0x00, 0x00, 0x00, // ASM: mov ecx,10h
        0xff, 0x15, 0xf1, 0x0f, 0x00, 0x00, // ASM: call [0x2000]
        0x48, 0x83, 0xc4, 0x28, 0xc3, // ASM: add rsp,28h; ret
    ];
    let p = importing("glib.dll!g_malloc", &code, "");
    let told = "argument 1 of g_malloc is handed over in 32 bits at line 3, and nothing says whether it reads 64";
    for (argument, open) in [("0x10", Some(told)), ("(uint64_t)0x10", None)] {
        let text = format!("// signature: void f(void)\n\ng_malloc({argument});\n");
        let run = ran(&p, &Overlay::default(), &text, &[]);
        assert_eq!((run.verdict, run.open.as_deref()), (Verdict::Agrees, open));
    }
}

/// A constant handed to a function of the image agrees whatever the function is
/// called: the unit declares no `_id`, and its own code says it reads one word.
///
/// # Panics
///
/// When a verdict is another.
#[test]
fn a_constant_agrees_under_a_name_the_unit_does_not_declare() {
    let mut code = vec![
        0xb9, 0x10, 0x00, 0x00, 0x00, // ASM: mov ecx,10h
        0xe8, 0x36, 0x00, 0x00, 0x00, // ASM: call 0x1040
        0xc3, // ASM: ret
    ];
    code.resize(0x40, 0xcc); // ASM: int3
    code.extend([0x48, 0x89, 0xc8, 0xc3]); // ASM: mov rax,rcx; ret
    let p = Program::raw_x64(&code);
    for name in ["_id", "id"] {
        let mut o = Overlay::default();
        o.names.insert(0x1040, name.to_owned());
        let text = format!("// signature: uint64_t f(void)\n\nreturn {name}(0x10);\n");
        let run = ran(&p, &o, &text, &[]);
        assert_eq!(
            (run.value, run.verdict),
            (Some(0x10), Verdict::Agrees),
            "{name}"
        );
    }
}

/// A negative constant handed in 32 bits to an undeclared function that reaches an
/// import agrees with a note, since no run compares what the import is handed.
///
/// `_log("%lld", -5)` prints 4294967291 where the binary prints -5.
///
/// # Panics
///
/// When a verdict or what it leaves open is another.
#[test]
fn a_negative_constant_that_reaches_an_import_agrees_with_a_note() {
    let mut code = vec![
        0x48, 0x83, 0xec, 0x28, // ASM: sub rsp,28h
        0x48, 0xc7, 0xc2, 0xfb, 0xff, 0xff, 0xff, // ASM: mov rdx,-5
        0x48, 0x8d, 0x0d, 0xfe, 0x0f, 0x00, 0x00, // ASM: lea rcx,[0x2010]
        0xe8, 0x29, 0x00, 0x00, 0x00, // ASM: call 0x1040
        0x48, 0x83, 0xc4, 0x28, 0xc3, // ASM: add rsp,28h; ret
    ];
    code.resize(0x40, 0xcc); // ASM: int3
    code.extend([
        0x48, 0x89, 0x4c, 0x24, 0x08, // ASM: mov [rsp+8],rcx
        0x48, 0x89, 0x54, 0x24, 0x10, // ASM: mov [rsp+10h],rdx
        0x4c, 0x89, 0x44, 0x24, 0x18, // ASM: mov [rsp+18h],r8
        0x4c, 0x89, 0x4c, 0x24, 0x20, // ASM: mov [rsp+20h],r9
        0x48, 0x83, 0xec, 0x28, // ASM: sub rsp,28h
        0x48, 0x8d, 0x54, 0x24, 0x38, // ASM: lea rdx,[rsp+38h]
        0xff, 0x15, 0x9d, 0x0f, 0x00, 0x00, // ASM: call [0x2000]
        0x48, 0x83, 0xc4, 0x28, 0xc3, // ASM: add rsp,28h; ret
    ]);
    let p = importing("msvcrt.dll!vprintf", &code, "%lld");
    let mut o = Overlay::default();
    o.names.insert(0x1040, "_log".to_owned());
    let told = "argument 2 of _log is handed over in 32 bits at line 3, and nothing says whether it reads 64";
    for (argument, open) in [("-5", Some(told)), ("(int64_t)-5", None), ("5", None)] {
        let text = format!("// signature: void f(void)\n\n_log(\"%lld\", {argument});\n");
        let run = ran(&p, &o, &text, &[]);
        assert_eq!(
            (run.verdict, run.open.as_deref()),
            (Verdict::Agrees, open),
            "{text}"
        );
    }
}

/// A parameter handed on as it came agrees for a negative drawn input, and still
/// differs where the binary extends its sign.
///
/// The input is drawn widened to 64 bits. One the reader typed runs with every
/// bit typed.
///
/// # Panics
///
/// When a verdict is another.
#[test]
fn a_parameter_handed_on_as_it_came_is_not_held_to_the_input_s_sign() {
    let whole = 5_u64.wrapping_neg();
    let bare = vec![0xe9, 0x3b, 0x00, 0x00, 0x00]; // ASM: jmp 0x1040
    let extended = vec![
        0x48, 0x63, 0xd2, // ASM: movsxd rdx,edx
        0xe9, 0x38, 0x00, 0x00, 0x00, // ASM: jmp 0x1040
    ];
    let mut o = Overlay::default();
    o.names.insert(0x1040, "_g".to_owned());
    for (mut code, typed, agrees) in [
        (bare.clone(), false, true),
        (bare, true, false),
        (extended, false, false),
    ] {
        code.resize(0x40, 0xcc); // ASM: int3
        code.extend([0x48, 0x89, 0xd0, 0xc3]); // ASM: mov rax,rdx; ret
        let text = "// signature: int64_t f(int a1, int a2)\n\nreturn _g(a1, a2);\n";
        let input = [Arg::Int(1), Arg::Int(whole)];
        let p = Program::raw_x64(&code);
        let run = if typed {
            ran(&p, &o, text, &input)
        } else {
            ran_as(&p, &o, text, |shared| shared.drawn(&input))
        };
        let returned = if agrees { whole & 0xffff_ffff } else { whole };
        let verdict = run.verdict;
        assert_eq!(run.value, Some(returned), "{verdict:?}");
        assert_eq!(verdict == Verdict::Agrees, agrees, "{verdict:?}");
        assert_eq!(matches!(verdict, Verdict::Differs(..)), !agrees);
    }
}

/// An argument of a function named as another's second result is the one its own
/// declaration converts.
///
/// # Panics
///
/// When the verdict is another.
#[test]
fn a_function_named_as_a_second_result_converts_its_own_arguments() {
    let mut code = vec![
        0x53, // ASM: push rbx
        0xe8, 0x3a, 0x00, 0x00, 0x00, // ASM: call 0x1040
        0xba, 0x02, 0x00, 0x00, 0x00, // ASM: mov edx,2
        0xe8, 0x30, 0x00, 0x00, 0x00, // ASM: call 0x1040
        0x48, 0xc7, 0xc2, 0xfb, 0xff, 0xff, 0xff, // ASM: mov rdx,-5
        0xe8, 0x34, 0x00, 0x00, 0x00, // ASM: call 0x1050
        0x5b, 0xc3, // ASM: pop rbx; ret
    ];
    code.resize(0x40, 0xcc); // ASM: int3
    code.extend([0x89, 0xc8, 0xc3]); // ASM: mov eax,ecx; ret
    code.resize(0x50, 0xcc); // ASM: int3
    code.extend([0x48, 0x89, 0xd0, 0xc3]); // ASM: mov rax,rdx; ret
    let mut o = Overlay::default();
    o.names.insert(0x1040, "g".to_owned());
    o.names.insert(0x1050, "g__rdx".to_owned());
    let text = "// signature: int64_t f(int a1)\n\ng(a1);\ng(a1, 2);\nreturn g__rdx(a1, -5);\n";
    let run = ran(&Program::raw_x64(&code), &o, text, &[Arg::Int(1)]);
    let whole = 5_u64.wrapping_neg();
    assert_eq!((run.value, run.verdict), (Some(whole), Verdict::Agrees));
}

/// A sign extension the text drops is a difference where the unit declares the
/// callee nowhere and its code reads 64 bits, for its name or for two counts.
///
/// # Panics
///
/// When a verdict is another.
#[test]
fn a_dropped_sign_extension_differs_for_an_undeclared_callee() {
    let mut code = vec![
        0x53, // ASM: push rbx
        0x48, 0x63, 0xd2, // ASM: movsxd rdx,edx
        0xe8, 0x37, 0x00, 0x00, 0x00, // ASM: call 0x1040
        0xe8, 0x32, 0x00, 0x00, 0x00, // ASM: call 0x1040
        0x5b, 0xc3, // ASM: pop rbx; ret
    ];
    code.resize(0x40, 0xcc); // ASM: int3
    code.extend([0x48, 0x89, 0xd0, 0xc3]); // ASM: mov rax,rdx; ret
    let p = Program::raw_x64(&code);
    let input = [Arg::Int(1), Arg::Int(u64::from(5_u32.wrapping_neg()))];
    for (name, first) in [("_g", "a1, (int64_t)a2"), ("g", "a1, (int64_t)a2, 0")] {
        let mut o = Overlay::default();
        o.names.insert(0x1040, name.to_owned());
        for (second, agrees) in [("(int64_t)a2", true), ("a2", false)] {
            let text = format!(
                "// signature: int64_t f(int a1, int a2)\n\n{name}({first});\nreturn {name}(a1, {second});\n"
            );
            let verdict = ran(&p, &o, &text, &input).verdict;
            assert_eq!(verdict == Verdict::Agrees, agrees, "{text}{verdict:?}");
            assert_eq!(
                matches!(verdict, Verdict::Differs(..)),
                !agrees,
                "{text}{verdict:?}"
            );
        }
    }
}

/// A sign extension the text drops is a difference where the callee takes the
/// argument in `...` and reads 64 bits, and nothing where it reads 32 or its
/// prototype converts.
///
/// # Panics
///
/// When a verdict is another.
#[test]
fn a_dropped_sign_extension_differs_only_where_the_callee_reads_it() {
    const WHOLE: [u8; 4] = [0x48, 0x89, 0xd0, 0xc3]; // ASM: mov rax,rdx; ret
    const LOW: [u8; 4] = [0x89, 0xd0, 0xc3, 0xcc]; // ASM: mov eax,edx; ret
    let minus_five = u64::from(5_u32.wrapping_neg());
    for (callee, proto, argument, agrees) in [
        (WHOLE, "int64_t g(int a1, ...)", "a2", false),
        (WHOLE, "int64_t g(int a1, ...)", "(int64_t)a2", true),
        (WHOLE, "int64_t g(int a1, int64_t a2)", "a2", true),
        (LOW, "int64_t g(int a1, ...)", "a2", true),
    ] {
        let mut code = vec![
            0x48, 0x83, 0xec, 0x28, // ASM: sub rsp,28h
            0x48, 0x63, 0xd2, // ASM: movsxd rdx,edx
            0xe8, 0x34, 0x00, 0x00, 0x00, // ASM: call 0x1040
            0x48, 0x83, 0xc4, 0x28, 0xc3, // ASM: add rsp,28h; ret
        ];
        code.resize(0x40, 0xcc); // ASM: int3
        code.extend(callee);
        let mut o = Overlay::default();
        for (entry, proto) in [(0x1000, "int64_t f(int a1, int a2)"), (0x1040, proto)] {
            o.prototypes.insert(entry, Proto::parse(proto).unwrap());
        }
        let text = format!(
            "// signature: int64_t f(int a1, int a2)\n\nreturn sub_1040(a1, {argument});\n"
        );
        let run = ran(
            &Program::raw_x64(&code),
            &o,
            &text,
            &[Arg::Int(1), Arg::Int(minus_five)],
        );
        match run.verdict {
            Verdict::Agrees => assert!(agrees, "{proto}: {text}"),
            Verdict::Differs(LINE, why) => {
                let told = "argument 2 of sub_1040 is handed over in 32 bits at line 3, and what is above them nothing sets";
                assert!(!agrees && why.ends_with(told), "{proto}: {why}");
            }
            verdict => panic!("{proto}: {verdict:?}"),
        }
    }
}
