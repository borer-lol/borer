//! Data symbols the file names alike, or C spells alike, are told apart
//! where one function refers to both.
#![expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]

use std::collections::BTreeSet;

use borer_engine::analysis::{Analysis, Overlay, resolve};

use crate::decompiled::{decompiled, runs_agree};
use crate::program64_with_globals;

/// Where the first of the two globals is.
const FIRST: u64 = 0x1_4000_3000;

/// Where the second one is.
const SECOND: u64 = 0x1_4000_3004;

/// Two symbols one function reads print two names. The one the file names so
/// keeps the name, else the first.
#[test]
fn two_symbols_of_one_spelling_print_two_names() {
    let code = [
        0x8b, 0x05, 0xfa, 0x1f, 0x00, 0x00, // ASM: mov eax,[rip+0x1ffa] = 0x140003000
        0x2b, 0x05, 0xf8, 0x1f, 0x00, 0x00, // ASM: sub eax,[rip+0x1ff8] = 0x140003004
        0xc3, // ASM: ret
    ];
    for (first, second, difference) in [
        ("foo.0", "foo_0", "foo_0_at_140003000 - foo_0;"),
        ("foo_0", "foo.0", "foo_0 - foo_0_at_140003004;"),
        ("buf", "buf", "buf - buf_at_140003004;"),
    ] {
        let p = program64_with_globals(&code, false, &[(first, FIRST), (second, SECOND)]);
        let text = runs_agree(&p, 0x1_4000_1000);
        assert!(text.contains(difference), "{text}");
    }
}

/// A symbol named as the text names its own slots and temporaries (`tmp_1`)
/// is told apart by a name no pass takes for one, so both stores stay.
#[test]
fn a_symbol_told_apart_is_no_name_of_our_own() {
    let code = [
        0x89, 0x3d, 0xfa, 0x1f, 0x00, 0x00, // ASM: mov [rip+0x1ffa],edi = 0x140003000
        0x89, 0x35, 0xf8, 0x1f, 0x00, 0x00, // ASM: mov [rip+0x1ff8],esi = 0x140003004
        0xc3, // ASM: ret
    ];
    for (name, first, second) in [
        ("tmp", "tmp = ", "data_tmp_at_140003004 = "),
        ("local", "local = ", "data_local_at_140003004 = "),
        ("home", "home = ", "data_home_at_140003004 = "),
        ("arg", "arg = ", "data_arg_at_140003004 = "),
        ("g32", "g32 = ", "g32_at_140003004 = "),
    ] {
        let p = program64_with_globals(&code, false, &[(name, FIRST), (name, SECOND)]);
        let text = runs_agree(&p, 0x1_4000_1000);
        let stores = |s: &str| text.lines().filter(|l| l.trim().starts_with(s)).count();
        assert_eq!((stores(first), stores(second)), (1, 1), "{text}");
    }
}

/// The name with an address in it is no other symbol's.
#[test]
fn a_symbol_told_apart_takes_no_name_of_a_third() {
    let code = [
        0x8b, 0x05, 0xfa, 0x1f, 0x00, 0x00, // ASM: mov eax,[rip+0x1ffa] = 0x140003000
        0x2b, 0x05, 0xf8, 0x1f, 0x00, 0x00, // ASM: sub eax,[rip+0x1ff8] = 0x140003004
        0x2b, 0x05, 0xf6, 0x1f, 0x00, 0x00, // ASM: sub eax,[rip+0x1ff6] = 0x140003008
        0xc3, // ASM: ret
    ];
    let symbols = [
        ("buf", FIRST),
        ("buf", SECOND),
        ("buf_at_140003004", SECOND + 4),
    ];
    let p = program64_with_globals(&code, false, &symbols);
    let text = runs_agree(&p, 0x1_4000_1000);
    let words: BTreeSet<&str> = text
        .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
        .collect();
    for name in ["buf", "buf_at_140003004", "buf_at_140003004_"] {
        assert!(words.contains(name), "{name}: {text}");
    }
}

/// Two symbols of one spelling that no function reads together keep it.
#[test]
fn symbols_of_one_spelling_read_apart_keep_it() {
    let mut code = vec![
        0x8b, 0x05, 0xfa, 0x1f, 0x00, 0x00, // ASM: mov eax,[rip+0x1ffa] = 0x140003000
        0xc3, // ASM: ret
    ];
    code.resize(0x10, 0xcc);
    code.extend([
        0x8b, 0x05, 0xee, 0x1f, 0x00, 0x00, // ASM: mov eax,[rip+0x1fee] = 0x140003004
        0xc3, // ASM: ret
    ]);
    let mut p = program64_with_globals(&code, false, &[("foo.0", FIRST), ("foo_0", SECOND)]);
    p.function_ranges = vec![
        (0x1_4000_1000, 0x1_4000_1007),
        (0x1_4000_1010, 0x1_4000_1017),
    ];
    for entry in [0x1_4000_1000, 0x1_4000_1010] {
        let text = decompiled(&p, entry);
        assert!(text.contains("return foo_0;"), "{text}");
    }
}

/// The name with an address in it finds its symbol, and is ambiguous where a
/// symbol no code refers to has it in the file.
#[test]
fn a_symbol_told_apart_is_found_by_its_printed_name() {
    let code = [
        0x8b, 0x05, 0xfa, 0x1f, 0x00, 0x00, // ASM: mov eax,[rip+0x1ffa] = 0x140003000
        0x2b, 0x05, 0xf8, 0x1f, 0x00, 0x00, // ASM: sub eax,[rip+0x1ff8] = 0x140003004
        0xc3, // ASM: ret
    ];
    let found = |symbols: &[(&str, u64)], text: &str| {
        let p = program64_with_globals(&code, false, symbols);
        resolve(&p, &Analysis::compute(&p), &Overlay::default(), text).ok()
    };
    let spelled_alike = [("foo.0", FIRST), ("foo_0", SECOND)];
    for text in ["foo_0_at_140003000", "FOO_0_AT_140003000"] {
        assert_eq!(found(&spelled_alike, text), Some(FIRST), "{text}");
    }
    assert_eq!(found(&spelled_alike, "foo_0_at_140003004"), None);
    let named_alike = [("tmp", FIRST), ("tmp", SECOND)];
    let told = "data_tmp_at_140003004";
    assert_eq!(found(&named_alike, told), Some(SECOND));
    let with_a_third = [("tmp", FIRST), ("tmp", SECOND), (told, SECOND + 4)];
    assert_eq!(found(&with_a_third, told), None);
}
