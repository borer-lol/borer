use std::collections::BTreeSet;

use super::{regions, stack_arrays};
use crate::analysis::decompile::line::drawn_lines;

/// Slots a computed index reads through the first one's address are
/// one array; slots only named directly stay apart.
#[test]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
fn an_indexed_run_of_slots_is_an_array() {
    let text = [
        "// signature: uint32_t f(uint64_t a1)",
        "uint64_t local_28, local_20, local_18, local_8;",
        "",
        "local_28 = 1;",
        "local_20 = 2;",
        "local_18 = 3;",
        "local_8 = 4;",
        "return ((uint32_t*)&local_28)[a1 & 3] + local_8;",
    ]
    .join("\n");
    let out = stack_arrays(&text);
    assert!(out.contains("uint64_t local_28[3];"), "{out}");
    assert!(out.contains("uint64_t local_8;"), "{out}");
    assert!(out.contains("local_28[1] = 2;"), "{out}");
    assert!(out.contains("local_28[2] = 3;"), "{out}");
    assert!(out.contains("((uint32_t*)local_28)[a1 & 3]"), "{out}");
    let direct = "uint64_t local_28, local_20;\n\nreturn local_28 + local_20;\n";
    assert_eq!(stack_arrays(direct), direct);
}

/// A lone indexed slot is the object up to the next slot the text
/// names, and a member of an indexed run is no object of its own.
#[test]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
fn a_lone_indexed_slot_runs_up_to_the_next_named_one() {
    let text = [
        "// signature: uint32_t f(uint64_t a1)",
        "uint32_t local_5c, local_c;",
        "uint64_t local_58;",
        "",
        "local_c = a1;",
        "((uint32_t*)&local_58)[local_5c] = 1;",
        "return ((uint32_t*)&local_58)[local_c & 0xf];",
    ]
    .join("\n");
    let out = stack_arrays(&text);
    assert!(out.contains("uint64_t local_58[10];"), "{out}");
    assert!(
        out.contains("return ((uint32_t*)local_58)[local_c & 0xf];"),
        "{out}"
    );
    let run = [
        "uint64_t local_8, local_0;",
        "",
        "((uint32_t*)&local_8)[a1] = 1;",
        "return ((uint8_t*)&local_0)[a1];",
    ]
    .join("\n");
    let out = stack_arrays(&run);
    assert!(out.contains("uint64_t local_8[2];"), "{out}");
    assert!(out.contains("((uint8_t*)&local_8[1])[a1]"), "{out}");
}

/// Rewriting only the members a line names rewrites it as every member would.
///
/// The names are prefixes of each other, the first member's address, and
/// names in strings and inside longer words.
#[test]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
fn rewriting_the_named_members_agrees_with_rewriting_every_member() {
    let pool = [
        "local_28",
        "local_20",
        "local_2",
        "local_200",
        "&local_28",
        "&local_20",
        "\"local_20\"",
        "x&local_28",
        "local_18",
        " = ",
        "[a1]",
        " + ",
        ";",
        "(",
        ")",
        "xlocal_20",
        " ",
    ];
    let members: Vec<String> = ["local_28", "local_20", "local_18"]
        .map(str::to_owned)
        .into();
    let places = regions::places(&members);
    for seed in [0x2545_f491_4f6c_dd1d, 5, 0x9e37_79b9_7f4a_7c15] {
        for line in drawn_lines(&pool, seed, 300) {
            let mut every = line.clone();
            regions::index_members(&mut every, "local_28", &members, 0..members.len());
            let mut named = line.clone();
            let visit = regions::named_members(&named, &places);
            regions::index_members(&mut named, "local_28", &members, visit);
            assert_eq!(named, every, "{line}");
        }
    }
    let mut line = String::from("f(&local_28, local_20, local_200, \"local_18\");");
    let visit = regions::named_members(&line, &places);
    assert_eq!(visit, BTreeSet::from([0, 1, 2]));
    regions::index_members(&mut line, "local_28", &members, visit);
    assert_eq!(
        line,
        "f(local_28, local_28[1], local_200, \"local_28[2]\");"
    );
}
