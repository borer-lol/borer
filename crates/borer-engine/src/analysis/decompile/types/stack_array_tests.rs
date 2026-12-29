use std::collections::{BTreeMap, BTreeSet};

use super::arrays::SlotArrays;
use super::stack_arrays;
use crate::analysis::decompile::line::{drawn_lines, word_positions};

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

/// Each indexed slot of a run is an array of its own, and a slot is spelled
/// through every array that holds it, in the order of the arrays' names.
#[test]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
fn a_slot_is_spelled_through_each_array_that_holds_it() {
    let text = [
        "uint64_t local_28, local_20, local_18, local_10;",
        "",
        "sub_1(&local_28 + a1);",
        "sub_1(&local_20 + a1);",
        "sub_1(&local_18 + a1);",
        "sub_1(&local_10 + a1);",
        "local_20 = local_10;",
        "",
    ]
    .join("\n");
    let want = [
        "uint64_t local_18[2];",
        "uint64_t local_20[3];",
        "uint64_t local_28[4];",
        "",
        "sub_1(local_28 + a1);",
        "sub_1(local_28[1] + a1);",
        "sub_1(local_28[1][1] + a1);",
        "sub_1(&local_28[1][1][1] + a1);",
        "local_28[1][0] = local_28[1][1][1];",
        "",
    ]
    .join("\n");
    assert_eq!(stack_arrays(&text), want);
}

/// Returns a line with the slots of each array written as its elements, one
/// array after the other: a plain reference for [`SlotArrays::spell`].
///
/// # Arguments
///
/// * `line` - One line.
/// * `arrays` - The slots of each array, its own first, in the order of the
///   arrays' names.
fn spelled_array_by_array(line: &str, arrays: &[&[&str]]) -> String {
    let mut line = line.to_owned();
    for slots in arrays {
        let name = slots[0];
        for (k, slot) in slots.iter().enumerate() {
            for at in word_positions(&line, slot).into_iter().rev() {
                if k == 0 && line[..at].ends_with('&') {
                    line.replace_range(at - 1..at + slot.len(), name);
                } else {
                    line.replace_range(at..at + slot.len(), &format!("{name}[{k}]"));
                }
            }
        }
    }
    line
}

/// Spelling each slot once agrees with writing the arrays one after the other.
///
/// The names sort in another order than their depths, two arrays start past
/// the first slot of a run, one holds a slot alone, and the lines hold
/// addresses, names in strings, names that begin another and an address right
/// after a word.
#[test]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
fn spelling_a_slot_once_agrees_with_writing_each_array() {
    let declared: BTreeMap<String, &'static str> = [
        ("local_110", "uint64_t"),
        ("local_108", "uint64_t"),
        ("local_100", "uint64_t"),
        ("local_f8", "uint64_t"),
        ("local_f0", "uint64_t"),
        ("local_e8", "uint32_t"),
        ("local_e4", "uint32_t"),
    ]
    .map(|(name, ty)| (name.to_owned(), ty))
    .into();
    let named = BTreeSet::from([0x110, 0x108, 0x100, 0xf8, 0xf0, 0xe8, 0xe4, 0x10]);
    let indexed = BTreeSet::from(["local_108", "local_100", "local_f8", "local_f0", "local_e4"]);
    let arrays = SlotArrays::of(&declared, &named, &indexed);
    let each: [&[&str]; 4] = [
        &["local_100", "local_f8", "local_f0"],
        &["local_108", "local_100", "local_f8", "local_f0"],
        &["local_e4"],
        &["local_f8", "local_f0"],
    ];
    let pool = [
        "local_110",
        "local_108",
        "local_100",
        "local_f8",
        "local_f0",
        "local_e8",
        "local_e4",
        " &local_110",
        " &local_108",
        " &local_100",
        " &local_f8",
        " &local_f0",
        " &local_e4",
        "\"local_f8\"",
        "x&local_100",
        "xlocal_f0",
        "local_10",
        " = ",
        "[a1]",
        " + ",
        ";",
        "(",
        " ",
    ];
    for seed in [0x2545_f491_4f6c_dd1d, 5, 0x9e37_79b9_7f4a_7c15] {
        for line in drawn_lines(&pool, seed, 500) {
            assert_eq!(
                arrays.spell(&line),
                spelled_array_by_array(&line, &each),
                "{line}"
            );
        }
    }
    let line = "f(&local_100, local_f8, local_e4, &local_e4, local_110, x&local_108);";
    let want = "f(local_108[1], local_108[1][1], local_e4[0], local_e4, local_110, xlocal_108);";
    assert_eq!(arrays.spell(line), want);
}
