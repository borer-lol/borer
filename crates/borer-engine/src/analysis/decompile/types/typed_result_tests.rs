use std::collections::BTreeMap;

use super::typed_results;

/// A variable takes the type of the call it is always set from until any
/// other write, and a name that only holds the variable's writes nothing.
///
/// # Panics
///
/// When a write keeps the type, or a read drops it.
#[test]
fn only_a_write_of_the_variable_drops_the_type_of_its_call() {
    let returns = BTreeMap::from([("open".to_owned(), "HANDLE".to_owned())]);
    let typed = |rest: &str| typed_results(&format!("h = open(x);\n{rest}\n"), &returns);
    for write in [
        "h += 1;",
        "h++;",
        "--h;",
        "f(&h);",
        "x = h = 2;",
        "h = 3;",
        "if (h == 1 || g(&h)) {",
    ] {
        assert_eq!(typed(write), BTreeMap::new(), "{write}");
    }
    let kept = BTreeMap::from([("h".to_owned(), "HANDLE".to_owned())]);
    for read in [
        "hh += 1;",
        "h_1++;",
        "f(&hh);",
        "p->h == 0;",
        "if (h == 1 || h == 2) {",
        "h = open(y);",
        "// h += 1;",
    ] {
        assert_eq!(typed(read), kept, "{read}");
    }
}
