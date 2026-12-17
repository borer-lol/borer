//! Checks the skeleton's formatting on short pieces of source text.

use super::skeleton;

/// A type at the start of a prototype is a whole word. Calls can start
/// with the same letters, as can variables assigned their results.
#[test]
fn the_skeleton_keeps_calls_whose_names_start_like_types() {
    let calls =
        "interpolate(x);\nuint_value(y);\nfloatToInt(z);\ndoubleCheck(x);\ninterval = read();\n";
    let text = format!("int read(void);\nuint32_t count(void);\ndouble *value(void);\n{calls}");
    assert_eq!(skeleton(&text), format!("...\n{calls}"));
}
