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

/// Clipped arguments can look alike even when the calls differ. A true
/// repeat still folds, and neither a new run nor a label joins it.
#[test]
fn the_skeleton_compares_calls_before_clipping_their_arguments() {
    let prefix = "x".repeat(29);
    let first = format!("show(\"{prefix}east\");");
    let other = format!("show(\"{prefix}west\");");
    let shown = format!("show(\"{prefix}...\");");
    let text = format!("{first}\n{other}\n{other}\nf();\nf();\nf();\nL_1:\nf();\n");
    assert_eq!(
        skeleton(&text),
        format!(
            "{shown}\n{shown}   // and 1 more the same\nf();   // and 2 more the same\nL_1:\nf();\n"
        )
    );
}
