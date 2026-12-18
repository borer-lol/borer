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

/// A repeat count shares the statement's line budget and stays whole.
///
/// # Panics
///
/// If a repeated call overruns the line budget or loses its count.
#[test]
fn a_repeated_call_fits_with_its_count() {
    let call = format!("show({});\n", "x".repeat(110));
    let text = skeleton(&call.repeat(3));
    assert_eq!(text.trim_end().len(), 120);
    assert!(text.ends_with("...;   // and 2 more the same\n"), "{text}");
}

/// A quote in a comment or character literal stays as written. A clip
/// keeps whole characters and leaves no half of an escaped quote.
#[test]
fn the_skeleton_clips_only_string_literals() {
    let comment = "// A double quote \" marks the start of the field.";
    let prefix = "é".repeat(28);
    let text = format!("{comment}\nshow('\"', L\"{prefix}\\\"tail\", \"end\");\n");
    assert_eq!(
        skeleton(&text),
        format!("{comment}\nshow('\"', L\"{prefix}...\", \"end\");\n")
    );
}

/// A pair of backslashes at the cut spells a complete escape.
#[test]
fn the_skeleton_keeps_a_complete_escape_before_the_ellipsis() {
    let prefix = format!("{}\\\\", "x".repeat(27));
    let text = format!("show(\"{prefix}tail\");\n");
    assert_eq!(skeleton(&text), format!("show(\"{prefix}...\");\n"));
}

/// The cut keeps whole hexadecimal and octal escapes. A doubled slash
/// leaves the following letters ordinary, and a bad escape ends the prefix.
#[test]
fn the_skeleton_keeps_numeric_escapes_whole() {
    for (count, original, kept) in [
        (26, r"\x41", ""),
        (26, r"\101", ""),
        (26, r"\\x41", r"\\x"),
        (25, r"\x41", r"\x41"),
        (25, r"\1012", r"\101"),
        (26, r"\xZ", ""),
    ] {
        let prefix = "é".repeat(count);
        let text = format!("show(\"{prefix}{original}tail\");\n");
        assert_eq!(
            skeleton(&text),
            format!("show(\"{prefix}{kept}...\");\n"),
            "{text}"
        );
    }
}
