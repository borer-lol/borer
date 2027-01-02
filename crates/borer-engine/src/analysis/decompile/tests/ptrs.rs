//! Checks the spelling of null pointer comparisons.

/// Skipping lines without a zero comparison still normalizes their endings.
#[test]
fn idle_nullptr_spelling_keeps_line_termination() {
    let raw = "  // p == 0\r\n\r\nx = 0;\r\nreturn p != q;";
    let want = "  // p == 0\n\nx = 0;\nreturn p != q;\n";
    assert_eq!(super::super::finish::spell_nullptr(raw), want);
    assert_eq!(super::super::finish::spell_nullptr(""), "");
}

/// A pointer declared later takes `nullptr` on either side of a comparison,
/// leaving quoted and commented comparisons alone.
#[test]
fn null_tests_see_later_pointer_declarations() {
    let raw = concat!(
        "  // p == 0\r\n",
        "check(p==0, \"p == 0\");\r\n",
        "check(0 != p); /* 0 != p */\r\n",
        "uint8_t *p;",
    );
    let want = concat!(
        "  // p == 0\n",
        "check(p==nullptr, \"p == 0\");\n",
        "check(nullptr != p); /* 0 != p */\n",
        "uint8_t *p;\n",
    );
    assert_eq!(super::super::finish::spell_nullptr(raw), want);
}
