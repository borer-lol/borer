use super::quiet_zero_tests;

/// An integer declared beside a pointer can have nonzero high bits even
/// when its low dword is zero.
///
/// # Panics
///
/// When the pointer hides an integer's width or inherits the pointee's width.
#[test]
fn a_pointer_in_a_declaration_does_not_hide_integer_widths() {
    for decl in [
        "uint64_t x, *p;",
        "uint64_t *p, x;",
        "uint64_t y, **p, x;",
        "uint64_t* p,x; // locals",
    ] {
        let text = format!("{decl}\n\nconsume(x, p);\nreturn (uint32_t)x == 0;\n");
        let result = quiet_zero_tests(&text);
        assert_eq!(result, text);
        assert_eq!(super::infer::integer_widths(&text).get("p"), None);
    }
    let text = "uint16_t *p, x;\nreturn (uint32_t)(uint16_t)x != 0;\n";
    assert_eq!(quiet_zero_tests(text), "uint16_t *p, x;\nreturn x != 0;\n");
}

/// Removing the last cast in a sum can turn zero into 256 when x is 128.
/// A cast in a quoted diagnostic is part of the message.
///
/// # Panics
///
/// When the pass rewrites part of an operand or a quoted diagnostic.
#[test]
fn zero_tests_require_a_whole_operand() {
    let text = concat!(
        "// signature: int f(uint8_t x)\n",
        "return (uint16_t)x + (int8_t)x == 0;\n",
        "return 1 + (int8_t)x == 0;\n",
        "return (int8_t)x == 0 - 1;\n",
        "return use(\"if ((int8_t)x == 0)\");\n",
    );
    assert_eq!(quiet_zero_tests(text), text);
}

/// Only the narrowest field decides whether an integer is zero. Keep the
/// original sequence when any other part of the comparison can use the sign.
///
/// # Panics
///
/// When the pass changes the wrong cast or changes the result on a second pass.
#[test]
fn zero_tests_keep_one_cast_at_the_smallest_width() {
    let text = concat!(
        "// signature: int f(uint32_t x)\n",
        "return (uint32_t)(int64_t)(int8_t)x != 0 && (int8_t)(uint16_t)x == 0;\n",
        "return (uint16_t)(int8_t)x == 0xff;\n",
        "return (uint32_t)(int64_t)(int8_t)x + 1 == 0;\n",
        "return (uint32_t)(int64_t)(int8_t)g() == 0;\n",
    );
    let expected = text.replacen(
        "(uint32_t)(int64_t)(int8_t)x != 0 && (int8_t)(uint16_t)x",
        "(int8_t)x != 0 && (int8_t)x",
        1,
    );
    assert_eq!(quiet_zero_tests(text), expected);
    assert_eq!(quiet_zero_tests(&expected), expected);
}

/// A narrowing byte or word guard is still needed on a dword. An equal
/// width cast may go on zero alone, never on a longer hexadecimal literal.
///
/// # Panics
///
/// When a guard loses its required width or a nonzero comparison changes.
#[test]
fn zero_tests_compare_the_field_with_the_declaration() {
    let text = concat!(
        "// signature: int f(uint32_t a1, int16_t a2)\n",
        "uint32_t x, y;\n",
        "if ((uint32_t)(int64_t)(int8_t)y != 0 && (uint16_t)x == 0) {\n",
        "  return (int16_t)a1 != 0 || (uint8_t)a2 == 0;\n",
        "}\n",
        "return (uint16_t)a2 == 0 || (uint16_t)a2 == 0xffff;\n",
    );
    assert_eq!(
        quiet_zero_tests(text),
        text.replace("(uint16_t)a2 == 0 ||", "a2 == 0 ||")
            .replace("(uint32_t)(int64_t)(int8_t)y", "(int8_t)y")
    );
}

/// A cast on a wide parameter or local stays even after another cast on
/// the same line goes. Header comments and empty lines stay in place.
#[test]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
fn mixed_zero_tests_keep_the_wide_casts() {
    let text = concat!(
        "// signature: int f(uint64_t a1)\r\n",
        "// (uint8_t)x == 0\r\n",
        "int64_t y, z;\r\n\r\n",
        "if ((int8_t)g() == 0 && (uint16_t)a1 != 0 && (int32_t)z == 0) {\r\n",
        "  return (uint32_t)(x + 1) != 0 || (uint8_t)x == 0;\r\n",
        "}",
    );
    let want = concat!(
        "// signature: int f(uint64_t a1)\n",
        "// (uint8_t)x == 0\n",
        "int64_t y, z;\n\n",
        "if (g() == 0 && (uint16_t)a1 != 0 && (int32_t)z == 0) {\n",
        "  return (uint32_t)(x + 1) != 0 || x == 0;\n",
        "}\n",
    );
    assert_eq!(quiet_zero_tests(text), want);
    assert_eq!(quiet_zero_tests(""), "");
}

/// A zero test of a call drops the register cast. A `uint64_t` the
/// function also uses whole keeps it, and a store of a parameter at 32
/// bits declares the parameter at that width.
#[test]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
fn a_zero_test_of_a_call_drops_its_cast() {
    let text = concat!(
        "// signature: uint32_t f(uint64_t a1, uint64_t a2)\n",
        "uint64_t var1;\n",
        "\n",
        "if ((uint32_t)sub_1() != 0) {\n",
        "  *(uint32_t*)a2 = a1;\n",
        "}\n",
        "var1 = var1 + a2;\n",
        "if ((uint32_t)var1 != 0) {\n",
        "  return a1;\n",
        "}\n",
        "return 0;\n",
    );
    let out = super::type_parameters(text, "uint64_t", &std::collections::BTreeSet::new());
    let out = quiet_zero_tests(&super::type_locals(&out, 64));
    assert!(out.contains("if (sub_1() != 0)"), "{out}");
    assert!(!out.contains("(uint32_t)sub_1"), "{out}");
    assert!(out.contains("uint32_t a1"), "{out}");
    assert!(out.contains("*(uint32_t*)a2 = a1;"), "{out}");
    assert!(out.contains("(uint32_t)var1 != 0"), "{out}");
}
