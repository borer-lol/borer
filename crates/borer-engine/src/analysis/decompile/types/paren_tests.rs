use super::type_parameters;

/// A `double` on a 32-bit stack owns the word after it: the signature
/// drops that word unless the body reads it by itself.
#[test]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
fn a_double_takes_the_word_after_it_on_a_32_bit_stack() {
    let text = concat!(
        "// signature: uint32_t f(void *this, double a2, uint32_t a3, double a4, uint32_t a5)\n",
        "return a2 > a4 && (a5 & 0x80000000) == 0;\n",
    );
    let typed = type_parameters(text, "uint32_t", &std::collections::BTreeSet::new());
    let sig = typed.lines().next().unwrap_or("");
    assert!(
        sig.ends_with("(void *this, double a2, double a4, uint32_t a5)"),
        "{sig}"
    );
}

/// A cast in front of a field read casts the field, not the pointer.
///
/// `(int32_t)a1->field_0x0` compares the field signed; `a1` stays the
/// pointer the layout pass named the field on.
#[test]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
fn a_cast_before_a_field_read_types_the_field() {
    let text = concat!(
        "// signature: uint32_t f(uint64_t a1, int32_t a2)\n",
        "// layout a1: 0x0 u32, 0x8 u32\n",
        "if (a2 >= (int32_t)a1->field_0x0) {\n",
        "  return a2 < (int32_t)a1->field_0x8;\n",
        "}\n",
        "return 0;\n",
    );
    let typed = type_parameters(text, "uint64_t", &std::collections::BTreeSet::new());
    let sig = typed.lines().next().unwrap_or("");
    assert!(sig.contains("(void *a1, int32_t a2)"), "{sig}");
}

/// A parameter the body loads or stores through is a pointer, one on
/// the stack included.
///
/// It is typed by what it points at only when it is read at its start.
/// An index into an absolute address, a parameter the body reassigns
/// and one it uses only as a number are no pointers.
#[test]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
fn a_parameter_loaded_through_is_a_pointer() {
    let text = concat!(
        "// signature: uint32_t f(uint32_t a1, uint32_t a2, uint32_t a3, uint32_t a4, uint32_t a5, uint32_t a6, uint32_t a7)\n",
        "edx = *(uint32_t*)(a1 + 0x3c);\n",
        "*(uint32_t*)a2 = edx;\n",
        "*(uint32_t*)(a2 + 4) = 0;\n",
        "eax = *(uint8_t*)(a3 + 0x4d1234);\n",
        "a4 = sub_1(a4);\n",
        "*(uint32_t*)a4 = 0;\n",
        "*(uint16_t*)a7 = 0;\n",
        "return a5 + a6->field_0x8;\n",
    );
    let typed = type_parameters(text, "uint32_t", &std::collections::BTreeSet::new());
    let sig = typed.lines().next().unwrap_or("");
    assert!(sig.contains("(void *a1, void *a2, uint32_t a3,"), "{sig}");
    assert!(
        sig.contains("uint32_t a4, uint32_t a5, void *a6, uint16_t *a7)"),
        "{sig}"
    );
}

/// A switch on a narrowed parameter keeps the parentheses C requires
/// around the value, and an operator's call those of its argument: the
/// mask or cast the type makes redundant goes, and they stay.
#[test]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
fn a_narrowed_parameter_keeps_the_parentheses_c_requires() {
    let text = "// signature: void f(uint16_t a1)
switch (a1 & 0xffff) {
case 5: {
  return;
}
}
if (a1 & 0xffff) {
  return;
}
";
    let typed = type_parameters(text, "uint64_t", &std::collections::BTreeSet::new());
    assert!(typed.contains("switch (a1) {"), "{typed}");
    assert!(typed.contains("if (a1) {"), "{typed}");
    assert_eq!(
        super::unwrap_parens("rax = Ptr<Item>::operator ->(a2);", "a2"),
        "rax = Ptr<Item>::operator ->(a2);"
    );
}

/// Two parameters the text widens before multiplying keep a 64-bit
/// product once both are narrowed.
///
/// `(a2 & 0xffffffff) * (int64_t)(int32_t)a1` multiplies in 64 bits;
/// `a2 * a1` of a `uint32_t` and an `int32_t` would multiply in 32 and
/// lose the high half, so each factor keeps a cast to the word.
#[test]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
fn a_product_of_narrowed_parameters_stays_wide() {
    let text = "// signature: uint64_t f(uint64_t a1, uint64_t a2, uint64_t a3)\nreturn (a2 & 0xffffffff) * (int64_t)(int32_t)a1 + a3 * 3;\n";
    let typed = type_parameters(text, "uint64_t", &std::collections::BTreeSet::new());
    assert!(
        typed.contains("f(int32_t a1, uint32_t a2, uint64_t a3)"),
        "{typed}"
    );
    assert!(
        typed.contains("return (uint64_t)a2 * (int64_t)a1 + a3 * 3;"),
        "{typed}"
    );
}

/// Narrowing a parameter drops the parentheses of a cast around it,
/// never the parentheses of a call it is the one argument of.
#[test]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
fn a_narrowed_parameter_keeps_its_call_parentheses() {
    let text = "// signature: uint64_t f(uint64_t a1)\nrax = sub_1(a1);\nif ((uint32_t)a1 == 0) {\n  return (a1);\n}\n";
    let typed = type_parameters(text, "uint64_t", &std::collections::BTreeSet::new());
    assert!(typed.contains("sub_1(a1)"), "{typed}");
    assert!(!typed.contains("sub_1a1"), "{typed}");
}

/// A narrow value shifted right by a computed count is cast to the word: C
/// leaves a count of 32 or more undefined for it, unless a mask keeps the
/// count below that.
#[test]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
fn a_name_shifted_right_by_a_computed_count_is_cast_to_the_word() {
    let unsigned: &[&str] = &["(uint32_t)"];
    let signed: &[&str] = &["(int64_t)(int32_t)", "(int32_t)"];
    for (line, casts, mask, stripped) in [
        (
            "return (a1 & 0xffffffff) >> (a2 & 0x3f);",
            unsigned,
            Some(32),
            "return (uint64_t)a1 >> (a2 & 0x3f);",
        ),
        (
            "return (a1 & 0xffffffff) >> (a2 & 0x1f);",
            unsigned,
            Some(32),
            "return a1 >> (a2 & 0x1f);",
        ),
        (
            "return (a1 & 0xffffffff) >> (a2 | a3 & 7);",
            unsigned,
            Some(32),
            "return (uint64_t)a1 >> (a2 | a3 & 7);",
        ),
        (
            "return (a1 & 0xffffffff) >> 3;",
            unsigned,
            Some(32),
            "return a1 >> 3;",
        ),
        (
            "return (a1 & 0xffffffff) >> 0x20;",
            unsigned,
            Some(32),
            "return (uint64_t)a1 >> 0x20;",
        ),
        (
            "return (int64_t)(int32_t)a1 >> (a2 & 0x3f);",
            signed,
            None,
            "return (int64_t)a1 >> (a2 & 0x3f);",
        ),
    ] {
        assert_eq!(super::strip_width(line, "a1", casts, mask), stripped);
    }
}

/// A mask's parentheses go after a cast and stay after a callee, whatever
/// the callee is written as.
#[test]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
fn a_mask_keeps_the_parentheses_of_a_call_through_an_expression() {
    for callee in [
        "((uint64_t (*)(uint64_t))var1)",
        "(*g64_1800e8020)",
        "f(x)",
        "table[i]",
        "map<u8>",
        "foo<fn(u32) -> u32>",
        "get(delta_t)",
        "(*get)(delta_t)",
        "table[i](delta_t)",
        "Ptr<Item>::operator ->",
    ] {
        let line = format!("var2 = {callee}(a1 & 0xffffffff);");
        let kept = format!("var2 = {callee}(a1);");
        assert_eq!(super::strip_width(&line, "a1", &[], Some(32)), kept);
    }
    for cast in [
        "(float)",
        "(uint64_t (*)(uint64_t))",
        "*(uint8_t*)",
        "(Node *)",
        "(float)(uint32_t)",
    ] {
        let line = format!("var2 = {cast}(a1 & 0xffffffff);");
        let bare = format!("var2 = {cast}a1;");
        assert_eq!(super::strip_width(&line, "a1", &[], Some(32)), bare);
    }
    for (line, stripped) in [
        ("var2 = f(a1 & 0xffffffff) * 3;", "var2 = f(a1) * 3;"),
        ("return (float)(a1 & 0xffffffff);", "return (float)a1;"),
        ("return(float)(a1 & 0xffffffff);", "return(float)a1;"),
    ] {
        assert_eq!(super::strip_width(line, "a1", &[], Some(32)), stripped);
    }
}

/// A mask under a cast to the word goes without a second cast, a call's
/// argument is not what stands beside the call, and the negation of an
/// `int32_t` stays 64 bits wide.
#[test]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
fn a_negated_name_is_cast_to_the_word_once() {
    let unsigned: &[&str] = &["(uint32_t)"];
    let signed: &[&str] = &["(int64_t)(int32_t)", "(int32_t)"];
    for (line, casts, mask, stripped) in [
        (
            "return ~(uint64_t)(a1 & 0xffffffff) + 1;",
            unsigned,
            Some(32),
            "return ~(uint64_t)a1 + 1;",
        ),
        (
            "return ~(f(a1 & 0xffffffff) + 1);",
            unsigned,
            Some(32),
            "return ~(f(a1) + 1);",
        ),
        (
            "return -(int64_t)(int32_t)a1;",
            signed,
            None,
            "return -(int64_t)a1;",
        ),
        ("return ~(int64_t)(int32_t)a1;", signed, None, "return ~a1;"),
    ] {
        assert_eq!(super::strip_width(line, "a1", casts, mask), stripped);
    }
}

/// A mask goes only where the name itself is its operand: over a
/// complement, a negation, a cast, a read through the name's address or a
/// sum it cuts what C computed in `int`.
#[test]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
fn a_mask_over_what_is_made_of_a_name_stays() {
    let byte: &[&str] = &["(uint8_t)", "(int32_t)"];
    for (line, stripped) in [
        ("return (~a1 & 0xff) + a2;", "return (~a1 & 0xff) + a2;"),
        ("return (-a1 & 0xff) + a2;", "return (-a1 & 0xff) + a2;"),
        (
            "if ((~(uint8_t)a1 & 0xff) != 0) {",
            "if ((~a1 & 0xff) != 0) {",
        ),
        (
            "var1 = *(uint32_t*)&a1 & 0xff;",
            "var1 = *(uint32_t*)&a1 & 0xff;",
        ),
        ("var1 = (int64_t)a1 & 0xff;", "var1 = (int64_t)a1 & 0xff;"),
        ("var1 = a2 - a1 & 0xff;", "var1 = a2 - a1 & 0xff;"),
        ("var1 = a2 - (a1 & 0xff);", "var1 = a2 - a1;"),
        ("var1 = a2 | a1 & 0xff;", "var1 = a2 | a1;"),
        ("return ~(a1 & 0xff);", "return ~a1;"),
    ] {
        assert_eq!(super::strip_width(line, "a1", byte, Some(8)), stripped);
    }
    for (line, stripped) in [
        ("return ~a1 & 0xffffffff;", "return ~a1;"),
        ("var1 = -(uint32_t)a1 & 0xffffffff;", "var1 = -a1;"),
        ("f(a2, ~a1 & 0xffffffff);", "f(a2, ~a1);"),
        (
            "return (~a1 & 0xffffffff) - 1;",
            "return (~(uint64_t)a1 & 0xffffffff) - 1;",
        ),
        (
            "var1 = -(~a1 & 0xffffffff);",
            "var1 = -(~(uint64_t)a1 & 0xffffffff);",
        ),
        (
            "return (uint64_t)((int8_t)~a1 & 0xffffffff) * a2;",
            "return (uint64_t)((int8_t)~a1 & 0xffffffff) * a2;",
        ),
        (
            "*(uint64_t*)(a2 + 8) = (~a1 & 0xffffffff) >> 8;",
            "*(uint64_t*)(a2 + 8) = (~a1 & 0xffffffff) >> 8;",
        ),
    ] {
        let out = super::strip_width(line, "a1", &["(uint32_t)"], Some(32));
        assert_eq!(out, stripped);
        assert_eq!(
            super::strip_width(&out, "a1", &["(uint32_t)"], Some(32)),
            out
        );
    }
}
