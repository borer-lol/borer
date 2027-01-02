use super::type_locals;

/// A `uint32_t` local or global the text only reads sign-extended is
/// an `int32_t`, and its casts go; one read any other way keeps its
/// type.
#[test]
fn a_name_read_only_signed_is_declared_signed() {
    let text = [
        "// signature: uint32_t f(const char *str)",
        "uint32_t local_10, local_c;",
        "double d;",
        "uint32_t limit; // @ 0x4010",
        "",
        "for (local_10 = 0; str[(int64_t)(int32_t)local_10] != 0; local_10 += 1) {",
        "  if ((int32_t)local_10 > (int32_t)limit) {",
        "    return local_c >> 1;",
        "  }",
        "}",
        "return limit;",
    ]
    .join("\n");
    let out = type_locals(&text, 64);
    let declared: Vec<&str> = out.lines().skip(1).take_while(|l| !l.is_empty()).collect();
    assert_eq!(
        declared,
        [
            "uint32_t local_c;",
            "int32_t local_10;",
            "double d;",
            "int32_t limit; // @ 0x4010"
        ],
        "{out}"
    );
    assert!(out.contains("str[local_10] != 0"), "{out}");
    assert!(out.contains("if (local_10 > limit) {"), "{out}");
    let unsigned = text.replace("return local_c >> 1;", "return local_10 >> 1;");
    let out = type_locals(&unsigned, 64);
    assert!(out.contains("uint32_t local_10, local_c;"), "{out}");
    assert!(out.contains("(int64_t)(int32_t)local_10"), "{out}");
}

/// Conflicting uses on either side of a cast rule a name out. Prefixes,
/// comments and an uncast write are no evidence of a signed read.
#[test]
fn signed_reads_are_whole_names_and_must_all_agree() {
    let text = concat!(
        "uint32_t x, xx, a, b, c; // @ 0x4010\n",
        "// x + (int32_t)c\n",
        "c = xx;\n",
        "f(a, (int32_t)a, (int32_t)b, b);\n",
        "f((int32_t)x, (int32_t)x);\n",
    );
    for word in [32, 64] {
        let out = type_locals(text, word);
        assert!(out.starts_with("uint32_t xx, a, b, c; // @ 0x4010\nint32_t x; // @ 0x4010\n"));
        assert!(out.contains("f(a, (int32_t)a, (int32_t)b, b);"), "{out}");
        assert!(out.ends_with("f(x, x);\n"), "{out}");
    }
}

/// A plain write without a signed cast leaves the original global and
/// line endings alone. A declared local still gets a final newline.
#[test]
fn an_uncast_write_keeps_the_line_endings_of_its_pass() {
    let global = "uint32_t count; // @ 0x4010\r\ncount = 1;";
    assert_eq!(type_locals(global, 64), global);
    let local = "uint32_t count;\r\ncount = 1;";
    assert_eq!(type_locals(local, 64), "uint32_t count;\ncount = 1;\n");
}
