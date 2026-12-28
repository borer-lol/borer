use super::{DataModel, type_locals};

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
    let out = type_locals(&text, DataModel::unknown(64));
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
    let out = type_locals(&unsigned, DataModel::unknown(64));
    assert!(out.contains("uint32_t local_10, local_c;"), "{out}");
    assert!(out.contains("(int64_t)(int32_t)local_10"), "{out}");
}

/// A 32-bit image's pointer keeps `uint32_t`: the casts sign what is read
/// through it, and stay.
#[test]
fn a_32_bit_pointer_is_not_declared_signed() {
    let text = [
        "// signature: int32_t f(uint32_t a1)",
        "uint32_t var1, var2, var3;",
        "",
        "var1 = *(uint32_t*)a1;",
        "var2 = *(uint32_t*)(a1 + 4);",
        "var3 = *(uint32_t*)(a1 + 8);",
        "*(uint32_t*)var3 = 0;",
        "if ((int32_t)var1->field_0x8 < (int32_t)var2) {",
        "  return (int32_t)var3;",
        "}",
        "return (uint32_t)var1->field_0xc;",
    ]
    .join("\n");
    let out = type_locals(&text, DataModel::unknown(32));
    let signed: Vec<&str> = out.lines().filter(|l| l.starts_with("int32_t ")).collect();
    assert_eq!(signed, ["int32_t var2;"], "{out}");
    assert!(out.contains("(int32_t)var1->field_0x8 < var2"), "{out}");
    assert!(out.contains("return (uint32_t)var1->field_0xc;"), "{out}");
}

/// A local a statement gave a signed type is cast to the unsigned one of its
/// width where the line shows the sign, and nowhere else.
///
/// The text's own signed cast says the machine read the sign, so it goes and
/// none replaces it.
#[test]
fn a_local_stated_signed_is_cast_only_where_its_sign_shows() {
    let cases: [(u8, &str, &str); 31] = [
        (
            64,
            "*(uint64_t*)a2 = count >> 3;",
            "*(uint64_t*)a2 = (uint32_t)count >> 3;",
        ),
        (64, "count = count >> 3;", "count = (uint32_t)count >> 3;"),
        (64, "if (count < 5) {", "if ((uint32_t)count < 5) {"),
        (
            64,
            "*(uint32_t*)a2 = count / 7;",
            "*(uint32_t*)a2 = (uint32_t)count / 7;",
        ),
        (
            64,
            "*(uint32_t*)a2 = count % 7;",
            "*(uint32_t*)a2 = (uint32_t)count % 7;",
        ),
        (
            64,
            "*(uint64_t*)a2 = count;",
            "*(uint64_t*)a2 = (uint32_t)count;",
        ),
        (
            64,
            "*(uint64_t*)a2 = count + 1;",
            "*(uint64_t*)a2 = (uint32_t)count + 1;",
        ),
        (
            64,
            "*(double*)a2 = count;",
            "*(double*)a2 = (uint32_t)count;",
        ),
        (
            64,
            "*(uint32_t*)a2 = count + 1;",
            "*(uint32_t*)a2 = count + 1;",
        ),
        (64, "*(uint32_t*)a2 = count;", "*(uint32_t*)a2 = count;"),
        (64, "if (count == 5) {", "if (count == 5) {"),
        (64, "if (count) {", "if (count) {"),
        (64, "switch (count) {", "switch (count) {"),
        (
            64,
            "*(uint64_t*)a2 = a1->count >> 3;",
            "*(uint64_t*)a2 = a1->count >> 3;",
        ),
        (
            64,
            "*(uint32_t*)a2 = (int32_t)count >> 3;",
            "*(uint32_t*)a2 = count >> 3;",
        ),
        (
            64,
            "*(uint64_t*)a2 = (int64_t)(int32_t)count;",
            "*(uint64_t*)a2 = count;",
        ),
        (
            64,
            "*(uint64_t*)a2 = total >> 3;",
            "*(uint64_t*)a2 = (uint64_t)total >> 3;",
        ),
        (
            64,
            "*(uint64_t*)a2 = total + 1;",
            "*(uint64_t*)a2 = total + 1;",
        ),
        (64, "if (total != 5) {", "if (total != 5) {"),
        (
            64,
            "*(uint32_t*)a2 = code;",
            "*(uint32_t*)a2 = (uint8_t)code;",
        ),
        (64, "*(uint8_t*)a2 = code + 1;", "*(uint8_t*)a2 = code + 1;"),
        (64, "if (code == 5) {", "if (code == 5) {"),
        (64, "if (code == 0xc8) {", "if ((uint8_t)code == 0xc8) {"),
        (64, "if (code) {", "if (code) {"),
        (32, "return var1 >> 0x1f;", "return (uint32_t)var1 >> 0x1f;"),
        (32, "return var2 >> 0x1f;", "return (uint32_t)var2 >> 0x1f;"),
        (32, "return count >> 3;", "return (uint32_t)count >> 3;"),
        (32, "return total >> 3;", "return (uint64_t)total >> 3;"),
        (
            32,
            "*(double*)a2 = count;",
            "*(double*)a2 = (uint32_t)count;",
        ),
        (32, "sub_1(count);", "sub_1(count);"),
        (32, "return count + 1;", "return count + 1;"),
    ];
    for (word, line, want) in cases {
        assert_eq!(typed(word, line), want, "{word}: {line}");
    }
}

/// Returns a line typed in a function with locals a statement gave signed
/// types.
///
/// # Arguments
///
/// * `word` - The machine word in bits.
/// * `line` - The line.
fn typed(word: u8, line: &str) -> String {
    let text = format!(
        "// signature: uint{word}_t f(uint{word}_t a1, uint{word}_t a2)\nHRESULT var1;\nint32_t var2;\nint count;\nint64_t total;\nchar code;\n\n{line}\n"
    );
    let out = type_locals(&text, DataModel::unknown(word));
    out.lines().last().unwrap_or_default().to_owned()
}

/// A callee reads an argument of 32 bits as that, so one takes no cast. A
/// narrower one does, and so does one of a helper, which C may choose by type.
#[test]
fn a_signed_local_handed_to_a_callee_is_cast_only_below_32_bits() {
    for (line, want) in [
        ("sub_1(count);", "sub_1(count);"),
        ("sub_1(count, code);", "sub_1(count, (uint8_t)code);"),
        ("a2 = popcnt(count);", "a2 = popcnt((uint32_t)count);"),
    ] {
        assert_eq!(typed(64, line), want, "{line}");
    }
}

/// The target of a `>>=`, a `/=` or a `%=` takes no cast, so one that shows the
/// sign is written out, and any other stays.
#[test]
fn a_step_of_a_signed_local_is_written_out_where_its_sign_shows() {
    let cases: [(u8, &str, &str); 10] = [
        (64, "count >>= 3;", "count = (uint32_t)count >> 3;"),
        (
            64,
            "count >>= code & 0x1f;",
            "count = (uint32_t)count >> (code & 0x1f);",
        ),
        (64, "count /= 7;", "count = (uint32_t)count / 7;"),
        (64, "count %= 7;", "count = (uint32_t)count % 7;"),
        (64, "total >>= 3;", "total = (uint64_t)total >> 3;"),
        (64, "code >>= 3;", "code = (uint8_t)code >> 3;"),
        (64, "count <<= 3;", "count <<= 3;"),
        (
            64,
            "for (a2 = 0; count != 0; count >>= 1) {",
            "for (a2 = 0; count != 0; count = (uint32_t)count >> 1) {",
        ),
        (32, "count >>= 3;", "count = (uint32_t)count >> 3;"),
        (32, "count /= a2;", "count /= a2;"),
    ];
    for (word, line, want) in cases {
        assert_eq!(typed(word, line), want, "{word}: {line}");
    }
}

/// A `switch` on a signed byte is cast where one of its labels is past the
/// sign bit, and nowhere else: a value below zero matches no other label.
#[test]
fn a_switch_on_a_signed_byte_is_cast_only_for_a_label_past_its_sign() {
    for (labels, want) in [
        ("case 65: case 127:", "switch (code) {"),
        ("case 65: case 128:", "switch ((uint8_t)code) {"),
        ("case 65:\n  case 200:", "switch ((uint8_t)code) {"),
        ("default:", "switch (code) {"),
    ] {
        let text = format!(
            "// signature: uint64_t f(uint64_t a1)\nchar code;\n\nswitch (code) {{\n  {labels}\n    return 1;\n}}\nswitch (a1) {{\n  case 200:\n    return 2;\n}}\nreturn 0;\n"
        );
        let out = type_locals(&text, DataModel::unknown(64));
        assert_eq!(out.lines().nth(3), Some(want), "{labels}: {out}");
    }
}
