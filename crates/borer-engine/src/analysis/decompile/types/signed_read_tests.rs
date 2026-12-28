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
/// none replaces it. `var2` was declared `int32_t` by a pass, whose bare read
/// is a signed one.
#[test]
fn a_local_stated_signed_is_cast_only_where_its_sign_shows() {
    let cases: [(u8, &str, &str); 33] = [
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
        (64, "sub_1(count);", "sub_1((uint32_t)count);"),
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
        (64, "switch (code) {", "switch ((uint8_t)code) {"),
        (32, "return var1 >> 0x1f;", "return (uint32_t)var1 >> 0x1f;"),
        (32, "return var2 >> 0x1f;", "return var2 >> 0x1f;"),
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
        let text = format!(
            "// signature: uint{word}_t f(uint{word}_t a1, uint{word}_t a2)\nHRESULT var1;\nint32_t var2;\nint count;\nint64_t total;\nchar code;\n\n{line}\n"
        );
        let out = type_locals(&text, DataModel::unknown(word));
        assert_eq!(out.lines().last(), Some(want), "{word}: {line}");
    }
}
