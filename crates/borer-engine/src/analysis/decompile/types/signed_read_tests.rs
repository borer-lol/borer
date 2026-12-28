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
