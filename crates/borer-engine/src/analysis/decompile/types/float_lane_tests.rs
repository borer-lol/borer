use super::float_lanes;

/// The low single of `var1` as the lifter reads it.
const LOW: &str = "((union { uint32_t from; float to; }){ .from = var1 & 0xffffffff }).to";

/// A register only scalar singles replace the low lane of is a `float`,
/// and a `float` function's merged `return` returns the lane.
#[test]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
fn a_register_only_singles_write_is_a_float() {
    let text = [
        "// signature: float f(float *a1, uint64_t a2, float a3)",
        "uint64_t var1, var2;",
        "",
        "var2 = 0;",
        "do {",
        "  var2 = (var2 & 0xffffffff00000000) | ((var2 * a3 + a1[var1]) & 0xffffffff);",
        "  var1 += 1;",
        "} while (var1 != a2);",
        "return var2;",
    ]
    .join("\n");
    let out = float_lanes(&text);
    assert!(out.contains("float var2;"), "{out}");
    assert!(out.contains("uint64_t var1;"), "{out}");
    assert!(out.contains("  var2 = var2 * a3 + a1[var1];"), "{out}");
    let ret = "// signature: float g(float a1, float a2)\n\nreturn (a2 & 0xffffffff00000000) | ((a2 - a1) & 0xffffffff);\n";
    assert!(
        float_lanes(ret).contains("return a2 - a1;"),
        "{}",
        float_lanes(ret)
    );
}

/// A read of the bits (an integer cast) keeps the register as it was.
#[test]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
fn a_bit_read_keeps_the_merge() {
    let text = [
        "// signature: uint32_t f(float a1)",
        "uint64_t var2;",
        "",
        "var2 = (var2 & 0xffffffff00000000) | ((var2 + a1) & 0xffffffff);",
        "return (uint32_t)var2;",
    ]
    .join("\n");
    let out = float_lanes(&text);
    assert!(out.contains("uint64_t var2;"), "{out}");
    assert!(out.contains("0xffffffff00000000"), "{out}");
}

/// A single loaded into the register and one read out of its low bits are the
/// `float` too.
#[test]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
fn a_loaded_single_is_a_float() {
    let text = [
        "// signature: uint64_t f(uint64_t a1, uint64_t a2)",
        "uint64_t var1;",
        "",
        "var1 = *(uint32_t*)(a1 + 4);",
        "if (a2 != 0) {",
        &format!("  var1 = (var1 & 0xffffffff00000000) | (({LOW} + {LOW}) & 0xffffffff);"),
        "}",
        &format!("g({LOW});"),
        "var1 = 0x3f800000;",
        "*(uint32_t*)(a1 + 8) = var1;",
    ]
    .join("\n");
    let out = float_lanes(&text);
    for line in [
        "float var1;",
        "var1 = *(float*)(a1 + 4);",
        "  var1 = var1 + var1;",
        "g(var1);",
        "var1 = 1.0f;",
        "*(float*)(a1 + 8) = var1;",
    ] {
        assert!(out.lines().any(|l| l == line), "{line}: {out}");
    }
}

/// A register whose upper half another merge keeps is a `float` only where that
/// merge's register is one too.
#[test]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
fn a_kept_half_is_read_where_its_merge_is() {
    for (read, float) in [
        ("return (uint32_t)var2;", false),
        ("return *(uint64_t*)&var2;", false),
        ("return 0;", true),
    ] {
        let text = [
            "// signature: uint64_t f(uint64_t a1, uint64_t a2)",
            "uint64_t var1, var2;",
            "",
            "var1 = *(uint32_t*)a1;",
            &format!("var2 = (var1 & 0xffffffff00000000) | (({LOW} + *(float*)a2) & 0xffffffff);"),
            read,
        ]
        .join("\n");
        let out = float_lanes(&text);
        assert_eq!(out.contains("float var1, var2;"), float, "{out}");
        assert_eq!(out.contains("var2 = var1 + *(float*)a2;"), float, "{out}");
        assert_eq!(out.contains("uint64_t var1, var2;"), !float, "{out}");
    }
}
