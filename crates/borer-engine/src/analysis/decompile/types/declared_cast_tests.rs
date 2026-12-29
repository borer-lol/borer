use super::type_locals;

/// A masked value written to a narrow local the mask covers loses the
/// mask; a narrower mask, a mask under `|`, and a wider local keep it.
#[test]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
fn a_narrow_local_drops_the_mask_of_what_it_stores() {
    let text = concat!(
        "uint32_t local_dc, local_d0;
",
        "uint8_t local_8a;
",
        "uint64_t local_c0;
",
        "
",
        "local_dc = a1 & 0xffffffff;
",
        "local_d0 = (a2 + a1) & 0xffffffff;
",
        "local_8a = (a2 >> 3) & 0xffff;
",
        "local_dc = a2 & 0xffff;
",
        "local_d0 = a1 | a2 & 0xffffffff;
",
        "local_c0 = a1 & 0xffffffff;
",
        "return local_dc + local_d0 + local_8a + local_c0;
",
    );
    let out = type_locals(text, 64);
    assert!(out.contains("local_dc = a1;"), "{out}");
    assert!(out.contains("local_d0 = a2 + a1;"), "{out}");
    assert!(out.contains("local_8a = a2 >> 3;"), "{out}");
    assert!(out.contains("local_dc = a2 & 0xffff;"), "{out}");
    assert!(out.contains("local_d0 = a1 | a2 & 0xffffffff;"), "{out}");
    assert!(out.contains("local_c0 = a1 & 0xffffffff;"), "{out}");
}

/// A `return` of a `uint32_t` function converts its value as a write to a
/// `uint32_t` does, so the mask of the whole value goes.
///
/// It stays under `|`, and where the result is a word, a pointer or a `bool`,
/// which takes every bit for its truth.
#[test]
fn a_uint32_result_drops_the_mask_of_what_it_returns() {
    let whole = "return (a1 ^ a2) & 0xffffffff;";
    let part = "return a1 | (a2 + 1) & 0xffffffff;";
    for (result, line, expected) in [
        ("uint32_t ", whole, "return a1 ^ a2;"),
        ("uint32_t ", part, part),
        ("uint64_t ", whole, whole),
        ("uint32_t *", whole, whole),
        ("bool ", whole, whole),
    ] {
        let text = format!("// signature: {result}f(uint64_t a1, uint64_t a2)\n\n{line}\n");
        let out = type_locals(&text, 64);
        assert!(out.contains(expected), "{result}: {out}");
    }
}

/// A local already declared at the cast's width does not need the cast.
/// A different width, a cast of a sum, a nonzero equality, and a zero
/// test of a `uint64_t` stay.
#[test]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
fn a_name_declared_at_the_cast_width_drops_the_cast() {
    let text = concat!(
        "uint32_t var1;\n",
        "int32_t var2;\n",
        "uint64_t var3;\n",
        "\n",
        "if ((uint32_t)var1 < 5) {\n",
        "  return var1;\n",
        "}\n",
        "if ((uint32_t)(var1) != 0) {\n",
        "  return 1;\n",
        "}\n",
        "if ((uint32_t)var2 == 6) {\n",
        "  return 2;\n",
        "}\n",
        "if ((int32_t)(var2 + 1) < 0) {\n",
        "  return 3;\n",
        "}\n",
        "var3 = var3 << 4;\n",
        "if ((uint32_t)var3 != 0) {\n",
        "  return 4;\n",
        "}\n",
    );
    let out = type_locals(text, 64);
    assert!(out.contains("if (var1 < 5) {"), "{out}");
    assert!(out.contains("if (var1 != 0) {"), "{out}");
    assert!(!out.contains("(uint32_t)var1"), "{out}");
    assert!(!out.contains("(uint32_t)(var1)"), "{out}");
    assert!(out.contains("if ((uint32_t)var2 == 6) {"), "{out}");
    assert!(out.contains("if ((int32_t)(var2 + 1) < 0) {"), "{out}");
    assert!(out.contains("if ((uint32_t)var3 != 0) {"), "{out}");
    assert!(out.contains("uint64_t var3;"), "{out}");
}

/// A 32-bit mask over arithmetic C already does in `unsigned int`
/// changes nothing, so it goes, with the parentheses it needed.
///
/// `var1` and `var2` are `uint32_t`, so `(var2 - var1) & 0xffffffff`
/// is `var2 - var1`, and a constant past `INT_MAX` is an `unsigned int`
/// too; `a2` is wider, so its mask stays.
#[test]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
fn a_mask_over_unsigned_int_arithmetic_goes() {
    let text = concat!(
        "// signature: uint64_t f(uint64_t *a1, uint64_t a2)\n",
        "uint32_t var1, var2;\n",
        "\n",
        "var1 = ((var2 - var1) & 0xffffffff) >> 1;\n",
        "var2 = a1[((var1 + 1) & 0xffffffff)];\n",
        "var1 = ((var2 + var1) & 0xffffffff);\n",
        "return ((a2 - var1) & 0xffffffff) + ((var1 ^ 0x80000000) & 0xffffffff);\n",
    );
    let out = type_locals(text, 64);
    assert!(out.contains("var1 = (var2 - var1) >> 1;"), "{out}");
    assert!(out.contains("var2 = a1[var1 + 1];"), "{out}");
    assert!(out.contains("var1 = var2 + var1;"), "{out}");
    assert!(out.contains("((a2 - var1) & 0xffffffff)"), "{out}");
    assert!(out.contains("+ (var1 ^ 0x80000000);"), "{out}");
}

/// The mask over a float cuts its bits, where C converts the number: a
/// float's name is read through its address, and any other float keeps its
/// mask. An integer converted from one loses it.
#[test]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
fn a_narrow_local_takes_the_bits_of_a_float() {
    let text = concat!(
        "// signature: uint32_t f(double a1, uint64_t a2)\n",
        "int16_t local_8, local_a, local_c;\n",
        "uint32_t local_10, local_14;\n",
        "double local_58;\n",
        "float local_5c;\n",
        "\n",
        "local_8 = local_58 & 0xffff;\n",
        "local_a = *(double*)a2 & 0xffff;\n",
        "local_c = (int32_t)local_58 & 0xffff;\n",
        "local_10 = local_5c & 0xffffffff;\n",
        "local_14 = a1 & 0xffffffff;\n",
        "return local_8 + local_a + local_c + local_10 + local_14;\n",
    );
    let out = type_locals(text, 64);
    assert!(out.contains("local_8 = *(uint16_t*)&local_58;"), "{out}");
    assert!(out.contains("local_a = *(double*)a2 & 0xffff;"), "{out}");
    assert!(out.contains("local_c = (int32_t)local_58;"), "{out}");
    assert!(out.contains("local_10 = *(uint32_t*)&local_5c;"), "{out}");
    assert!(out.contains("local_14 = *(uint32_t*)&a1;"), "{out}");
}

/// A 32-bit mask over a load or a call stays though the address or the
/// argument in its parentheses is `unsigned int` arithmetic.
#[test]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
fn a_mask_over_what_parentheses_lead_to_stays() {
    let text = concat!(
        "uint32_t local_10;\n",
        "uint64_t local_8;\n",
        "\n",
        "local_8 = (*(int16_t*)(local_10 + 4) & 0xffffffff) + a2;\n",
        "local_8 = (f(local_10 + 4) & 0xffffffff) + a2;\n",
        "return ((local_10 + 4) & 0xffffffff) + local_8;\n",
    );
    let out = type_locals(text, 64);
    assert!(
        out.contains("(*(int16_t*)(local_10 + 4) & 0xffffffff) + a2"),
        "{out}"
    );
    assert!(out.contains("(f(local_10 + 4) & 0xffffffff) + a2"), "{out}");
    assert!(out.contains("return (local_10 + 4) + local_8;"), "{out}");
}

/// Lines with a masked sum in them, each with what it becomes.
const MASKED_SUMS: &[(&str, &str)] = &[
    (
        "return ((var1 + 1) & 0xffffffff) * 2;",
        "return (uint64_t)(var1 + 1) * 2;",
    ),
    (
        "return f(8, ((var1 + 1) & 0xffffffff) * 2);",
        "return f(8, (uint64_t)(var1 + 1) * 2);",
    ),
    (
        "return ((var1 + 1) & 0xffffffff) << 0x30;",
        "return (uint64_t)(var1 + 1) << 0x30;",
    ),
    (
        "return (~(var1 + 4) & 0xffffffff) + 1;",
        "return (uint64_t)~(var1 + 4) + 1;",
    ),
    (
        "return -((var1 + 1) & 0xffffffff);",
        "return -(uint64_t)(var1 + 1);",
    ),
    (
        "return (((var1 + 1) & 0xffffffff) >> 1) * 8;",
        "return ((uint64_t)(var1 + 1) >> 1) * 8;",
    ),
    (
        "return a1[((var1 + 1) & 0xffffffff) * 2];",
        "return a1[(uint64_t)(var1 + 1) * 2];",
    ),
    (
        "return a2 + ((var1 + 1) & 0xffffffff);",
        "return a2 + (var1 + 1);",
    ),
    (
        "return a2 >> ((var1 + 1) & 0xffffffff);",
        "return a2 >> (var1 + 1);",
    ),
    (
        "return f((var1 + 1) & 0xffffffff) * 2;",
        "return f(var1 + 1) * 2;",
    ),
    (
        "return f(~(var1 + 4) & 0xffffffff) * 2;",
        "return f(~(var1 + 4)) * 2;",
    ),
    (
        "return (int8_t)~(var1 + 4) & 0xffffffff;",
        "return (int8_t)~(var1 + 4) & 0xffffffff;",
    ),
    (
        "return ((var1 + 1) & 0xffffffff) % *(uint32_t*)a2 * 8;",
        "return (uint64_t)(var1 + 1) % *(uint32_t*)a2 * 8;",
    ),
    (
        "return ((var1 + 1) & 0xffffffff) / f(a2)->field_0x8 * 8;",
        "return (uint64_t)(var1 + 1) / f(a2)->field_0x8 * 8;",
    ),
    (
        "return a2 + ((var1 + 1) & 0xffffffff) % 3;",
        "return a2 + (var1 + 1) % 3;",
    ),
    (
        "return a2 * ((var1 + 1) & 0xffffffff) / 3 * 8;",
        "return a2 * (var1 + 1) / 3 * 8;",
    ),
    (
        "return ((var1 + 1) & 0xffffffff) >> 0x1f;",
        "return (var1 + 1) >> 0x1f;",
    ),
    (
        "var3 = ((var1 + 1) & 0xffffffff) * 2;",
        "var3 = (var1 + 1) * 2;",
    ),
    (
        "local_8 = ((var1 + 1) & 0xffffffff) * 2;",
        "local_8 = (uint64_t)(var1 + 1) * 2;",
    ),
    (
        "a1->field_0x8 = ((var1 + 1) & 0xffffffff) * 2;",
        "a1->field_0x8 = (var1 + 1) * 2;",
    ),
    (
        "a1->field_0x10 = ((var1 + 1) & 0xffffffff) * 2;",
        "a1->field_0x10 = (uint64_t)(var1 + 1) * 2;",
    ),
    (
        "*(uint32_t*)a2 = ((var1 + 1) & 0xffffffff) * 2;",
        "*(uint32_t*)a2 = (var1 + 1) * 2;",
    ),
    (
        "*(uint64_t*)a2 = ((var1 + 1) & 0xffffffff) * 2;",
        "*(uint64_t*)a2 = (uint64_t)(var1 + 1) * 2;",
    ),
    (
        "if (((var1 + 1) & 0xffffffff) * 2 >= 66) {",
        "if ((uint64_t)(var1 + 1) * 2 >= 66) {",
    ),
    (
        "return (((var1 - 9) & 0xffffffff) >> 3) + 1;",
        "return ((var1 - 9) >> 3) + 1;",
    ),
    (
        "return ((((var1 + 1) & 0xffffffff) * 2 + 4) & 0xffffffff) + a2;",
        "return ((var1 + 1) * 2 + 4) + a2;",
    ),
    (
        "return ((var1 + 1) & 0xffffffff) + popcnt(a2);",
        "return (var1 + 1) + popcnt(a2);",
    ),
    (
        "case 3: return ((var1 + 1) & 0xffffffff) * 2;",
        "case 3: return (uint64_t)(var1 + 1) * 2;",
    ),
    (
        "default: return ((var1 + 1) & 0xffffffff) * 2;",
        "default: return (uint64_t)(var1 + 1) * 2;",
    ),
    (
        "return ((1 << (((var1 + 1) & 0xffffffff) >> 0x1b)) & 0xffffffff) + a2 * ((var3 + 1) & 0xffffffff);",
        "return ((1 << ((var1 + 1) >> 0x1b)) & 0xffffffff) + a2 * (var3 + 1);",
    ),
    (
        "return ((var4 - 48) & 0xffffffff) * 2;",
        "return ((uint64_t)(var4 - 48) & 0xffffffff) * 2;",
    ),
    (
        "return @ + ((var1 + 1) & 0xffffffff) * 2;",
        "return @ + ((var1 + 1) & 0xffffffff) * 2;",
    ),
    (
        "return (~(1 << (var1 & 0x1f)) & 0xffffffff) >> 3;",
        "return (~(1 << (var1 & 0x1f)) & 0xffffffff) >> 3;",
    ),
];

/// Masks of values that name nothing narrow, each line with the machine words
/// it is read at and what it becomes.
const MASKED_VALUES: &[(&[u8], &str, &str)] = &[
    (
        &[32, 64],
        "return ((*(uint32_t*)a1 * *(uint32_t*)a2) & 0xffffffff) >> 0x18;",
        "return (*(uint32_t*)a1 * *(uint32_t*)a2) >> 0x18;",
    ),
    (
        &[32, 64],
        "return (((*(uint32_t*)a1 * *(uint32_t*)a2) & 0xffffffff) >> 0x18) | ((mulhi32(*(uint32_t*)a1, *(uint32_t*)a2)) << 8);",
        "return ((*(uint32_t*)a1 * *(uint32_t*)a2) >> 0x18) | ((mulhi32(*(uint32_t*)a1, *(uint32_t*)a2)) << 8);",
    ),
    (
        &[32, 64],
        "return ((*a3 * a3[1]) & 0xffffffff) >> 0x18;",
        "return (*a3 * a3[1]) >> 0x18;",
    ),
    (
        &[32, 64],
        "*(uint64_t*)a2 = (g32_140002000 * 3) & 0xffffffff;",
        "*(uint64_t*)a2 = g32_140002000 * 3;",
    ),
    (
        &[32, 64],
        "return f((a1->field_0x8 * 3) & 0xffffffff);",
        "return f(a1->field_0x8 * 3);",
    ),
    (
        &[32, 64],
        "return ((mulhi32(a2, 5) + 1) & 0xffffffff) >> 3;",
        "return (mulhi32(a2, 5) + 1) >> 3;",
    ),
    (
        &[32, 64],
        "return (uint64_t)((*(uint32_t*)a2 + 1) & 0xffffffff) * 2;",
        "return (uint64_t)(*(uint32_t*)a2 + 1) * 2;",
    ),
    (
        &[64],
        "return ((*(uint32_t*)a1 * a2) & 0xffffffff) >> 3;",
        "return ((*(uint32_t*)a1 * a2) & 0xffffffff) >> 3;",
    ),
    (
        &[32, 64],
        "return ((*(uint32_t*)a2 + a1->field_0x10) & 0xffffffff) >> 3;",
        "return ((*(uint32_t*)a2 + a1->field_0x10) & 0xffffffff) >> 3;",
    ),
    (
        &[32, 64],
        "return ((((uint64_t)*(uint32_t*)a1 << 32) | *(uint32_t*)a2) & 0xffffffff) >> 3;",
        "return ((((uint64_t)*(uint32_t*)a1 << 32) | *(uint32_t*)a2) & 0xffffffff) >> 3;",
    ),
    (
        &[32, 64],
        "return ((*(int32_t*)a1 * *(int32_t*)a2) & 0xffffffff) >> 3;",
        "return ((*(int32_t*)a1 * *(int32_t*)a2) & 0xffffffff) >> 3;",
    ),
    (
        &[32, 64],
        "return ((((uint16_t*)a1)[3] * ((uint16_t*)a2)[5]) & 0xffffffff) >> 3;",
        "return ((((uint16_t*)a1)[3] * ((uint16_t*)a2)[5]) & 0xffffffff) >> 3;",
    ),
    (
        &[32, 64],
        "return ((a1->kind - 1) & 0xffffffff) >> 1;",
        "return ((a1->kind - 1) & 0xffffffff) >> 1;",
    ),
    (
        &[32, 64],
        "return ((a1->kind + a4) & 0xffffffff) >> 1;",
        "return ((a1->kind + a4) & 0xffffffff) >> 1;",
    ),
    (
        &[32, 64],
        "return ((*(uint32_t*)a1 + a4) & 0xffffffff) >> 1;",
        "return ((*(uint32_t*)a1 + a4) & 0xffffffff) >> 1;",
    ),
    (
        &[32, 64],
        "return ((*(uint32_t*)a1 + (off64_t)*a3) & 0xffffffff) >> 1;",
        "return ((*(uint32_t*)a1 + (off64_t)*a3) & 0xffffffff) >> 1;",
    ),
    (
        &[32, 64],
        "return ((a2 != 0 ? *(uint32_t*)a1 : *(uint32_t*)a2) & 0xffffffff) >> 3;",
        "return (a2 != 0 ? *(uint32_t*)a1 : *(uint32_t*)a2) >> 3;",
    ),
    (
        &[32, 64],
        "return ((a2 != 0 ? *(int32_t*)a1 : *(int32_t*)a2) & 0xffffffff) >> 3;",
        "return ((a2 != 0 ? *(int32_t*)a1 : *(int32_t*)a2) & 0xffffffff) >> 3;",
    ),
    (
        &[32, 64],
        "return (-(*(uint32_t*)a1 + 1) & 0xffffffff) >> 3;",
        "return (-(*(uint32_t*)a1 + 1)) >> 3;",
    ),
    (
        &[32, 64],
        "return (-(*(int32_t*)a1 + 1) & 0xffffffff) >> 3;",
        "return (-(*(int32_t*)a1 + 1) & 0xffffffff) >> 3;",
    ),
    (
        &[32, 64],
        "return (~(*(uint32_t*)a1 + 1) & 0xffffffff) >> 3;",
        "return (~(*(uint32_t*)a1 + 1)) >> 3;",
    ),
    (
        &[32, 64],
        "return (~(*(int32_t*)a1 + 1) & 0xffffffff) >> 3;",
        "return (~(*(int32_t*)a1 + 1) & 0xffffffff) >> 3;",
    ),
    (
        &[32, 64],
        "return ((a3 - (uint32_t*)a1) & 0xffffffff) >> 3;",
        "return ((a3 - (uint32_t*)a1) & 0xffffffff) >> 3;",
    ),
    (
        &[32, 64],
        "return ((g32_140003000 - 1) & 0xffffffff) >> 1;",
        "return ((g32_140003000 - 1) & 0xffffffff) >> 1;",
    ),
    (
        &[32, 64],
        "return ((f(a2)->field_0x8 + 1) & 0xffffffff) >> 3;",
        "return ((f(a2)->field_0x8 + 1) & 0xffffffff) >> 3;",
    ),
];

/// The mask of a value C computes in `unsigned int` goes though no name in it
/// is narrow, and no cast takes its place.
///
/// The mask of one with a 64-bit term, of a signed one, of narrow terms C
/// promotes to `int`, of a pointer difference, and of one with a field or
/// a parameter of unknown type stays.
///
/// `ssize_t` is such a type: only its name is read, which says neither its sign
/// nor its width, so expecting a sum with one to lose its mask was wrong.
#[test]
fn a_mask_over_32_bit_loads_goes() {
    for (words, line, expected) in MASKED_VALUES {
        for &word in *words {
            let text = format!(
                "// signature: uint64_t f(uint64_t *a1, uint64_t a2, uint32_t *a3, ssize_t a4)\n// layout a1: 0x8 u32, 0x10 u64\nint32_t g32_140003000;\n\n{line}\n"
            );
            let out = type_locals(&text, word);
            assert!(out.contains(expected), "{line}, {word} bits: {out}");
        }
    }
}

/// A `uint32_t` sum loses its mask, and is cast to 64 bits where something
/// takes a bit C drops: C would wrap a product of it at 32 bits.
///
/// The line is read in C's order: a quotient before the product behind it,
/// that product before the sum in front. A target of 32 bits, a sum a shift
/// keeps small and a sum cut again take no such bit, and a line that does not
/// read as a statement keeps its mask.
#[test]
fn a_masked_sum_is_widened_only_for_what_takes_64_bits() {
    for (line, expected) in MASKED_SUMS {
        let text = format!(
            "// signature: uint64_t f(uint64_t *a1, uint64_t a2)\n// layout a1: 0x8 u32, 0x10 u64\nuint32_t var1, var3;\nuint8_t var4;\nuint64_t local_8;\n\n{line}\n"
        );
        let out = type_locals(&text, 64);
        assert!(out.contains(expected), "{line}: {out}");
    }
}

/// A masked value keeps its own parentheses beside a comparison, which binds
/// before `^`, and loses them only where it is the whole assigned value.
#[test]
fn a_masked_value_keeps_its_parentheses_beside_a_comparison() {
    for (head, value) in [
        (
            "// signature: uint64_t f(uint64_t a1, uint64_t a2)\nuint32_t var1, var3;\n",
            "var1 ^ var3",
        ),
        (
            "// signature: uint64_t f(uint32_t a1, uint64_t a2, uint32_t a3)\n",
            "a1 ^ a3",
        ),
    ] {
        let typed = |line: &str| type_locals(&format!("{head}\n{line}\n"), 64);
        for op in ["==", "!=", "<=", ">=", "<", ">"] {
            let out = typed(&format!("return a2 {op} (({value}) & 0xffffffff);"));
            let kept = format!("return a2 {op} ({value});");
            assert!(out.contains(&kept), "{out}");
        }
        for op in [
            "=", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<=", ">>=",
        ] {
            let out = typed(&format!("a2 {op} ({value}) & 0xffffffff;"));
            assert!(out.contains(&format!("a2 {op} {value};")), "{out}");
        }
    }
}

/// A sum of a `long` keeps its mask in 64-bit text, where the `long` may have
/// 64 bits, and loses it in 32-bit text. One of a `uint32_t` beside a `long`
/// is cast, since the `long` may have 32.
#[test]
fn a_long_is_not_taken_for_32_bits() {
    let sum = "return ((n + 1) & 0xffffffff) * 2;";
    let beside = "return ((var1 + 1) & 0xffffffff) * n;";
    for (ty, word, line, expected) in [
        ("long unsigned int", 64, sum, sum),
        ("unsigned long", 64, sum, sum),
        ("long", 64, sum, sum),
        ("long unsigned int", 32, sum, "return (n + 1) * 2;"),
        (
            "long unsigned int",
            64,
            beside,
            "return (uint64_t)(var1 + 1) * n;",
        ),
        (
            "long long unsigned int",
            64,
            beside,
            "return (var1 + 1) * n;",
        ),
    ] {
        let text = format!("// signature: {ty} f({ty} n)\nuint32_t var1;\n\n{line}\n");
        let out = type_locals(&text, word);
        assert!(out.contains(expected), "{ty}, {word} bits: {out}");
    }
}

/// On a 32-bit machine C and the word drop the same bits, so only a type of
/// more than 32 bits, or a shift by 32, needs the cast.
#[test]
fn a_masked_sum_in_32_bit_code_is_widened_for_a_wider_type_alone() {
    for (result, line, expected) in [
        (
            "uint32_t",
            "var1 = (((local_4 + 0xf) & 0xffffffff) >> 4) * 2;",
            "var1 = ((local_4 + 0xf) >> 4) * 2;",
        ),
        (
            "uint32_t",
            "var2 = (((var4 & 0xff) + 7) & 0xffffffff) >> 3;",
            "var2 = ((var4 & 0xff) + 7) >> 3;",
        ),
        (
            "uint32_t",
            "var1 = ((var2 - var4) & 0xffffffff) / var3 + 1;",
            "var1 = (var2 - var4) / var3 + 1;",
        ),
        (
            "uint32_t",
            "if (((var1 + 1) & 0xffffffff) * 2 >= a2) {",
            "if ((var1 + 1) * 2 >= a2) {",
        ),
        (
            "uint32_t",
            "return f(((var1 + 1) & 0xffffffff) * 2);",
            "return f((var1 + 1) * 2);",
        ),
        (
            "uint32_t",
            "return ((var1 + 1) & 0xffffffff) * 2;",
            "return (var1 + 1) * 2;",
        ),
        (
            "uint64_t",
            "return ((var1 + 1) & 0xffffffff) * 2;",
            "return (uint64_t)(var1 + 1) * 2;",
        ),
        (
            "uint32_t",
            "local_10 = ((var1 + 1) & 0xffffffff) * 2;",
            "local_10 = (uint64_t)(var1 + 1) * 2;",
        ),
        (
            "uint32_t",
            "local_18 = ((var1 + 1) & 0xffffffff) * 2;",
            "local_18 = (uint64_t)(var1 + 1) * 2;",
        ),
        (
            "uint32_t",
            "*(uint64_t*)a2 = ((var1 + 1) & 0xffffffff) * 2;",
            "*(uint64_t*)a2 = (uint64_t)(var1 + 1) * 2;",
        ),
        (
            "uint32_t",
            "var3 = ((var1 + 1) & 0xffffffff) >> 0x20;",
            "var3 = (uint64_t)(var1 + 1) >> 0x20;",
        ),
    ] {
        let text = format!(
            "// signature: {result} f(uint32_t *a1, uint32_t a2)\nuint32_t var1, var2, var3, var4, local_4;\nuint64_t local_10;\ndouble local_18;\n\n{line}\n"
        );
        let out = type_locals(&text, 32);
        assert!(out.contains(expected), "{line}: {out}");
    }
}
