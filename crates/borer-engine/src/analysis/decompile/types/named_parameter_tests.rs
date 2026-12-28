use super::{DataModel, type_parameters};

/// A parameter the debug information names with a signed type drops
/// the casts that type makes redundant, as an `aN` one does, and one with an
/// unsigned type its mask.
#[test]
fn a_named_signed_parameter_drops_its_casts() {
    let text = [
        "// signature: uint32_t f(int total, unsigned int mask)",
        "",
        "return ((int64_t)(int32_t)total >> 5) + (int32_t)total / 3 + (mask & 0xffffffff);",
    ]
    .join("\n");
    let out = type_parameters(
        &text,
        DataModel::unknown(64),
        &std::collections::BTreeSet::new(),
    );
    assert!(
        out.contains("return (total >> 5) + total / 3 + mask;"),
        "{out}"
    );
}

/// A named parameter of 32 bits is cast where the line shifts it past them, a
/// name the text reads bare too, and a field of that name is left alone.
#[test]
fn a_named_parameter_is_cast_where_its_width_loses_bits() {
    let text = [
        "// signature: uint64_t f(unsigned int count, uint64_t a2)",
        "",
        "a2 = (count & 0x7f) << 0x28;",
        "a2 = a2 + a2->count;",
        "return count << 0x28;",
    ]
    .join("\n");
    let out = type_parameters(
        &text,
        DataModel::unknown(64),
        &std::collections::BTreeSet::new(),
    );
    for line in [
        "a2 = ((uint64_t)count & 0x7f) << 0x28;",
        "a2 = a2 + a2->count;",
        "return (uint64_t)count << 0x28;",
    ] {
        assert!(out.lines().any(|l| l == line), "{line}\n{out}");
    }
}
