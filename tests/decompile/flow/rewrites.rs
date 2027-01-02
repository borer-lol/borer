//! Structured control flow after moving or rewriting statements.

use crate::*;

/// Cleanup reserves the final newline even when no statements remain.
#[test]
fn cleanup_sizes_the_buffer_for_the_whole_body() {
    for body in ["", "return 1;", "step();\nreturn 1;"] {
        let text = cleanup(body);
        assert_eq!(text, format!("{body}\n"));
        assert_eq!(text.capacity(), text.len());
    }
}

/// When the call in the other arm falls through, the run must follow.
/// The loop after the run keeps the shared tail from being copied.
#[test]
fn a_lone_guard_keeps_the_else_path_into_the_run() {
    let body = concat!(
        "if (a1 < 8) {\n",
        "  if (a1 < 2) goto L_10;\n",
        "} else {\n",
        "  if (probe()) goto L_20;\n",
        "}\n",
        "first();\nsecond();\nthird();\nfourth();\nlast();\n",
        "L_10:\ndone();\n",
        "L_20:\nstep();\nif (a1 == 7) goto L_20;\nreturn;\n",
    );
    let out = cleanup(body);
    assert!(out.contains("if (a1 < 2) goto L_10;"), "{out}");
    assert!(
        out.contains("if (probe()) goto L_20;\n}\nfirst();"),
        "{out}"
    );
}

/// Moving a landing pad keeps just one copy of its result inside the handler.
#[test]
fn a_wrapped_landing_pad_keeps_its_own_result_once() {
    let out = decompiled(&lsda_image::throwing(true), 0x1000);
    assert_eq!(out.matches("return 1;").count(), 1, "{out}");
    let handler = out.split_once("catch (foo::Bar) {").map(|(_, rest)| rest);
    assert!(handler.is_some_and(|s| s.contains("return 1;")), "{out}");
}

/// Two landing pads protect the same call. Wrapping the outer catch
/// must keep the inner catch and its distinct return value.
#[test]
fn an_outer_region_preserves_the_inner_landing_pad() {
    let mut p = lsda_image::throwing(true);
    p.bytes[0x50..0x56].copy_from_slice(&[0xb8, 2, 0, 0, 0, 0xc3]); // ASM: mov eax,2; ret
    p.bytes[0x209..0x20d].copy_from_slice(&[0, 0x10, 0x50, 1]);
    let out = decompiled(&p, 0x1000);
    let before_catch = out.split("catch (foo::Bar) {").next().unwrap_or_default();
    assert_eq!(before_catch.matches("try {").count(), 2, "{out}");
    assert_eq!(out.matches("catch (foo::Bar) {").count(), 2, "{out}");
    let mut bodies = out.split("catch (foo::Bar) {").skip(1);
    assert!(
        bodies.next().is_some_and(|s| s.contains("return 1;")),
        "{out}"
    );
    assert!(
        bodies.next().is_some_and(|s| s.contains("return 2;")),
        "{out}"
    );
}

/// A string mentioning the loop header stays intact when the back edge folds.
#[test]
fn a_loop_keeps_a_jump_spelled_in_a_string() {
    let code = [
        0x48, 0x8d, 0x05, 0xf9, 0x0f, 0, 0, // ASM: lea rax,[rip+0xff9]
        0x48, 0x89, 0x02, // ASM: mov [rdx],rax
        0xff, 0xc9, // ASM: dec ecx
        0x75, 0xf2, // ASM: jnz 0x140001000
        0xc3, // ASM: ret
    ];
    let p = program64_with_data(&code, b"goto L_140001000;\0");
    let out = decompiled(&p, 0x1_4000_1000);
    assert!(out.contains("\"goto L_140001000;\""), "{out}");
}

/// A text with no loop still reaches later passes and a guarded loop still folds.
#[test]
fn polishing_checks_for_do_loops_before_the_loop_passes() {
    let packs = borer_engine::pack::Packs::default();
    let plain = "// signature: int f(void *p)\n\nreturn p == 0;\n";
    assert!(polish(plain, 64, &packs).contains("p == nullptr"));
    let looped = "// signature: void f(uint64_t a1)\n\nif (a1 != 0) {\n  do {\n    a1 = sub_1(a1);\n  } while (0 != a1);\n}\nreturn;\n";
    let out = polish(looped, 64, &packs);
    assert!(!out.contains("do {") && out.contains("while ("), "{out}");
}

/// A short-circuit expression alone needs select cleanup even without a
/// branch, a conditional assignment or a helper call.
#[test]
fn a_returned_flag_chain_still_loses_its_zero_tests() {
    let packs = borer_engine::pack::Packs::default();
    for op in ["&&", "||"] {
        let raw = format!("return (g8_10 == 0 {op} g8_20 != 0);");
        let out = polish(&raw, 64, &packs);
        assert_eq!(out, format!("return (!g8_10 {op} g8_20);\n"));
    }
}

/// A comparison inside a bitwise expression cannot invert the entire
/// condition. A grouped mask or a pointer operand can still be compared.
#[test]
fn a_bitwise_condition_inverts_as_a_whole() {
    let packs = borer_engine::pack::Packs::default();
    let check = |cond: &str, inverse: &str| {
        let raw = format!("x = {cond} ? x : y;\n");
        assert_eq!(
            polish(&raw, 64, &packs),
            format!("if ({inverse}) {{\n  x = y;\n}}\n"),
            "{cond}"
        );
    };
    for op in ["&", "|", "^"] {
        for cond in [format!("n {op} mask == 0"), format!("n < limit {op} mask")] {
            check(&cond, &format!("!({cond})"));
        }
        check(
            &format!("(n {op} mask) == 0"),
            &format!("(n {op} mask) != 0"),
        );
    }
    check("n & mask == 0 || *p > 3", "!(n & mask == 0 || *p > 3)");
    check("(n & mask) == 0 && *p != 0", "(n & mask) != 0 || *p == 0");
    check("p == &item || *p > 3", "p != &item && *p <= 3");
}

/// A nonzero value is evaluated again when chosen. An increment, an
/// assignment, an indirect call or a volatile read must run again too.
#[test]
fn a_fallback_keeps_the_second_evaluation_of_an_effect() {
    let packs = borer_engine::pack::Packs::default();
    for value in [
        "i++",
        "items[--i]",
        "(n += 2)",
        "callbacks[i]()",
        "*(volatile uint32_t*)p",
    ] {
        let raw = format!("return ({value} != 0 ? {value} : 8);\n");
        assert_eq!(polish(&raw, 64, &packs), raw);
    }
}

/// Equality binds tighter than bitwise AND. Only the grouped value is
/// the operand tested against zero.
#[test]
fn a_fallback_tests_the_whole_repeated_value() {
    let packs = borer_engine::pack::Packs::default();
    let raw = "return (n & mask != 0 ? n & mask : 8);\n";
    assert_eq!(polish(raw, 64, &packs), raw);
    let grouped = "return ((n & mask) != 0 ? (n & mask) : (x != 0 ? x : 8));\n";
    assert_eq!(
        polish(grouped, 64, &packs),
        "return ((n & mask) ?: (x ?: 8));\n"
    );
}

/// Quoted text and comments keep the spelling of a choice beside real code.
#[test]
fn a_fallback_leaves_literals_and_comments_alone() {
    let raw = "log(\"(x != 0 ? x : y)\", (p->field != 0 ? p->field : y)); // (a != 0 ? a : b)\n";
    assert_eq!(
        polish(raw, 64, &borer_engine::pack::Packs::default()),
        "log(\"(x != 0 ? x : y)\", (p->field ?: y)); // (a != 0 ? a : b)\n"
    );
}

/// Every wide integer load can feed a copy on either word size.
#[test]
fn wide_pointer_reads_still_make_a_copy() {
    let packs = borer_engine::pack::Packs::default();
    for (ty, step) in [("int64_t", 8), ("uint64_t", 8), ("uint128_t", 16)] {
        let raw = format!(
            "// signature: void f(void *dst, void *src)\n\n\
             *({ty}*)dst = *({ty}*)src;\n\
             *({ty}*)(dst + {step}) = *({ty}*)(src + {step});\n"
        );
        let want = format!("memcpy(dst, src, {:#x});\n", 2 * step);
        for bits in [32, 64] {
            let out = polish(&raw, bits, &packs);
            assert!(out.ends_with(&want), "{out}");
        }
    }
}

/// A fill through a slot's address still declares the full array.
#[test]
fn a_fill_past_one_slot_still_makes_an_array() {
    let raw = "uint32_t local_20;\n\nmemset(&local_20, 0, 16);\n";
    let out = polish(raw, 32, &borer_engine::pack::Packs::default());
    assert_eq!(out, "uint8_t local_20[16];\n\nmemset(local_20, 0, 16);\n");
}

/// Names and strings outside ASCII stay byte for byte, on the line whose
/// pointer test becomes `nullptr` and on a line without one.
#[test]
fn a_null_test_keeps_the_non_ascii_text_around_it() {
    let raw = concat!(
        "// signature: int32_t f(uint32_t*a1, int32_t a2)\n",
        "if (naïve(\"größe\") || a1 == 0 || naïve(\"a1 == 0 é\")) {\n",
        "  return 1;\n",
        "}\n",
        "größe(\"日本 \\\" a1 == 0\", a2);\n",
        "return 0;\n",
    );
    let out = polish(raw, 64, &borer_engine::pack::Packs::default());
    assert!(
        out.contains("if (naïve(\"größe\") || a1 == nullptr || naïve(\"a1 == 0 é\")) {\n"),
        "{out}"
    );
    assert!(
        out.contains("\ngröße(\"日本 \\\" a1 == 0\", a2);\n"),
        "{out}"
    );
}

/// A counted loop takes one step per round: the one its header names is not
/// left in the body too.
#[test]
fn a_counted_loop_steps_once_per_round() {
    let code = [
        0x48, 0x31, 0xc9, // ASM: xor rcx,rcx
        0x48, 0x39, 0xd1, // ASM: cmp rcx,rdx
        0x73, 0x0a, // ASM: jae 0x140001012
        0x41, 0xc6, 0x04, 0x08, 0x00, // ASM: mov byte [r8+rcx],0
        0x48, 0xff, 0xc1, // ASM: inc rcx
        0xeb, 0xf1, // ASM: jmp 0x140001003
        0xc3, // ASM: ret
    ];
    let out = decompiled(&program64(&code), 0x1_4000_1000);
    assert!(out.contains("for (i = 0; i < a2; i += 1) {"), "{out}");
    assert_eq!(out.matches("i += 1").count(), 1, "{out}");
}

/// A round that goes back to the test before the step does not step, so the
/// loop is no `for`, whose `continue` runs the header's step.
#[test]
fn a_round_that_skips_the_step_keeps_the_loop_a_while() {
    let code = [
        0x48, 0x31, 0xc9, // ASM: xor rcx,rcx
        0x48, 0x39, 0xd1, // ASM: cmp rcx,rdx
        0x73, 0x11, // ASM: jae 0x140001019
        0x41, 0x80, 0x3c, 0x08, 0x00, // ASM: cmp byte [r8+rcx],0
        0x74, 0xf4, // ASM: je 0x140001003
        0x41, 0xc6, 0x04, 0x08, 0x00, // ASM: mov byte [r8+rcx],0
        0x48, 0xff, 0xc1, // ASM: inc rcx
        0xeb, 0xea, // ASM: jmp 0x140001003
        0xc3, // ASM: ret
    ];
    let out = decompiled(&program64(&code), 0x1_4000_1000);
    assert!(!out.contains("for ("), "{out}");
    assert_eq!(out.matches(" += 1;").count(), 1, "{out}");
    assert!(out.contains("while ("), "{out}");
}

/// A counter loaded before a store that may overwrite what it was loaded
/// from is still loaded before it: the load is not moved into a `for`.
#[test]
fn a_counter_loaded_before_a_store_is_not_moved_below_it() {
    let code = [
        0x48, 0x8b, 0x0a, // ASM: mov rcx,[rdx]
        0x49, 0x89, 0x09, // ASM: mov [r9],rcx
        0x4c, 0x39, 0xc1, // ASM: cmp rcx,r8
        0x73, 0x05, // ASM: jae 0x140001010
        0x48, 0xff, 0xc1, // ASM: inc rcx
        0xeb, 0xf6, // ASM: jmp 0x140001006
        0xc3, // ASM: ret
    ];
    let out = decompiled(&program64(&code), 0x1_4000_1000);
    let load = out.find("var1 = *(uint64_t*)a2;");
    let store = out.find("*(uint64_t*)a4 = ");
    assert!(load.is_some() && load < store, "{out}");
    assert!(!out.contains("for ("), "{out}");
}
