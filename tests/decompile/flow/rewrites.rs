//! Structured control flow after moving or rewriting statements.

use crate::*;
use borer_engine::program::Program;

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

/// `counter = f(); return counter;` keeps its store: the global's name is
/// no local's, whoever gives it.
#[test]
fn a_named_global_returned_keeps_its_store() {
    const GLOBAL: u64 = 0x1_4000_3000;
    let mut code = vec![
        0x48, 0x83, 0xec, 0x08, // ASM: sub rsp,8
        0xe8, 0x17, 0x00, 0x00, 0x00, // ASM: call f
        0x89, 0x05, 0xf1, 0x1f, 0x00, 0x00, // ASM: mov [rip+0x1ff1],eax
        0x8b, 0x05, 0xeb, 0x1f, 0x00, 0x00, // ASM: mov eax,[rip+0x1feb]
        0x48, 0x83, 0xc4, 0x08, // ASM: add rsp,8
        0xc3, // ASM: ret
    ];
    code.resize(0x20, 0xcc);
    code.extend_from_slice(&[0x8d, 0x47, 0x01, 0xc3]); // ASM: f: lea eax,[rdi+1]; ret
    let kept = |p: &Program, o: &Overlay, name: &str| {
        let text = decompile(p, &Analysis::compute(p), o, 0x1_4000_1000).unwrap_or_default();
        assert!(text.contains(&format!("{name} = ")), "{text}");
    };
    let mut o = Overlay::default();
    let p = program64_with_globals(&code, false, &[]);
    kept(&p, &o, "g32_140003000");
    o.names.insert(GLOBAL, "counter".to_owned());
    kept(&p, &o, "counter");
    let p = program64_with_globals(&code, false, &[("counter", GLOBAL)]);
    kept(&p, &Overlay::default(), "counter");
}
