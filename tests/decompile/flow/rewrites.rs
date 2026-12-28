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

/// A global named like a parameter or a register's variable is not taken
/// for one: a call that may set it stands between two tests of it.
///
/// `first` clears the global, so the machine skips `run` where the first
/// test held and `bl` is odd. The text once asked `a1 != 1` again after the
/// call and ran it.
#[test]
fn a_global_named_like_a_variable_is_not_tested_again_after_a_call() {
    const GLOBAL: u64 = 0x1_4000_3000;
    let mut code = vec![
        0x53, // ASM: push rbx
        0x89, 0xf3, // ASM: mov ebx,esi
        0x83, 0x3d, 0xf6, 0x1f, 0x00, 0x00, 0x01, // ASM: cmp dword [rip+0x1ff6],1
        0x75, 0x0a, // ASM: jne B
        0xe8, 0x2f, 0x00, 0x00, 0x00, // ASM: call first
        0xf6, 0xc3, 0x01, // ASM: test bl,1
        0x75, 0x05, // ASM: jne L
        0xe8, 0x35, 0x00, 0x00, 0x00, // ASM: B: call run
        0x5b, // ASM: L: pop rbx
        0xc3, // ASM: ret
    ];
    code.resize(0x40, 0xcc);
    code.extend_from_slice(&[
        0xc7, 0x05, 0xb6, 0x1f, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, // ASM: first: mov dword [rip+0x1fb6],0
        0xc3, // ASM: ret
    ]);
    code.resize(0x50, 0xcc);
    code.extend_from_slice(&[
        0xc7, 0x05, 0xae, 0x1f, 0x00, 0x00, 0x07, 0x00, 0x00,
        0x00, // ASM: run: mov dword [rip+0x1fae],7
        0xc3, // ASM: ret
    ]);
    let told_apart = |p: &Program, o: &Overlay, spelled: &str| {
        let text = decompile(p, &Analysis::compute(p), o, 0x1_4000_1000).unwrap_or_default();
        let declared = format!("uint32_t {spelled}; // @ 0x140003000");
        assert!(text.contains(&declared), "{text}");
        let tests = text
            .lines()
            .filter(|l| !l.contains("//") && l.contains(spelled));
        assert_eq!(tests.count(), 1, "{text}");
    };
    for (name, spelled) in [("a1", "a1_"), ("var1", "var1_"), ("a1_", "a1__")] {
        let p = program64_with_globals(&code, false, &[(name, GLOBAL)]);
        told_apart(&p, &Overlay::default(), spelled);
        let p = program64_with_globals(&code, false, &[]);
        let mut o = Overlay::default();
        o.names.insert(GLOBAL, name.to_owned());
        told_apart(&p, &o, spelled);
    }
}

/// A parameter the debug information or the user names like a global's
/// printed form is told apart from it, and so is one nothing names from a
/// global called `a1`.
///
/// `int x1; void set(int x1_) { x1 = x1_; }` once read `x1_ = x1_;`.
#[test]
fn a_parameter_named_like_a_printed_global_is_told_apart() {
    use borer_engine::analysis::protos::{Var, VarKey};
    use borer_engine::dwarf::{Extent, Parameter, Subprogram};
    const TEXT: u64 = 0x1_4000_1000;
    let code = [
        0x89, 0x3d, 0xfa, 0x1f, 0x00, 0x00, // ASM: mov [rip+0x1ffa],edi
        0xc3, // ASM: ret
    ];
    let mut o = Overlay::default();
    let global = |name: &str| program64_with_globals(&code, false, &[(name, 0x1_4000_3000)]);
    let told_apart = |p: &Program, o: &Overlay, store: &str| {
        let text = decompile(p, &Analysis::compute(p), o, TEXT).unwrap_or_default();
        assert!(text.contains(store), "{text}");
    };
    told_apart(&global("a1"), &o, "\na1_ = a1;\n");
    let mut p = global("x1");
    p.debug_functions.push(Subprogram {
        low_pc: TEXT,
        name: "set".to_owned(),
        extent: Extent::Whole,
        parameters: vec![Parameter {
            name: "x1_".to_owned(),
            type_name: Some("int".to_owned()),
        }],
        return_type: None,
        locals: std::collections::BTreeMap::new(),
    });
    told_apart(&p, &o, "\nx1_ = x1__;\n");
    let named = Var {
        name: "x1_".to_owned(),
        ty: None,
    };
    o.vars.insert(TEXT, [(VarKey::Param(0), named)].into());
    told_apart(&global("x1"), &o, "\nx1_ = x1__;\n");
}

/// A parameter named like a global its function refers to makes way for it,
/// and so does the next one, whose name it takes. A global the function does
/// not refer to is in no one's way.
///
/// `int count; void set(int count, int count_)` once read `count = count;`.
#[test]
fn a_parameter_named_like_a_global_is_told_apart() {
    use borer_engine::analysis::protos::{Var, VarKey};
    use borer_engine::dwarf::{Extent, Parameter, Subprogram};
    const TEXT: u64 = 0x1_4000_1000;
    const STORED: u64 = 0x1_4000_3000;
    let code = [
        0x89, 0x3d, 0xfa, 0x1f, 0x00, 0x00, // ASM: mov [rip+0x1ffa],edi
        0xc3, // ASM: ret
    ];
    let holds = |p: &Program, o: &Overlay, wanted: &[&str]| {
        let text = decompile(p, &Analysis::compute(p), o, TEXT).unwrap_or_default();
        assert!(wanted.iter().all(|w| text.contains(w)), "{text}");
    };
    let recorded = |at: u64| {
        let mut p = program64_with_globals(&code, false, &[("count", at)]);
        p.debug_functions.push(Subprogram {
            low_pc: TEXT,
            name: "set".to_owned(),
            extent: Extent::Whole,
            parameters: ["count", "count_"]
                .map(|name| Parameter {
                    name: name.to_owned(),
                    type_name: Some("int".to_owned()),
                })
                .to_vec(),
            return_type: None,
            locals: std::collections::BTreeMap::new(),
        });
        p
    };
    let mut o = Overlay::default();
    let told = [" count_, ", " count__)", "\ncount = count_;\n"];
    holds(&recorded(STORED), &o, &told);
    let kept = [" count, ", " count_)", "\ng32_140003000 = count;\n"];
    holds(&recorded(STORED + 8), &o, &kept);
    let named = Var {
        name: "count".to_owned(),
        ty: None,
    };
    o.vars.insert(TEXT, [(VarKey::Param(0), named)].into());
    let stated = program64_with_globals(&code, false, &[("count", STORED)]);
    holds(&stated, &o, &["\ncount = count_;\n"]);
    o.names.insert(STORED, "total".to_owned());
    let renamed = program64_with_globals(&code, false, &[]);
    holds(&renamed, &o, &["\ntotal = count;\n"]);
}

/// A name answers to the form the text prints it in, and is ambiguous where
/// another symbol is stored so.
#[test]
fn a_printed_name_finds_its_symbol() {
    use borer_engine::analysis::{ResolveError, resolve_name};
    const FIRST: u64 = 0x1_4000_3000;
    const SECOND: u64 = 0x1_4000_3008;
    let found = |symbols: &[(&str, u64)], o: &Overlay, name: &str| {
        let p = program64_with_globals(&READ_GLOBAL, false, symbols);
        resolve_name(&p, &Analysis::compute(&p), o, name)
    };
    let o = Overlay::default();
    let both = [("a1", FIRST), ("a1_", SECOND)];
    for (symbols, name, at) in [
        (&both[..1], "a1_", Some(FIRST)),
        (&both[..], "a1", Some(FIRST)),
        (&both[..], "a1__", Some(SECOND)),
        (&both[..], "a1___", None),
        (&[("counter.0", FIRST)][..], "counter_0", Some(FIRST)),
    ] {
        let got = found(symbols, &o, name).unwrap_or_else(|e| panic!("{name}: {e}"));
        assert_eq!(got, at, "{name}");
    }
    let mut user = Overlay::default();
    user.names.insert(FIRST, "rax".to_owned());
    assert_eq!(found(&[], &user, "rax_").ok().flatten(), Some(FIRST));
    for (symbols, o) in [(&both[..], &o), (&[("rax_", SECOND)][..], &user)] {
        let name = symbols.last().map_or("", |(name, _)| name);
        let twice = found(symbols, o, name);
        assert!(
            matches!(&twice, Err(ResolveError::Ambiguous(why))
                if why.contains("0x140003000") && why.contains("0x140003008")),
            "{name}: {twice:?}"
        );
    }
}

/// An Objective-C class named like a register's variable is told apart from
/// it.
#[test]
fn a_class_named_like_a_variable_is_told_apart() {
    let p = program64_with_globals(&READ_GLOBAL, false, &[]);
    let mut a = Analysis::compute(&p);
    a.objc.classrefs.insert(0x1_4000_3000, "v1".to_owned());
    let text = decompile(&p, &a, &Overlay::default(), 0x1_4000_1000).unwrap_or_default();
    assert!(text.contains("return v1_;"), "{text}");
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
