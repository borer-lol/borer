/// Checks line normalization for a function with no field or assertion names.
#[test]
fn idle_naming_keeps_the_same_line_terminators() {
    let p = crate::program::Program::raw_x64(&[0x31, 0xc0, 0xc3]);
    let a = crate::analysis::Analysis::compute(&p);
    let o = crate::analysis::Overlay::default();
    for (input, expected) in [
        ("", "\n"),
        ("return 0;", "return 0;\n"),
        ("return 0;\n\n", "return 0;\n\n"),
        ("{\r\n  return 0;\r\n}\r\n", "{\n  return 0;\n}\n"),
        ("return \"abc\";\n", "return \"abc\";\n"),
    ] {
        let named = super::name_fields(&p, &a, &o, 0x1000, input);
        assert_eq!(named.as_deref(), Some(expected));
    }
}

/// The lifter agrees with the emulator on integer and stack arithmetic.
///
/// Every register it writes, the ones it leaves alone and the stack
/// pointer match. Each 32-bit write clears the upper half (`shr r9d`
/// shifts only the low half in, a byte merged into `r12d` keeps it
/// clear, `mov edx, edx` and a `cmov` not taken clear it) and `movsxd`
/// sign-extends.
#[test]
fn the_lifter_agrees_with_the_emulator() {
    let p = crate::program::Program::raw_x64(&[
        0x48, 0x89, 0xc8, // ASM: mov rax, rcx
        0x48, 0x01, 0xd0, // ASM: add rax, rdx
        0x48, 0xc1, 0xe0, 0x03, // ASM: shl rax, 3
        0x8d, 0x0c, 0x12, // ASM: lea ecx, [rdx+rdx]
        0x0f, 0xaf, 0xc1, // ASM: imul eax, ecx
        0x48, 0x83, 0xec, 0x10, // ASM: sub rsp, 0x10
        0x48, 0x89, 0x04, 0x24, // ASM: mov [rsp], rax
        0x48, 0x8b, 0x5c, 0x24, 0x08, // ASM: mov rbx, [rsp+8]
        0x48, 0x0f, 0xb6, 0xf3, // ASM: movzx rsi, bl
        0x49, 0x89, 0xc9, // ASM: mov r9, rcx
        0x41, 0xc1, 0xe9, 0x04, // ASM: shr r9d, 4
        0x41, 0x89, 0xc4, // ASM: mov r12d, eax
        0x41, 0x80, 0xf4, 0x01, // ASM: xor r12b, 1
        0x89, 0xd2, // ASM: mov edx, edx
        0x48, 0x63, 0x7c, 0x24, 0x08, // ASM: movsxd rdi, [rsp+8]
        0x31, 0xc0, // ASM: xor eax, eax
        0x85, 0xc0, // ASM: test eax, eax
        0x44, 0x0f, 0x45, 0xc1, // ASM: cmovne r8d, ecx (not taken)
        0x48, 0x83, 0xc4, 0x10, // ASM: add rsp, 0x10
        0xc3, // ASM: ret
    ]);
    let a = crate::analysis::Analysis::compute(&p);
    for seed in 1..=4 {
        let v = super::verify::verify(&p, &a, &[0x1000], seed);
        assert_eq!(v.checked, 1, "{v:?}");
        assert!(v.compared >= 16, "{v:?}");
        assert!(v.mismatches.is_empty(), "{}", super::verify::verify_tsv(&v));
    }
}

/// Folding one arm before emission leaves the same graph, effects and
/// text whether or not a caller keeps the lift for replay.
#[test]
fn a_folded_branch_keeps_its_live_path_with_or_without_a_witness() {
    use super::{Kept, decompile_with};
    let p = crate::program::Program::raw_x64(&[
        0x85, 0xd2, // ASM: test edx, edx
        0x74, 0x02, // ASM: je 0x1006
        0xff, 0xc2, // ASM: inc edx
        0x89, 0xd0, // ASM: mov eax, edx
        0xc3, // ASM: ret
    ]);
    let a = crate::analysis::Analysis::compute(&p);
    let o = crate::analysis::Overlay::default();
    let run = |kept| decompile_with(&p, &a, &o, 0x1000, true, &[(1, 0)], kept).unwrap();
    let plain = run(Kept::NOTHING);
    let checked = run(Kept::WITNESS);
    assert_eq!(plain.cut, 1);
    assert_eq!(plain.live.succs, [vec![2], vec![], vec![]]);
    assert_eq!(plain.live, checked.live);
    assert_eq!(plain.text, checked.text);
    assert!(plain.take_witness().is_none());
    assert_eq!(checked.take_witness().unwrap().emitted, [true, false, true]);
    for (b, block) in a.function(0x1000).unwrap().blocks.iter().enumerate() {
        assert_eq!(
            plain.effects.block(b, block.start).unwrap(),
            checked.effects.block(b, block.start).unwrap()
        );
    }
}

/// A scenario folds the branches on its parameter: under `a2 = 2` only
/// the arm for 2 is written, and the header counts the cut blocks.
#[test]
fn a_scenario_keeps_the_code_that_can_run() {
    let p = crate::program::Program::raw_x64(&[
        0x83, 0xfa, 0x02, // ASM: cmp edx, 2
        0x74, 0x0b, // ASM: je 0x1010
        0x83, 0xfa, 0x03, // ASM: cmp edx, 3
        0x74, 0x0c, // ASM: je 0x1016
        0xb8, 0x01, 0x00, 0x00, 0x00, // ASM: mov eax, 1
        0xc3, // ASM: ret
        0xb8, 0x14, 0x00, 0x00, 0x00, // ASM: mov eax, 20 (0x1010)
        0xc3, // ASM: ret
        0xb8, 0x1e, 0x00, 0x00, 0x00, // ASM: mov eax, 30 (0x1016)
        0xc3, // ASM: ret
    ]);
    let a = crate::analysis::Analysis::compute(&p);
    let o = crate::analysis::Overlay::default();
    let all = super::decompile(&p, &a, &o, 0x1000).expect("decompiles");
    assert!(
        all.contains("return 20;") && all.contains("return 30;"),
        "{all}"
    );
    let two = super::decompile_scenario(&p, &a, &o, 0x1000, &[(1, 2)]).expect("decompiles");
    assert!(
        two.starts_with("// scenario: a2 = 2; 3 of 5 blocks cannot run\n"),
        "{two}"
    );
    assert!(
        two.contains("return 20;") && !two.contains("return 30;"),
        "{two}"
    );
    assert!(!two.contains("return 1;"), "{two}");
    assert_eq!(
        super::parse_scenario("a2=5, a1=0x10"),
        Ok(vec![(1, 5), (0, 0x10)])
    );
    assert_eq!(super::parse_scenario("a3=-1"), Ok(vec![(2, u64::MAX)]));
    assert!(super::parse_scenario("b2=5").is_err());
    assert!(super::parse_scenario("").is_err());
    let cases = super::explode(&p, &a, &o, 0x1000, 1, &[0, 2, 3, 4, 5]);
    let text = super::explode_tsv(&cases, 1, 5);
    assert!(
        text.starts_with("# a2 over 5 values: 3 behaviours in a function of 5 blocks\n"),
        "{text}"
    );
    assert!(text.contains("\n0,4-5\t"), "{text}");
    assert!(text.contains("\t20\n"), "{text}");
    assert_eq!(super::parse_explosion("a2=0..4"), Ok((1, vec![0, 1, 2, 3])));
    assert_eq!(super::parse_explosion("a1=1|0x20"), Ok((0, vec![1, 0x20])));
    assert!(super::parse_explosion("a1=0..100000").is_err());
}

/// A sign test after a compare that overflows its width folds by the
/// width's top bit: `0x7fffffff - -1` is negative at 32 bits, so the
/// `js` is taken.
#[test]
fn a_sign_test_folds_at_the_compare_width() {
    let p = crate::program::Program::raw_x64(&[
        0xb9, 0xff, 0xff, 0xff, 0x7f, // ASM: mov ecx, 0x7fffffff
        0x83, 0xf9, 0xff, // ASM: cmp ecx, -1
        0x78, 0x06, // ASM: js 0x1010
        0xb8, 0x01, 0x00, 0x00, 0x00, // ASM: mov eax, 1
        0xc3, // ASM: ret
        0xb8, 0x02, 0x00, 0x00, 0x00, // ASM: mov eax, 2 (0x1010)
        0xc3, // ASM: ret
    ]);
    let a = crate::analysis::Analysis::compute(&p);
    let text =
        super::decompile(&p, &a, &crate::analysis::Overlay::default(), 0x1000).expect("decompiles");
    assert!(
        text.contains("return 2;") && !text.contains("return 1;"),
        "{text}"
    );
}

/// A value used when set and a fallback otherwise is written once; a
/// value that calls something, or a test of one value that uses
/// another, stays as it is.
#[test]
fn a_value_or_its_fallback_is_written_once() {
    assert_eq!(
        super::elvis("rbx = (rax->heapBuffer != 0 ? rax->heapBuffer : rax);"),
        "rbx = (rax->heapBuffer ?: rax);"
    );
    assert_eq!(
        super::elvis("g(\"s\", (*(uint64_t*)(rax + 0x30) != 0 ? *(uint64_t*)(rax + 0x30) : rax));"),
        "g(\"s\", (*(uint64_t*)(rax + 0x30) ?: rax));"
    );
    let call = "x = (f(a) != 0 ? f(a) : b);";
    assert_eq!(super::elvis(call), call);
    let other = "x = (a != 0 ? b : c);";
    assert_eq!(super::elvis(other), other);
}

/// A plain name combined with one value is a compound assignment.
/// A sum of two values, a call, and a store through a pointer stay
/// assignments, and an add is not `++`.
#[test]
fn a_name_added_to_itself_is_a_compound_assignment() {
    assert_eq!(
        super::finish::compound_assign("  var1 = var1 + var2;"),
        "  var1 += var2;"
    );
    assert_eq!(
        super::finish::compound_assign("var1 = var1 - 1;"),
        "var1 -= 1;"
    );
    assert_eq!(
        super::finish::compound_assign("var1 = var1 << 2;"),
        "var1 <<= 2;"
    );
    assert_eq!(
        super::finish::compound_assign("var1 = var1 & 0xff;"),
        "var1 &= 0xff;"
    );
    let sum = "var1 = var1 + var2 + var3;";
    assert_eq!(super::finish::compound_assign(sum), sum);
    let call = "var1 = var1 + f();";
    assert_eq!(super::finish::compound_assign(call), call);
    let star = "*p = *p + 1;";
    assert_eq!(super::finish::compound_assign(star), star);
    let other = "var1 = var2 + var1;";
    assert_eq!(super::finish::compound_assign(other), other);
    assert!(!super::finish::compound_assign("var1 = var1 + 1;").contains("++"));
}

/// An `if` block that opens with the assignment the line before its
/// `if` made drops the repeat; a loop, a condition that names the
/// variable, and a value that is no constant or name keep theirs.
#[test]
fn a_repeated_assignment_into_an_if_goes() {
    let text = concat!(
        "var1 = 0;\n",
        "if ((uint32_t)a1 != 0) {\n",
        "  var1 = 0;\n",
        "  var2 = a1;\n",
        "}\n",
        "var3 = 0;\n",
        "while (a2 != 0) {\n",
        "  var3 = 0;\n",
        "}\n",
        "var4 = 1;\n",
        "if (var4 != a2) {\n",
        "  var4 = 1;\n",
        "}\n",
        "var5 = f();\n",
        "if (a2 != 0) {\n",
        "  var5 = f();\n",
        "}\n",
    );
    let out = super::finish::polish(text, 64, &crate::pack::Packs::default());
    assert_eq!(out.matches("var1 = 0;").count(), 1, "{out}");
    assert_eq!(out.matches("var3 = 0;").count(), 2, "{out}");
    assert_eq!(out.matches("var4 = 1;").count(), 2, "{out}");
    assert_eq!(out.matches("var5 = f();").count(), 2, "{out}");
}

/// A panic's location names the source file of a text that quotes nothing.
#[test]
fn a_location_alone_names_the_source_file() {
    let text = concat!(
        "// f @ 0x1000\n",
        "// signature: void f(uint64_t a1)\n",
        "\n",
        "sub_2000(a1, 0x2100);  // at rhai-1.26.1/src/parser.rs:1015:32\n",
        "return;\n",
    );
    let out = super::finish::polish(text, 64, &crate::pack::Packs::default());
    assert!(
        out.contains("// source: rhai-1.26.1/src/parser.rs\n"),
        "{out}"
    );
}

/// A pointer compared with zero is `nullptr`. An integer, a field, a
/// cast to an integer and a string stay on `0`.
#[test]
fn a_pointer_compared_with_zero_is_nullptr() {
    let text = concat!(
        "// signature: int32_t f(uint32_t*a1, int32_t a2, void *this)\n",
        "uint64_t *var1;\n",
        "if (a1 == 0 || *(uint8_t**)a1 != 0) {\n",
        "  return 0;\n",
        "}\n",
        "if (a2 == 0 || *(uint32_t*)a1 == 0) {\n",
        "  return 1;\n",
        "}\n",
        "if (this == 0 && var1 != 0 && 0 == a1) {\n",
        "  return 2;\n",
        "}\n",
        "if (this->head == 0 || (uint32_t)a1 == 0 || a1 + a2 == 0) {\n",
        "  return 3;\n",
        "}\n",
        "f(\"a1 == 0\");\n",
        "return *(uint32_t*)a1;\n",
    );
    let out = super::finish::spell_nullptr(text);
    assert!(
        out.contains("if (a1 == nullptr || *(uint8_t**)a1 != nullptr)"),
        "{out}"
    );
    assert!(out.contains("return 0;"), "{out}");
    assert!(out.contains("if (a2 == 0 || *(uint32_t*)a1 == 0)"), "{out}");
    assert!(
        out.contains("if (this == nullptr && var1 != nullptr && nullptr == a1)"),
        "{out}"
    );
    assert!(
        out.contains("if (this->head == 0 || (uint32_t)a1 == 0 || a1 + a2 == 0)"),
        "{out}"
    );
    assert!(out.contains("f(\"a1 == 0\");"), "{out}");
    assert!(!out.contains("NULL"), "{out}");
}

/// A byte a call returned, moved into another byte register whose upper
/// bits nothing reads, needs no mask: it fills the lane already.
#[test]
fn a_returned_byte_moved_to_a_byte_register_is_not_masked() {
    let p = crate::program::Program::raw_x64(&[
        0x53, // ASM: push rbx
        0x48, 0x83, 0xec, 0x20, // ASM: sub rsp, 0x20
        0xe8, 0x16, 0x00, 0x00, 0x00, // ASM: call 0x1020
        0x88, 0xc3, // ASM: mov bl, al
        0x0f, 0xb6, 0xcb, // ASM: movzx ecx, bl
        0xe8, 0x0c, 0x00, 0x00, 0x00, // ASM: call 0x1020
        0x48, 0x83, 0xc4, 0x20, // ASM: add rsp, 0x20
        0x5b, // ASM: pop rbx
        0xc3, // ASM: ret
        0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, // ASM: int3 padding
        0x33, 0xc0, // ASM: xor eax, eax (0x1020)
        0x85, 0xc9, // ASM: test ecx, ecx
        0x0f, 0x94, 0xc0, // ASM: sete al
        0xc3, // ASM: ret
    ]);
    let a = crate::analysis::Analysis::compute(&p);
    let o = crate::analysis::Overlay::default();
    let text = super::decompile(&p, &a, &o, 0x1000).expect("decompiles");
    assert!(text.contains("return sub_1020("), "{text}");
    assert!(!text.contains("& 0xff"), "{text}");
}

/// Parentheses left around a bare variable go, unless they are a
/// call's: a mask stripped from `sub_1020(rax & 0xff)` leaves the call.
#[test]
fn unwrapping_a_variable_keeps_call_parentheses() {
    assert_eq!(
        super::unwrap_parens("x = sub_1020(rax) + (rax);", "rax"),
        "x = sub_1020(rax) + rax;"
    );
    assert_eq!(
        super::strip_width(
            "return sub_1020(rax & 0xff);",
            &[super::Narrow {
                name: "rax",
                ty: "uint8_t",
                was: None,
            }],
            &super::Declared::read(&[], 64)
        ),
        "return sub_1020(rax);"
    );
}

/// A callee that only loads registers and jumps on to a named function
/// reads as that call, and one that loads a global and returns reads as
/// the global; a field getter stays a call.
#[test]
fn a_callee_that_only_loads_is_read_in_place() {
    let p = crate::program::Program::raw_x64(&[
        0x48, 0x83, 0xec, 0x28, // ASM: sub rsp, 0x28
        0xe8, 0x2f, 0x00, 0x00, 0x00, // ASM: call 0x1038 (the target, so it is a function)
        0xe8, 0x12, 0x00, 0x00, 0x00, // ASM: call 0x1020 (a field getter)
        0x48, 0x8b, 0xc8, // ASM: mov rcx, rax
        0xe8, 0x12, 0x00, 0x00, 0x00, // ASM: call 0x1028 (the forwarder)
        0x48, 0x83, 0xc4, 0x28, // ASM: add rsp, 0x28
        0xc3, // ASM: ret
        0xcc, 0xcc, 0xcc, 0xcc, 0xcc, // ASM: int3 padding
        0x8b, 0x41, 0x08, // ASM: mov eax, [rcx+8] (0x1020)
        0xc3, // ASM: ret
        0xcc, 0xcc, 0xcc, 0xcc, // ASM: int3 padding
        0xba, 0x07, 0x00, 0x00, 0x00, // ASM: mov edx, 7 (0x1028)
        0xe9, 0x06, 0x00, 0x00, 0x00, // ASM: jmp 0x1038
        0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, // ASM: int3 padding
        0x48, 0x8d, 0x04, 0x11, // ASM: lea rax, [rcx+rdx] (0x1038)
        0xc3, // ASM: ret
    ]);
    let a = crate::analysis::Analysis::compute(&p);
    let mut o = crate::analysis::Overlay::default();
    o.names.insert(0x1038, "Sum::Add".to_owned());
    let text = super::decompile(&p, &a, &o, 0x1000).expect("decompiles");
    assert!(text.contains("Sum::Add(sub_1020(a1), 7);"), "{text}");
    assert!(!text.contains("sub_1028("), "{text}");
    assert!(text.contains("sub_1028 is read in place"), "{text}");
}

/// A call to a function whose body is `ret` is no statement, and the
/// header says which callee was left out.
#[test]
fn a_call_to_a_function_that_only_returns_is_left_out() {
    let p = crate::program::Program::raw_x64(&[
        0x48, 0x83, 0xec, 0x28, // ASM: sub rsp, 0x28
        0xba, 0x10, 0x00, 0x00, 0x00, // ASM: mov edx, 16
        0xe8, 0x0a, 0x00, 0x00, 0x00, // ASM: call 0x1018
        0xb8, 0x07, 0x00, 0x00, 0x00, // ASM: mov eax, 7
        0x48, 0x83, 0xc4, 0x28, // ASM: add rsp, 0x28
        0xc3, // ASM: ret
        0xc3, // ASM: ret (0x1018, the empty callee)
    ]);
    let a = crate::analysis::Analysis::compute(&p);
    let o = crate::analysis::Overlay::default();
    let text = super::decompile(&p, &a, &o, 0x1000).expect("decompiles");
    assert!(!text.contains("sub_1018("), "{text}");
    assert!(text.contains("calls to sub_1018 are left out"), "{text}");
    assert!(text.contains("return 7;"), "{text}");
}

/// A byte count the structurer closed as `while (1)` with its exit
/// folded in reads as the `strlen` it is.
#[test]
fn a_strlen_loop_closed_as_while_reads_as_strlen() {
    let text = [
        "rax = 0;",
        "if (a2 != 0) {",
        "  r8 = -1;",
        "  while (1) {",
        "    r8 += 1;",
        "    if (*(uint8_t*)(a2 + r8) != 0) continue;",
        "    rax = r8;",
        "    break;",
        "  }",
        "}",
        "return f(a1, a2, rax);",
    ];
    let mut lines: Vec<String> = text.iter().map(|l| (*l).to_owned()).collect();
    assert!(super::strlen_loops(&mut lines));
    assert_eq!(
        lines.join(
            "
"
        ),
        "rax = 0;
if (a2 != 0) {
  r8 = strlen(a2);
  rax = r8;
}
return f(a1, a2, rax);"
    );
}

/// A signed division by a power of two reads as one, however the
/// compiler rounded it toward zero.
#[test]
fn signed_power_of_two_divisions_read_as_divisions() {
    let dc = |code: &[u8]| {
        let p = crate::program::Program::raw_x64(code);
        let a = crate::analysis::Analysis::compute(&p);
        let o = crate::analysis::Overlay::default();
        super::decompile(&p, &a, &o, 0x1000).expect("decompiles")
    };
    let half = dc(&[
        0x8b, 0xc1, // ASM: mov eax, ecx
        0x99, // ASM: cdq
        0x2b, 0xc2, // ASM: sub eax, edx
        0xd1, 0xf8, // ASM: sar eax, 1
        0xc3, // ASM: ret
    ]);
    assert!(half.contains("a1 / 2;"), "{half}");
    assert!(!half.contains(">> 31"), "{half}");
    let quarter = dc(&[
        0x8b, 0xc1, // ASM: mov eax, ecx
        0x99, // ASM: cdq
        0x83, 0xe2, 0x03, // ASM: and edx, 3
        0x03, 0xc2, // ASM: add eax, edx
        0xc1, 0xf8, 0x02, // ASM: sar eax, 2
        0xc3, // ASM: ret
    ]);
    assert!(quarter.contains("/ 4"), "{quarter}");
    let wide = dc(&[
        0x48, 0x8b, 0xc1, // ASM: mov rax, rcx
        0x48, 0x99, // ASM: cqo
        0x48, 0x2b, 0xc2, // ASM: sub rax, rdx
        0x48, 0xd1, 0xf8, // ASM: sar rax, 1
        0xc3, // ASM: ret
    ]);
    assert!(wide.contains("/ 2"), "{wide}");
    assert!(!wide.contains(">> 63"), "{wide}");
}

/// An integer store of a float's bits reads as the float; a flag word
/// that happens to spell a float stays an integer.
#[test]
fn a_float_stored_as_bits_reads_as_a_float() {
    let p = crate::program::Program::raw_x64(&[
        0xc7, 0x41, 0x10, 0x00, 0x00, 0x80, 0x3f, // ASM: mov dword [rcx+0x10], 0x3f800000
        0xc7, 0x01, 0x00, 0x00, 0x00, 0x40, // ASM: mov dword [rcx], 0x40000000
        0xc7, 0x41, 0x08, 0x43, 0x46, 0x45, 0x52, // ASM: mov dword [rcx+8], 'REFC'
        0xc3, // ASM: ret
    ]);
    let a = crate::analysis::Analysis::compute(&p);
    let o = crate::analysis::Overlay::default();
    let text = super::decompile(&p, &a, &o, 0x1000).expect("decompiles");
    assert!(text.contains("= 1.0f;"), "{text}");
    assert!(!text.contains("0x3f800000"), "{text}");
    assert!(text.contains("0x40000000"), "{text}");
    assert!(!text.contains("= 212"), "{text}");
    let p = crate::program::Program::raw_x64(&[
        0xc7, 0x44, 0x24, 0x08, 0x00, 0x00, 0x00, 0x3f, // ASM: mov dword [rsp+8], 0x3f000000
        0xf3, 0x0f, 0x10, 0x44, 0x24, 0x08, // ASM: movss xmm0, [rsp+8]
        0xf3, 0x0f, 0x59, 0xc1, // ASM: mulss xmm0, xmm1
        0xf3, 0x0f, 0x11, 0x01, // ASM: movss [rcx], xmm0
        0xc3, // ASM: ret
    ]);
    let a = crate::analysis::Analysis::compute(&p);
    let text = super::decompile(&p, &a, &o, 0x1000).expect("decompiles");
    assert!(text.contains("0.5f"), "{text}");
    assert!(!text.contains("0x3f000000"), "{text}");
}

/// A temporary that only copies a register gives way to the register,
/// unless a loop, a write of the register or a label comes between.
#[test]
fn temporaries_that_copy_a_register_fold() {
    let run = |text: &str| {
        let mut lines: Vec<String> = text.lines().map(str::to_owned).collect();
        super::fold_temp_copies(&mut lines);
        lines.join("\n")
    };
    assert_eq!(
        run("rax = f();
tmp_1 = rcx = rax;
rax = 0;
if (tmp_1 != 0) {
  rax = g(rcx);
}
return rax;"),
        "rax = f();
rcx = rax;
rax = 0;
if (rcx != 0) {
  rax = g(rcx);
}
return rax;"
    );
    assert_eq!(
        run("tmp_4 = rbx;
h(tmp_4);"),
        "h(rbx);"
    );
    let looped = "tmp_2 = rbx = rdi;
while (1) {
  f(tmp_2);
  rbx = 5;
}";
    assert_eq!(run(looped), looped);
    let rewritten = "tmp_3 = rsi = rax;
rsi = 0;
g(tmp_3);";
    assert_eq!(run(rewritten), rewritten);
    let labeled = "tmp_5 = rsi = rax;
L_1:
g(tmp_5);";
    assert_eq!(run(labeled), labeled);
}

/// An atomic whose flags nothing reads is a statement: a reference
/// count taken leaves no temporary behind.
///
/// # Panics
///
/// When the atomic is missing or assigned to a temporary.
#[test]
fn an_atomic_nothing_tests_is_a_statement() {
    let p = crate::program::Program::raw_x64(&[
        0xf0, 0xff, 0x41, 0x08, // ASM: lock inc dword [rcx+8]
        0xc3, // ASM: ret
    ]);
    let a = crate::analysis::Analysis::compute(&p);
    let o = crate::analysis::Overlay::default();
    let text = super::decompile(&p, &a, &o, 0x1000).expect("decompiles");
    assert!(text.contains("atomic_add32("), "{text}");
    assert!(!text.contains("tmp_"), "{text}");
}

/// Junk that computes nothing produces no statements.
///
/// An obfuscator pads code with instructions whose effect cancels: a
/// register moved to itself, a zero added, a push and its pop, a `not`
/// twice. A lifter that tracks values rather than instructions drops all
/// of it without a rule per pattern, and this is the test that says so,
/// because the property is easy to lose and invisible when lost.
///
/// # Panics
///
/// When any of the junk reaches the output.
#[test]
fn junk_that_computes_nothing_is_not_rendered() {
    // ASM: mov eax,3; mov rax,rax; add rax,0; or rax,0; and rax,-1;
    //      xor rax,0; push rcx; pop rcx; not rax; not rax; xchg rax,rax;
    //      lea rax,[rax]; nop; ret
    let code: &[u8] = &[
        0xb8, 0x03, 0x00, 0x00, 0x00, 0x48, 0x89, 0xc0, 0x48, 0x83, 0xc0, 0x00, 0x48, 0x83, 0xc8,
        0x00, 0x48, 0x83, 0xe0, 0xff, 0x48, 0x83, 0xf0, 0x00, 0x51, 0x59, 0x48, 0xf7, 0xd0, 0x48,
        0xf7, 0xd0, 0x48, 0x90, 0x48, 0x8d, 0x00, 0x90, 0xc3,
    ];
    let mut bytes = vec![0u8; 0x2000];
    bytes[0x1000..0x1000 + code.len()].copy_from_slice(code);
    let sections = vec![crate::program::Section::mapped(
        ".text", 0x1000, 0x1000, 0x1000, false, true,
    )];
    let p = crate::program::Program::raw(
        bytes,
        crate::program::Arch::X86_64,
        0,
        Some(0x1000),
        sections,
    );
    let a = crate::analysis::Analysis::compute(&p);
    let o = crate::analysis::Overlay::default();
    let text = super::decompile(&p, &a, &o, 0x1000).expect("decompiles");
    for junk in ["rax = rax", "+ 0", "| 0", "^ 0", "~~", "push", "pop", "nop"] {
        assert!(
            !text.contains(junk),
            "{junk} survived:
{text}"
        );
    }
    assert!(
        text.contains("return 3"),
        "the one real effect is missing:
{text}"
    );
}

/// The accesses through a pointer name what it points at.
///
/// One width at offset zero is a pointer to that; anything else is a
/// structure, a lone field away from the start included, and `void *`
/// says so rather than inventing a layout.
#[test]
fn accesses_name_the_pointee() {
    use std::collections::BTreeSet;
    let set = |v: &[usize]| v.iter().copied().collect::<BTreeSet<usize>>();
    let at = |v: &[i64]| v.iter().copied().collect::<BTreeSet<i64>>();
    for (widths, offsets, want) in [
        (set(&[1]), at(&[0]), "uint8_t *"),
        (set(&[2]), at(&[0]), "uint16_t *"),
        (set(&[4]), at(&[0]), "uint32_t *"),
        (set(&[8]), at(&[0]), "uint64_t *"),
        (set(&[8]), at(&[0, 0x18]), "void *"),
        (set(&[4]), at(&[0x14]), "void *"),
        (set(&[8]), at(&[-0x18]), "void *"),
        (set(&[1, 8]), at(&[0]), "void *"),
        (set(&[]), at(&[]), "void *"),
    ] {
        assert_eq!(
            super::pointee_type(&widths, &offsets, None),
            want,
            "{widths:?} at {offsets:?}"
        );
    }
}

/// A block whose whole body was elided folds onto one line.
///
/// Three lines saying "there was a body here" become one, and only when
/// the closing brace belongs to the block that opened.
#[test]
fn an_elided_block_folds_onto_one_line() {
    let mut lines: Vec<String> = [
        "if (a) {",
        "  ...",
        "}",
        "while (b) {",
        "  ...",
        "} else {",
        "  keep();",
        "}",
    ]
    .iter()
    .map(|l| (*l).to_owned())
    .collect();
    super::fold_elided_blocks(&mut lines);
    assert_eq!(
        lines,
        vec![
            "if (a) { ... }",
            "while (b) { ... } else {",
            "  keep();",
            "}",
        ]
    );
}

/// A block with real content is left alone.
#[test]
fn a_block_with_content_is_not_folded() {
    let mut lines: Vec<String> = ["if (a) {", "  work();", "}"]
        .iter()
        .map(|l| (*l).to_owned())
        .collect();
    let before = lines.clone();
    super::fold_elided_blocks(&mut lines);
    assert_eq!(lines, before);
}

/// Identical statements in a row fold to one and a count.
///
/// A label between two of them ends the run, so nothing a `goto` names
/// can be inside what was removed.
#[test]
fn repeated_statements_fold() {
    let mut lines: Vec<String> = [
        "  throw_error(\"append\");",
        "  throw_error(\"append\");",
        "  throw_error(\"append\");",
        "  L_1400:",
        "  throw_error(\"append\");",
    ]
    .iter()
    .map(|l| (*l).to_owned())
    .collect();
    super::fold_repeated_statements(&mut lines);
    assert_eq!(
        lines,
        vec![
            "  throw_error(\"append\");   // and 2 more the same",
            "  L_1400:",
            "  throw_error(\"append\");",
        ]
    );
}

use super::{
    LIFT_TMP_BASE, SKELETON_LINE_MAX, clip_statement, fold_guarded_runs, impure, normalize_temps,
    opening_control_word, transfers, traps, unreserved,
};

/// Builds the three lines of one guarded call over `local`.
///
/// # Arguments
///
/// * `local` - The local the guard and the call name.
/// * `name` - The called function.
fn guarded(local: &str, name: &str) -> Vec<String> {
    vec![
        format!("  if ({local} != &buf) {{"),
        format!("    {name}({local});"),
        String::from("  }"),
    ]
}

/// A run of inlined destructors folds to the call it repeats.
#[test]
fn a_run_of_guarded_calls_folds() {
    let mut lines = vec![String::from("x = 1;")];
    for i in 0..40 {
        lines.extend(guarded(&format!("local_{i}"), "release"));
    }
    lines.push(String::from("return;"));
    fold_guarded_runs(&mut lines);
    assert_eq!(lines.len(), 3, "{lines:?}");
    assert_eq!(lines[1], "  // 40 guarded release(...) calls elided");
}

/// Two guarded calls are left alone; a run must be worth folding.
#[test]
fn a_short_run_of_guarded_calls_is_left_alone() {
    let mut lines = guarded("a", "release");
    lines.extend(guarded("b", "release"));
    let before = lines.clone();
    fold_guarded_runs(&mut lines);
    assert_eq!(lines, before);
}

/// A run calling different functions is not one run.
#[test]
fn guarded_calls_to_different_functions_do_not_fold() {
    let mut lines = guarded("a", "release");
    lines.extend(guarded("b", "flush"));
    lines.extend(guarded("c", "release"));
    let before = lines.clone();
    fold_guarded_runs(&mut lines);
    assert_eq!(lines, before);
}

/// An over-long conditional jump keeps its destination and loses condition.
///
/// Cutting the tail instead leaves `goto L_140...;`, a label that names
/// nowhere and that the dangling-goto check cannot resolve.
#[test]
fn clipping_a_statement_keeps_a_trailing_goto() {
    let mut line = format!("if ({}) goto L_14000a58f;", "a || ".repeat(40));
    assert!(line.len() > SKELETON_LINE_MAX);
    clip_statement(&mut line);
    assert!(line.ends_with(" goto L_14000a58f;"), "{line}");
    assert!(line.contains("..."), "{line}");
}

/// A statement with no `goto` still loses its tail to the cap.
#[test]
fn clipping_a_statement_without_a_goto_cuts_the_tail() {
    let mut line = format!("x = {};", "a + ".repeat(40));
    clip_statement(&mut line);
    assert!(line.ends_with("...;"), "{line}");
    assert!(line.len() <= SKELETON_LINE_MAX, "{line}");
}

/// A statement that already fits is untouched.
#[test]
fn clipping_leaves_a_short_statement_alone() {
    let mut line = String::from("goto L_1000;");
    clip_statement(&mut line);
    assert_eq!(line, "goto L_1000;");
}

/// Removing the last consumer exposes dead definitions on earlier
/// registers in later rounds. A separate observable call must survive.
///
/// # Panics
///
/// If a dead source survives its last use.
#[test]
fn dead_register_chains_revisit_their_sources() {
    let text = "// f @ 0x1000: 9 instructions, 1 blocks\n// signature: uint64_t f(uint64_t a1)\nuint64_t rax, rcx, rdx;\n\nrax = a1 + 1;\nrcx = rax + 2;\nrdx = rcx + 3;\nsub_1(a1);\nreturn 0;\n";
    let out = super::vars::split_webs(text);
    assert!(out.ends_with("\n\nsub_1(a1);\nreturn 0;\n"), "{out}");
}

/// Dropping an ignored result preserves a volatile read or a call as
/// an expression statement while an unqualified load remains pure.
///
/// # Panics
///
/// If eliminating the result also removes the volatile access.
#[test]
fn dropping_a_result_keeps_an_explicitly_volatile_read() {
    let body = "return *(volatile uint32_t*)a1;\nreturn *(uint32_t*)a1;\nreturn f();\n";
    assert_eq!(
        super::drop_returned_values(body),
        "*(volatile uint32_t*)a1;\nreturn;\nreturn;\nf();\nreturn;\n"
    );
}

/// A call is impure whether or not its name carries template arguments.
///
/// So `drop_returned_values` keeps it as a statement in a `void` function
/// instead of discarding the whole tail call. A plain value stays pure.
#[test]
fn a_templated_call_counts_as_impure() {
    assert!(impure("f(x)"), "plain call not impure");
    assert!(impure("ns::g(a, b)"), "qualified call not impure");
    assert!(
        impure("FrameSync::Data::OwnerSetup<Shared::ModelEntityShared>(rax)"),
        "templated call not impure"
    );
    assert!(
        impure("(rax + 8)->vtable[4](this, 34)"),
        "vtable call not impure"
    );
    assert!(!impure("rax + 1"), "arithmetic wrongly impure");
    assert!(!impure("*(uint32_t*)(this + 0x30)"), "load wrongly impure");
}

/// A leaked lift-pass temporary is renumbered just past the readable ones,
/// while a real `tmp_1` and unrelated tokens are left untouched.
#[test]
fn normalize_temps_renumbers_a_leaked_id() {
    let big = LIFT_TMP_BASE + 1;
    let input = format!("local_4 = tmp_1;\nif (rbx == tmp_{big}) {{\n");
    let out = normalize_temps(&input);
    assert!(
        out.contains("rbx == tmp_2"),
        "leaked id not renumbered: {out}"
    );
    assert!(
        out.contains("local_4 = tmp_1;"),
        "readable temp changed: {out}"
    );
    assert!(
        !out.contains(&format!("tmp_{big}")),
        "raw internal id survived: {out}"
    );
}

/// The same leaked id maps to the same name; distinct ids stay distinct.
#[test]
fn normalize_temps_is_consistent() {
    let a = LIFT_TMP_BASE + 5;
    let b = LIFT_TMP_BASE + 9;
    let input = format!("a = tmp_{a}; b = tmp_{b}; c = tmp_{a};\n");
    let out = normalize_temps(&input);
    assert_eq!(
        out, "a = tmp_1; b = tmp_2; c = tmp_1;\n",
        "inconsistent remap: {out}"
    );
}

/// Text with no leaked temporary is returned unchanged, and a longer
/// identifier ending in `tmp_<n>` is not mistaken for one.
#[test]
fn normalize_temps_leaves_clean_text_alone() {
    let input = "local_4 = tmp_1 + tmp_2; call sub_tmp_3();\n";
    assert_eq!(normalize_temps(input), input);
}

/// A line ends its path only at a trap or a fast fail.
///
/// The fast fail counts whatever it is passed, a parenthesis in a literal
/// included, and only as the whole statement the lifter writes: not at
/// another interrupt, a call whose name only contains the fast fail's, a
/// literal or comment that spells it, an assignment, a store to a name
/// spelled like a call to it, or a fast fail under a condition or a label.
#[test]
fn only_a_trap_or_a_fast_fail_ends_a_line() {
    for line in [
        "__builtin_trap();",
        "__fastfail(7);",
        "  __fastfail(var1 + 2);",
        "__fastfail(f(\"a)b\"));",
    ] {
        assert!(transfers(line), "{line}");
    }
    for line in [
        "__interrupt(45);",
        "my__fastfail(7);",
        "__fastfail_count(7);",
        "puts(\"__fastfail(\");",
        "// see __fastfail(3);",
        "x = __fastfail(1);",
        "ns::__fastfail(1);",
        "if (c) __fastfail(7);",
        "case 3: __fastfail(7);",
        "if (c) __builtin_trap();",
        "x = __builtin_trap();",
        "__fastfail(0) = rand();",
        "__fastfail(x) = g();",
    ] {
        assert!(!transfers(line), "{line}");
    }
}

/// A fast fail passed a name holding a quote is missed, a known miss
/// rather than a right answer.
///
/// The quote opens a literal the lexer never closes, so the call's `(`
/// has no `)`. The rule errs toward missing a fast fail, which costs a
/// structure check, over a false one, which deletes the text after it.
#[test]
fn a_fast_fail_passed_a_quoted_name_is_missed() {
    for line in ["__fastfail(a'b);", "__fastfail(`anonymous namespace'::g);"] {
        assert!(!traps(line), "{line}");
    }
}

/// A name that opens with a control word prints with `_` after the word.
///
/// The control words, listed in alphabetical order, are the statement
/// keywords, the `try` heads and handlers, and the calls that end a path,
/// each opening a name as a whole word; a name that only contains one, or
/// differs in case, opens with none and prints as it is.
#[test]
fn a_control_word_prints_renamed() {
    for word in [
        "__builtin_trap",
        "__except",
        "__fastfail",
        "__finally",
        "__try",
        "break",
        "case",
        "catch",
        "continue",
        "default",
        "do",
        "else",
        "for",
        "goto",
        "if",
        "return",
        "switch",
        "try",
        "while",
    ] {
        assert_eq!(opening_control_word(word), Some((word, "")), "{word}");
    }
    assert_eq!(
        opening_control_word("__fastfail(x"),
        Some(("__fastfail", "(x"))
    );
    assert_eq!(opening_control_word("return::x"), Some(("return", "::x")));
    assert_eq!(opening_control_word("goto L"), Some(("goto", " L")));
    assert_eq!(
        opening_control_word(" __fastfail"),
        Some(("__fastfail", ""))
    );
    for name in [
        "__fastfail_",
        "fastfail",
        "__fastfail_count",
        "returns",
        "Return",
        "goto_end",
        "ns::return",
        "sub_401000",
        "",
    ] {
        assert_eq!(opening_control_word(name), None, "{name}");
    }
    assert_eq!(unreserved("__fastfail".into()), "__fastfail_");
    assert_eq!(unreserved("__fastfail(x".into()), "__fastfail_(x");
    assert_eq!(unreserved("return::x".into()), "return_::x");
    assert_eq!(unreserved(" __fastfail".into()), " __fastfail_");
    assert_eq!(unreserved("returns".into()), "returns");
}

/// A name no file and no user chooses opens with no control word, so
/// [`Names::key`](super::Names::key) asks it of none: every register's and
/// every placeholder's. An x86 register's is its lowercase name.
#[test]
fn no_name_of_the_text_itself_opens_with_a_control_word() {
    use super::expr_render::{a64_name, a64_reg, reg_name, slot_name, tmp_name};
    use super::line::opening_control_word;
    use crate::isa::{a32, rv, x86::Register};
    for r in Register::values() {
        assert_eq!(reg_name(r), format!("{r:?}").to_lowercase());
    }
    let numbered = (0..=u8::MAX).flat_map(|n| {
        [
            a64_reg(n).map_or_else(String::new, a64_name),
            a32::name(a32::Reg::R(n)),
            a32::name(a32::Reg::S(n)),
            a32::name(a32::Reg::D(n)),
            rv::var_name(rv::Reg::X(n)),
            rv::var_name(rv::Reg::F(n)),
            tmp_name(n.into()),
            crate::analysis::protos::unnamed_param(n.into(), |_| false),
        ]
    });
    let slots = (-0x200..0x200).map(|off| slot_name(off, 8, 32, 8));
    let fixed = ["this", "result", "arg_0"].map(str::to_owned);
    for name in Register::values()
        .map(reg_name)
        .chain(numbered)
        .chain(slots)
        .chain(fixed)
    {
        assert_eq!(opening_control_word(&name), None, "{name}");
    }
}

use super::verify::Rng;

/// Returns a seeded x86 block: up to four of two tests, then a `jz`, `jnz`
/// or `jb` between three addresses, or a `ret`.
///
/// So few tests and addresses leave many blocks making one test.
///
/// # Arguments
///
/// * `draw` - The generator.
fn seeded_block(draw: &mut Rng) -> Vec<crate::isa::x86::Instruction> {
    use crate::isa::x86::{Decoder, DecoderOptions};
    const BODY: [&[u8]; 2] = [
        &[0x85, 0xc0],       // ASM: test eax, eax
        &[0x83, 0xf9, 0x01], // ASM: cmp ecx, 1
    ];
    const EXITS: [u64; 3] = [0x100, 0x110, 0x120];
    const CLOSE: [u8; 4] = [
        0x74, // ASM: jz rel8
        0x75, // ASM: jnz rel8
        0x72, // ASM: jb rel8
        0xc3, // ASM: ret
    ];
    let mut bytes = Vec::new();
    for _ in 0..draw.below(5) {
        bytes.extend_from_slice(BODY[draw.below(BODY.len())]);
    }
    let mut block: Vec<_> = Decoder::with_ip(64, &bytes, 0, DecoderOptions::NONE)
        .into_iter()
        .collect();
    let (fall, target) = (EXITS[draw.below(3)], EXITS[draw.below(3)]);
    let close = [
        CLOSE[draw.below(CLOSE.len())],
        target.wrapping_sub(fall).to_le_bytes()[0],
    ];
    block.push(Decoder::with_ip(64, &close, fall - 2, DecoderOptions::NONE).decode());
    block
}

/// Returns seeded predecessor lists for `n` blocks, up to three each, some
/// empty.
///
/// # Arguments
///
/// * `draw` - The generator.
/// * `n` - The blocks.
fn seeded_preds(draw: &mut Rng, n: usize) -> Vec<Vec<usize>> {
    (0..n)
        .map(|_| (0..draw.below(4)).map(|_| draw.below(n)).collect())
        .collect()
}

/// Pairs twin tests the way [`super::structure::twin_tests`] did before
/// it indexed the blocks by their exits: each block against every earlier
/// one.
///
/// # Arguments
///
/// * `code` - Each block's instructions.
/// * `preds` - Each block's predecessors.
fn twins_by_scan(
    code: &[Vec<crate::isa::x86::Instruction>],
    preds: &[Vec<usize>],
) -> std::collections::BTreeMap<usize, usize> {
    use super::arch::{Lifter, X86};
    let runs_forward = |from: usize, to: usize| {
        let mut seen = std::collections::BTreeSet::from([to]);
        let mut work = vec![to];
        while let Some(b) = work.pop() {
            if b == from {
                return true;
            }
            work.extend(
                preds[b]
                    .iter()
                    .copied()
                    .filter(|&p| p >= from && p < b && seen.insert(p)),
            );
        }
        false
    };
    let mut twins = std::collections::BTreeMap::new();
    for (b, (instrs, pb)) in code.iter().zip(preds).enumerate() {
        if instrs.len() > super::structure::TWIN_MAX_INSTRS || pb.is_empty() {
            continue;
        }
        for (a, (other, pa)) in code.iter().zip(preds).enumerate().take(b) {
            let apart = pb
                .iter()
                .all(|&p| p != a && !pa.contains(&p) && !runs_forward(a, p));
            if !twins.contains_key(&a) && X86::same_test(other, instrs) && apart {
                twins.insert(b, a);
                break;
            }
        }
    }
    twins
}

/// Indexing the blocks by their branch's exits pairs the twin tests the
/// scan over every earlier block paired, on seeded functions where many
/// blocks make one test.
#[test]
fn indexed_twin_tests_pair_what_the_scan_paired() {
    let mut draw = Rng(0x7477_696e);
    let mut paired = 0;
    for _ in 0..1000 {
        let n = 1 + draw.below(40);
        let code: Vec<_> = (0..n).map(|_| seeded_block(&mut draw)).collect();
        let preds = seeded_preds(&mut draw, n);
        let twins = super::structure::twin_tests::<super::arch::X86>(&code, &preds);
        assert_eq!(twins, twins_by_scan(&code, &preds), "{code:?} {preds:?}");
        paired += twins.len();
    }
    assert!(paired > 50, "{paired} twins: the inputs test too little");
}

/// Runs `check` on the emission state of a function whose blocks each hold
/// one `jmp` that writes nothing and have the successors `succs` and the
/// predecessors `preds`.
///
/// # Arguments
///
/// * `succs` - Each block's successors.
/// * `preds` - Each block's predecessors.
/// * `check` - What runs on the state.
fn on_bare_emit(
    succs: Vec<Vec<usize>>,
    preds: Vec<Vec<usize>>,
    check: impl FnOnce(&mut super::Emit<'_, super::arch::X86>),
) {
    use crate::isa::x86::{Decoder, DecoderOptions};
    let live = super::Live {
        regs: Vec::new(),
        need: Vec::new(),
        slots: None,
        past_calls: None,
        lanes: super::lanes::Lanes::default(),
    };
    let n = preds.len();
    let blocks: Vec<super::BasicBlock> = (0..n)
        .map(|b| super::BasicBlock {
            start: 2 * crate::num::from_usize(b),
            end: 2 * crate::num::from_usize(b) + 2,
            term: super::BlockTerm::Jmp,
            successors: smallvec::SmallVec::new(),
        })
        .collect();
    let jmp = Decoder::with_ip(64, &[0xeb, 0x00], 0, DecoderOptions::NONE).decode(); // ASM: jmp $+2
    let code = vec![vec![jmp]; n];
    let (in_envs, processed) = (vec![super::lift::Env::entry(); n], vec![false; n]);
    check(&mut super::Emit {
        assumes: &[],
        blocks: &blocks,
        bound: n,
        code: &code,
        cycles: vec![super::emit::Cycles::of(&succs)],
        copy_calls: false,
        copy_stop: false,
        copy_targets: std::collections::BTreeSet::new(),
        dead: vec![false; n],
        dup_stack: Vec::new(),
        eh_roots: std::collections::BTreeSet::new(),
        emitted: vec![false; n],
        entry: 0,
        guards: std::collections::BTreeMap::new(),
        in_envs: &in_envs,
        live: &live,
        loops: Vec::new(),
        no_dup: std::collections::BTreeSet::new(),
        orders: Vec::new(),
        preds,
        processed: &processed,
        skipped: std::collections::BTreeSet::new(),
        starts: crate::fxmap::FxHashMap::default(),
        succs,
        tail_clones: 0,
        twins: std::collections::BTreeMap::new(),
        varying: std::collections::BTreeSet::new(),
        vector_test: None,
    });
}

/// A shared loop leaves the region even when a separate internal path
/// enters it downstream of the externally reached block.
///
/// # Panics
///
/// If a surviving loop loses its shared region.
#[test]
fn region_shedding_propagates_through_a_shared_loop() {
    let succs = vec![vec![1, 2], vec![3], vec![3], vec![4], vec![3], vec![1]];
    let preds = preds_per_edge(&succs);
    on_bare_emit(succs, preds, |st| {
        st.no_dup.extend(0..6);
        let region = super::closed_run_from(st, 0, &std::collections::BTreeSet::new(), None);
        assert_eq!(region.order, [0, 2]);
        assert_eq!(region.exits, [1, 3].into());
        assert!(region.closed);
    });
}

/// A trampoline whose one predecessor is not the header is not followed,
/// and nothing is rewired: its predecessor still jumps to it.
///
/// Block 2 is a lone `jmp` to block 3 that only block 1 enters, and block
/// 0 asks to follow it: in a graph that agrees, and in one where block 0
/// names block 2 too while block 2's predecessors list only block 1, as
/// after a rewiring. Any other block would have been followed.
#[test]
fn a_trampoline_entered_from_another_block_is_not_followed() {
    let agreeing = vec![vec![1], vec![2], vec![3], Vec::new()];
    let rewired = (
        vec![vec![2], vec![2], vec![3], Vec::new()],
        vec![Vec::new(), Vec::new(), vec![1], vec![2]],
    );
    for (succs, preds) in [
        (agreeing.clone(), crate::analysis::predecessors(&agreeing)),
        rewired,
    ] {
        on_bare_emit(succs, preds, |st| {
            let (succs, preds) = (st.succs.clone(), st.preds.clone());
            let mut journal = super::structure::Journal::default();
            assert_eq!(super::emit::follow_trampoline(st, 0, 2, &mut journal), 2);
            assert_eq!((&st.succs, &st.preds), (&succs, &preds));
            assert!(!st.emitted[2]);
        });
    }
}

/// Tells whether block `b` may be on a loop the search finds.
///
/// The rule is spelled out here rather than read from
/// [`super::Emit::open`], so the reference stands apart from the code it
/// checks: inside the bound, not skipped, not written and no open loop's
/// header.
///
/// # Arguments
///
/// * `st` - Emission state.
/// * `b` - Block index.
fn open_by_rule(st: &super::Emit<'_, super::arch::X86>, b: usize) -> bool {
    b < st.bound && !st.skipped.contains(&b) && !st.emitted[b] && !st.loops.contains(&b)
}

/// Returns the loop block `i` belongs to as [`super::emit::cycle_of`]
/// found it before it searched only `i`'s component: over every block.
///
/// # Arguments
///
/// * `st` - Emission state.
/// * `i` - Any block.
///
/// # Returns
///
/// The loop's blocks and its entry, or `None` when `i` is on no cycle or
/// the cycle has several entries.
fn cycle_by_scan(
    st: &super::Emit<'_, super::arch::X86>,
    i: usize,
) -> Option<(std::collections::BTreeSet<usize>, usize)> {
    let from_i = |edges: &[Vec<usize>]| {
        let mut seen = vec![false; edges.len()];
        let mut work = vec![i];
        while let Some(b) = work.pop() {
            for &s in &edges[b] {
                if open_by_rule(st, s) && !std::mem::replace(&mut seen[s], true) {
                    work.push(s);
                }
            }
        }
        seen
    };
    let (forward, backward) = (from_i(&st.succs), from_i(&st.preds));
    if !forward[i] {
        return None;
    }
    let body: std::collections::BTreeSet<usize> = (0..forward.len())
        .filter(|&b| forward[b] && backward[b])
        .collect();
    let entries: Vec<usize> = body
        .iter()
        .copied()
        .filter(|&b| b == st.entry || st.preds[b].iter().any(|p| !body.contains(p)))
        .collect();
    match entries[..] {
        [entry] => Some((body, entry)),
        _ => None,
    }
}

/// Tells whether no successor edge and no predecessor entry of `st` runs
/// to a higher component of `order` than the one it leaves.
///
/// # Arguments
///
/// * `st` - Emission state.
/// * `order` - Each block's component in the graph structuring started
///   from, a component reaching only lower numbers.
fn keeps_component_order(st: &super::Emit<'_, super::arch::X86>, order: &[usize]) -> bool {
    let downward = |from: usize, to: usize| order[from] >= order[to];
    (0..order.len()).all(|b| {
        st.succs[b].iter().all(|&s| downward(b, s)) && st.preds[b].iter().all(|&p| downward(p, b))
    })
}

/// The loop search kept to a block's component finds what the search over
/// every block found.
///
/// The graphs are drawn and change as structuring changes them: blocks
/// emitted, skipped or put past the bound, loops opened, blocks folded into
/// a predecessor, trampolines followed and changes given back. No change
/// makes an edge climb the components the search started from.
#[test]
fn a_cycle_search_in_one_component_finds_what_the_whole_search_found() {
    use super::emit::{cycle_of, follow_trampoline};
    use super::structure::{Journal, consume};
    let mut draw = Rng(0x6379_636c);
    let (mut found, mut followed) = (0, 0);
    for _ in 0..300 {
        let n = 1 + draw.below(24);
        let succs = drawn_graph(&mut draw, n);
        let order = crate::analysis::components(&succs);
        let preds = preds_per_edge(&succs);
        on_bare_emit(succs, preds, |st| {
            st.entry = draw.below(n);
            let (mut journal, mut marks) = (Journal::default(), Vec::new());
            for _ in 0..30 {
                let h = draw.below(n);
                let b = st.succs[h].get(draw.below(4)).copied().unwrap_or(h);
                match draw.below(8) {
                    0 => st.emitted[b] = true,
                    1 => st.loops.push(b),
                    2 => st.bound = 1 + b,
                    3 => {
                        st.skipped.insert(b);
                    }
                    4 => marks.push(journal.mark()),
                    5 => journal.restore(st, marks.pop().unwrap_or(0)),
                    _ if b == h || st.emitted[b] => {}
                    6 => consume(st, h, b, &mut journal),
                    _ => {
                        let passed = |&b: &usize| {
                            st.preds[b].len() == 1 && st.succs[b].len() == 1 && !st.emitted[b]
                        };
                        let b = (b..n).chain(0..b).find(passed).unwrap_or(b);
                        let h = st.preds[b].first().copied().unwrap_or(h);
                        followed += usize::from(follow_trampoline(st, h, b, &mut journal) != b);
                    }
                }
                assert!(keeps_component_order(st, &order), "{:?}", st.succs);
                for i in 0..n {
                    let want = cycle_by_scan(st, i);
                    found += usize::from(want.is_some());
                    assert_eq!(cycle_of(st, i), want, "block {i} of {:?}", st.succs);
                }
            }
        });
    }
    assert!(
        found > 1000 && followed > 50,
        "{found} loops found, {followed} trampolines followed: the graphs test too little"
    );
}

/// Returns a drawn graph of `n` blocks, each with up to three successors.
///
/// # Arguments
///
/// * `draw` - The generator.
/// * `n` - The blocks, at least one.
fn drawn_graph(draw: &mut Rng, n: usize) -> Vec<Vec<usize>> {
    (0..n)
        .map(|_| (0..draw.below(4)).map(|_| draw.below(n)).collect())
        .collect()
}

/// Returns each block's predecessors in the graph `succs` draws, one entry
/// per edge.
///
/// # Arguments
///
/// * `succs` - Each block's successors.
fn preds_per_edge(succs: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let mut preds = vec![Vec::new(); succs.len()];
    for (b, ss) in succs.iter().enumerate() {
        for &s in ss {
            preds[s].push(b);
        }
    }
    preds
}

/// Checks that the loop search finds for every block what the search over
/// every block finds.
///
/// # Arguments
///
/// * `st` - Emission state.
/// * `covered` - Per block, whether the last table covers it.
///
/// # Returns
///
/// How many of the searches were of a covered block, and how many of
/// those found a loop.
///
/// # Panics
///
/// When a search finds something else.
fn searches_agree(st: &super::Emit<'_, super::arch::X86>, covered: &[bool]) -> (usize, usize) {
    let (mut searches, mut loops) = (0, 0);
    for (b, &covered) in covered.iter().enumerate() {
        let want = cycle_by_scan(st, b);
        assert_eq!(
            super::emit::cycle_of(st, b),
            want,
            "block {b} of {:?}",
            st.succs
        );
        if covered {
            searches += 1;
            loops += usize::from(want.is_some());
        }
    }
    (searches, loops)
}

/// The loop search under a loop's own component table finds what the
/// search over every block finds, while the loop's blocks are written.
///
/// Each graph opens the loop of its first block that enters the loop
/// through it, as [`super::emit::try_loop`] opens one: the bound past the
/// loop's range, the blocks it skips skipped, its header pushed, then the
/// table over the range. Under the table blocks are only written, and
/// folded into or followed from a written block, as structuring changes
/// them; the searches are compared before each step and once the loop is
/// closed again.
///
/// The first graph is drawn by hand: `0 -> 1 -> 2 <-> 3 -> 4 -> 1`, and
/// `4 -> 5`. Block 1 heads the loop `{1, 2, 3, 4}`, so its table covers
/// blocks 2, 3 and 4, the open ones of its range, and in it blocks 2 and 3
/// are a loop entered at 2. Before the first step, then, three searches
/// are answered from an inner table and two of them find a loop; the drawn
/// graphs only add to both.
#[test]
fn a_cycle_search_under_a_loops_table_finds_what_the_whole_search_found() {
    use super::emit::{cycle_of, follow_trampoline, skipped_blocks, within_table};
    use super::structure::{Journal, consume};
    let mut draw = Rng(0x6c6f_6f70);
    let mut graphs = vec![vec![
        vec![1],
        vec![2],
        vec![3],
        vec![2, 4],
        vec![1, 5],
        Vec::new(),
    ]];
    for _ in 0..300 {
        let n = 1 + draw.below(24);
        graphs.push(drawn_graph(&mut draw, n));
    }
    let (mut inner, mut inner_loops) = (0, 0);
    for succs in graphs {
        let n = succs.len();
        let preds = preds_per_edge(&succs);
        on_bare_emit(succs, preds, |st| {
            let mut count = |(searches, loops): (usize, usize)| {
                inner += searches;
                inner_loops += loops;
            };
            let headed = (0..n).find_map(|i| match cycle_of(st, i) {
                Some((body, entry)) if entry == i => Some((i, body)),
                _ => None,
            });
            let Some((i, body)) = headed else {
                return;
            };
            let (Some(&min), Some(&max)) = (body.first(), body.last()) else {
                return;
            };
            let skipped = skipped_blocks(st, &body, min..=max);
            st.bound = max + 1;
            st.skipped.extend(skipped);
            st.loops.push(i);
            let covered: Vec<bool> = (0..n)
                .map(|b| (min..=max).contains(&b) && open_by_rule(st, b))
                .collect();
            within_table(st, min..max + 1, |st| {
                let mut journal = Journal::default();
                for _ in 0..20 {
                    count(searches_agree(st, &covered));
                    let b = draw.below(n);
                    let written: Vec<usize> = (0..n).filter(|&h| st.emitted[h]).collect();
                    let h = written.get(draw.below(n)).copied();
                    match (draw.below(3), h) {
                        (1, Some(h)) if h != b && !st.emitted[b] => consume(st, h, b, &mut journal),
                        (2, _) => {
                            let passed = |&b: &usize| {
                                st.preds[b].len() == 1 && st.succs[b].len() == 1 && !st.emitted[b]
                            };
                            let b = (b..n).chain(0..b).find(passed).unwrap_or(b);
                            match st.preds[b].first().copied() {
                                Some(h) if st.emitted[h] => {
                                    follow_trampoline(st, h, b, &mut journal);
                                }
                                Some(h) => st.emitted[h] = true,
                                None => st.emitted[b] = true,
                            }
                        }
                        _ => st.emitted[b] = true,
                    }
                }
            });
            st.loops.pop();
            st.bound = n;
            st.skipped.clear();
            count(searches_agree(st, &vec![false; n]));
        });
    }
    assert!(
        inner >= 3 && inner_loops >= 2,
        "{inner} searches from an inner table, {inner_loops} loops found there"
    );
}

/// A branch whose arms are not walked heads nothing when they are: no
/// `while`, and no `if`, its written target being no copy under any rule.
///
/// The graphs are drawn and written block by block, a block at times folded
/// into the branch before it.
#[test]
fn a_branch_left_unwalked_heads_no_structure() {
    use super::emit::{heads_nothing, try_while};
    use super::structure::{Journal, consume};
    let mut draw = Rng(0x6172_6d73);
    let mut unwalked = 0;
    for _ in 0..4000 {
        let n = 3 + draw.below(8);
        let succs = drawn_graph(&mut draw, n);
        let preds = preds_per_edge(&succs);
        on_bare_emit(succs, preds, |st| {
            for i in 0..n {
                if std::mem::replace(&mut st.emitted[i], true) {
                    continue;
                }
                if let &[b, ..] = st.succs[i].as_slice()
                    && !st.emitted[b]
                    && draw.below(4) == 0
                {
                    consume(st, i, b, &mut Journal::default());
                }
                let &[t, f] = st.succs[i].as_slice() else {
                    continue;
                };
                if t == f || !heads_nothing(st, i, t, f) {
                    continue;
                }
                unwalked += 1;
                assert!(try_while(st, i, t, f).is_none(), "{i} of {:?}", st.succs);
                for copy_calls in [true, false] {
                    st.copy_calls = copy_calls;
                    let then = super::closed_run_from(st, t, &[i].into(), Some(f));
                    assert!(!then.dups.contains(&t), "{i} of {:?}", st.succs);
                }
            }
        });
    }
    assert!(unwalked > 50, "{unwalked} branches: too few to tell");
}

/// Structuring a loop of tests that each go round again walks each test's
/// arms a few times, however many the loop has.
#[test]
fn a_loop_of_tests_that_go_round_is_walked_in_line() {
    use super::structure::WALKED;
    let walked = |tests: u32| {
        let mut code = Vec::new();
        for i in 0..tests {
            code.extend([0x89, 0x91]); // ASM: mov [rcx+4*i], edx
            code.extend((4 * i).to_le_bytes());
            code.extend([0xf7, 0xc1]); // ASM: test ecx, 1 << i % 31
            code.extend((1u32 << (i % 31)).to_le_bytes());
            code.extend([0x0f, 0x85]); // ASM: jne 0x1000
            code.extend((18 * (i + 1)).wrapping_neg().to_le_bytes());
        }
        code.push(0xc3); // ASM: ret
        let p = crate::program::Program::raw_x64(&code);
        let a = crate::analysis::Analysis::compute(&p);
        super::verify_testing::on_a_worker(|| {
            WALKED.set(0);
            let overlay = crate::analysis::Overlay::default();
            super::decompile(&p, &a, &overlay, 0x1000).expect("decompiles");
            WALKED.get()
        })
    };
    let (small, large) = (walked(64), walked(128));
    assert!(small > 0 && large < 3 * small, "{small}, then {large}");
}

/// A journal of the predecessor entries each change replaced gives back
/// what a copy of each changed list gave back, on seeded tables, changes,
/// marks and restores.
#[test]
fn a_journal_of_changed_entries_restores_what_copies_restored() {
    let mut draw = Rng(0x6a6f_7572);
    for _ in 0..200 {
        let n = 1 + draw.below(12);
        let first = seeded_preds(&mut draw, n);
        on_bare_emit(vec![Vec::new(); n], first.clone(), |st| {
            let mut copied = first.clone();
            let mut journal = super::structure::Journal::default();
            let mut copies: Vec<(usize, Vec<usize>)> = Vec::new();
            let mut marks = Vec::new();
            for _ in 0..40 {
                match draw.below(4) {
                    0 => marks.push((journal.mark(), copies.len())),
                    1 => {
                        let (mark, len) = marks.pop().unwrap_or((0, 0));
                        journal.restore(st, mark);
                        while copies.len() > len {
                            let (b, was) = copies.pop().unwrap();
                            copied[b] = was;
                        }
                    }
                    _ => {
                        let b = draw.below(n);
                        let (from, to) = (draw.below(n), draw.below(n));
                        copies.push((b, copied[b].clone()));
                        for p in &mut copied[b] {
                            if *p == from {
                                *p = to;
                            }
                        }
                        journal.repoint(&mut st.preds, b, from, to);
                    }
                }
                assert_eq!(st.preds, copied);
            }
            journal.restore(st, 0);
            assert_eq!(st.preds, first);
        });
    }
}

/// Draws a body of up to 60 lines from the shapes the passes over text
/// read: blocks, loops, switches, jumps, labels, breaks and returns, braces
/// balanced or not, at indents of up to eight.
///
/// # Arguments
///
/// * `draw` - The generator.
pub(super) fn drawn_body(draw: &mut Rng) -> Vec<String> {
    const SHAPES: [&str; 23] = [
        "if (a1 == 0) {",
        "} else {",
        "} else if (a2 != 0) {",
        "while (1) {",
        "while (a1 != 0) {",
        "for (;;) {",
        "do {",
        "} while (a2 != 0);",
        "switch (a1) {",
        "case 1:",
        "default:",
        "}",
        "}",
        "break;",
        "if (a2 == 0) break;",
        "goto L_1;",
        "if (a1 == 2) goto L_2;",
        "L_1:",
        "L_2:",
        "x = 1;",
        "return 0;",
        "if (a1 == 3) return 0;",
        "",
    ];
    (0..draw.below(60))
        .map(|_| {
            let shape = draw.pick(&SHAPES);
            if shape.is_empty() {
                String::new()
            } else {
                format!("{}{shape}", " ".repeat(2 * draw.below(5)))
            }
        })
        .collect()
}

/// A float returned through an integer local is a bit copy whatever the
/// function's name holds.
#[test]
fn a_parenthesized_name_keeps_its_float_result() {
    let text = "// signature: float (anonymous namespace)::f(uint32_t a1)\nuint32_t var1;\n\nvar1 = a1;\nreturn var1;\n";
    let out = super::finish::float_bit_copies(text);
    assert!(out.contains("return *(float*)&var1;"), "{out}");
}

/// A parenthesis in a character literal neither opens nor closes a
/// signature's parameter list, so the result type stays readable.
#[test]
fn a_quoted_parenthesis_keeps_the_float_result() {
    use crate::analysis::schema::signature_split;
    for sig in ["float ns::f(Tag<')'> *a1)", "float ns::f(Tag<'('> *a1)"] {
        let text =
            format!("// signature: {sig}\nuint32_t var1;\n\nvar1 = a1->bits;\nreturn var1;\n");
        let out = super::finish::float_bit_copies(&text);
        assert!(out.contains("return *(float*)&var1;"), "{out}");
    }
    assert_eq!(
        signature_split("float ns::Tag<')'>::f(Tag<'('> *a1)"),
        Some(("float ns::Tag<')'>::f", "Tag<'('> *a1"))
    );
}

/// A name of an anonymous namespace and an operator's read as one token, so
/// a call of either is a call with its arguments.
#[test]
fn a_parenthesized_name_is_one_token() {
    use super::ctext::{Tok, name_end, tokens};
    for name in [
        "(anonymous namespace)::Load",
        "ns::(anonymous namespace)::Pool::~Pool",
        "ns::Less::operator()",
        "ns::Less::operator ()",
        "Ptr<Item>::operator ->",
        "Array<int>::operator =",
        "Array<int>::operator []",
        "ns::List::operator,",
    ] {
        let call = format!("{name}(a1, a2)");
        assert_eq!(name_end(&call), name.len(), "{call}");
        let toks = tokens(&call).unwrap_or_default();
        assert_eq!(toks.first(), Some(&Tok::Name(name.to_owned())), "{call}");
        assert_eq!(toks.len(), 6, "{call}");
    }
    assert_eq!(name_end("my_operator()"), "my_operator".len());
    for name in ["A::operator==", "A::operator()", "A::operator,"] {
        assert_eq!(name_end(name), name.len(), "{name}");
    }
    let toks = tokens("f(A::operator==, (a2 + 1))").unwrap_or_default();
    assert_eq!(toks.get(2), Some(&Tok::Name("A::operator==".to_owned())));
    assert_eq!(toks.get(3), Some(&Tok::Punct(",")));
    assert_eq!(toks.len(), 10, "{toks:?}");
}

/// A switch can emit an arm in a gap in its enclosing while body.
/// Its cycle must still reach blocks beyond the end of the body.
#[test]
fn a_switch_arm_in_a_while_gap_keeps_its_loop() {
    use super::emit::{cycle_of, within_table, written_span};
    use super::structure::Region;
    let succs = vec![
        vec![2, 1],
        vec![4],
        vec![5, 3],
        vec![2],
        vec![0, 2],
        vec![3],
    ];
    let preds = preds_per_edge(&succs);
    on_bare_emit(succs, preds, |st| {
        st.emitted[0] = true;
        let body = Region {
            order: vec![1, 4],
            exits: [0, 2].into(),
            closed: true,
            dups: std::collections::BTreeSet::new(),
        };
        within_table(st, written_span(&body), |st| {
            assert_eq!(cycle_of(st, 2), Some(([2, 3, 5].into(), 2)));
        });
    });
}

/// Returns `jz +5; jmp t` for each of `targets` but the last, which gets
/// the `jmp` alone.
///
/// # Arguments
///
/// * `at` - The address of the first byte.
/// * `targets` - Where the jumps go, in order.
fn tail_jumps(at: u32, targets: &[u32]) -> Vec<u8> {
    let mut code = Vec::new();
    for (i, t) in targets.iter().enumerate() {
        if i + 1 < targets.len() {
            code.extend([0x74, 0x05]); // ASM: jz past the jmp
        }
        code.push(0xe9); // ASM: jmp t
        let next = at + u32::try_from(code.len()).expect("a page of code") + 4;
        code.extend(t.wrapping_sub(next).to_le_bytes());
    }
    code
}

/// A function that ends in tail jumps pops what every function it reaches
/// pops, within four jumps on every path.
///
/// Two targets that agree state their pop and two that disagree state
/// nothing. A function reached by a short and a long path is judged at
/// each: `0x1140` reaches `0x10c0` directly, where the three jumps left
/// suffice, and through `0x10e0`, where they do not.
#[test]
fn tail_jumps_pop_what_every_target_pops() {
    use crate::program::{Arch, Program, Section};
    let jumps: [(u32, &[u32]); 11] = [
        (0x1000, &[0x1040, 0x1060]),
        (0x1020, &[0x1040, 0x11a0]),
        (0x1080, &[0x1040]),
        (0x10a0, &[0x1080]),
        (0x10c0, &[0x10a0]),
        (0x10e0, &[0x10c0]),
        (0x1100, &[0x10e0]),
        (0x1120, &[0x10a0, 0x10c0]),
        (0x1140, &[0x10c0, 0x10e0]),
        (0x1160, &[0x1180]),
        (0x1180, &[0x1160]),
    ];
    let mut code: Vec<(u32, Vec<u8>)> = jumps.map(|(at, to)| (at, tail_jumps(at, to))).into();
    code.extend([
        (0x1040, vec![0xc2, 0x04, 0x00]), // ASM: ret 4
        (0x1060, vec![0xc2, 0x04, 0x00]), // ASM: ret 4
        (0x11a0, vec![0xc2, 0x08, 0x00]), // ASM: ret 8
    ]);
    code.sort_unstable();
    let mut bytes = vec![0xcc; 0x1000];
    let mut ranges = Vec::new();
    for (at, body) in &code {
        let off = usize::try_from(at - 0x1000).expect("an offset fits");
        bytes[off..off + body.len()].copy_from_slice(body);
        let start = u64::from(*at);
        ranges.push((start, start + crate::num::from_usize(body.len())));
    }
    let text = Section::mapped(".text", 0x1000, 0, 0x1000, false, true);
    let mut p = Program::raw(bytes, Arch::X86, 0, Some(0x1000), vec![text]);
    p.function_ranges = ranges;
    let a = crate::analysis::Analysis::compute(&p);
    for (entry, pops, why) in [
        (0x1040, Some(4), "its own ret"),
        (0x1000, Some(4), "two targets that agree"),
        (0x1020, None, "two targets that disagree"),
        (0x10e0, Some(4), "four jumps to the ret"),
        (0x1100, None, "five jumps to the ret"),
        (
            0x1120,
            Some(4),
            "one target at two depths, both near enough",
        ),
        (0x1140, None, "one target at two depths, one too far"),
        (0x1160, None, "a cycle"),
    ] {
        let f = a.function(entry).expect("a declared function");
        let got = super::lift::function_pop(&a, f);
        assert_eq!(got, pops, "{entry:#x}: {why}");
    }
}
