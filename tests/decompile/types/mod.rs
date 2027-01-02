//! Parameter and local types that need a witness: a narrow type is printed
//! only when the code shows that width, and a wide fact vetoes it.

use super::{
    Analysis, Overlay, decompile, decompile_scenario, polish, program64, replays_clean, runs_agree,
};
use borer_engine::pack::Packs;
use borer_engine::program::{Arch, BinaryFormat, Program, Symbol, SymbolKind};

mod classes;
mod hkey;
mod joins;
mod negfields;
mod param_types;

/// The entry every x64 image here is decompiled at.
const ENTRY: u64 = 0x1_4000_1000;

/// The entry of the raw arm64 and A32 images ([`crate::raw::image`]).
const RAW_ENTRY: u64 = 0x40_1000;

/// Returns a System V image of `code` at [`ENTRY`].
///
/// # Arguments
///
/// * `code` - The bytes of `.text`, at most a page.
fn sysv(code: &[u8]) -> Program {
    let mut p = program64(code);
    p.format = BinaryFormat::Elf;
    p
}

/// Decompiles a function and replays its lift on the machine.
///
/// # Arguments
///
/// * `p` - The image.
/// * `entry` - The function.
///
/// # Returns
///
/// The text, empty when it does not decompile.
fn checked_at(p: &Program, entry: u64) -> String {
    let a = Analysis::compute(p);
    let text = decompile(p, &a, &Overlay::default(), entry).unwrap_or_default();
    replays_clean(p, &a, &[entry]);
    text
}

/// [`checked_at`] for a System V x64 function at [`ENTRY`].
///
/// # Arguments
///
/// * `code` - The bytes of `.text`.
fn checked(code: &[u8]) -> String {
    checked_at(&sysv(code), ENTRY)
}

/// [`checked_at`] for a raw image of 32-bit words at [`RAW_ENTRY`].
///
/// # Arguments
///
/// * `arch` - [`Arch::Arm64`] or [`Arch::Arm`].
/// * `words` - The instructions.
fn checked_words(arch: Arch, words: &[u32]) -> String {
    let code: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
    checked_at(&crate::raw::image(arch, &code, &[]), RAW_ENTRY)
}

/// Two slots declared together each need every star of their stated type.
/// In `uint64_t * *left, *right;` only `left` is a pointer to a pointer.
#[test]
fn grouped_locals_each_keep_their_pointer_depth() {
    use borer_engine::analysis::protos::{Var, VarKey};
    let p = program64(&[
        0x48, 0x8b, 0x44, 0x24, 0x08, // ASM: mov rax, [rsp+8]
        0x48, 0x3b, 0x44, 0x24, 0x10, // ASM: cmp rax, [rsp+16]
        0x0f, 0x94, 0xc0, // ASM: sete al
        0x0f, 0xb6, 0xc0, // ASM: movzx eax, al
        0xc3, // ASM: ret
    ]);
    let a = Analysis::compute(&p);
    for stars in ["", "*", "**", "***"] {
        let mut o = Overlay::default();
        let vars = o.vars.entry(ENTRY).or_default();
        for (offset, name) in [(8, "left"), (16, "right")] {
            let var = Var::parse(&format!("uint64_t {stars}{name}")).expect("a declaration");
            vars.insert(VarKey::Slot(offset), var);
        }
        let text = decompile(&p, &a, &o, ENTRY).expect("decompiles");
        let decl = format!("uint64_t {stars}left, {stars}right;");
        assert!(text.lines().any(|line| line == decl), "{text}");
    }
}

/// An unoptimized prologue spilling `rdi` and then `rsi` (`spill` bytes)
/// to the frame, and a body storing the low half of the second to a field
/// of the first.
///
/// # Arguments
///
/// * `spill` - The bytes of the `rsi` spill and its reload.
fn spilled_store(spill: &[u8]) -> Vec<u8> {
    let mut code = vec![
        0x55, // ASM: push rbp
        0x48, 0x89, 0xe5, // ASM: mov rbp, rsp
        0x48, 0x89, 0x7d, 0xf8, // ASM: mov [rbp-0x8], rdi
    ];
    code.extend_from_slice(spill);
    code.extend_from_slice(&[
        0x48, 0x8b, 0x55, 0xf8, // ASM: mov rdx, [rbp-0x8]
        0x89, 0x42, 0x04, // ASM: mov [rdx+0x4], eax
        0x90, // ASM: nop
        0x5d, // ASM: pop rbp
        0xc3, // ASM: ret
    ]);
    code
}

/// An eight-byte home spill keeps a parameter 64 bits wide.
///
/// The spill reads the whole register, so storing only its low half to a
/// field does not make it a `uint32_t`: the header keeps the word, the
/// 32-bit store is what truncates it, and the final text runs as the
/// binary does.
#[test]
fn an_eight_byte_home_spill_keeps_the_parameter_wide() {
    let code = spilled_store(&[
        0x48, 0x89, 0x75, 0xf0, // ASM: mov [rbp-0x10], rsi
        0x48, 0x8b, 0x45, 0xf0, // ASM: mov rax, [rbp-0x10]
    ]);
    let text = checked(&code);
    assert!(text.contains("uint64_t a2"), "{text}");
    assert!(text.contains("*(uint32_t*)(a1 + 4) = a2;"), "{text}");
    runs_agree(&sysv(&code), ENTRY);
}

/// A four-byte home spill is the narrow witness: the parameter was 32 bits.
#[test]
fn a_four_byte_home_spill_keeps_the_parameter_narrow() {
    let code = spilled_store(&[
        0x89, 0x75, 0xf4, // ASM: mov [rbp-0xc], esi
        0x8b, 0x45, 0xf4, // ASM: mov eax, [rbp-0xc]
    ]);
    let text = checked(&code);
    assert!(text.contains("uint32_t a2"), "{text}");
    runs_agree(&sysv(&code), ENTRY);
}

/// A prologue homing every argument register as a word shows nothing of
/// any one's width: the store's narrow type stands.
#[test]
fn a_prologue_homing_every_register_is_no_wide_witness() {
    let code = [
        0x55, // ASM: push rbp
        0x48, 0x89, 0xe5, // ASM: mov rbp, rsp
        0x48, 0x89, 0x7d, 0xf8, // ASM: mov [rbp-0x8], rdi
        0x48, 0x89, 0x75, 0xf0, // ASM: mov [rbp-0x10], rsi
        0x48, 0x89, 0x55, 0xe8, // ASM: mov [rbp-0x18], rdx
        0x48, 0x89, 0x4d, 0xe0, // ASM: mov [rbp-0x20], rcx
        0x4c, 0x89, 0x45, 0xd8, // ASM: mov [rbp-0x28], r8
        0x4c, 0x89, 0x4d, 0xd0, // ASM: mov [rbp-0x30], r9
        0x48, 0x8b, 0x45, 0xf0, // ASM: mov rax, [rbp-0x10]
        0x48, 0x8b, 0x55, 0xf8, // ASM: mov rdx, [rbp-0x8]
        0x89, 0x42, 0x04, // ASM: mov [rdx+0x4], eax
        0x31, 0xc0, // ASM: xor eax, eax
        0x5d, // ASM: pop rbp
        0xc3, // ASM: ret
    ];
    let text = checked(&code);
    assert!(text.contains("uint32_t a2"), "{text}");
    runs_agree(&sysv(&code), ENTRY);
}

/// A narrow store with no wide witness keeps the narrow type.
///
/// Nothing shows the upper half of a parameter only ever stored at 32 bits.
#[test]
fn a_narrow_store_with_no_wide_witness_stays_narrow() {
    let code = [
        0x89, 0x77, 0x04, // ASM: mov [rdi+0x4], esi
        0xc3, // ASM: ret
    ];
    let text = checked(&code);
    assert!(text.contains("uint32_t a2"), "{text}");
    runs_agree(&sysv(&code), ENTRY);
}

/// Bytes at several constant offsets are fields, so the pointer is `void *`.
#[test]
fn bytes_at_constant_offsets_make_no_byte_pointer() {
    let text = checked(&[
        0x0f, 0xb6, 0x07, // ASM: movzx eax, byte [rdi]
        0x0f, 0xb6, 0x57, 0x01, // ASM: movzx edx, byte [rdi+0x1]
        0x01, 0xd0, // ASM: add eax, edx
        0x0f, 0xb6, 0x57, 0x04, // ASM: movzx edx, byte [rdi+0x4]
        0x01, 0xd0, // ASM: add eax, edx
        0xc3, // ASM: ret
    ]);
    assert!(text.contains("void *a1"), "{text}");
    assert!(!text.contains("uint8_t *a1"), "{text}");
}

/// A computed index walks the pointer, so bytes read through it at two
/// offsets still make a byte pointer: only the walk decides.
#[test]
fn bytes_read_through_an_index_make_a_byte_pointer() {
    let text = checked(&[
        0x0f, 0xb6, 0x04, 0x37, // ASM: movzx eax, byte [rdi+rsi]
        0x0f, 0xb6, 0x57, 0x01, // ASM: movzx edx, byte [rdi+0x1]
        0x01, 0xd0, // ASM: add eax, edx
        0xc3, // ASM: ret
    ]);
    assert!(text.contains("uint8_t *a1"), "{text}");
}

/// Adding the zero-extended byte 0xff gives zero with -255 and 256 with
/// one. Reading the byte as a signed `char` reverses both zero tests.
#[test]
fn a_sum_tested_for_zero_keeps_the_byte_unsigned() {
    use borer_engine::analysis::protos::Proto;
    use borer_engine::analysis::render::run_tsv;
    let p = program64(&[
        0x0f, 0xb6, 0x41, 0x01, // ASM: movzx eax,byte [rcx+1]
        0x48, 0x01, 0xc2, // ASM: add rdx,rax
        0x0f, 0x94, 0xc0, // ASM: sete al
        0x0f, 0xb6, 0xc0, // ASM: movzx eax,al
        0xc3, // ASM: ret
    ]);
    let a = Analysis::compute(&p);
    let mut o = Overlay::default();
    let proto = Proto::parse("uint32_t f(signed char *s, uint64_t n)").expect("a prototype");
    o.prototypes.insert(ENTRY, proto);
    let mut disagreements = 0;
    for start in (0..256).step_by(32) {
        let inputs = (start..start + 32)
            .flat_map(|byte| [-byte, 256 - byte].map(|n| format!("hex:00{byte:02x},{n}")))
            .collect::<Vec<_>>();
        let spec = format!("{ENTRY:#x}/{}", inputs.join(";"));
        let report = run_tsv(&p, &a, &o, &spec).expect("buffer runs");
        let mut rows = report.lines().filter(|l| !l.starts_with('#'));
        for expected in [1, 0].into_iter().cycle().take(inputs.len()) {
            let row = rows.next().expect("a run");
            assert!(row.contains(&format!("\t{expected}\treturned\t")), "{row}");
            disagreements += usize::from(!row.ends_with("\tagrees"));
        }
        assert_eq!(rows.next(), None, "{report}");
    }
    assert_eq!(disagreements, 0, "unsigned byte zero tests");
}

/// A byte and a zero must each stand alone for either sign to compare alike.
#[test]
fn a_byte_test_keeps_the_cast_when_either_operand_continues() {
    for test in ["~*(uint8_t*)s != 0", "*(uint8_t*)s == 0 + n"] {
        let text = format!("// signature: int f(signed char *s, int n)\n\nreturn {test};\n");
        let out = polish(&text, 64, &Packs::default());
        assert!(out.contains("(uint8_t)*s"), "{out}");
    }
}

/// An address or a prefix update requires an lvalue. A value cast
/// cannot replace the dereference, even when the result tests for zero.
#[test]
fn address_and_prefix_updates_keep_the_typed_byte_lvalue() {
    for expr in [
        "&*(uint8_t*)s == 0",
        "++*(uint8_t*)s != 0",
        "--*(uint8_t*)(s + 1) == 0",
    ] {
        let text = format!("// signature: int f(signed char *s)\n\nreturn {expr};\n");
        let out = polish(&text, 64, &Packs::default());
        assert!(out.contains(expr), "{out}");
    }
}

/// A copy of a parameter that is only read through holds the parameter:
/// its constant offsets are the parameter's fields.
#[test]
fn an_unstepped_copy_reads_fields() {
    let raw = concat!(
        "// signature: uint32_t f(uint64_t a1)\n",
        "uint64_t local_10;\n",
        "\n",
        "local_10 = a1;\n",
        "return *(uint8_t*)(local_10 + 4) + *(uint8_t*)(local_10 + 8);\n",
    );
    let out = polish(raw, 64, &Packs::default());
    assert!(out.contains("void *a1"), "{out}");
    assert!(!out.contains("uint8_t *a1"), "{out}");
}

/// A call through any copy in a chain types the parameter. Conflicting
/// calls keep the word type unless another write rules out that copy.
#[test]
fn calls_through_chained_copies_must_agree() {
    let head = concat!(
        "// signature: void f(uint64_t a1)\n",
        "uint64_t local_8, local_10, local_18;\n\n",
        "local_8 = local_10 = local_18 = a1;\n",
    );
    let typed = |tail| polish(&format!("{head}{tail}\n"), 64, &Packs::default());
    let agreed = typed("puts(local_10);");
    assert!(agreed.contains("f(char *a1)"), "{agreed}");
    let conflict = typed("puts(local_8);\nfclose(local_10);");
    assert!(conflict.contains("f(uint64_t a1)"), "{conflict}");
    let rewritten = typed("local_10 = 0;\nputs(local_8);\nfclose(local_10);");
    assert!(rewritten.contains("f(char *a1)"), "{rewritten}");
}

/// A copy stepped by itself walks the bytes: the parameter is a byte
/// pointer.
#[test]
fn a_stepped_copy_walks_bytes() {
    let raw = concat!(
        "// signature: uint64_t f(uint64_t a1)\n",
        "uint64_t local_10;\n",
        "\n",
        "local_10 = a1;\n",
        "while (*(uint8_t*)local_10 != 0) {\n",
        "  local_10 += 1;\n",
        "}\n",
        "return local_10;\n",
    );
    let out = polish(raw, 64, &Packs::default());
    assert!(out.contains("uint8_t *a1"), "{out}");
}

/// arm64: bytes at constant offsets are fields; a register index or a
/// post-indexed load walks the bytes.
#[test]
fn arm64_byte_pointers_need_a_walk() {
    let fields = checked_words(
        Arch::Arm64,
        &[
            0x3940_0001, // ASM: ldrb w1, [x0]
            0x3940_0402, // ASM: ldrb w2, [x0, #1]
            0x3940_1003, // ASM: ldrb w3, [x0, #4]
            0x0b02_0020, // ASM: add w0, w1, w2
            0x0b03_0000, // ASM: add w0, w0, w3
            0xd65f_03c0, // ASM: ret
        ],
    );
    assert!(fields.contains("void *a1"), "{fields}");
    let indexed = checked_words(
        Arch::Arm64,
        &[
            0x3861_6803, // ASM: ldrb w3, [x0, x1]
            0x3940_0002, // ASM: ldrb w2, [x0]
            0x3940_0404, // ASM: ldrb w4, [x0, #1]
            0x0b03_0040, // ASM: add w0, w2, w3
            0x0b04_0000, // ASM: add w0, w0, w4
            0xd65f_03c0, // ASM: ret
        ],
    );
    assert!(indexed.contains("uint8_t *a1"), "{indexed}");
    let post = checked_words(
        Arch::Arm64,
        &[
            0x3940_0402, // ASM: ldrb w2, [x0, #1]
            0x3840_1401, // ASM: ldrb w1, [x0], #1
            0x0b02_0020, // ASM: add w0, w1, w2
            0xd65f_03c0, // ASM: ret
        ],
    );
    assert!(post.contains("uint8_t *a1"), "{post}");
}

/// A32: bytes at constant offsets are fields; a post-indexed load reads at
/// the base and walks; a register offset walks.
#[test]
fn a32_byte_pointers_need_a_walk() {
    let fields = checked_words(
        Arch::Arm,
        &[
            0xe5d0_1000, // ASM: ldrb r1, [r0]
            0xe5d0_2001, // ASM: ldrb r2, [r0, #1]
            0xe5d0_3004, // ASM: ldrb r3, [r0, #4]
            0xe081_0002, // ASM: add r0, r1, r2
            0xe080_0003, // ASM: add r0, r0, r3
            0xe12f_ff1e, // ASM: bx lr
        ],
    );
    assert!(fields.contains("void *a1"), "{fields}");
    let post = checked_words(
        Arch::Arm,
        &[
            0xe4d0_1001, // ASM: ldrb r1, [r0], #1
            0xe1a0_0001, // ASM: mov r0, r1
            0xe12f_ff1e, // ASM: bx lr
        ],
    );
    assert!(post.contains("uint8_t *a1"), "{post}");
    let walked = checked_words(
        Arch::Arm,
        &[
            0xe5d0_2001, // ASM: ldrb r2, [r0, #1]
            0xe4d0_1001, // ASM: ldrb r1, [r0], #1
            0xe081_0002, // ASM: add r0, r1, r2
            0xe12f_ff1e, // ASM: bx lr
        ],
    );
    assert!(walked.contains("uint8_t *a1"), "{walked}");
    let indexed = checked_words(
        Arch::Arm,
        &[
            0xe7d0_3001, // ASM: ldrb r3, [r0, r1]
            0xe5d0_2001, // ASM: ldrb r2, [r0, #1]
            0xe082_0003, // ASM: add r0, r2, r3
            0xe12f_ff1e, // ASM: bx lr
        ],
    );
    assert!(indexed.contains("uint8_t *a1"), "{indexed}");
}

/// A chain write shares its constant, not a type.
///
/// The slot `getenv` fills is a `char *`; the one zeroed with it is not.
#[test]
fn a_chain_write_shares_no_type() {
    let raw = concat!(
        "// signature: void f(void)\n",
        "uint64_t local_10;\n",
        "uint64_t local_8;\n",
        "\n",
        "local_10 = local_8 = 0;\n",
        "local_8 = getenv(\"HOME\");\n",
        "puts(local_8);\n",
        "sub_2000(local_10);\n",
    );
    let out = polish(raw, 64, &Packs::default());
    assert!(out.contains("char* local_8;"), "{out}");
    assert!(!out.contains("char* local_10"), "{out}");
}

/// A copy of a located global the text declares `char *` types the slot;
/// one the text declares only by its width does not.
///
/// The type comes from the copy, not from the chain that zeroed it.
#[test]
fn a_copy_of_a_char_pointer_global_types_the_slot() {
    let raw = |declared: &str| {
        [
            "// signature: void f(void)",
            "uint64_t local_10;",
            "uint64_t local_8;",
            &format!("extern {declared}optarg; // @ 0x8040"),
            "",
            "local_10 = local_8 = 0;",
            "local_8 = optarg;",
            "sub_2000(local_8);",
            "sub_2000(local_10);",
        ]
        .join("\n")
    };
    let out = polish(&raw("char *"), 64, &Packs::default());
    assert!(out.contains("char* local_8;"), "{out}");
    assert!(!out.contains("char* local_10"), "{out}");
    let untyped = polish(&raw("uint64_t "), 64, &Packs::default());
    assert!(!untyped.contains("char* local_8"), "{untyped}");
}

/// Tells whether a polished text declares `name` a pointer.
///
/// # Arguments
///
/// * `text` - The polished text.
/// * `name` - A local.
fn declares_a_pointer(text: &str, name: &str) -> bool {
    let declared = format!("* {name};");
    text.lines().any(|l| l.ends_with(&declared))
}

/// A local copied from a `FILE*` local and from a local that takes
/// `char*` from another copy stays a word.
#[test]
fn a_copy_of_a_char_pointer_copy_and_a_file_pointer_stays_a_word() {
    let raw = [
        "// signature: void f(uint64_t a1)",
        "uint64_t local_8, local_10, local_18, local_20, local_28;",
        "",
        "local_8 = g();",
        "h(&local_8);",
        "local_20 = g();",
        "local_28 = g();",
        "puts(local_20);",
        "fclose(local_28);",
        "local_10 = local_20;",
        "local_10 = local_8;",
        "local_18 = local_28;",
        "local_18 = local_10;",
    ]
    .join("\n");
    let out = polish(&raw, 64, &Packs::default());
    assert!(!declares_a_pointer(&out, "local_18"), "{out}");
}

/// Two locals a chain write fills together, one later a `char*` and the
/// other a `FILE*`, both stay words, whichever is declared first.
#[test]
fn locals_a_chain_write_fills_together_stay_words_in_any_order() {
    let [first, second] = ["local_10, local_18", "local_18, local_10"].map(|order| {
        let raw = [
            "// signature: void f(uint64_t a1)",
            &format!("uint64_t {order}, local_20, local_28;"),
            "",
            "local_20 = g();",
            "local_28 = g();",
            "puts(local_20);",
            "fclose(local_28);",
            "local_10 = local_18 = k();",
            "local_10 = local_20;",
            "local_18 = local_28;",
        ]
        .join("\n");
        polish(&raw, 64, &Packs::default())
    });
    for out in [&first, &second] {
        assert!(!declares_a_pointer(out, "local_10"), "{out}");
        assert!(!declares_a_pointer(out, "local_18"), "{out}");
    }
}

/// Polishes a function of `f(uint64_t a1)` that declares `declared`,
/// types `local_20` a `char*` through `puts`, then runs `body`.
///
/// # Arguments
///
/// * `declared` - The word locals, comma separated.
/// * `body` - The lines after.
fn polished_after_a_char_pointer(declared: &str, body: &[&str]) -> String {
    let head = [
        "// signature: void f(uint64_t a1)",
        &format!("uint64_t {declared};"),
        "",
        "local_20 = g();",
        "puts(local_20);",
    ];
    let raw: Vec<&str> = head.into_iter().chain(body.iter().copied()).collect();
    polish(&raw.join("\n"), 64, &Packs::default())
}

/// Two locals a chain write copies a `char*` into both take `char*`.
#[test]
fn locals_a_chain_write_copies_a_char_pointer_into_take_it() {
    let out = polished_after_a_char_pointer(
        "local_10, local_18, local_20",
        &[
            "local_10 = local_18 = local_20;",
            "g(local_10);",
            "g(local_18);",
        ],
    );
    assert!(out.contains("char* local_10;"), "{out}");
    assert!(out.contains("char* local_18;"), "{out}");
}

/// A local stepping a byte from a `char*` copy passes the `char*` on to
/// the local copied from it and from the source.
#[test]
fn a_stepped_copy_passes_its_char_pointer_on() {
    let out = polished_after_a_char_pointer(
        "local_10, local_18, local_20",
        &[
            "local_10 = local_20;",
            "local_10 = local_10 + 1;",
            "local_18 = local_10;",
            "local_18 = local_20;",
            "g(local_18);",
        ],
    );
    assert!(out.contains("char* local_18;"), "{out}");
}

/// Locals copied from each other and from one `char*` all take `char*`.
#[test]
fn locals_copied_in_a_cycle_from_one_char_pointer_take_it() {
    let out = polished_after_a_char_pointer(
        "local_10, local_18, local_20, local_30",
        &[
            "local_10 = local_20;",
            "local_10 = local_18;",
            "local_18 = local_10;",
            "local_30 = local_10;",
        ],
    );
    for name in ["local_10", "local_18", "local_30"] {
        assert!(out.contains(&format!("char* {name};")), "{out}");
    }
}

/// Polishes a function in which `local_10` and `local_18` are copied
/// from each other in a loop, one also from the `char*` `local_20` and
/// the other from the `FILE*` `local_28`.
///
/// # Arguments
///
/// * `declared` - The word locals after those four, comma separated.
/// * `tail` - The lines after the loop.
fn polished_copies_of_each_other(declared: &str, tail: &[&str]) -> String {
    let declared = format!("uint64_t local_10, local_18, local_20, local_28{declared};");
    let head = [
        "// signature: void f(uint64_t a1)",
        &declared,
        "",
        "local_20 = g();",
        "local_28 = g();",
        "puts(local_20);",
        "fclose(local_28);",
        "while (a1 != 0) {",
        "  local_10 = local_20;",
        "  local_10 = local_18;",
        "  local_18 = local_28;",
        "  local_18 = local_10;",
        "}",
    ];
    let raw: Vec<&str> = head.into_iter().chain(tail.iter().copied()).collect();
    polish(&raw.join("\n"), 64, &Packs::default())
}

/// Two locals copied from each other in a loop, one also from a `char*`
/// and the other from a `FILE*`, both stay words.
#[test]
fn two_locals_copied_from_each_other_stay_words() {
    let out = polished_copies_of_each_other("", &[]);
    assert!(!declares_a_pointer(&out, "local_10"), "{out}");
    assert!(!declares_a_pointer(&out, "local_18"), "{out}");
}

/// A local copied from locals whose copies disagree on their type, and
/// from a `char*`, stays a word: the disagreement passes on.
#[test]
fn a_copy_of_locals_that_disagree_stays_a_word() {
    let out = polished_copies_of_each_other(
        ", local_30",
        &[
            "local_30 = local_10;",
            "local_30 = local_20;",
            "g(local_30);",
        ],
    );
    assert!(!declares_a_pointer(&out, "local_30"), "{out}");
}

/// Locals a chain write fills together with a local whose address is
/// taken, one later a `char*` and the other a `FILE*`, both stay words,
/// in whatever order the chain names them.
#[test]
fn locals_a_chain_write_fills_beside_a_ruled_out_local_stay_words() {
    for chain in [
        "local_8 = local_10 = local_18 = k();",
        "local_10 = local_8 = local_18 = k();",
        "local_18 = local_10 = local_8 = k();",
    ] {
        let raw = [
            "// signature: void f(uint64_t a1)",
            "uint64_t local_8, local_10, local_18, local_20, local_28;",
            "",
            "local_20 = g();",
            "local_28 = g();",
            "puts(local_20);",
            "fclose(local_28);",
            chain,
            "h(&local_18);",
            "local_10 = local_20;",
            "local_8 = local_28;",
        ]
        .join("\n");
        let out = polish(&raw, 64, &Packs::default());
        assert!(!declares_a_pointer(&out, "local_10"), "{chain}\n{out}");
        assert!(!declares_a_pointer(&out, "local_8"), "{chain}\n{out}");
    }
}

/// A local copied from a local that holds an integer stays a word, though
/// its own use reads a `char*`.
#[test]
fn a_copy_of_an_integer_local_stays_a_word() {
    let raw = [
        "// signature: void f(char *a1)",
        "uint64_t local_18, local_10;",
        "",
        "local_18 = strlen(a1);",
        "local_10 = local_18;",
        "puts(local_10);",
    ]
    .join("\n");
    let out = polish(&raw, 64, &Packs::default());
    assert!(!declares_a_pointer(&out, "local_10"), "{out}");
}

/// A local stepped by a byte read from a `char*` whose address is taken
/// takes `char*`.
#[test]
fn a_stepped_copy_of_a_char_pointer_whose_address_is_taken_takes_it() {
    let raw = [
        "// signature: void f(char *a1)",
        "uint64_t local_8, local_10, local_18;",
        "",
        "local_8 = strdup(a1);",
        "h(&local_8);",
        "local_10 = local_8 + *(uint8_t*)local_18;",
        "puts(local_10);",
    ]
    .join("\n");
    let out = polish(&raw, 64, &Packs::default());
    assert!(out.contains("char* local_10;"), "{out}");
}

/// A string local gives its type to the first parameter copied into it,
/// skipping a comment and a copy into a longer name.
#[test]
fn a_string_local_retypes_its_first_parameter_copy() {
    let raw = [
        "// signature: void f(uint64_t a1, uint64_t a2, uint64_t a3)",
        "uint64_t local_8, local_80;",
        "",
        "// local_8 = a1;",
        "local_80 = a3;",
        "if (local_80 != 0) {",
        "  local_8 = a2;",
        "} else {",
        "  local_8 = a1;",
        "}",
        "puts(local_8);",
    ]
    .join("\n");
    let out = polish(&raw, 64, &Packs::default());
    assert!(
        out.contains("f(uint64_t a1, char *a2, uint64_t a3)"),
        "{out}"
    );
}

/// A local copied into a local that takes `char*` from another copy
/// takes `char*` too.
#[test]
fn a_local_copied_into_a_char_pointer_copy_takes_it() {
    let out = polished_after_a_char_pointer(
        "local_10, local_18, local_20",
        &[
            "local_18 = local_20;",
            "local_18 = local_10;",
            "local_10 = k();",
            "g(local_10);",
        ],
    );
    assert!(out.contains("char* local_10;"), "{out}");
}

/// Polishes `f(char *a1)` stepping `local_10` by `step` and handing it
/// to `puts`.
///
/// # Arguments
///
/// * `step` - The operand added to `local_10`.
fn polished_byte_step(step: &str) -> String {
    let raw = [
        "// signature: void f(char *a1)",
        "uint64_t local_10, local_18, local_20;",
        "",
        &format!("local_10 = local_10 + {step};"),
        "puts(local_10);",
    ]
    .join("\n");
    polish(&raw, 64, &Packs::default())
}

/// A local stepped by a byte it reads is a `char*`.
#[test]
fn a_local_stepped_by_a_byte_read_is_a_char_pointer() {
    let out = polished_byte_step("*(uint8_t*)local_18");
    assert!(out.contains("char* local_10;"), "{out}");
}

/// A comparison whose left side steps a `char*` by a byte read is no
/// copy of the `char*`: the local it is written to stays a word.
#[test]
fn a_comparison_of_a_stepped_char_pointer_is_no_copy() {
    let out = polished_after_a_char_pointer(
        "local_10, local_18, local_20, local_28",
        &[
            "local_10 = local_20 + *(uint8_t*)local_18 == local_28;",
            "g(local_10);",
        ],
    );
    assert!(!declares_a_pointer(&out, "local_10"), "{out}");
}

/// A local added to an expression that only starts with a byte read
/// is no pointer step: it stays a word.
#[test]
fn a_sum_starting_with_a_byte_read_is_no_step() {
    let out = polished_byte_step("*(uint8_t*)local_18 == local_20");
    assert!(!declares_a_pointer(&out, "local_10"), "{out}");
}

/// A local a `char *` parameter is added to, alone or as the last of
/// several terms, or a literal holding a `;`, is the index: the sum is
/// the `char*`, and the local stays a word.
#[test]
fn an_index_added_to_a_pointer_stays_a_word() {
    for added in ["a1", "1 + a1", "\"a; b\""] {
        let raw = [
            "// signature: void f(char *a1)",
            "uint64_t local_10, local_18;",
            "",
            "local_10 = k();",
            &format!("local_18 = local_10 + {added};"),
            "puts(local_18);",
        ]
        .join("\n");
        let out = polish(&raw, 64, &Packs::default());
        assert!(!declares_a_pointer(&out, "local_10"), "{out}");
        assert!(out.contains("char* local_18;"), "{out}");
    }
}

/// A local added to a copy of a `char *` parameter that is stepped first
/// is the index: the sum is the `char*`, and the local stays a word.
#[test]
fn an_index_added_to_a_stepped_pointer_stays_a_word() {
    let raw = [
        "// signature: void f(char *a1)",
        "uint64_t local_10, local_18, local_20;",
        "",
        "local_20 = a1;",
        "local_20 += 1;",
        "local_10 = k();",
        "local_18 = local_10 + local_20;",
        "puts(local_18);",
    ]
    .join("\n");
    let out = polish(&raw, 64, &Packs::default());
    assert!(!declares_a_pointer(&out, "local_10"), "{out}");
    assert!(out.contains("char* local_18;"), "{out}");
}

/// A sum of an index and a `char *` parameter takes its type from the
/// parameter when another of its writes steps from an untyped local.
#[test]
fn a_sum_takes_the_pointer_and_not_the_index() {
    let raw = [
        "// signature: void f(char *a1)",
        "uint64_t local_10, local_18, local_20;",
        "",
        "local_10 = k();",
        "local_20 = k();",
        "local_18 = local_20 + 1;",
        "local_18 = local_10 + a1;",
        "g(local_18);",
    ]
    .join("\n");
    let out = polish(&raw, 64, &Packs::default());
    assert!(!declares_a_pointer(&out, "local_10"), "{out}");
    assert!(out.contains("char* local_18;"), "{out}");
}

/// A `char*` parameter's sum types the local it is written to; a value
/// that compares or masks the sum, or subtracts from it a word that may be
/// a pointer, leaves it a word.
#[test]
fn a_sum_from_a_char_pointer_types_its_local_only_when_whole() {
    for (a2, value, declared) in [
        ("uint64_t", "a1 + 1", "char* local_18;"),
        ("uint64_t", "a1 + a2 * 4", "char* local_18;"),
        ("uint64_t", "a1 + a2 - 1", "char* local_18;"),
        ("uint64_t", "a1 + 4 - a2", "uint64_t local_18;"),
        ("uint32_t", "a1 + 4 - a2", "char* local_18;"),
        ("uint64_t", "a1 + 1 == a2", "uint64_t local_18;"),
        ("uint64_t", "a1 + 1 < a2", "uint64_t local_18;"),
        ("uint64_t", "a1 + 1 & 7", "uint64_t local_18;"),
    ] {
        let signature = format!("// signature: void f(char *a1, {a2} a2)");
        let raw = [
            signature.as_str(),
            "uint64_t local_18;",
            "",
            &format!("local_18 = {value};"),
            "g(local_18);",
        ]
        .join("\n");
        let out = polish(&raw, 64, &Packs::default());
        assert!(out.contains(declared), "{a2} {value}\n{out}");
    }
}

/// A scenario's text keeps the wide parameter the plain decompile keeps:
/// it is polished from the same decompilation, machine facts included.
#[test]
fn a_scenario_keeps_the_wide_parameter() {
    let p = sysv(&spilled_store(&[
        0x48, 0x89, 0x75, 0xf0, // ASM: mov [rbp-0x10], rsi
        0x48, 0x8b, 0x45, 0xf0, // ASM: mov rax, [rbp-0x10]
    ]));
    let a = Analysis::compute(&p);
    let text = decompile_scenario(&p, &a, &Overlay::default(), ENTRY, &[]).unwrap_or_default();
    assert!(text.contains("uint64_t a2"), "{text}");
}

/// A declared `void *` read through an unstepped copy at two byte offsets
/// points at fields: it stays `void *`.
#[test]
fn a_void_pointer_read_through_an_unstepped_copy_stays_void() {
    let raw = concat!(
        "// signature: uint32_t f(void *a1)\n",
        "uint64_t local_10;\n",
        "\n",
        "local_10 = a1;\n",
        "return *(uint8_t*)(local_10 + 4) + *(uint8_t*)(local_10 + 8);\n",
    );
    let out = polish(raw, 64, &Packs::default());
    assert!(out.contains("void *a1"), "{out}");
    assert!(!out.contains("uint8_t *a1"), "{out}");
}

/// A copy stepped by its load's width walks elements of that width; one
/// stepped by another amount, or read only away from where it points,
/// shows no element: `void *`.
#[test]
fn a_stepped_copy_names_its_element_only_when_the_step_fits() {
    let walk = |load: &str, step: &str| {
        let raw = [
            "// signature: uint64_t f(uint64_t a1)",
            "uint64_t local_10;",
            "",
            "local_10 = a1;",
            &format!("while ({load} != 0) {{"),
            &format!("  local_10 += {step};"),
            "}",
            "return local_10;",
        ]
        .join("\n");
        polish(&raw, 64, &Packs::default())
    };
    let fits = walk("*(uint16_t*)local_10", "2");
    assert!(fits.contains("uint16_t *a1"), "{fits}");
    let wider = walk("*(uint16_t*)local_10", "4");
    assert!(wider.contains("void *a1"), "{wider}");
    let away = walk("*(uint8_t*)(local_10 + 5)", "1");
    assert!(away.contains("void *a1"), "{away}");
}

/// A string walk that reads the next byte and then steps onto it reads
/// where its step lands: the parameter is a byte pointer.
#[test]
fn a_copy_read_where_its_step_lands_walks_bytes() {
    let raw = concat!(
        "// signature: uint32_t f(uint64_t a1)\n",
        "uint64_t var3;\n",
        "uint8_t var1;\n",
        "\n",
        "var1 = *(uint8_t*)a1;\n",
        "var3 = a1;\n",
        "while (var1 != 0) {\n",
        "  var1 = *(uint8_t*)(var3 + 1);\n",
        "  var3 += 1;\n",
        "}\n",
        "return var1;\n",
    );
    let out = polish(raw, 64, &Packs::default());
    assert!(out.contains("uint8_t *a1"), "{out}");
}

/// Byte stores through a copy stepped by 2 on one path and by 1 on
/// another walk bytes: every step is a whole number of them.
#[test]
fn byte_stores_through_unequal_steps_walk_bytes() {
    let raw = concat!(
        "// signature: void f(uint64_t a1, uint32_t a2)\n",
        "uint64_t local_8;\n",
        "\n",
        "local_8 = a1;\n",
        "if (a2 != 0) {\n",
        "  *(uint8_t*)local_8 = 77;\n",
        "  *(uint8_t*)(local_8 + 1) = 45;\n",
        "  local_8 += 2;\n",
        "}\n",
        "*(uint8_t*)local_8 = 94;\n",
        "local_8 += 1;\n",
        "*(uint8_t*)local_8 = 0;\n",
    );
    let out = polish(raw, 64, &Packs::default());
    assert!(out.contains("uint8_t *a1"), "{out}");
}

/// A `for` header's step is a step like a body line's: two-byte loads
/// stepped by 4 there name no element, and bytes stepped by 1 there walk.
#[test]
fn a_for_header_step_counts_as_a_step() {
    let walk = |init: &str, head: &str| {
        let raw = [
            "// signature: uint64_t f(uint64_t a1)",
            "uint64_t p;",
            "",
            init,
            &format!("for ({head}) {{"),
            "}",
            "return p;",
        ]
        .join("\n");
        polish(&raw, 64, &Packs::default())
    };
    let wider = walk("p = a1;", "; *(uint16_t*)p != 0; p += 4");
    assert!(wider.contains("void *a1"), "{wider}");
    let bytes = walk(
        "p = a1;",
        "; *(uint8_t*)p != 0 && *(uint8_t*)(p + 1) != 0; p += 1",
    );
    assert!(bytes.contains("uint8_t *a1"), "{bytes}");
    let header_copy = walk(
        "",
        "p = a1; *(uint8_t*)p != 0 && *(uint8_t*)(p + 1) != 0; p += 1",
    );
    assert!(header_copy.contains("uint8_t *a1"), "{header_copy}");
}

/// Repeated loop headers copy each parameter into the same variable.
/// A write after the loops disqualifies only the copy it overwrites.
#[test]
fn repeated_header_copies_check_writes_after_the_last_loop() {
    let pair = concat!(
        "for (p = a1; *(uint8_t*)p != 0; p += 1) {\n}\n",
        "for (q = a2; *(uint8_t*)q != 0; q += 1) {\n}\n",
    );
    let raw = format!(
        "// signature: uint64_t f(uint64_t a1, uint64_t a2)\nuint64_t p, q;\n\n{pair}{pair}p = 0;\nreturn q;\n"
    );
    let out = polish(&raw, 64, &Packs::default());
    assert!(out.contains("f(uint64_t a1, uint8_t *a2)"), "{out}");
}

/// A copy stepped back by one and read one byte back reads where its step
/// lands: a backward string walk is a byte pointer.
#[test]
fn a_backward_step_lands_on_its_read() {
    let raw = concat!(
        "// signature: uint64_t f(uint64_t a1)\n",
        "uint64_t p;\n",
        "\n",
        "p = a1;\n",
        "while (*(uint8_t*)(p - 1) != 0) {\n",
        "  p -= 1;\n",
        "}\n",
        "return p;\n",
    );
    let out = polish(raw, 64, &Packs::default());
    assert!(out.contains("uint8_t *a1"), "{out}");
}

/// The callee at `ENTRY + 0x20` of [`call_site_image`]: it stores the low
/// half of its second parameter to a field of its first and returns.
const CALLEE: u64 = ENTRY + 0x20;

/// Returns an image of one or two callers of [`CALLEE`].
///
/// The callers at [`ENTRY`] and `ENTRY + 0x10` run their setup, then call
/// [`CALLEE`], which stores `esi` to `[rdi+4]`.
///
/// # Arguments
///
/// * `first` - The setup of the first caller, 3 bytes.
/// * `second` - The setup of the second caller, 3 bytes, or `None` for
///   one caller only.
fn call_site_image(first: [u8; 3], second: Option<[u8; 3]>) -> Program {
    let mut code = first.to_vec();
    code.extend_from_slice(&[0xe8, 0x18, 0x00, 0x00, 0x00, 0xc3]); // ASM: call CALLEE; ret
    code.resize(0x10, 0xcc);
    if let Some(s) = second {
        code.extend_from_slice(&s);
        code.extend_from_slice(&[0xe8, 0x08, 0x00, 0x00, 0x00, 0xc3]); // ASM: call CALLEE; ret
    }
    code.resize(0x20, 0xcc);
    code.extend_from_slice(&[
        0x89, 0x77, 0x04, // ASM: mov [rdi+0x4], esi
        0xc3, // ASM: ret
    ]);
    let mut p = sysv(&code);
    p.symbols = [
        ("first", ENTRY),
        ("second", ENTRY + 0x10),
        ("callee", CALLEE),
    ]
    .map(|(name, addr)| Symbol {
        name: name.to_owned(),
        addr,
        kind: SymbolKind::Local,
    })
    .to_vec();
    p
}

/// A caller's sign extension keeps the callee's parameter 64 bits wide.
///
/// The callee reads only the low half; a caller passing a 32-bit value says
/// nothing, and one such caller vetoes another's extension.
#[test]
fn a_callers_sign_extension_keeps_the_parameter_wide() {
    let movsxd = [0x48, 0x63, 0xf0]; // ASM: movsxd rsi, eax
    let narrow = [0x89, 0xc6, 0x90]; // ASM: mov esi, eax; nop
    let wide = checked_at(&call_site_image(movsxd, None), CALLEE);
    assert!(wide.contains("uint64_t a2"), "{wide}");
    assert!(wide.contains("*(uint32_t*)(a1 + 4) = a2;"), "{wide}");
    runs_agree(&call_site_image(movsxd, None), CALLEE);
    let plain = checked_at(&call_site_image(narrow, None), CALLEE);
    assert!(plain.contains("uint32_t a2"), "{plain}");
    let mixed = checked_at(&call_site_image(movsxd, Some(narrow)), CALLEE);
    assert!(mixed.contains("uint32_t a2"), "{mixed}");
}

/// Returns an x64 image with each part's bytes at its offset from
/// [`ENTRY`], every part named as a function.
///
/// # Arguments
///
/// * `parts` - Each part's offset and bytes, in order.
/// * `format` - The convention's format: System V for ELF, Windows for PE.
fn layout(parts: &[(u64, &[u8])], format: BinaryFormat) -> Program {
    let mut code = Vec::new();
    for &(at, bytes) in parts {
        code.resize(usize::try_from(at).unwrap_or(0), 0xcc);
        code.extend_from_slice(bytes);
    }
    let mut p = program64(&code);
    p.format = format;
    p.symbols = parts
        .iter()
        .enumerate()
        .map(|(k, &(at, _))| Symbol {
            name: format!("part{k}"),
            addr: ENTRY + at,
            kind: SymbolKind::Local,
        })
        .collect();
    p
}

/// The callee's own four-byte home spill outweighs a caller's sign
/// extension: the callee is the one that says what it keeps.
#[test]
fn the_callees_narrow_spill_outweighs_a_callers_widening() {
    let p = layout(
        &[
            (0, &[0x48, 0x63, 0xf0, 0xe8, 0x18, 0x00, 0x00, 0x00, 0xc3]), // ASM: movsxd rsi, eax; call +0x20; ret
            (
                0x20,
                &[
                    0x55, // ASM: push rbp
                    0x48, 0x89, 0xe5, // ASM: mov rbp, rsp
                    0x48, 0x89, 0x7d, 0xf8, // ASM: mov [rbp-0x8], rdi
                    0x89, 0x75, 0xe4, // ASM: mov [rbp-0x1c], esi
                    0xe8, 0x10, 0x00, 0x00, 0x00, // ASM: call +0x40
                    0x8b, 0x45, 0xe4, // ASM: mov eax, [rbp-0x1c]
                    0x48, 0x8b, 0x55, 0xf8, // ASM: mov rdx, [rbp-0x8]
                    0x89, 0x42, 0x04, // ASM: mov [rdx+0x4], eax
                    0x5d, // ASM: pop rbp
                    0xc3, // ASM: ret
                ],
            ),
            (0x40, &[0xc3]), // ASM: ret
        ],
        BinaryFormat::Elf,
    );
    let text = checked_at(&p, CALLEE);
    assert!(text.contains("uint32_t a2"), "{text}");
}

/// A call that writes the argument register any way but a constant, here
/// as the second operand of `xchg`, vetoes another call's widening.
#[test]
fn an_xchg_into_the_argument_register_vetoes_a_widening() {
    let xchg = [0x87, 0xf0, 0x90]; // ASM: xchg eax, esi; nop
    let text = checked_at(&call_site_image([0x48, 0x63, 0xf0], Some(xchg)), CALLEE); // ASM: movsxd rsi, eax
    assert!(text.contains("uint32_t a2"), "{text}");
}

/// Near misses: a 32-bit sign extension widens nothing; a call or a branch
/// target between the extension and the call hides it; the Windows
/// convention's `rdx` is read the same way.
#[test]
fn a_callers_widening_needs_the_whole_register_right_before_the_call() {
    let movsx32 = checked_at(&call_site_image([0x0f, 0xbe, 0xf0], None), CALLEE); // ASM: movsx esi, al
    assert!(movsx32.contains("uint32_t a2"), "{movsx32}");
    let store = [0x89, 0x77, 0x04, 0xc3]; // ASM: mov [rdi+0x4], esi; ret
    let call_between = layout(
        &[
            (
                0,
                &[
                    0x48, 0x63, 0xf0, 0xe8, 0x28, 0x00, 0x00, 0x00, 0xe8, 0x13, 0x00, 0x00, 0x00,
                    0xc3,
                ],
            ), // ASM: movsxd rsi, eax; call +0x30; call +0x20; ret
            (0x20, &store),
            (0x30, &[0xc3]), // ASM: ret
        ],
        BinaryFormat::Elf,
    );
    let between = checked_at(&call_between, CALLEE);
    assert!(between.contains("uint32_t a2"), "{between}");
    let branch_target = layout(
        &[
            (
                0,
                &[
                    0x48, 0x63, 0xf0, 0x85, 0xc9, 0x74, 0x00, 0xe8, 0x14, 0x00, 0x00, 0x00, 0xc3,
                ],
            ), // ASM: movsxd rsi, eax; test ecx, ecx; je +0; call +0x20; ret
            (0x20, &store),
        ],
        BinaryFormat::Elf,
    );
    let target = checked_at(&branch_target, CALLEE);
    assert!(target.contains("uint32_t a2"), "{target}");
    let windows = layout(
        &[
            (0, &[0x48, 0x63, 0xd0, 0xe8, 0x18, 0x00, 0x00, 0x00, 0xc3]), // ASM: movsxd rdx, eax; call +0x20; ret
            (0x20, &[0x89, 0x51, 0x04, 0xc3]), // ASM: mov [rcx+0x4], edx; ret
        ],
        BinaryFormat::Pe,
    );
    let win = checked_at(&windows, CALLEE);
    assert!(win.contains("uint64_t a2"), "{win}");
}

/// One call can read many locals at both widths. Dropping every wide
/// argument in the first round still leaves each cast argument narrow.
#[test]
fn shared_arguments_keep_their_own_widths() {
    let raw = concat!(
        "// signature: void f(void)\n",
        "uint64_t var1, var2, var3, var4;\n\n",
        "consume(var1, var2, (uint32_t)var3, (uint32_t)var4);\n",
    );
    let text = polish(raw, 64, &Packs::default());
    assert!(text.contains("uint64_t var1, var2;"), "{text}");
    assert!(text.contains("uint32_t var3, var4;"), "{text}");
}

/// Only a consecutive save area longer than one spill pair suggests
/// variable arguments. Storing parameters to an output buffer does not.
#[test]
fn an_arm64_argument_save_area_agrees_with_the_emulator() {
    for (first, last, variadic) in [
        (0xd503_201f, 0xa901_1fe6, false), // ASM: nop; stp x6,x7,[sp,#16]
        (0xa900_1404, 0xa901_1c06, false), // ASM: stp x4,x5,[x0]; stp x6,x7,[x0,#16]
        (0xa900_17e4, 0xa902_1fe6, false), // ASM: stp x4,x5,[sp]; stp x6,x7,[sp,#32]
        (0xa900_17e4, 0xa901_1fe6, true),  // ASM: stp x4,x5,[sp]; stp x6,x7,[sp,#16]
    ] {
        let text = checked_words(
            Arch::Arm64,
            &[
                0xd100_c3ff, // ASM: sub sp,sp,#48
                first,
                last,
                0x9100_c3ff, // ASM: add sp,sp,#48
                0xd65f_03c0, // ASM: ret
            ],
        );
        assert!(!text.is_empty());
        assert_eq!(text.contains("..."), variadic, "{text}");
    }
}

/// Field evidence names both locals without changing a note or a string.
#[test]
fn naming_locals_preserves_header_notes_and_literals() {
    let text = concat!(
        "// signature: uint64_t f(uint64_t a1)\n",
        "// note: var1 and var2\n",
        "uint64_t var1, var2;\n\n",
        "var1 = a1->count;\n",
        "var2 = a1->limit;\n",
        "log_pair(var1, var2, \"var1 and var2\");\n",
        "return var1 + var2;\n"
    );
    let out = polish(text, 64, &Packs::default());
    assert!(out.contains("// note: var1 and var2\n"), "{out}");
    assert!(out.contains("count, limit;"), "{out}");
    assert!(
        out.contains("log_pair(count, limit, \"var1 and var2\");"),
        "{out}"
    );
}

/// Reversed operands of a load survive when the layout cannot name its cast.
#[test]
fn an_unmatched_cast_keeps_the_order_of_its_address() {
    let text = concat!(
        "// signature: uint64_t f(uint64_t a1)\n\n",
        "read_pair(*(char*)(8 + a1), *(uint32_t*)(8 + a1));\n",
        "return *(uint64_t*)(a1 + 0x10) + *(uint64_t*)a1;\n"
    );
    let out = polish(text, 64, &Packs::default());
    assert!(out.contains("*(char*)(8 + a1)"), "{out}");
    assert!(out.contains("a1->field_0x8"), "{out}");
}
