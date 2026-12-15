//! Windows' fast fail, `int 0x29`: how the text writes it and where it
//! ends a path.

use super::*;

/// The entry the images below are decompiled at.
const FAST_FAIL_ENTRY: u64 = 0x1_4000_1000;

/// A loop that fast-fails on a pending status, then calls through `rax`.
///
/// `loop: call [read_status]; cmp eax, 0x103; jne ok; call
/// [write_message]; call [drop_result]; mov ecx, 7; int 0x29; ok: test
/// eax, eax; jns done; call [error_code]; cmp qword [g], 0; je regs; call
/// [set_hook]; regs: call rax` four times, `test al, al; jne loop; done:
/// ret`, the shape of a Windows read whose pending arm fast-fails, with the
/// global `g` in writable data so its test stays a branch.
fn fast_fail_loop() -> borer_engine::program::Program {
    let code = [
        0x48, 0x83, 0xec, 0x28, // ASM: sub rsp, 0x28
        0xff, 0x15, 0xf6, 0x0f, 0x00, 0x00, // ASM: call [0x140002000]
        0x3d, 0x03, 0x01, 0x00, 0x00, // ASM: cmp eax, 0x103
        0x75, 0x13, // ASM: jne 0x140001024
        0xff, 0x15, 0xf1, 0x0f, 0x00, 0x00, // ASM: call [0x140002008]
        0xff, 0x15, 0xf3, 0x0f, 0x00, 0x00, // ASM: call [0x140002010]
        0xb9, 0x07, 0x00, 0x00, 0x00, // ASM: mov ecx, 7
        0xcd, 0x29, // ASM: int 0x29
        0x85, 0xc0, // ASM: test eax, eax
        0x79, 0x22, // ASM: jns 0x14000104a
        0xff, 0x15, 0xea, 0x0f, 0x00, 0x00, // ASM: call [0x140002018]
        0x48, 0x83, 0x3d, 0xf2, 0x0f, 0x00, 0x00, 0x00, // ASM: cmp qword [0x140002028], 0
        0x74, 0x06, // ASM: je 0x14000103e
        0xff, 0x15, 0xe2, 0x0f, 0x00, 0x00, // ASM: call [0x140002020]
        0xff, 0xd0, // ASM: call rax
        0xff, 0xd0, // ASM: call rax
        0xff, 0xd0, // ASM: call rax
        0xff, 0xd0, // ASM: call rax
        0x84, 0xc0, // ASM: test al, al
        0x75, 0xba, // ASM: jne 0x140001004
        0x48, 0x83, 0xc4, 0x28, // ASM: add rsp, 0x28
        0xc3, // ASM: ret
    ];
    let mut p = program64_with_imports(
        &code,
        &[0; 0x30],
        &[
            (0x1_4000_2000, "io.dll!read_status"),
            (0x1_4000_2008, "io.dll!write_message"),
            (0x1_4000_2010, "io.dll!drop_result"),
            (0x1_4000_2018, "io.dll!error_code"),
            (0x1_4000_2020, "io.dll!set_hook"),
        ],
    );
    p.sections[1].writable = true;
    p
}

/// `int 0x29` on Windows is a fast fail: the text writes it with the code
/// `ecx` holds, and ends the arm there as the graph does, so the structure
/// agrees.
#[test]
fn a_fast_fail_ends_its_path() {
    use borer_engine::analysis::decompile::traces::{Structure, check_structure};
    let p = fast_fail_loop();
    let text = decompiled(&p, FAST_FAIL_ENTRY);
    assert!(text.lines().any(|l| l.trim() == "__fastfail(7);"), "{text}");
    assert!(!text.contains("__interrupt("), "{text}");
    let a = Analysis::compute(&p);
    assert_eq!(
        check_structure(&p, &a, &Overlay::default(), FAST_FAIL_ENTRY, &text),
        Structure::Agrees,
        "{text}"
    );
}

/// Returns the argument of the text's fast fail.
///
/// # Arguments
///
/// * `text` - The pseudo-C.
///
/// # Returns
///
/// The text between the parentheses of the first `__fastfail(...);` line,
/// or `None` when there is none.
fn fast_fail_argument(text: &str) -> Option<&str> {
    text.lines()
        .find_map(|l| l.trim().strip_prefix("__fastfail(")?.strip_suffix(");"))
}

/// Returns the signature line of a decompiled function.
///
/// # Arguments
///
/// * `text` - The pseudo-C.
///
/// # Returns
///
/// The `// signature: ` line, empty when there is none.
fn signature(text: &str) -> &str {
    text.lines()
        .find(|l| l.starts_with("// signature: "))
        .unwrap_or("")
}

/// A fast fail's code a call returned is the call itself, passed
/// straight on: the text calls `get_code` once, inside the fast fail, and
/// reads no variable it never set.
///
/// `call [get_code]; mov ecx, eax; int 0x29` prints
/// `__fastfail(get_code());`, not the register the result came back in,
/// a variable or a second call.
#[test]
fn a_fast_fail_code_from_a_call_stays_set() {
    use borer_engine::analysis::decompile::{decompile_named, unset_reads};
    let code = [
        0x48, 0x83, 0xec, 0x28, // ASM: sub rsp, 0x28
        0xff, 0x15, 0xf6, 0x0f, 0x00, 0x00, // ASM: call [0x140002000]
        0x89, 0xc1, // ASM: mov ecx, eax
        0xcd, 0x29, // ASM: int 0x29
    ];
    let p = program64_with_imports(&code, &[0; 8], &[(0x1_4000_2000, "err.dll!get_code")]);
    let a = Analysis::compute(&p);
    let o = Overlay::default();
    let text = decompile_named(&p, &a, &o, FAST_FAIL_ENTRY).unwrap_or_default();
    assert_eq!(fast_fail_argument(&text), Some("get_code()"), "{text}");
    assert_eq!(text.matches("get_code(").count(), 1, "{text}");
    assert_eq!(
        unset_reads(&p, &a, &o, FAST_FAIL_ENTRY, &text),
        Ok(Vec::new()),
        "{text}"
    );
}

/// Asserts the code a fast fail is passed is the value loaded into `ecx`
/// before a store, not the parameter the load overwrote nor the field
/// read again after a store to it.
///
/// `mov rbx, rcx; mov ecx, [rbx+0x10]; mov dword [rbx+field], 1; int
/// 0x29`. The fast fail is passed a variable set to the load of `a1`'s
/// field at 0x10 before the store, or the load itself where the store
/// hits another field.
///
/// # Arguments
///
/// * `field` - The offset the store writes, its one displacement byte.
fn assert_passes_the_load(field: u8) {
    let p = program64(&[
        0x48, 0x89, 0xcb, // ASM: mov rbx, rcx
        0x8b, 0x4b, 0x10, // ASM: mov ecx, [rbx+0x10]
        0xc7, 0x43, field, 0x01, 0x00, 0x00, 0x00, // ASM: mov dword [rbx+field], 1
        0xcd, 0x29, // ASM: int 0x29
    ]);
    let text = decompiled(&p, FAST_FAIL_ENTRY);
    let lines: Vec<&str> = text.lines().map(str::trim).collect();
    let argument = fast_fail_argument(&text).unwrap_or("");
    let set = format!("{argument} = ");
    let load = lines
        .iter()
        .position(|l| l.starts_with(&set) && l.contains("a1") && l.contains("0x10"));
    let store_offset = format!("{field:#x}");
    let store = lines
        .iter()
        .position(|l| l.contains("a1") && l.contains(&store_offset) && l.ends_with(" = 1;"));
    let fail = lines.iter().position(|l| l.starts_with("__fastfail("));
    assert!(store.is_some() && store < fail, "{text}");
    match load {
        Some(_) => assert!(load < store, "{text}"),
        None => assert!(field != 0x10 && argument.contains("0x10"), "{text}"),
    }
    assert!(!argument.contains("rcx"), "{text}");
}

/// A fast fail's code loaded before a store to the same field is the
/// load ([`assert_passes_the_load`]).
#[test]
fn a_fast_fail_code_loaded_before_a_store_is_the_load() {
    assert_passes_the_load(0x10);
}

/// A fast fail's code loaded before a store to another field of the same
/// object is the load too ([`assert_passes_the_load`]).
#[test]
fn a_fast_fail_code_loaded_before_another_field_store_is_the_load() {
    assert_passes_the_load(0x14);
}

/// A function that only fast-fails takes the code as its one parameter:
/// the fast fail reads `ecx`, which the instruction does not name.
///
/// `int 0x29`.
#[test]
fn a_fast_fail_reads_its_code_as_a_parameter() {
    let p = program64(&[
        0xcd, 0x29, // ASM: int 0x29
    ]);
    let text = decompiled(&p, FAST_FAIL_ENTRY);
    assert!(signature(&text).contains(" a1)"), "{text}");
    assert!(!signature(&text).contains(" a2"), "{text}");
    assert!(
        text.lines().any(|l| l.trim() == "__fastfail(a1);"),
        "{text}"
    );
}

/// The address the fixtures below export a callee of the entry at.
const CALLEE: u64 = 0x1_4000_1010;

/// Decompiles the entry of a 64-bit image of `code` that exports [`CALLEE`]
/// under `name`.
///
/// # Arguments
///
/// * `code` - The bytes of `.text`, the callee's at offset 0x10.
/// * `name` - The name the export gives the callee.
///
/// # Returns
///
/// The entry's pseudo-C.
fn decompiled_with_export(code: &[u8], name: &str) -> String {
    use borer_engine::program::{Symbol, SymbolKind};
    let mut p = program64(code);
    p.symbols.push(Symbol {
        name: name.to_owned(),
        addr: CALLEE,
        kind: SymbolKind::Export,
    });
    decompiled(&p, FAST_FAIL_ENTRY)
}

/// Decompiles `f` at the entry, whose first bytes hand on to `fail` at
/// [`CALLEE`], an exported function that fast-fails with the code its
/// caller passes: `sub rsp, 0x28; int 0x29`.
///
/// # Arguments
///
/// * `head` - The bytes of `f`, which call or jump to [`CALLEE`].
///
/// # Returns
///
/// The pseudo-C of `f`.
fn hands_on_to_a_fast_fail(head: &[u8]) -> String {
    let code = with_callee(
        head,
        &[
            0x48, 0x83, 0xec, 0x28, // ASM: sub rsp, 0x28
            0xcd, 0x29, // ASM: int 0x29
        ],
    );
    decompiled_with_export(&code, "fail")
}

/// Returns `head` padded with `int3` to 0x10 bytes, then `callee`.
///
/// # Arguments
///
/// * `head` - The caller's bytes, at most 0x10.
/// * `callee` - The callee's bytes, at offset 0x10.
fn with_callee(head: &[u8], callee: &[u8]) -> Vec<u8> {
    let mut code = head.to_vec();
    code.resize(0x10, 0xcc);
    code.extend_from_slice(callee);
    code
}

/// A function that calls one whose fast fail reads `ecx` it never wrote
/// passes the code on: it takes it as its own parameter.
///
/// `f: sub rsp, 0x28; call fail`.
#[test]
fn a_call_to_a_fast_fail_takes_its_code() {
    let text = hands_on_to_a_fast_fail(&[
        0x48, 0x83, 0xec, 0x28, // ASM: sub rsp, 0x28
        0xe8, 0x07, 0x00, 0x00, 0x00, // ASM: call 0x140001010
    ]);
    assert!(signature(&text).contains(" a1)"), "{text}");
}

/// A wrapper that jumps on to a function that fast-fails takes the code
/// that function reads.
///
/// `f: jmp fail`.
#[test]
fn a_jump_to_a_fast_fail_takes_its_code() {
    let text = hands_on_to_a_fast_fail(&[
        0xe9, 0x0b, 0x00, 0x00, 0x00, // ASM: jmp 0x140001010
    ]);
    assert!(signature(&text).contains(" a1)"), "{text}");
}

/// A 32-bit function that only fast-fails takes the code in `ecx` as a
/// fastcall argument: the fast fail's read of `ecx` is no `this`.
///
/// `int 0x29`.
#[test]
fn a_32_bit_fast_fail_code_is_no_this() {
    let p = program32(&[
        0xcd, 0x29, // ASM: int 0x29
    ]);
    let text = decompiled(&p, 0x40_1000);
    assert_eq!(fast_fail_argument(&text), Some("a1"), "{text}");
    assert!(!text.contains("this"), "{text}");
}

/// A home slot spill of `ecx` is no 32-bit witness when a fast fail in
/// another block reads `ecx` too: the parameter keeps the word type.
///
/// `mov [rsp+8], ecx; test eax, eax; je fail; ret; fail: int 0x29`. Were
/// the fast fail's read missed, the spill alone would type `a1` as
/// `uint32_t`.
#[test]
fn a_fast_fail_read_is_no_narrow_spill() {
    let p = program64(&[
        0x89, 0x4c, 0x24, 0x08, // ASM: mov [rsp+8], ecx
        0x85, 0xc0, // ASM: test eax, eax
        0x74, 0x01, // ASM: je 0x140001009
        0xc3, // ASM: ret
        0xcd, 0x29, // ASM: int 0x29
    ]);
    let text = decompiled(&p, FAST_FAIL_ENTRY);
    assert!(signature(&text).contains("(uint64_t a1)"), "{text}");
}

/// Asserts a call to a callee exported as `name` is no fast fail: the
/// text runs on past it to the caller's `return 1;`.
///
/// `mov ecx, 7; call g; mov eax, 1; ret`, with `g` (`ret`) exported as
/// `name`.
///
/// # Arguments
///
/// * `name` - The export's name, which spells a fast fail.
///
/// # Returns
///
/// The caller's pseudo-C.
fn runs_past_a_callee_named(name: &str) -> String {
    let code = [
        0xb9, 0x07, 0x00, 0x00, 0x00, // ASM: mov ecx, 7
        0xe8, 0x06, 0x00, 0x00, 0x00, // ASM: call 0x140001010
        0xb8, 0x01, 0x00, 0x00, 0x00, // ASM: mov eax, 1
        0xc3, // ASM: ret
        0xc3, // ASM: ret
    ];
    let text = decompiled_with_export(&code, name);
    assert!(text.lines().any(|l| l.trim() == "return 1;"), "{text}");
    assert!(
        !text.lines().any(|l| l.trim().starts_with("__fastfail(")),
        "{text}"
    );
    text
}

/// A callee the binary names `__fastfail` prints renamed
/// ([`runs_past_a_callee_named`]).
#[test]
fn a_callee_named_like_a_fast_fail_is_renamed() {
    let text = runs_past_a_callee_named("__fastfail");
    assert!(text.contains("__fastfail_("), "{text}");
}

/// A callee named `__fastfail` after a space prints renamed too
/// ([`runs_past_a_callee_named`]).
#[test]
fn a_callee_named_like_a_fast_fail_after_a_space_is_renamed() {
    let text = runs_past_a_callee_named(" __fastfail");
    assert!(text.contains("__fastfail_("), "{text}");
}

/// A store to a global named `__fastfail(0)` prints renamed, so it is no
/// fast fail and the text runs on past it to `return 2;`.
///
/// `mov dword [rip+g], 1; mov eax, 2; ret` with the data symbol
/// `__fastfail(0)` at `0x140003000`.
#[test]
fn a_global_named_like_a_fast_fail_is_renamed() {
    let code = [
        0xc7, 0x05, 0xf6, 0x1f, 0x00, 0x00, 0x01, 0x00, 0x00,
        0x00, // ASM: mov dword [rip+0x1ff6], 1
        0xb8, 0x02, 0x00, 0x00, 0x00, // ASM: mov eax, 2
        0xc3, // ASM: ret
    ];
    let p = program64_with_globals(&code, false, &[("__fastfail(0)", 0x1_4000_3000)]);
    let text = decompiled(&p, FAST_FAIL_ENTRY);
    assert!(
        text.lines().any(|l| l.trim() == "__fastfail_(0) = 1;"),
        "{text}"
    );
    assert!(text.lines().any(|l| l.trim() == "return 2;"), "{text}");
}

/// A function that hands on to a fast fail of one instruction takes its
/// code, and passes it: `fail`'s lone `int 0x29` reads `ecx` for both.
///
/// `f: sub rsp, 0x28; call fail`, `fail: int 0x29`.
#[test]
fn a_call_to_a_lone_fast_fail_passes_its_code() {
    let code = with_callee(
        &[
            0x48, 0x83, 0xec, 0x28, // ASM: sub rsp, 0x28
            0xe8, 0x07, 0x00, 0x00, 0x00, // ASM: call 0x140001010
        ],
        &[
            0xcd, 0x29, // ASM: int 0x29
        ],
    );
    let text = decompiled_with_export(&code, "fail");
    assert!(signature(&text).contains(" a1)"), "{text}");
    assert!(text.lines().any(|l| l.trim() == "fail(a1);"), "{text}");
}

/// Decompiles a 32-bit wrapper, `jmp callee`, whose callee at 0x401010 is
/// exported as `name`.
///
/// # Arguments
///
/// * `callee` - The callee's bytes.
/// * `name` - The callee's export name.
///
/// # Returns
///
/// The wrapper's pseudo-C.
fn jumps_on_32(callee: &[u8], name: &str) -> String {
    use borer_engine::program::{Symbol, SymbolKind};
    let mut p = program32(&with_callee(
        &[
            0xeb, 0x0e, // ASM: jmp 0x401010
        ],
        callee,
    ));
    p.symbols.push(Symbol {
        name: name.to_owned(),
        addr: 0x40_1010,
        kind: SymbolKind::Export,
    });
    decompiled(&p, 0x40_1000)
}

/// A 32-bit wrapper that jumps on to a method whose error path fast-fails
/// stays a thiscall and passes `this`: the method reads `ecx` as `this`
/// before its fast fail sets the code.
///
/// `W: jmp M`, `M: mov eax, [ecx+4]; test eax, eax; jnz ok; mov ecx, 3;
/// int 0x29; ok: ret`.
#[test]
fn a_32_bit_jump_to_a_method_that_fast_fails_is_a_thiscall() {
    let text = jumps_on_32(
        &[
            0x8b, 0x41, 0x04, // ASM: mov eax, [ecx+4]
            0x85, 0xc0, // ASM: test eax, eax
            0x75, 0x07, // ASM: jnz 0x40101e
            0xb9, 0x03, 0x00, 0x00, 0x00, // ASM: mov ecx, 3
            0xcd, 0x29, // ASM: int 0x29
            0xc3, // ASM: ret
        ],
        "M",
    );
    assert!(signature(&text).contains("*this)"), "{text}");
    assert!(text.contains("M(this)"), "{text}");
}

/// A 32-bit wrapper that jumps on to a method whose fast fail comes first
/// by address stays a thiscall: the method reads `ecx` as `this` on its
/// other path, and any such read makes `ecx` more than a code.
///
/// `W: jmp M`, `M: test byte [esp+4], 1; jz ok; int 0x29; ok: mov eax,
/// [ecx+4]; ret`.
#[test]
fn a_32_bit_jump_to_a_method_that_fast_fails_first_is_a_thiscall() {
    let text = jumps_on_32(
        &[
            0xf6, 0x44, 0x24, 0x04, 0x01, // ASM: test byte [esp+4], 1
            0x74, 0x02, // ASM: jz 0x401019
            0xcd, 0x29, // ASM: int 0x29
            0x8b, 0x41, 0x04, // ASM: mov eax, [ecx+4]
            0xc3, // ASM: ret
        ],
        "M",
    );
    assert!(signature(&text).contains("*this"), "{text}");
    assert!(text.contains("M(this"), "{text}");
}

/// A 32-bit wrapper of a method whose shared fast fail lies above its
/// read of `this` stays a thiscall.
///
/// `W: jmp M`, `M: mov edi, edi; jmp body; fail: int 0x29; body: mov eax,
/// [ecx+4]; test eax, eax; jne ok; mov ecx, 3; jmp fail; ok: ret`.
#[test]
fn a_32_bit_jump_to_a_method_whose_fast_fail_lies_above_is_a_thiscall() {
    let text = jumps_on_32(
        &[
            0x8b, 0xff, // ASM: mov edi, edi
            0xeb, 0x02, // ASM: jmp 0x401016
            0xcd, 0x29, // ASM: int 0x29
            0x8b, 0x41, 0x04, // ASM: mov eax, [ecx+4]
            0x85, 0xc0, // ASM: test eax, eax
            0x75, 0x07, // ASM: jne 0x401024
            0xb9, 0x03, 0x00, 0x00, 0x00, // ASM: mov ecx, 3
            0xeb, 0xf0, // ASM: jmp 0x401014
            0xc3, // ASM: ret
        ],
        "M",
    );
    assert!(signature(&text).contains("*this"), "{text}");
    assert!(text.contains("M(this"), "{text}");
}

/// A 32-bit wrapper of a function that reads an `ecx` it set itself
/// after its fast fail is no thiscall.
///
/// `W: jmp F`, `F: test byte [esp+4], 1; jz ok; int 0x29; ok: mov ecx,
/// [esp+8]; mov eax, [ecx+4]; ret`: the later read is of `F`'s own value.
#[test]
fn a_32_bit_jump_to_a_fast_fail_that_then_sets_ecx_is_no_this() {
    let text = jumps_on_32(
        &[
            0xf6, 0x44, 0x24, 0x04, 0x01, // ASM: test byte [esp+4], 1
            0x74, 0x02, // ASM: jz 0x401019
            0xcd, 0x29, // ASM: int 0x29
            0x8b, 0x4c, 0x24, 0x08, // ASM: mov ecx, [esp+8]
            0x8b, 0x41, 0x04, // ASM: mov eax, [ecx+4]
            0xc3, // ASM: ret
        ],
        "F",
    );
    assert!(!signature(&text).contains("this"), "{text}");
    assert!(text.contains("F(a1"), "{text}");
}

/// A 32-bit wrapper that jumps on to a fast fail takes one argument.
///
/// The fast fail's read of `ecx` it hands on is the code, no `this`, and
/// no `edx` it never sets is a second argument.
///
/// `f: jmp fail`, `fail: mov edi, edi; push ebp; mov ebp, esp; int 0x29`.
#[test]
fn a_32_bit_jump_to_a_fast_fail_is_no_this() {
    let text = jumps_on_32(
        &[
            0x8b, 0xff, // ASM: mov edi, edi
            0x55, // ASM: push ebp
            0x8b, 0xec, // ASM: mov ebp, esp
            0xcd, 0x29, // ASM: int 0x29
        ],
        "fail",
    );
    assert!(!text.contains("this"), "{text}");
    assert!(signature(&text).contains(" a1)"), "{text}");
    assert!(!signature(&text).contains(','), "{text}");
    assert!(text.contains("fail(a1)"), "{text}");
}

/// A fast fail the text writes ends its path even where calls through a
/// register follow the arm it falls out of.
///
/// The text below ends the pending arm in `__fastfail(7);`. Read as a line
/// that runs on, the arm falls into the status test and `error_code`, and
/// the binary's calls through `rax` after it take any step, so the walk
/// carries the binary past the trap's stop and the text claims a path to
/// `set_hook` the binary lacks.
#[test]
fn a_fast_fail_ends_the_path_before_calls_through_a_register() {
    use borer_engine::analysis::decompile::traces::{Structure, check_structure};
    let p = fast_fail_loop();
    let a = Analysis::compute(&p);
    let text = "// f @ 0x140001000\n\
                \n\
                while (1) {\n\
                \x20 var1 = read_status();\n\
                \x20 if ((int32_t)var1 == 0x103) {\n\
                \x20   write_message();\n\
                \x20   drop_result();\n\
                \x20   __fastfail(7);\n\
                \x20 }\n\
                \x20 if ((int32_t)var1 >= 0) break;\n\
                \x20 var2 = error_code();\n\
                \x20 if (g != 0) {\n\
                \x20   var2 = set_hook();\n\
                \x20 }\n\
                \x20 var3 = var2();\n\
                \x20 var3 = var3();\n\
                \x20 var3 = var3();\n\
                \x20 var5 = var3();\n\
                \x20 if ((uint8_t)var5 == 0) break;\n\
                }\n\
                return;\n";
    assert_eq!(
        check_structure(&p, &a, &Overlay::default(), FAST_FAIL_ENTRY, text),
        Structure::Agrees,
        "{text}"
    );
}

/// `int 0x29` is a fast fail only on Windows: in an ELF image it stays an
/// interrupt.
///
/// `mov ecx, 7; int 0x29`.
#[test]
fn int_0x29_outside_windows_is_no_fast_fail() {
    let code = [
        0xb9, 0x07, 0x00, 0x00, 0x00, // ASM: mov ecx, 7
        0xcd, 0x29, // ASM: int 0x29
    ];
    let mut p = program64(&code);
    p.format = borer_engine::program::BinaryFormat::Elf;
    let text = decompiled(&p, FAST_FAIL_ENTRY);
    assert!(text.contains("__interrupt(41);"), "{text}");
    assert!(!text.contains("__fastfail"), "{text}");
}
