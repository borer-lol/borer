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

/// The names the code of a fast fail would print as had the text lost
/// the value the register holds.
const CODE_REGISTERS: [&str; 4] = ["rax", "eax", "rcx", "ecx"];

/// Returns the argument of the text's fast fail.
///
/// # Arguments
///
/// * `text` - The pseudo-C.
///
/// # Returns
///
/// The text between the parentheses of the first `__fastfail(...);` line,
/// empty when there is none.
fn fast_fail_argument(text: &str) -> &str {
    text.lines()
        .find_map(|l| l.trim().strip_prefix("__fastfail(")?.strip_suffix(");"))
        .unwrap_or("")
}

/// A fast fail's code a call returned is the call's result in the text,
/// not the register it came back in.
///
/// `call [get_code]; mov ecx, eax; int 0x29`.
#[test]
fn a_fast_fail_code_from_a_call_stays_set() {
    use borer_engine::analysis::decompile::decompile_named;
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
    let result = text
        .lines()
        .find_map(|l| l.trim().strip_suffix(" = get_code();"))
        .unwrap_or("get_code()");
    assert!(
        text.lines()
            .any(|l| l.trim().starts_with("__fastfail(") && l.contains(result)),
        "{text}"
    );
    let argument = fast_fail_argument(&text);
    assert!(!CODE_REGISTERS.contains(&argument), "{text}");
}

/// The code a fast fail is passed is the value loaded into `ecx`, kept
/// across the store between the load and the fast fail, not the
/// parameter `rcx` the load overwrote.
///
/// `mov rbx, rcx; mov ecx, [rbx+0x10]; mov dword [rbx+0x14], 1; int
/// 0x29`.
#[test]
fn a_fast_fail_code_loaded_before_a_store_is_the_load() {
    let p = program64(&[
        0x48, 0x89, 0xcb, // ASM: mov rbx, rcx
        0x8b, 0x4b, 0x10, // ASM: mov ecx, [rbx+0x10]
        0xc7, 0x43, 0x14, 0x01, 0x00, 0x00, 0x00, // ASM: mov dword [rbx+0x14], 1
        0xcd, 0x29, // ASM: int 0x29
    ]);
    let text = decompiled(&p, FAST_FAIL_ENTRY);
    let argument = fast_fail_argument(&text);
    let set = format!("{argument} = ");
    let value = text
        .lines()
        .find_map(|l| l.trim().strip_prefix(set.as_str()))
        .unwrap_or(argument);
    assert!(value.contains("0x10"), "{text}");
    assert!(!argument.contains("rcx"), "{text}");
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
    let signature = text
        .lines()
        .find(|l| l.starts_with("// signature: "))
        .unwrap_or("");
    assert!(signature.contains(" a1)"), "{text}");
    assert!(!signature.contains(" a2"), "{text}");
    assert!(
        text.lines().any(|l| l.trim() == "__fastfail(a1);"),
        "{text}"
    );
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
