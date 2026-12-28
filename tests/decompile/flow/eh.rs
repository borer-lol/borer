//! Guarded regions in the pseudo-C: the code a `try` or `__try` protects
//! is written inside one, and the code its handler runs inside the
//! handler, for each kind of exception metadata.

use borer_engine::analysis::decompile::{checked_header, decompile};
use borer_engine::analysis::{Analysis, Overlay};
use borer_engine::headers::ExceptionHandler;
use borer_engine::program::{Arch, Program, Section, Symbol, SymbolKind};

use crate::decompiled::decompiled;
use crate::x86_image::image_with_data;

/// Image base of the PE-like fixtures.
const BASE: u64 = 0x1_4000_0000;

/// Asserts that `needles` appear in `text` in order.
///
/// # Arguments
///
/// * `text` - The pseudo-C.
/// * `needles` - What must appear, in order.
///
/// # Panics
///
/// When one is missing or out of order.
#[expect(
    clippy::panic,
    reason = "a test helper; the panic names the missing needle and the text"
)]
fn in_order(text: &str, needles: &[&str]) {
    let mut at = 0;
    for n in needles {
        let Some(k) = text[at..].find(n) else {
            panic!("{n:?} missing after byte {at}:\n{text}");
        };
        at += k + n.len();
    }
}

/// An Itanium landing pad that catches one type is the `catch` of a
/// `try` around the call sites that land on it, and its code is the
/// clause's body.
///
/// # Panics
///
/// When the `try` or the `catch` is missing.
#[test]
fn an_itanium_landing_pad_is_a_catch() {
    let p = crate::lsda_image::throwing(true);
    let text = decompiled(&p, 0x1000);
    in_order(
        &text,
        &["try {\n", "} catch (foo::Bar) {\n", "return 1;\n", "}\n"],
    );
}

/// A landing pad's test of a negative filter, an exception specification,
/// written in one byte is not the test of the type whose number that byte
/// is: the `catch` of type 255 keeps its own code.
///
/// # Panics
///
/// When the `catch` runs the specification's code.
#[test]
fn a_negative_filter_takes_no_catch_s_code() {
    let pad = [
        0x81, 0xfa, 0xff, 0x00, 0x00, 0x00, // ASM: cmp edx, 255
        0x74, 0x06, // ASM: je 0x104e
        0x83, 0xfa, 0xff, // ASM: cmp edx, -1
        0x74, 0x07, // ASM: je 0x1054
        0xc3, // ASM: ret
        0xb8, 0x02, 0x00, 0x00, 0x00, // ASM: mov eax, 2
        0xc3, // ASM: ret
        0xb8, 0x03, 0x00, 0x00, 0x00, // ASM: mov eax, 3
        0xc3, // ASM: ret
    ];
    let p = crate::lsda_image::throwing_to(&pad, &[0xff, 0x01, 0x00], true);
    let text = decompiled(&p, 0x1000);
    in_order(&text, &["try {\n", "} catch (type_255) {\n"]);
    let body = text.split_once("catch (type_255) {").map_or("", |(_, b)| b);
    let body = body.split_once('}').map_or("", |(b, _)| b);
    assert!(body.contains("return 2;"), "{text}");
}

/// The code of [`seh64`]'s guarded function: a call the scope table
/// guards, and the `__except` body that returns -1.
const SEH64_CALL: &[(usize, &[u8])] = &[
    (0x1000, &[0x48, 0x83, 0xec, 0x28]),       // ASM: sub rsp, 0x28
    (0x1004, &[0xe8, 0xf7, 0x00, 0x00, 0x00]), // ASM: call 0x1100
    (0x1009, &[0x48, 0x83, 0xc4, 0x28]),       // ASM: add rsp, 0x28
    (0x100d, &[0xc3]),                         // ASM: ret
    (0x1010, &[0xb8, 0xff, 0xff, 0xff, 0xff]), // ASM: mov eax, -1
    (0x1015, &[0x48, 0x83, 0xc4, 0x28]),       // ASM: add rsp, 0x28
    (0x1019, &[0xc3]),                         // ASM: ret
];

/// Builds an x64 image whose function at `0x1000` has a scope record.
///
/// The record guards part of the function with
/// `__except (EXCEPTION_EXECUTE_HANDLER)`, its `__except` body inside the
/// function, and a callee at `0x1100` loads through its argument.
///
/// # Arguments
///
/// * `code` - The function's instructions, each at its offset.
/// * `record` - The scope record: guarded start, end and the `__except`
///   body, each an offset.
/// * `end` - The offset the function ends at.
///
/// # Panics
///
/// When `code` reaches past the text section.
fn seh64(code: &[(usize, &[u8])], record: [u32; 3], end: u32) -> Program {
    let [start, stop, target] = record;
    scoped64(code, &[[start, stop, 1, target]], end, &[])
}

/// Builds the image of [`seh64`] with any scope records.
///
/// # Arguments
///
/// * `code` - The instructions, each at its offset.
/// * `records` - The scope records, three at most: guarded start and end,
///   the filter or `__finally` body, and the `__except` body or 0, each an
///   offset.
/// * `end` - The offset the function ends at.
/// * `prologue` - Its unwind info past the first byte: the prologue's
///   length, how many codes, the frame register, the codes; empty for no
///   unwind info.
///
/// # Panics
///
/// When `code` reaches past the text section.
fn scoped64(code: &[(usize, &[u8])], records: &[[u32; 4]], end: u32, prologue: &[u8]) -> Program {
    let mut bytes = vec![0xccu8; 0x2100];
    let callee: &[(usize, &[u8])] = &[
        (0x1100, &[0x8b, 0x01]), // ASM: mov eax, [rcx]
        (0x1102, &[0xc3]),       // ASM: ret
        (0x1180, &[0xc3]),       // ASM: ret
    ];
    for (at, b) in code.iter().chain(callee) {
        bytes[*at..*at + b.len()].copy_from_slice(b);
    }
    let count = u32::try_from(records.len()).unwrap_or(0);
    let scope = [[count].as_slice(), records.as_flattened()].concat();
    let entry: &[u32] = &[0x1000, end, 0x2060];
    for (at, words) in [(0x2000, scope.as_slice()), (0x2040, entry)] {
        for (k, v) in words.iter().enumerate() {
            bytes[at + 4 * k..at + 4 + 4 * k].copy_from_slice(&v.to_le_bytes());
        }
    }
    bytes[0x2060] = 0x19;
    bytes[0x2061..0x2061 + prologue.len()].copy_from_slice(prologue);
    let sections = vec![
        Section::mapped(".text", BASE + 0x1000, 0x1000, 0x1000, false, true),
        Section::mapped(".rdata", BASE + 0x2000, 0x2000, 0x100, false, false),
        Section::mapped(".data", BASE + 0x3000, 0x2080, 0x10, true, false),
    ];
    let mut p = Program::raw(bytes, Arch::X86_64, BASE, Some(BASE + 0x1000), sections);
    p.function_ranges = vec![
        (BASE + 0x1000, BASE + u64::from(end)),
        (BASE + 0x1100, BASE + 0x1103),
    ];
    p.headers.exception_handlers = vec![ExceptionHandler {
        function: BASE + 0x1000,
        handler: BASE + 0x1180,
        data: BASE + 0x2000,
    }];
    p.headers.exception_table = (!prologue.is_empty()).then_some((BASE + 0x2040, 12));
    p
}

/// Returns the text of an x64 function whose `__finally` body, a function
/// of its own the runtime hands the frame in `rdx`, lies at `0x1040`.
///
/// # Arguments
///
/// * `code` - The function's instructions, each at its offset.
/// * `guarded` - The guarded range's start and end, each an offset.
/// * `end` - The offset the function ends at.
/// * `prologue` - Its unwind info ([`scoped64`]).
/// * `body` - The `__finally` body's instructions.
///
/// # Panics
///
/// When the code reaches past the text section.
fn through_a_finally(
    code: &[(usize, &[u8])],
    guarded: [u32; 2],
    end: u32,
    prologue: &[u8],
    body: &[u8],
) -> String {
    let mut code = code.to_vec();
    code.push((0x1040, body));
    let [start, stop] = guarded;
    let mut p = scoped64(&code, &[[start, stop, 0x1040, 0]], end, prologue);
    let len = u64::try_from(body.len()).unwrap_or(0);
    let range = (BASE + 0x1040, BASE + 0x1040 + len);
    p.function_ranges.insert(1, range);
    decompiled(&p, BASE + 0x1000)
}

/// A scope-table record is a `__try` around its range, its `__except`
/// written with the constant filter and its body the function's own code
/// the runtime resumes at.
///
/// # Panics
///
/// When the `__try` or the `__except` is missing.
#[test]
fn a_scope_table_record_is_a_try_except() {
    let text = decompiled(
        &seh64(SEH64_CALL, [0x1004, 0x1009, 0x1010], 0x101a),
        BASE + 0x1000,
    );
    in_order(
        &text,
        &[
            "__try {\n",
            "sub_140001100(",
            "} __except (EXCEPTION_EXECUTE_HANDLER) {\n",
            "return 0xffffffff;\n",
            "}\n",
        ],
    );
}

/// The registers a guarded region sets become variables like any others:
/// a `__try` around a call and the sum of its result keeps no `rax` or
/// `rdx` in the text, and the call stays inside the `__try`.
///
/// # Panics
///
/// When the text names a register or the call left the `__try`.
#[test]
fn a_guarded_region_names_its_values_as_variables() {
    let code: &[(usize, &[u8])] = &[
        (0x1000, &[0x48, 0x83, 0xec, 0x28]),       // ASM: sub rsp, 0x28
        (0x1004, &[0xe8, 0xf7, 0x00, 0x00, 0x00]), // ASM: call 0x1100
        (0x1009, &[0x8d, 0x50, 0x01]),             // ASM: lea edx, [rax+1]
        (0x100c, &[0x89, 0xd0]),                   // ASM: mov eax, edx
        (0x100e, &[0x48, 0x83, 0xc4, 0x28]),       // ASM: add rsp, 0x28
        (0x1012, &[0xc3]),                         // ASM: ret
        (0x1013, &[0xb8, 0xff, 0xff, 0xff, 0xff]), // ASM: mov eax, -1
        (0x1018, &[0x48, 0x83, 0xc4, 0x28]),       // ASM: add rsp, 0x28
        (0x101c, &[0xc3]),                         // ASM: ret
    ];
    let text = decompiled(
        &seh64(code, [0x1004, 0x100c, 0x1013], 0x101d),
        BASE + 0x1000,
    );
    in_order(
        &text,
        &[
            "__try {
",
            "sub_140001100(",
            "} __except (",
        ],
    );
    for reg in ["rax", "rdx", "eax", "edx"] {
        assert!(
            !text
                .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
                .any(|w| w == reg),
            "{reg} left in:
{text}"
        );
    }
}

/// An `__except` body that loops on its own test waits only while the
/// test holds: the runtime resumes it with whatever the registers hold,
/// not only what its back edge brings.
///
/// The body is `L: cmp ecx, 5; je L; mov eax, -1`. Its one predecessor is
/// its own back edge, and read as the only way in, `ecx == 5` held on
/// entry and the `return` after the loop was dropped.
///
/// # Panics
///
/// When the loop's test or the `return` after it is missing.
#[test]
fn an_except_body_s_loop_is_entered_with_any_register() {
    let code: &[(usize, &[u8])] = &[
        (0x1000, &[0x48, 0x83, 0xec, 0x28]),       // ASM: sub rsp, 0x28
        (0x1004, &[0xe8, 0xf7, 0x00, 0x00, 0x00]), // ASM: call 0x1100
        (0x1009, &[0x48, 0x83, 0xc4, 0x28]),       // ASM: add rsp, 0x28
        (0x100d, &[0xc3]),                         // ASM: ret
        (0x1010, &[0x83, 0xf9, 0x05]),             // ASM: cmp ecx, 5
        (0x1013, &[0x74, 0xfb]),                   // ASM: je 0x1010
        (0x1015, &[0xb8, 0xff, 0xff, 0xff, 0xff]), // ASM: mov eax, -1
        (0x101a, &[0x48, 0x83, 0xc4, 0x28]),       // ASM: add rsp, 0x28
        (0x101e, &[0xc3]),                         // ASM: ret
    ];
    let text = decompiled(
        &seh64(code, [0x1004, 0x1009, 0x1010], 0x101f),
        BASE + 0x1000,
    );
    in_order(
        &text,
        &[
            "} __except (EXCEPTION_EXECUTE_HANDLER) {\n",
            "while (",
            " == 5);\n",
            "return 0xffffffff;\n",
        ],
    );
}

/// A slot stored before a guarded call and read by the `__except` body is
/// stored in the text before the call that may throw.
///
/// # Panics
///
/// When the store is missing or does not stand before the call.
#[test]
fn a_slot_an_except_body_reads_is_stored_before_the_guarded_call() {
    let code: &[(usize, &[u8])] = &[
        (0x1000, &[0x48, 0x83, 0xec, 0x38]),       // ASM: sub rsp, 0x38
        (0x1004, &[0x48, 0x89, 0x54, 0x24, 0x30]), // ASM: mov [rsp+0x30], rdx
        (0x1009, &[0xe8, 0xf2, 0x00, 0x00, 0x00]), // ASM: call 0x1100
        (0x100e, &[0x31, 0xc0]),                   // ASM: xor eax, eax
        (0x1010, &[0x48, 0x83, 0xc4, 0x38]),       // ASM: add rsp, 0x38
        (0x1014, &[0xc3]),                         // ASM: ret
        (0x1018, &[0x48, 0x8b, 0x44, 0x24, 0x30]), // ASM: mov rax, [rsp+0x30]
        (0x101d, &[0x48, 0x83, 0xc4, 0x38]),       // ASM: add rsp, 0x38
        (0x1021, &[0xc3]),                         // ASM: ret
    ];
    let text = decompiled(
        &seh64(code, [0x1009, 0x100e, 0x1018], 0x1022),
        BASE + 0x1000,
    );
    in_order(
        &text,
        &[
            "local_0 = a2;\n",
            "sub_140001100(",
            "} __except (EXCEPTION_EXECUTE_HANDLER) {\n",
            "return local_0;\n",
        ],
    );
}

/// So is one where the instruction that may throw is a plain load, whose
/// block runs on through the epilogue.
///
/// # Panics
///
/// When the store is missing.
#[test]
fn a_slot_an_except_body_reads_is_stored_before_a_guarded_load() {
    let code: &[(usize, &[u8])] = &[
        (0x1000, &[0x48, 0x83, 0xec, 0x18]),       // ASM: sub rsp, 0x18
        (0x1004, &[0x48, 0x89, 0x54, 0x24, 0x10]), // ASM: mov [rsp+0x10], rdx
        (0x1009, &[0x48, 0x8b, 0x01]),             // ASM: mov rax, [rcx]
        (0x100c, &[0x48, 0x83, 0xc4, 0x18]),       // ASM: add rsp, 0x18
        (0x1010, &[0xc3]),                         // ASM: ret
        (0x1014, &[0x48, 0x8b, 0x44, 0x24, 0x10]), // ASM: mov rax, [rsp+0x10]
        (0x1019, &[0x48, 0x83, 0xc4, 0x18]),       // ASM: add rsp, 0x18
        (0x101d, &[0xc3]),                         // ASM: ret
    ];
    let record = [0x1009, 0x100c, 1, 0x1014];
    let p = scoped64(code, &[record], 0x101e, &[4, 1, 0, 0x04, 0x22]);
    let text = decompiled(&p, BASE + 0x1000);
    in_order(
        &text,
        &[
            "local_0 = a2;\n",
            "} __except (EXCEPTION_EXECUTE_HANDLER) {\n",
            "return local_0;\n",
        ],
    );
}

/// So is one an `__except` body stores before a guarded call of its own,
/// for the `__except` body of that.
///
/// # Panics
///
/// When the store is missing or does not stand before the call.
#[test]
fn a_slot_a_nested_except_body_reads_is_stored_before_the_guarded_call() {
    let code: &[(usize, &[u8])] = &[
        (0x1000, &[0x48, 0x83, 0xec, 0x38]),       // ASM: sub rsp, 0x38
        (0x1004, &[0xe8, 0xf7, 0x00, 0x00, 0x00]), // ASM: call 0x1100
        (0x1009, &[0x31, 0xc0]),                   // ASM: xor eax, eax
        (0x100b, &[0x48, 0x83, 0xc4, 0x38]),       // ASM: add rsp, 0x38
        (0x100f, &[0xc3]),                         // ASM: ret
        (
            0x1010,
            &[0x48, 0xc7, 0x44, 0x24, 0x30, 0x05, 0x00, 0x00, 0x00],
        ), // ASM: mov qword [rsp+0x30], 5
        (0x1019, &[0xe8, 0xe2, 0x00, 0x00, 0x00]), // ASM: call 0x1100
        (0x101e, &[0x31, 0xc0]),                   // ASM: xor eax, eax
        (0x1020, &[0x48, 0x83, 0xc4, 0x38]),       // ASM: add rsp, 0x38
        (0x1024, &[0xc3]),                         // ASM: ret
        (0x1028, &[0x48, 0x8b, 0x44, 0x24, 0x30]), // ASM: mov rax, [rsp+0x30]
        (0x102d, &[0x48, 0x83, 0xc4, 0x38]),       // ASM: add rsp, 0x38
        (0x1031, &[0xc3]),                         // ASM: ret
    ];
    let records = [[0x1004, 0x1009, 1, 0x1010], [0x1019, 0x101e, 1, 0x1028]];
    let p = scoped64(code, &records, 0x1032, &[4, 1, 0, 0x04, 0x62]);
    let text = decompiled(&p, BASE + 0x1000);
    in_order(
        &text,
        &["local_0 = 5;\n", "sub_140001100(", "return local_0;\n"],
    );
}

/// `sub rsp, 0x40`: the body moves the stack pointer by a constant.
const DROP: [u8; 4] = [0x48, 0x83, 0xec, 0x40]; // ASM: sub rsp, 0x40
/// Four bytes that do nothing in its place.
const NO_DROP: [u8; 4] = [0x0f, 0x1f, 0x40, 0x00]; // ASM: nop dword [rax]
/// Eight bytes that do nothing before the guarded load.
const STEADY: [u8; 8] = [0x0f, 0x1f, 0x84, 0, 0, 0, 0, 0]; // ASM: nop dword [rax+rax]
/// Room made by an amount no constant gives.
const ALLOCA: [u8; 8] = [
    0x48, 0x29, 0xcc, // ASM: sub rsp, rcx
    0x0f, 0x1f, 0x44, 0x00, 0x00, // ASM: nop dword [rax+rax]
];

/// Returns the text of an x64 function that sets `rbp` before it allocates
/// its frame, stores `a2` at `[rsp+0x18]` and loads through `a1`, its
/// `__except` body reading the slot through `rsp`.
///
/// # Arguments
///
/// * `before` - The instruction before the store.
/// * `after` - The instructions between the store and the load.
/// * `guarded` - The guarded ranges, two at most, each its start and end as
///   an offset; the store lies at `0x100c`, `after` at `0x1011`, the load at
///   `0x1019`. The second has a filter function, so is a `__try` of its own.
///
/// # Panics
///
/// When the code reaches past the text section.
fn on_a_frame_register(before: [u8; 4], after: [u8; 8], guarded: &[[u32; 2]]) -> String {
    let code: &[(usize, &[u8])] = &[
        (0x1000, &[0x55]),                   // ASM: push rbp
        (0x1001, &[0x48, 0x89, 0xe5]),       // ASM: mov rbp, rsp
        (0x1004, &[0x48, 0x83, 0xec, 0x20]), // ASM: sub rsp, 0x20
        (0x1008, &before),
        (0x100c, &[0x48, 0x89, 0x54, 0x24, 0x18]), // ASM: mov [rsp+0x18], rdx
        (0x1011, &after),
        (0x1019, &[0x48, 0x8b, 0x01]),       // ASM: mov rax, [rcx]
        (0x101c, &[0x48, 0x8d, 0x65, 0x00]), // ASM: lea rsp, [rbp]
        (0x1020, &[0x5d]),                   // ASM: pop rbp
        (0x1021, &[0xc3]),                   // ASM: ret
        (0x1024, &[0x48, 0x8b, 0x44, 0x24, 0x18]), // ASM: mov rax, [rsp+0x18]
        (0x1029, &[0x48, 0x8d, 0x65, 0x00]), // ASM: lea rsp, [rbp]
        (0x102d, &[0x5d]),                   // ASM: pop rbp
        (0x102e, &[0xc3]),                   // ASM: ret
    ];
    let prologue = [8, 3, 0x05, 0x08, 0x32, 0x04, 0x03, 0x01, 0x50];
    let records: Vec<[u32; 4]> = guarded
        .iter()
        .zip([1, 0x1100])
        .map(|(&[start, stop], filter)| [start, stop, filter, 0x1024])
        .collect();
    decompiled(&scoped64(code, &records, 0x102f, &prologue), BASE + 0x1000)
}

/// Returns the text of a function's `__except` body and what follows it.
///
/// # Arguments
///
/// * `text` - The function's text.
///
/// # Panics
///
/// When the text has no `__except`.
#[expect(
    clippy::panic,
    reason = "a test helper; the panic shows the text without the handler"
)]
fn except_body(text: &str) -> &str {
    let Some((_, body)) = text.split_once("} __except (") else {
        panic!("no __except:\n{text}");
    };
    body
}

/// What the prologue allocates past a frame register's setting is part of
/// the frame an `__except` body runs on.
///
/// A push the guarded code takes back before the load, and the epilogue after
/// it, are not.
///
/// # Panics
///
/// When the store is missing or the body reads another slot.
#[test]
fn an_except_body_runs_below_what_a_frame_register_was_set_to() {
    let pushed_and_popped = [
        0x52, // ASM: push rdx
        0x5a, // ASM: pop rdx
        0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00, // ASM: nop word [rax+rax]
    ];
    for after in [STEADY, pushed_and_popped] {
        let text = on_a_frame_register(NO_DROP, after, &[[0x1011, 0x101c]]);
        assert!(text.contains("local_8 = a2;\n"), "{text}");
        assert!(except_body(&text).contains("local_8"), "{text}");
    }
}

/// An access above the frame the prologue leaves is an epilogue's and says
/// nothing of the frame an `__except` body runs on.
///
/// # Panics
///
/// When the store is missing or the body reads another slot.
#[test]
fn an_access_past_the_teardown_of_a_frame_moves_no_except_body() {
    let teardown = [
        0x48, 0x89, 0xec, // ASM: mov rsp, rbp
        0x0f, 0x1f, 0x44, 0x00, 0x00, // ASM: nop dword [rax+rax]
    ];
    let text = on_a_frame_register(NO_DROP, teardown, &[[0x100c, 0x101c]]);
    assert!(text.contains("local_8 = a2;\n"), "{text}");
    assert!(except_body(&text).contains("local_8"), "{text}");
}

/// What the body allocates by a constant before the guarded code lies in
/// that frame too, whether that is a load or an instruction not known to
/// raise.
///
/// # Panics
///
/// When the store is missing or the body reads another slot.
#[test]
fn an_except_body_runs_below_what_the_body_allocated_by_a_constant() {
    let privileged = [
        0x0f, 0x32, // ASM: rdmsr
        0x48, 0x89, 0xec, // ASM: mov rsp, rbp
        0x0f, 0x1f, 0x00, // ASM: nop dword [rax]
    ];
    for (after, stop) in [(STEADY, 0x101c), (privileged, 0x1013)] {
        let text = on_a_frame_register(DROP, after, &[[0x1011, stop]]);
        assert!(text.contains("local_48 = a2;\n"), "{text}");
        assert!(except_body(&text).contains("local_48"), "{text}");
    }
}

/// An `alloca`, on every path or on one, moves the stack pointer the runtime
/// resumes an `__except` body with, so no slot is named for what the body
/// reads through it.
///
/// # Panics
///
/// When the body names one.
#[test]
fn an_except_body_after_an_alloca_names_no_slot_through_the_stack_pointer() {
    let on_one_path = [
        0x4d, 0x85, 0xc0, // ASM: test r8, r8
        0x74, 0x03, // ASM: je 0x1019
        0x48, 0x29, 0xcc, // ASM: sub rsp, rcx
    ];
    for after in [ALLOCA, on_one_path] {
        let text = on_a_frame_register(NO_DROP, after, &[[0x1019, 0x101c]]);
        assert!(text.contains("alloca("), "{text}");
        for slot in ["local_", "home_", "arg_"] {
            assert!(!except_body(&text).contains(slot), "{slot}: {text}");
        }
    }
}

/// Two `__try` blocks may resume at one `__except` body: it runs on the frame
/// either leaves, so an `alloca` before the second leaves its slots unnamed.
///
/// # Panics
///
/// When the body names the slot of the first's frame.
#[test]
fn an_except_body_of_two_tries_runs_on_the_frame_of_either() {
    let guarded = [[0x100c, 0x1011], [0x1019, 0x101c]];
    let steady = on_a_frame_register(NO_DROP, STEADY, &guarded);
    assert!(steady.contains("return local_8;"), "{steady}");
    let moved = on_a_frame_register(NO_DROP, ALLOCA, &guarded);
    assert!(moved.contains("alloca("), "{moved}");
    assert!(!moved.contains("return local_8;"), "{moved}");
}

/// So is every one where the `__except` body reads through an index that
/// may be negative, so may read any.
///
/// # Panics
///
/// When a store is missing or does not stand before the call.
#[test]
fn slots_an_except_body_may_read_through_an_index_are_stored_before_the_call() {
    let code: &[(usize, &[u8])] = &[
        (0x1000, &[0x48, 0x83, 0xec, 0x48]), // ASM: sub rsp, 0x48
        (0x1004, &[0xc7, 0x44, 0x24, 0x38, 0x05, 0x00, 0x00, 0x00]), // ASM: mov dword [rsp+0x38], 5
        (0x100c, &[0xc7, 0x44, 0x24, 0x3c, 0x07, 0x00, 0x00, 0x00]), // ASM: mov dword [rsp+0x3c], 7
        (0x1014, &[0xe8, 0xe7, 0x00, 0x00, 0x00]), // ASM: call 0x1100
        (0x1019, &[0x31, 0xc0]),             // ASM: xor eax, eax
        (0x101b, &[0x48, 0x83, 0xc4, 0x48]), // ASM: add rsp, 0x48
        (0x101f, &[0xc3]),                   // ASM: ret
        (0x1020, &[0x48, 0x63, 0x05, 0xd9, 0x1f, 0x00, 0x00]), // ASM: movsxd rax, dword [0x3000]
        (0x1027, &[0x8b, 0x44, 0x84, 0x38]), // ASM: mov eax, [rsp+rax*4+0x38]
        (0x102b, &[0x48, 0x83, 0xc4, 0x48]), // ASM: add rsp, 0x48
        (0x102f, &[0xc3]),                   // ASM: ret
    ];
    let text = decompiled(
        &seh64(code, [0x1014, 0x1019, 0x1020], 0x1030),
        BASE + 0x1000,
    );
    in_order(&text, &["= 5;\n", "= 7;\n", "sub_140001100("]);
}

/// So is one only the `__finally` body reads, a function of its own the
/// runtime hands the frame in `rdx`.
///
/// # Panics
///
/// When the store is missing or does not stand before the call.
#[test]
fn a_slot_a_finally_funclet_reads_is_stored_before_the_guarded_call() {
    let code: &[(usize, &[u8])] = &[
        (0x1000, &[0x48, 0x83, 0xec, 0x38]),       // ASM: sub rsp, 0x38
        (0x1004, &[0x48, 0x89, 0x54, 0x24, 0x30]), // ASM: mov [rsp+0x30], rdx
        (0x1009, &[0xe8, 0xf2, 0x00, 0x00, 0x00]), // ASM: call 0x1100
        (0x100e, &[0x90]),                         // ASM: nop
        (0x100f, &[0x31, 0xc0]),                   // ASM: xor eax, eax
        (0x1011, &[0x48, 0x83, 0xc4, 0x38]),       // ASM: add rsp, 0x38
        (0x1015, &[0xc3]),                         // ASM: ret
    ];
    let body = [
        0x55, // ASM: push rbp
        0x48, 0x83, 0xec, 0x20, // ASM: sub rsp, 0x20
        0x48, 0x8b, 0xea, // ASM: mov rbp, rdx
        0x48, 0x8b, 0x4d, 0x30, // ASM: mov rcx, [rbp+0x30]
        0xe8, 0xaf, 0x00, 0x00, 0x00, // ASM: call 0x1100
        0x48, 0x83, 0xc4, 0x20, // ASM: add rsp, 0x20
        0x5d, // ASM: pop rbp
        0xc3, // ASM: ret
    ];
    let prologue = [4, 1, 0, 0x04, 0x62];
    let text = through_a_finally(code, [0x1009, 0x100e], 0x1016, &prologue, &body);
    in_order(&text, &["local_0 = a2;\n", "sub_140001100("]);
}

/// The frame a funclet is handed is the one the unwind info states, in a
/// function that never leaves its first block too.
///
/// # Panics
///
/// When the store is missing.
#[test]
fn a_slot_a_funclet_reads_is_stored_in_a_function_of_one_block() {
    let code: &[(usize, &[u8])] = &[
        (0x1000, &[0x48, 0x83, 0xec, 0x18]),       // ASM: sub rsp, 0x18
        (0x1004, &[0x48, 0x89, 0x54, 0x24, 0x08]), // ASM: mov [rsp+8], rdx
        (0x1009, &[0x48, 0x8b, 0x01]),             // ASM: mov rax, [rcx]
        (0x100c, &[0x48, 0x83, 0xc4, 0x18]),       // ASM: add rsp, 0x18
        (0x1010, &[0xc3]),                         // ASM: ret
    ];
    let body = [
        0x48, 0x8b, 0x4a, 0x08, // ASM: mov rcx, [rdx+8]
        0xe9, 0xb7, 0x00, 0x00, 0x00, // ASM: jmp 0x1100
    ];
    let prologue = [4, 1, 0, 0x04, 0x22];
    let text = through_a_finally(code, [0x1009, 0x100c], 0x1011, &prologue, &body);
    in_order(&text, &["local_8 = a2;\n", "return "]);
}

/// What the function allocates after its prologue is below that frame.
///
/// # Panics
///
/// When the store is missing or does not stand before the call.
#[test]
fn a_slot_a_funclet_reads_is_stored_in_a_function_that_allocates_later() {
    let code: &[(usize, &[u8])] = &[
        (0x1000, &[0x55]),                         // ASM: push rbp
        (0x1001, &[0x48, 0x83, 0xec, 0x30]),       // ASM: sub rsp, 0x30
        (0x1005, &[0x48, 0x8d, 0x6c, 0x24, 0x20]), // ASM: lea rbp, [rsp+0x20]
        (0x100a, &[0x48, 0x89, 0x55, 0x08]),       // ASM: mov [rbp+8], rdx
        (0x100e, &[0x48, 0x83, 0xec, 0x20]),       // ASM: sub rsp, 0x20
        (0x1012, &[0xe8, 0xe9, 0x00, 0x00, 0x00]), // ASM: call 0x1100
        (0x1017, &[0x90]),                         // ASM: nop
        (0x1018, &[0x31, 0xc0]),                   // ASM: xor eax, eax
        (0x101a, &[0x48, 0x8d, 0x65, 0x10]),       // ASM: lea rsp, [rbp+0x10]
        (0x101e, &[0x5d]),                         // ASM: pop rbp
        (0x101f, &[0xc3]),                         // ASM: ret
    ];
    let body = [
        0x48, 0x8b, 0x4a, 0x28, // ASM: mov rcx, [rdx+0x28]
        0xe9, 0xb7, 0x00, 0x00, 0x00, // ASM: jmp 0x1100
    ];
    let prologue = [0x0a, 3, 0x25, 0x0a, 0x03, 0x05, 0x52, 0x01, 0x50];
    let text = through_a_finally(code, [0x1012, 0x1017], 0x1020, &prologue, &body);
    in_order(&text, &["local_8 = a2;\n", "sub_140001100("]);
}

/// Returns the text of a function that stores 5 at `rsp + 0x20` and 7 at
/// `rsp + 0x30` before a guarded call, reads neither, and has a `__finally`
/// body handed `rsp` ([`through_a_finally`]).
///
/// # Arguments
///
/// * `body` - The `__finally` body's instructions.
///
/// # Panics
///
/// When the body reaches past the text section.
fn two_stores_and_a_finally(body: &[u8]) -> String {
    let code: &[(usize, &[u8])] = &[
        (0x1000, &[0x48, 0x83, 0xec, 0x38]), // ASM: sub rsp, 0x38
        (0x1004, &[0xc7, 0x44, 0x24, 0x20, 0x05, 0x00, 0x00, 0x00]), // ASM: mov dword [rsp+0x20], 5
        (0x100c, &[0xc7, 0x44, 0x24, 0x30, 0x07, 0x00, 0x00, 0x00]), // ASM: mov dword [rsp+0x30], 7
        (0x1014, &[0xe8, 0xe7, 0x00, 0x00, 0x00]), // ASM: call 0x1100
        (0x1019, &[0x90]),                   // ASM: nop
        (0x101a, &[0x31, 0xc0]),             // ASM: xor eax, eax
        (0x101c, &[0x48, 0x83, 0xc4, 0x38]), // ASM: add rsp, 0x38
        (0x1020, &[0xc3]),                   // ASM: ret
    ];
    let prologue = [4, 1, 0, 0x04, 0x62];
    through_a_finally(code, [0x1014, 0x1019], 0x1021, &prologue, body)
}

/// A funclet that indexes the frame, or hands on an address in it, may read
/// every slot from there up.
///
/// # Panics
///
/// When a store is missing or does not stand before the call.
#[test]
fn slots_above_an_address_a_funclet_takes_are_stored_before_the_guarded_call() {
    let handed_on = [
        0x48, 0x8d, 0x4a, 0x20, // ASM: lea rcx, [rdx+0x20]
        0xe9, 0xb7, 0x00, 0x00, 0x00, // ASM: jmp 0x1100
    ];
    let indexed = [
        0x0f, 0xb6, 0xc1, // ASM: movzx eax, cl
        0x48, 0x8b, 0x4c, 0xc2, 0x20, // ASM: mov rcx, [rdx+rax*8+0x20]
        0xe9, 0xb3, 0x00, 0x00, 0x00, // ASM: jmp 0x1100
    ];
    for body in [&handed_on[..], &indexed] {
        let text = two_stores_and_a_finally(body);
        in_order(&text, &["= 5;\n", "= 7;\n", "sub_140001100("]);
    }
}

/// An index that may be negative reaches the slots below the address it is
/// added to as well, on one path or on all, and one proven not negative
/// leaves them out.
///
/// # Panics
///
/// When a store the funclet may read is missing or does not stand before the
/// call, or the one it never reads is written.
#[test]
fn a_slot_below_an_index_of_a_funclet_is_stored_unless_it_is_not_negative() {
    let signed = [
        0x48, 0x63, 0xc1, // ASM: movsxd rax, ecx
        0x48, 0x8b, 0x4c, 0xc2, 0x28, // ASM: mov rcx, [rdx+rax*8+0x28]
        0xc3, // ASM: ret
    ];
    let signed_on_a_path = [
        0x48, 0x63, 0xc1, // ASM: movsxd rax, ecx
        0x85, 0xc9, // ASM: test ecx, ecx
        0x74, 0x02, // ASM: jz 0x1049
        0x89, 0xc8, // ASM: mov eax, ecx
        0x48, 0x8b, 0x4c, 0xc2, 0x28, // ASM: mov rcx, [rdx+rax*8+0x28]
        0xc3, // ASM: ret
    ];
    for body in [&signed[..], &signed_on_a_path] {
        let text = two_stores_and_a_finally(body);
        in_order(&text, &["= 5;\n", "= 7;\n", "sub_140001100("]);
    }
    let widened = [
        0x89, 0xc8, // ASM: mov eax, ecx
        0x48, 0x8b, 0x4c, 0xc2, 0x28, // ASM: mov rcx, [rdx+rax*8+0x28]
        0xc3, // ASM: ret
    ];
    let masked = [
        0x48, 0x89, 0xc8, // ASM: mov rax, rcx
        0x48, 0x83, 0xe0, 0x07, // ASM: and rax, 7
        0x48, 0x8b, 0x4c, 0xc2, 0x28, // ASM: mov rcx, [rdx+rax*8+0x28]
        0xc3, // ASM: ret
    ];
    for body in [&widened[..], &masked] {
        let text = two_stores_and_a_finally(body);
        in_order(&text, &["= 7;\n", "sub_140001100("]);
        assert!(!text.contains("= 5;"), "{text}");
    }
}

/// A body outlined on the frame register a funclet restores reads the locals
/// below it, so the frame handed on reaches every slot.
///
/// # Panics
///
/// When a store is missing or does not stand before the call.
#[test]
fn slots_below_the_frame_a_funclet_hands_on_are_stored_before_the_guarded_call() {
    let body = [
        0x48, 0x8d, 0x6a, 0x40, // ASM: lea rbp, [rdx+0x40]
        0x48, 0x89, 0xea, // ASM: mov rdx, rbp
        0xe9, 0xb4, 0x00, 0x00, 0x00, // ASM: jmp 0x1100
    ];
    let text = two_stores_and_a_finally(&body);
    in_order(&text, &["= 5;\n", "= 7;\n", "sub_140001100("]);
}

/// A conditional move may leave the frame in the register it writes.
///
/// # Panics
///
/// When the store is missing or does not stand before the call.
#[test]
fn a_slot_a_funclet_reads_past_a_conditional_move_is_stored() {
    let body = [
        0x48, 0x89, 0xd3, // ASM: mov rbx, rdx
        0x85, 0xc9, // ASM: test ecx, ecx
        0x48, 0x0f, 0x44, 0xd9, // ASM: cmovz rbx, rcx
        0x48, 0x8b, 0x43, 0x30, // ASM: mov rax, [rbx+0x30]
        0xc3, // ASM: ret
    ];
    let text = two_stores_and_a_finally(&body);
    in_order(&text, &["= 7;\n", "sub_140001100("]);
}

/// The frame a funclet saves in its own frame, by a store or a push, is the
/// frame again once loaded back.
///
/// # Panics
///
/// When the store is missing or does not stand before the call.
#[test]
fn a_slot_a_funclet_reads_through_a_reloaded_frame_is_stored() {
    let stored = [
        0x48, 0x89, 0x54, 0x24, 0x10, // ASM: mov [rsp+0x10], rdx
        0xe8, 0xb6, 0x00, 0x00, 0x00, // ASM: call 0x1100
        0x48, 0x8b, 0x4c, 0x24, 0x10, // ASM: mov rcx, [rsp+0x10]
        0x48, 0x8b, 0x41, 0x30, // ASM: mov rax, [rcx+0x30]
        0xc3, // ASM: ret
    ];
    let pushed = [
        0x52, // ASM: push rdx
        0x48, 0x83, 0xec, 0x20, // ASM: sub rsp, 0x20
        0xe8, 0xb6, 0x00, 0x00, 0x00, // ASM: call 0x1100
        0x48, 0x83, 0xc4, 0x20, // ASM: add rsp, 0x20
        0x5b, // ASM: pop rbx
        0x48, 0x8b, 0x43, 0x30, // ASM: mov rax, [rbx+0x30]
        0xc3, // ASM: ret
    ];
    for body in [&stored[..], &pushed] {
        let text = two_stores_and_a_finally(body);
        in_order(&text, &["= 7;\n", "sub_140001100("]);
    }
}

/// The usual funclet, which saves the frame it is handed, takes it for its own
/// frame register and hands on the address of one local, reaches no slot
/// below that local.
///
/// # Panics
///
/// When the local's store is missing or does not stand before the call, or
/// the store below it is written.
#[test]
fn a_funclet_handing_on_one_local_leaves_the_slots_below_it_unstored() {
    let body = [
        0x48, 0x89, 0x54, 0x24, 0x10, // ASM: mov [rsp+0x10], rdx
        0x55, // ASM: push rbp
        0x48, 0x83, 0xec, 0x20, // ASM: sub rsp, 0x20
        0x48, 0x8b, 0xea, // ASM: mov rbp, rdx
        0x48, 0x8d, 0x4d, 0x28, // ASM: lea rcx, [rbp+0x28]
        0xe8, 0xaa, 0x00, 0x00, 0x00, // ASM: call 0x1100
        0x90, // ASM: nop
        0x48, 0x83, 0xc4, 0x20, // ASM: add rsp, 0x20
        0x5d, // ASM: pop rbp
        0xc3, // ASM: ret
    ];
    let text = two_stores_and_a_finally(&body);
    in_order(&text, &["= 7;\n", "sub_140001100("]);
    assert!(!text.contains("= 5;"), "{text}");
}

/// The frame stays in the register the runtime hands it in past a branch.
///
/// # Panics
///
/// When the store is missing or does not stand before the call.
#[test]
fn a_slot_a_funclet_reads_past_a_branch_is_stored_before_the_guarded_call() {
    let body = [
        0x85, 0xc9, // ASM: test ecx, ecx
        0x74, 0x04, // ASM: jz 0x1048
        0x48, 0x8b, 0x4a, 0x30, // ASM: mov rcx, [rdx+0x30]
        0xc3, // ASM: ret
    ];
    let text = two_stores_and_a_finally(&body);
    in_order(&text, &["= 7;\n", "sub_140001100("]);
}

/// A register two paths leave at two offsets may be at any from the lower
/// one up, and one a loop steps down may be anywhere.
///
/// # Panics
///
/// When a store is missing or does not stand before the call.
#[test]
fn slots_a_funclet_reads_at_an_offset_paths_disagree_on_are_all_stored() {
    let joined = [
        0x53, // ASM: push rbx
        0x48, 0x8d, 0x5a, 0x20, // ASM: lea rbx, [rdx+0x20]
        0x85, 0xc9, // ASM: test ecx, ecx
        0x74, 0x04, // ASM: jz 0x104d
        0x48, 0x8d, 0x5a, 0x30, // ASM: lea rbx, [rdx+0x30]
        0x48, 0x8b, 0x03, // ASM: mov rax, [rbx]
        0x5b, // ASM: pop rbx
        0xc3, // ASM: ret
    ];
    let stepped = [
        0x53, // ASM: push rbx
        0x48, 0x8d, 0x5a, 0x30, // ASM: lea rbx, [rdx+0x30]
        0x48, 0x83, 0xeb, 0x08, // ASM: sub rbx, 8
        0xff, 0xc9, // ASM: dec ecx
        0x75, 0xf8, // ASM: jnz 0x1045
        0x48, 0x8b, 0x03, // ASM: mov rax, [rbx]
        0x5b, // ASM: pop rbx
        0xc3, // ASM: ret
    ];
    for body in [&joined[..], &stepped] {
        let text = two_stores_and_a_finally(body);
        in_order(&text, &["= 5;\n", "= 7;\n", "sub_140001100("]);
    }
}

/// Returns two x64 functions that share one folded cleanup, and their
/// entries: each stores 5 and 7 and calls, and the cleanup hands on the
/// address of the slot that holds the 5.
///
/// # Panics
///
/// Never: the layout is fixed.
fn folded_cleanup() -> (Program, [u64; 2]) {
    let words = |words: &[u32]| -> Vec<u8> { words.iter().flat_map(|w| w.to_le_bytes()).collect() };
    let second_entry = words(&[0x1040, 0x1060, 0x2060]);
    let func_info = words(&[0x20a4, 0x1993_0522, 1, 0x20c0, 0, 0, 0, 0]);
    let unwind_map = words(&[u32::MAX, 0x1080]);
    let first: &[(usize, &[u8])] = &[
        (0x00, &[0x48, 0x83, 0xec, 0x38]), // ASM: sub rsp, 0x38
        (0x04, &[0xc7, 0x44, 0x24, 0x20, 0x05, 0x00, 0x00, 0x00]), // ASM: mov dword [rsp+0x20], 5
        (0x0c, &[0xc7, 0x44, 0x24, 0x28, 0x07, 0x00, 0x00, 0x00]), // ASM: mov dword [rsp+0x28], 7
        (0x19, &[0x31, 0xc0]),             // ASM: xor eax, eax
        (0x1b, &[0x48, 0x83, 0xc4, 0x38]), // ASM: add rsp, 0x38
        (0x1f, &[0xc3]),                   // ASM: ret
    ];
    let at = |start: usize| first.iter().map(move |&(k, b)| (start + k, b));
    let mut code: Vec<(usize, &[u8])> = at(0x1000).chain(at(0x1040)).collect();
    code.extend::<[(usize, &[u8]); 7]>([
        (0x1014, &[0xe8, 0xe7, 0x00, 0x00, 0x00]), // ASM: call 0x1100
        (0x1054, &[0xe8, 0xa7, 0x00, 0x00, 0x00]), // ASM: call 0x1100
        (0x1080, &[0x48, 0x8d, 0x4a, 0x20]),       // ASM: lea rcx, [rdx+0x20]
        (0x1084, &[0xe9, 0x77, 0x00, 0x00, 0x00]), // ASM: jmp 0x1100
        (0x204c, &second_entry),
        (0x20a0, &func_info),
        (0x20c0, &unwind_map),
    ]);
    let mut p = scoped64(&code, &[[0; 4]], 0x1020, &[4, 1, 0, 0x04, 0x62]);
    let ranges = [
        (0x1000, 0x1020),
        (0x1040, 0x1060),
        (0x1080, 0x1089),
        (0x1100, 0x1103),
    ];
    p.function_ranges = ranges.map(|(from, to)| (BASE + from, BASE + to)).to_vec();
    p.headers.exception_table = Some((BASE + 0x2040, 24));
    let parents = [BASE + 0x1000, BASE + 0x1040];
    p.headers.exception_handlers = parents
        .map(|function| ExceptionHandler {
            function,
            handler: BASE + 0x1180,
            data: BASE + 0x20a0,
        })
        .to_vec();
    (p, parents)
}

/// A cleanup the linker folded for two functions runs on the frame of
/// either, so both store what it reads.
///
/// # Panics
///
/// When a store is missing or does not stand before the call.
#[test]
fn a_cleanup_two_functions_share_is_a_reader_of_both() {
    let (p, parents) = folded_cleanup();
    for parent in parents {
        let text = decompiled(&p, parent);
        in_order(&text, &["= 5;\n", "= 7;\n", "sub_140001100("]);
    }
}

/// The load keeps every parent of a shared cleanup, so a decompile reads no
/// exception table: with the tables gone the text is the same.
///
/// # Panics
///
/// When a store is missing or does not stand before the call.
#[test]
fn a_decompile_knows_the_parents_of_a_cleanup_from_the_load() {
    let (mut p, parents) = folded_cleanup();
    let analysis = Analysis::compute(&p);
    p.headers.exception_handlers.clear();
    for parent in parents {
        let text = decompile(&p, &analysis, &Overlay::default(), parent).unwrap_or_default();
        in_order(&text, &["= 5;\n", "= 7;\n", "sub_140001100("]);
    }
}

/// The 32-bit runtime's handler for a scope table.
#[derive(Clone, Copy)]
enum Handler {
    /// `_except_handler3`, whose outermost level is -1.
    Eh3,
    /// `_except_handler3` around a second `__try` inside the first, entered
    /// by storing its index as one byte.
    Eh3Nested,
    /// `_except_handler4`, whose outermost level is -2.
    Eh4,
}

/// Builds a 32-bit image whose function registers a handler inline and calls
/// inside each `__try`.
///
/// It enters a `__try` by storing its index at `[ebp-4]`, and leaves it for
/// the outermost level, which the older compiler sets with an `or`. Only
/// `_except_handler3` has a name: the other's table is read without one.
///
/// # Arguments
///
/// * `handler` - The handler.
///
/// # Panics
///
/// Never: the layout is fixed.
fn seh32(handler: Handler) -> Program {
    const IMAGE: u64 = 0x40_0000;
    const CALL: u8 = 0xe8; // ASM: call rel32
    let enter: &[&[u8]] = match handler {
        Handler::Eh3 | Handler::Eh4 => &[
            &[0xc7, 0x45, 0xfc, 0x00, 0x00, 0x00, 0x00], // ASM: mov dword [ebp-4], 0
        ],
        Handler::Eh3Nested => &[
            &[0x83, 0x65, 0xfc, 0x00], // ASM: and dword [ebp-4], 0
            &[0xc6, 0x45, 0xfc, 0x01], // ASM: mov byte [ebp-4], 1
        ],
    };
    let (push, leave, header): ([u8; 2], &[u8], &[u32]) = match handler {
        Handler::Eh3 | Handler::Eh3Nested => (
            [0x6a, 0xff],              // ASM: push -1
            &[0x83, 0x4d, 0xfc, 0xff], // ASM: or dword [ebp-4], -1
            &[],
        ),
        Handler::Eh4 => (
            [0x6a, 0xfe],                                // ASM: push -2
            &[0xc7, 0x45, 0xfc, 0xfe, 0xff, 0xff, 0xff], // ASM: mov dword [ebp-4], -2
            &[0xffff_fffe, 0, 0xffff_fffe, 0],
        ),
    };
    let mut body = Vec::new();
    for store in enter {
        body.extend_from_slice(store);
        let next = 0x1016 + body.len() + 5;
        body.push(CALL);
        body.extend_from_slice(
            &u32::try_from(0x1100 - next)
                .unwrap_or_default()
                .to_le_bytes(),
        );
    }
    body.extend_from_slice(leave);
    body.extend_from_slice(&[0x8b, 0xe5, 0x5d, 0xc3]); // ASM: mov esp, ebp; pop ebp; ret
    let outermost = i32::from(push[1].cast_signed()).cast_unsigned();
    let mut bytes = vec![0xccu8; 0x2100];
    let code: &[(usize, &[u8])] = &[
        (0x1000, &[0x55]),       // ASM: push ebp
        (0x1001, &[0x8b, 0xec]), // ASM: mov ebp, esp
        (0x1003, &push),
        (0x1005, &[0x68, 0x00, 0x20, 0x40, 0x00]), // ASM: push 0x402000
        (0x100a, &[0x68, 0x80, 0x11, 0x40, 0x00]), // ASM: push 0x401180
        (0x100f, &[0x64, 0xa1, 0x00, 0x00, 0x00, 0x00]), // ASM: mov eax, fs:[0]
        (0x1015, &[0x50]),                         // ASM: push eax
        (0x1016, &body),
        (0x1030, &[0xb8, 0xff, 0xff, 0xff, 0xff]), // ASM: mov eax, -1
        (0x1035, &[0x8b, 0xe5]),                   // ASM: mov esp, ebp
        (0x1037, &[0x5d]),                         // ASM: pop ebp
        (0x1038, &[0xc3]),                         // ASM: ret
        (0x1040, &[0xb8, 0x01, 0x00, 0x00, 0x00]), // ASM: mov eax, 1
        (0x1045, &[0xc3]),                         // ASM: ret
        (0x1050, &[0xb8, 0xfe, 0xff, 0xff, 0xff]), // ASM: mov eax, -2
        (0x1055, &[0x8b, 0xe5]),                   // ASM: mov esp, ebp
        (0x1057, &[0x5d]),                         // ASM: pop ebp
        (0x1058, &[0xc3]),                         // ASM: ret
        (0x1100, &[0x33, 0xc0]),                   // ASM: xor eax, eax
        (0x1102, &[0xc3]),                         // ASM: ret
        (0x1180, &[0xc3]),                         // ASM: ret
    ];
    for (at, b) in code {
        bytes[*at..*at + b.len()].copy_from_slice(b);
    }
    let nested: &[u32] = match handler {
        Handler::Eh3Nested => &[0, 0x40_1040, 0x40_1050],
        Handler::Eh3 | Handler::Eh4 => &[],
    };
    let table = [header, &[outermost, 0x40_1040, 0x40_1030], nested].concat();
    for (k, v) in table.iter().enumerate() {
        bytes[0x2000 + 4 * k..0x2004 + 4 * k].copy_from_slice(&v.to_le_bytes());
    }
    let sections = vec![
        Section::mapped(".text", IMAGE + 0x1000, 0x1000, 0x1000, false, true),
        Section::mapped(".rdata", IMAGE + 0x2000, 0x2000, 0x100, false, false),
    ];
    let mut p = Program::raw(bytes, Arch::X86, IMAGE, Some(IMAGE + 0x1000), sections);
    if matches!(handler, Handler::Eh3 | Handler::Eh3Nested) {
        p.symbols.push(Symbol {
            name: "_except_handler3".to_owned(),
            addr: IMAGE + 0x1180,
            kind: SymbolKind::Local,
        });
    }
    p
}

/// A 32-bit `__try` is the instructions run while the frame's index is
/// its own: the call between the two stores is guarded, and the
/// `__except` body the scope table names is its handler.
///
/// # Panics
///
/// When the `__try` or the `__except` is missing.
#[test]
fn a_32_bit_try_level_is_a_try_except() {
    let text = decompiled(&seh32(Handler::Eh4), 0x40_1000);
    in_order(
        &text,
        &[
            "__try {\n",
            "sub_401100(",
            "} __except (",
            ") {\n",
            "return -1;\n",
            "}\n",
        ],
    );
}

/// An `__except` body that takes the stack pointer back and leaves the
/// `__try` agrees with the machine: its store of the level is left out of
/// the text on purpose.
///
/// # Panics
///
/// When the header claims a disagreement.
#[test]
fn a_level_an_except_body_stores_is_no_disagreement() {
    let mut p = seh32(Handler::Eh4);
    let body = [
        0x8b, 0x65, 0xe8, // ASM: mov esp, [ebp-0x18]
        0xc7, 0x45, 0xfc, 0xfe, 0xff, 0xff, 0xff, // ASM: mov dword [ebp-4], -2
        0x33, 0xc0, // ASM: xor eax, eax
        0xeb, 0xeb, // ASM: jmp 0x401029
    ];
    p.bytes[0x1030..0x1030 + body.len()].copy_from_slice(&body);
    let a = Analysis::compute(&p);
    let header = checked_header(&p, &a, &Overlay::default(), 0x40_1000).expect("a header");
    assert!(!header.contains("disagree"), "{header}");
}

/// Leaving a `__try` with `or dword [ebp-4], -1`, whose immediate is one
/// byte, ends it like a store of the whole level.
///
/// # Panics
///
/// When the `__try` or the `__except` is missing.
#[test]
fn a_32_bit_try_level_left_with_an_or_is_a_try_except() {
    let text = decompiled(&seh32(Handler::Eh3), 0x40_1000);
    in_order(&text, &["__try {\n", "sub_401100(", "} __except ("]);
}

/// A nested `__try` entered by storing its index as one byte guards the call
/// after the store, inside the `__try` around it.
///
/// # Panics
///
/// When a `__try` or an `__except` is missing or misplaced.
#[test]
fn a_32_bit_try_level_stored_as_a_byte_is_a_try_except() {
    let text = decompiled(&seh32(Handler::Eh3Nested), 0x40_1000);
    in_order(
        &text,
        &[
            "__try {\n",
            "sub_401100(",
            "__try {\n",
            "sub_401100(",
            "} __except (",
            "// runs sub_401050 @",
            "} __except (",
            "// runs sub_401030 @",
        ],
    );
}

/// A C++ frame an imported `_EH_prolog` builds has its `try` blocks.
///
/// The state is followed from the slot the helper keeps it in, so the one call
/// made in state 0 is guarded and those before and after it are not.
///
/// # Panics
///
/// When the `try` or its `catch` is missing, or holds another call.
#[test]
fn a_frame_an_imported_helper_builds_has_its_try_blocks() {
    let code: &[(usize, &[u8])] = &[
        (0x000, &[0xb8, 0x30, 0x11, 0x40, 0x00]), // ASM: mov eax, 0x401130
        (0x005, &[0xe8, 0x46, 0x01, 0x00, 0x00]), // ASM: call 0x401150
        (0x00a, &[0xe8, 0xf1, 0x00, 0x00, 0x00]), // ASM: call 0x401100
        (0x00f, &[0xeb, 0x00]),                   // ASM: jmp 0x401011
        (0x011, &[0xc7, 0x45, 0xfc, 0x00, 0x00, 0x00, 0x00]), // ASM: mov dword [ebp-4], 0
        (0x018, &[0xe8, 0xf3, 0x00, 0x00, 0x00]), // ASM: call 0x401110
        (0x01d, &[0x83, 0x4d, 0xfc, 0xff]),       // ASM: or dword [ebp-4], -1
        (0x021, &[0xeb, 0x00]),                   // ASM: jmp 0x401023
        (0x023, &[0xe8, 0xf8, 0x00, 0x00, 0x00]), // ASM: call 0x401120
        (0x028, &[0x8b, 0x4d, 0xf4]),             // ASM: mov ecx, [ebp-0xc]
        (0x02b, &[0x64, 0x89, 0x0d, 0x00, 0x00, 0x00, 0x00]), // ASM: mov fs:[0], ecx
        (0x032, &[0xc9, 0xc3]),                   // ASM: leave; ret
        (0x100, &[0x33, 0xc0, 0xc3]),             // ASM: xor eax, eax; ret
        (0x110, &[0x33, 0xc0, 0xc3]),             // ASM: xor eax, eax; ret
        (0x120, &[0x33, 0xc0, 0xc3]),             // ASM: xor eax, eax; ret
        (0x130, &[0xb8, 0x00, 0x20, 0x40, 0x00]), // ASM: mov eax, 0x402000
        (0x135, &[0xff, 0x25, 0x84, 0x20, 0x40, 0x00]), // ASM: jmp [0x402084]
        (0x140, &[0xb8, 0x23, 0x10, 0x40, 0x00, 0xc3]), // ASM: mov eax, 0x401023; ret
        (0x150, &[0xff, 0x25, 0x80, 0x20, 0x40, 0x00]), // ASM: jmp [0x402080]
    ];
    let mut text = vec![0xcc; 0x156];
    for (at, bytes) in code {
        text[*at..*at + bytes.len()].copy_from_slice(bytes);
    }
    let tables: &[(usize, &[u32])] = &[
        (0x00, &[0x1993_0520, 2, 0x40_2020, 1, 0x40_2030]),
        (0x20, &[u32::MAX, 0, u32::MAX, 0]),
        (0x30, &[0, 0, 1, 1, 0x40_2048]),
        (0x48, &[0x40, 0, 0, 0x40_1140]),
    ];
    let mut data = vec![0; 0x88];
    for (at, words) in tables {
        let bytes: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
        data[*at..*at + bytes.len()].copy_from_slice(&bytes);
    }
    let mut p = image_with_data(&text, &data);
    p.symbols = [
        (0x40_2080, "MSVCRT40.dll!_EH_prolog"),
        (0x40_2084, "MSVCRT40.dll!__CxxFrameHandler"),
    ]
    .map(|(addr, name)| Symbol {
        name: name.to_owned(),
        addr,
        kind: SymbolKind::Import,
    })
    .to_vec();
    let text = decompiled(&p, 0x40_1000);
    in_order(
        &text,
        &[
            "sub_401100(",
            "try {\n",
            "sub_401110(",
            "} catch (...) {\n",
            "@ 0x401140",
            "}\n",
            "sub_401120(",
        ],
    );
    let guarded = text.split_once("try {\n").map_or("", |(_, rest)| rest);
    let guarded = guarded.split_once("} catch").map_or("", |(body, _)| body);
    assert_eq!(guarded.lines().count(), 1, "{text}");
}
