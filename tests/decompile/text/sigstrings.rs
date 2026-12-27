//! Which string an assert hands its reporter names the function: the
//! signature in the function-name position, never the condition text.
//!
//! GitHub issue 28: `audio::GetDefaultSourceArray(audio::SourceType)` asserts
//! `thread_util::IsMainThread()` and `false && "Unsupported SourceType"`,
//! each call passing Clang's `__PRETTY_FUNCTION__` last. borer took the first
//! condition for the function's own signature, named it
//! `thread_util::IsMainThread`, gave it a `this`, printed the condition as
//! `__FUNCSIG__`, warned that `__FUNCSIG__` was undeclared and listed only
//! the second assert.
//!
//! A call-shaped string (`Class::Method()`) is often a trace of the
//! method's own name, so it may still name a function, unsure, when no
//! other function references it and no full signature or second such
//! string competes.

use std::fmt::Write as _;

use borer_engine::analysis::decompile::{answer_header, decompile};
use borer_engine::analysis::{Analysis, HandedBack, Overlay};
use borer_engine::num::{from_usize, lo32};
use borer_engine::program::{Arch, BinaryFormat, Program, Section, Symbol, SymbolKind};

use crate::decompiled::program64_with_data;

/// An assert renames the parameter in the signature and body, never in the file path.
#[test]
fn assert_renames_keep_source_paths_literal() {
    let code = [
        0x8b, 0x44, 0x24, 0x04, 0x85, 0xc0, 0x75,
        0x14, // ASM: mov eax,[esp+4]; test eax,eax; jnz done
        0x6a, 0x09, 0x68, 0x0f, 0x20, 0x40, 0x00, // ASM: push 9; push path
        0x68, 0x00, 0x20, 0x40, 0x00, 0xe8, 0x06, 0, 0, 0, // ASM: push condition; call report
        0x83, 0xc4, 0x0c, 0x8b, 0x00, 0xc3,
        0xc3, // ASM: add esp,12; done: mov eax,[eax]; ret; report: ret
    ];
    let p = crate::raw::image(Arch::X86, &code, b"buf.isvalid()\0\0src/a1.cc\0");
    let a = Analysis::compute(&p);
    let text =
        borer_engine::analysis::decompile::decompile_named(&p, &a, &Overlay::default(), 0x401000)
            .unwrap_or_default();
    assert!(text.contains("sub_401000(uint32_t buf)"), "{text}");
    assert!(text.contains("var1 = buf;"), "{text}");
    assert!(text.contains("// source: src/a1.cc"), "{text}");
    assert!(text.contains("\"src/a1.cc\""), "{text}");
}

/// The source file both asserts cite, at offset 0x100 of the data page.
const PATH: &str = "audio/SourceArray.cpp";

/// The first assert's condition, at offset 0x140: a call expression.
const COND1: &str = "thread_util::IsMainThread()";

/// The second assert's condition, at offset 0x180.
const COND2: &str = "false && \"Unsupported SourceType\"";

/// The pretty-function string both asserts pass last, at offset 0x200.
const PRETTY: &str = "audio::SourceArray &audio::GetDefaultSourceArray(audio::SourceType)";

/// Returns a read-only page holding the strings at their offsets, the
/// last one `last` in place of [`PRETTY`].
///
/// # Arguments
///
/// * `last` - The text each assert passes in the function-name position.
fn strings(last: &str) -> Vec<u8> {
    let mut page = vec![0u8; 0x1000];
    for (off, text) in [(0x100, PATH), (0x140, COND1), (0x180, COND2), (0x200, last)] {
        page[off..off + text.len()].copy_from_slice(text.as_bytes());
    }
    page
}

/// Returns an x64 instruction at `at` whose last four bytes reach `to`.
///
/// # Arguments
///
/// * `at` - Where the instruction starts.
/// * `op` - Its bytes before the displacement.
/// * `to` - The address it reaches.
fn rip(at: u64, op: &[u8], to: u64) -> Vec<u8> {
    let end = at + from_usize(op.len()) + 4;
    [op, &lo32(to.wrapping_sub(end)).to_le_bytes()].concat()
}

/// Returns an x64 image of the reported function at 0x1000, its callee at
/// 0x1100 reading a writable word, and the reporter as an import.
///
/// `push rbx; mov ebx, ecx; call IsMainThread; test eax, eax; jnz A;
/// assert(COND1, PATH, 54, last); A: cmp ebx, 3; je R; test ebx, ebx; jz R;
/// assert(COND2, PATH, 61, last); R: pop rbx; ret`.
///
/// # Arguments
///
/// * `last` - The text each assert passes in the function-name position.
fn x64(last: &str) -> Program {
    let data = 0x2000u64;
    let report = |at: u64, cond: u64, line: u32| {
        let mut c = rip(at, &[0x48, 0x8d, 0x0d], data + cond); // ASM: lea rcx, [cond]
        c.extend(rip(at + 7, &[0x48, 0x8d, 0x15], data + 0x100)); // ASM: lea rdx, [path]
        c.extend([&[0x41, 0xb8][..], &line.to_le_bytes()].concat()); // ASM: mov r8d, line
        c.extend(rip(at + 20, &[0x4c, 0x8d, 0x0d], data + 0x200)); // ASM: lea r9, [last]
        c.extend(rip(at + 27, &[0xff, 0x15], data)); // ASM: call [reporter]
        c
    };
    let mut code = vec![0x53, 0x89, 0xcb]; // ASM: push rbx; mov ebx, ecx
    code.extend(rip(0x1003, &[0xe8], 0x1100)); // ASM: call IsMainThread
    code.extend([0x85, 0xc0, 0x75, 0x21]); // ASM: test eax, eax; jnz +0x21
    code.extend(report(0x100c, 0x140, 54));
    code.extend([0x83, 0xfb, 0x03, 0x74, 0x25, 0x85, 0xdb, 0x74, 0x21]); // ASM: cmp ebx, 3; je +0x25; test ebx, ebx; jz +0x21
    code.extend(report(0x1036, 0x180, 61));
    code.extend([0x5b, 0xc3]); // ASM: pop rbx; ret
    let mut bytes = vec![0xccu8; 0x1000];
    bytes[..code.len()].copy_from_slice(&code);
    let callee = rip(0x1100, &[0x8b, 0x05], 0x3000); // ASM: mov eax, [flag]
    bytes[0x100..0x106].copy_from_slice(&callee);
    bytes[0x106] = 0xc3; // ASM: ret
    bytes.extend(strings(last));
    bytes.resize(0x3000, 0);
    let mut p = Program::raw(
        bytes,
        Arch::X86_64,
        0,
        Some(0x1000),
        vec![
            Section::mapped(".text", 0x1000, 0, 0x1000, false, true),
            Section::mapped(".rdata", data, 0x1000, 0x1000, false, false),
            Section::mapped(".data", 0x3000, 0x2000, 0x1000, true, false),
        ],
    );
    p.symbols.push(Symbol {
        name: "libc!assert_fail".to_owned(),
        addr: data,
        kind: SymbolKind::Import,
    });
    p
}

/// Returns the arm64 `adrp rd, to; add rd, rd, lo12(to)` placed at `pc`.
///
/// # Arguments
///
/// * `pc` - Where the `adrp` is.
/// * `rd` - The register.
/// * `to` - The address it forms.
fn address_of(pc: u64, rd: u32, to: u64) -> [u32; 2] {
    let pages = lo32((to >> 12).wrapping_sub(pc >> 12));
    let adrp = 0x9000_0000 | ((pages & 3) << 29) | (((pages >> 2) & 0x7_ffff) << 5) | rd;
    [
        adrp,
        0x9100_0000 | (lo32(to & 0xfff) << 10) | (rd << 5) | rd,
    ]
}

/// Returns the arm64 words of a branch at `pc` to `to` under `op`, the
/// offset in words placed at `shift` and masked to `mask`.
///
/// # Arguments
///
/// * `op` - The instruction with a zero offset.
/// * `pc` - Where it is.
/// * `to` - Where it goes.
/// * `shift` - The offset field's lowest bit.
/// * `mask` - The offset field's width as a mask.
fn branch(op: u32, pc: u64, to: u64, shift: u32, mask: u32) -> u32 {
    op | ((lo32(to.wrapping_sub(pc) >> 2) & mask) << shift)
}

/// Returns an arm64 image of the reported function at 0x10000, its callee
/// reading a writable word, and a named reporter.
///
/// The function holds the same code as [`x64`], `w19` keeping the
/// parameter across the call.
///
/// # Arguments
///
/// * `last` - The text each assert passes in the function-name position.
fn arm64(last: &str) -> Program {
    let (base, data, callee, reporter) = (0x1_0000u64, 0x1_1000u64, 0x1_0100u64, 0x1_0180u64);
    let mut w: Vec<u32> = vec![0xa9be_7bfd, 0x9100_03fd, 0xf900_0bf3, 0x2a00_03f3]; // ASM: stp x29, x30, [sp, #-0x20]!; mov x29, sp; str x19, [sp, #0x10]; mov w19, w0
    let pc = |w: &Vec<u32>| base + 4 * from_usize(w.len());
    w.push(branch(0x9400_0000, pc(&w), callee, 0, 0x3ff_ffff)); // ASM: bl IsMainThread
    let skip1 = pc(&w) + 4 * 9;
    w.push(branch(0x3500_0000, pc(&w), skip1, 5, 0x7_ffff)); // ASM: cbnz w0, A
    let report = |w: &mut Vec<u32>, cond: u64, line: u32| {
        for (rd, to) in [(0, data + cond), (1, data + 0x100)] {
            let at = pc(w);
            w.extend(address_of(at, rd, to)); // ASM: adrp xN, s; add xN, xN, lo12(s)
        }
        w.push(0x5280_0002 | (line << 5)); // ASM: mov w2, line
        let at = pc(w);
        w.extend(address_of(at, 3, data + 0x200)); // ASM: adrp x3, last; add x3, x3, lo12(last)
        let at = pc(w);
        w.push(branch(0x9400_0000, at, reporter, 0, 0x3ff_ffff)); // ASM: bl assert_fail
    };
    report(&mut w, 0x140, 54);
    let done = pc(&w) + 4 * 11;
    w.push(0x7100_0e7f); // ASM: cmp w19, #3
    let at = pc(&w);
    w.push(branch(0x5400_0000, at, done, 5, 0x7_ffff)); // ASM: b.eq R
    let at = pc(&w);
    w.push(branch(0x3400_0013, at, done, 5, 0x7_ffff)); // ASM: cbz w19, R
    report(&mut w, 0x180, 61);
    w.extend([0xf940_0bf3, 0xa8c2_7bfd, 0xd65f_03c0]); // ASM: ldr x19, [sp, #0x10]; ldp x29, x30, [sp], #0x20; ret
    let mut code: Vec<u8> = w.iter().flat_map(|x| x.to_le_bytes()).collect();
    code.resize(0x100, 0);
    let flag = address_of(callee, 8, 0x1_2000);
    for x in [flag[0], 0xb940_0100, 0xd65f_03c0] {
        code.extend(x.to_le_bytes()); // ASM: adrp x8, flag; ldr w0, [x8]; ret
    }
    code.resize(0x180, 0);
    code.extend(0xd65f_03c0u32.to_le_bytes()); // ASM: ret (assert_fail)
    code.resize(0x1000, 0);
    code.extend(strings(last));
    code.resize(0x3000, 0);
    let mut p = Program::raw(
        code,
        Arch::Arm64,
        0,
        Some(base),
        vec![
            Section::mapped(".text", base, 0, 0x1000, false, true),
            Section::mapped(".rodata", data, 0x1000, 0x1000, false, false),
            Section::mapped(".data", 0x1_2000, 0x2000, 0x1000, true, false),
        ],
    );
    p.symbols.push(Symbol {
        name: "assert_fail".to_owned(),
        addr: reporter,
        kind: SymbolKind::Local,
    });
    p
}

/// Checks what the reported shape decompiles to on one target.
///
/// # Arguments
///
/// * `p` - The image, [`PRETTY`] in the function-name position.
/// * `entry` - The function.
/// * `callee` - The real `IsMainThread`.
fn the_pretty_function_names_it(p: &Program, entry: u64, callee: u64) {
    let a = Analysis::compute(p);
    let name = a.function(entry).and_then(|f| f.name.clone());
    assert_eq!(name.as_deref(), Some("audio::GetDefaultSourceArray"));
    assert_eq!(a.function(callee).and_then(|f| f.name.clone()), None);
    let text = decompile(p, &a, &Overlay::default(), entry).unwrap_or_default();
    let signature = text
        .lines()
        .find_map(|l| l.strip_prefix("// signature: "))
        .unwrap_or("");
    assert!(
        signature.starts_with("audio::SourceArray &audio::GetDefaultSourceArray(")
            && !signature.contains("this"),
        "{text}"
    );
    assert!(text.contains(&format!("\"{COND1}\"")), "{text}");
    assert!(text.contains("__FUNCSIG__"), "{text}");
    let header = answer_header(p, &a, &Overlay::default(), entry, None).unwrap_or_default();
    assert!(!header.contains("__FUNCSIG__"), "{header}");
    assert!(
        text.contains("// asserts: thread_util::IsMainThread(), false && 'Unsupported SourceType'"),
        "{text}"
    );
}

/// The reported shape names the function by the pretty-function string
/// both asserts pass, prints the condition as its literal, lists both
/// asserts and names nothing after the condition, on x64 and arm64.
#[test]
fn the_shared_pretty_function_names_the_asserting_function() {
    the_pretty_function_names_it(&x64(PRETTY), 0x1000, 0x1100);
    the_pretty_function_names_it(&arm64(PRETTY), 0x1_0000, 0x1_0100);
}

/// An asserting function's header points at the source file its asserts
/// cite, on x64 and arm64.
#[test]
fn an_assert_points_at_its_source_on_x64_and_arm64() {
    let step = "// next: borer://sources/SourceArray.cpp (the source file they cite)";
    for (p, entry) in [(x64(PRETTY), 0x1000), (arm64(PRETTY), 0x1_0000)] {
        let a = Analysis::compute(&p);
        let header = answer_header(&p, &a, &Overlay::default(), entry, None).unwrap_or_default();
        assert!(header.lines().any(|l| l == step), "{header}");
    }
}

/// The unsure wording a name from a trace string carries.
const UNSURE: &str = "// name: unsure: a trace string only this function references";

/// Apple's assert passes the function's unqualified name beside the
/// condition, and the condition names nothing.
///
/// `__assert_rtn(__func__, file, line, "thread_util::IsMainThread()")`: the
/// name differs from the trace's last segment, on x64 and arm64.
#[test]
fn an_apple_assert_condition_names_nothing() {
    let func = "GetDefaultSourceArray";
    for (p, entry) in [(x64(func), 0x1000), (arm64(func), 0x1_0000)] {
        let a = Analysis::compute(&p);
        assert_eq!(a.function(entry).and_then(|f| f.name.clone()), None);
        let text = decompile(&p, &a, &Overlay::default(), entry).expect("decompiles");
        assert!(text.contains(&format!("\"{COND1}\"")), "{text}");
        assert!(!text.contains("__FUNCSIG__"), "{text}");
    }
}

/// A call-shaped string only one function references, with no full
/// signature and no name word beside it, names it with the unsure wording,
/// no types, no `this` and no `__FUNCSIG__`, on x64 and arm64.
#[test]
fn a_lone_trace_names_its_function_unsure() {
    let last = "(no name)";
    for (p, entry) in [(x64(last), 0x1000), (arm64(last), 0x1_0000)] {
        let a = Analysis::compute(&p);
        let f = a.function(entry).expect("a function");
        assert_eq!(f.name.as_deref(), Some("thread_util::IsMainThread"));
        assert!(f.signature.is_none());
        let header = answer_header(&p, &a, &Overlay::default(), entry, None).unwrap_or_default();
        assert!(header.lines().any(|l| l == UNSURE), "{header}");
        let text = decompile(&p, &a, &Overlay::default(), entry).expect("decompiles");
        let signature = text.lines().find(|l| l.starts_with("// signature: "));
        assert!(signature.is_some_and(|s| !s.contains("this")), "{text}");
        assert!(text.contains(&format!("\"{COND1}\"")), "{text}");
        assert!(!text.contains("__FUNCSIG__"), "{text}");
    }
}

/// Returns the text of the function at `entry`, and its `// signature: `
/// line without that mark.
///
/// # Arguments
///
/// * `p` - The image.
/// * `entry` - The function.
fn printed(p: &Program, entry: u64) -> (String, String) {
    let a = Analysis::compute(p);
    let text = decompile(p, &a, &Overlay::default(), entry).unwrap_or_default();
    let line = text
        .lines()
        .find_map(|l| l.strip_prefix("// signature: "))
        .unwrap_or("")
        .to_owned();
    (text, line)
}

/// Returns what [`printed`] does of the x64 shape's function, `last` in the
/// function-name position.
///
/// # Arguments
///
/// * `last` - The text each assert passes in the function-name position.
fn signature_line(last: &str) -> (String, String) {
    printed(&x64(last), 0x1000)
}

/// `static` and `virtual` are no part of the return type, and say whether
/// the function takes an object.
#[test]
fn static_and_virtual_settle_the_object() {
    let (text, line) = signature_line("static void audio::Mixer::Reset()");
    assert!(
        line.starts_with("void audio::Mixer::Reset(") && !line.contains("this"),
        "{text}"
    );
    let (text, line) = signature_line("virtual void audio::Mixer::Reset()");
    assert_eq!(
        line, "void audio::Mixer::Reset(audio::Mixer *this)",
        "{text}"
    );
}

/// A static function declared to return a `float` returns the float
/// register, not the integer one the string's address was left in.
#[test]
fn a_static_float_returns_the_float_register() {
    use borer_engine::analysis::render::function_summary;
    let code = [
        0xf3, 0x0f, 0x58, 0xc0, // ASM: addss xmm0,xmm0
        0x48, 0x8d, 0x05, 0xf5, 0x0f, 0x00, 0x00, // ASM: lea rax,[rip+0xff5]
        0xc3, // ASM: ret
    ];
    let p = program64_with_data(&code, b"static float ns::Math::Twice(float)\0");
    let a = Analysis::compute(&p);
    let text = decompile(&p, &a, &Overlay::default(), 0x1_4000_1000).expect("decompiles");
    let returned = text
        .lines()
        .find(|l| l.trim().starts_with("return "))
        .unwrap_or("");
    assert!(
        returned.contains("a1") && !returned.contains('"') && !returned.contains("__FUNCSIG__"),
        "{text}"
    );
    let summary = function_summary(&p, &a, &Overlay::default(), 0x1_4000_1000).unwrap_or_default();
    assert!(
        summary.contains("declared: static float ns::Math::Twice(float); from "),
        "{summary}"
    );
}

/// Registers that a class passed or returned by value explains show no
/// object on System V.
///
/// On Microsoft x64 every place past the declared ones does.
#[test]
fn a_class_by_value_is_no_object_on_system_v() {
    let two_words = [
        0x8d, 0x04, 0x37, // ASM: lea eax,[rdi+rsi]
        0x48, 0x8d, 0x0d, 0xf6, 0x0f, 0x00, 0x00, // ASM: lea rcx,[rip+0xff6]
        0xc3, // ASM: ret
    ];
    let floats = [
        0xf3, 0x0f, 0x58, 0xc1, // ASM: addss xmm0,xmm1
        0x48, 0x8d, 0x05, 0xf5, 0x0f, 0x00, 0x00, // ASM: lea rax,[rip+0xff5]
        0xc3, // ASM: ret
    ];
    let result = [
        0x89, 0x37, // ASM: mov [rdi],esi
        0x48, 0x8d, 0x0d, 0xf7, 0x0f, 0x00, 0x00, // ASM: lea rcx,[rip+0xff7]
        0x48, 0x89, 0xf8, // ASM: mov rax,rdi
        0xc3, // ASM: ret
    ];
    for (code, signature, start) in [
        (&two_words[..], "int ns::Size(ns::Text)", "int ns::Size("),
        (
            &floats[..],
            "float ns::Length(ns::Vec3)",
            "float ns::Length(",
        ),
        (&result[..], "Text ns::Make(int)", "Text ns::Make("),
    ] {
        let mut p = program64_with_data(code, format!("{signature}\0").as_bytes());
        p.format = BinaryFormat::Elf;
        let (text, line) = printed(&p, 0x1_4000_1000);
        assert!(line.starts_with(start) && !line.contains("this"), "{text}");
    }
    let places = [
        0x8d, 0x04, 0x11, // ASM: lea eax,[rcx+rdx]
        0x48, 0x8d, 0x0d, 0xf6, 0x0f, 0x00, 0x00, // ASM: lea rcx,[rip+0xff6]
        0xc3, // ASM: ret
    ];
    let p = program64_with_data(&places, b"int ns::Size(ns::Text)\0");
    let (text, line) = printed(&p, 0x1_4000_1000);
    assert_eq!(line, "int ns::Size(ns *this, ns::Text a2)", "{text}");
}

/// A method taking an enum by value on System V has its object once another
/// signature spells its class, and none is made up before.
///
/// Such an enum is spelled as a class of two words is.
#[test]
fn a_known_class_gives_a_method_its_object_on_system_v() {
    let mut code = vec![
        0xe8, 0x0b, 0x00, 0x00, 0x00, // ASM: call 0x140001010
        0xe8, 0x16, 0x00, 0x00, 0x00, // ASM: call 0x140001020
        0xc3, // ASM: ret
    ];
    code.resize(0x10, 0xcc);
    code.extend([
        0x89, 0x77, 0x08, // ASM: mov [rdi+8],esi
        0x48, 0x8d, 0x05, 0xe6, 0x0f, 0x00, 0x00, // ASM: lea rax,[0x140002000]
        0xc3, // ASM: ret
    ]);
    code.resize(0x20, 0xcc);
    code.extend([
        0x48, 0x8d, 0x05, 0xd9, 0x10, 0x00, 0x00, // ASM: lea rax,[0x140002100]
        0x8b, 0x47, 0x08, // ASM: mov eax,[rdi+8]
        0xc3, // ASM: ret
    ]);
    let set_mode = |draw: &str| {
        let mut data = b"void ns::Grid::SetMode(ns::Mode)\0".to_vec();
        data.resize(0x100, 0);
        data.extend(draw.as_bytes());
        data.push(0);
        let mut p = program64_with_data(&code, &data);
        p.format = BinaryFormat::Elf;
        printed(&p, 0x1_4000_1010)
    };
    let (text, line) = set_mode("int ns::Draw(ns::Grid *)");
    assert_eq!(
        line, "void ns::Grid::SetMode(ns::Grid *this, ns::Mode a2)",
        "{text}"
    );
    let (text, line) = set_mode("int ns::Draw(int)");
    assert!(line.starts_with("void ns::Grid::SetMode("), "{text}");
    assert!(!line.contains("this") && !line.contains("Mode a"), "{text}");
}

/// Where [`arm64_method`] puts its method.
const METHOD: u64 = 0x1_0100;

/// Returns an arm64 image of a function at 0x10000 calling the one at
/// [`METHOD`], which references its own signature string.
///
/// # Arguments
///
/// * `passes` - What the caller does between saving its frame and the call.
/// * `body` - The method's words before it takes the string's address in
///   `x9` and returns.
/// * `signature` - The string.
fn arm64_method(passes: &[u32], body: &[u32], signature: &str) -> Program {
    let (base, data) = (0x1_0000u64, 0x1_1000u64);
    let mut caller = vec![0xa9bf_7bfd, 0x9100_03fd]; // ASM: stp x29, x30, [sp, #-0x10]!; mov x29, sp
    caller.extend(passes);
    let at = base + 4 * from_usize(caller.len());
    caller.push(branch(0x9400_0000, at, METHOD, 0, 0x3ff_ffff)); // ASM: bl METHOD
    caller.extend([0xa8c1_7bfd, 0xd65f_03c0]); // ASM: ldp x29, x30, [sp], #0x10; ret
    let mut method = body.to_vec();
    method.extend(address_of(METHOD + 4 * from_usize(body.len()), 9, data)); // ASM: adrp x9, string; add x9, x9, lo12(string)
    method.push(0xd65f_03c0); // ASM: ret
    let bytes = |words: &[u32]| -> Vec<u8> { words.iter().flat_map(|w| w.to_le_bytes()).collect() };
    let mut image = bytes(&caller);
    image.resize(0x100, 0);
    image.extend(bytes(&method));
    image.resize(0x1000, 0);
    image.extend(signature.as_bytes());
    image.resize(0x2000, 0);
    Program::raw(
        image,
        Arch::Arm64,
        0,
        Some(base),
        vec![
            Section::mapped(".text", base, 0, 0x1000, false, true),
            Section::mapped(".rodata", data, 0x1000, 0x1000, false, false),
        ],
    )
}

/// A method that reads one register more than its signature declares takes
/// its object, on x64 and on arm64.
#[test]
fn a_method_takes_its_object_on_x64_and_arm64() {
    let last = "void audio::Mixer::Reset()";
    for (p, entry) in [(x64(last), 0x1000), (arm64(last), 0x1_0000)] {
        let (text, line) = printed(&p, entry);
        assert_eq!(
            line, "void audio::Mixer::Reset(audio::Mixer *this)",
            "{text}"
        );
    }
}

/// An arm64 method's object is `x0` and its declared parameters follow it,
/// in its header, its body, its class's layout and a call to it.
#[test]
fn an_arm64_method_s_parameters_follow_its_object() {
    use borer_engine::analysis::classes::class_layout;
    let p = arm64_method(
        &[
            0x9100_4001, // ASM: add x1, x0, #0x10
            0x1e2e_1000, // ASM: fmov s0, #1.0
        ],
        &[
            0xb940_0028, // ASM: ldr w8, [x1]
            0xb900_3008, // ASM: str w8, [x0, #0x30]
            0xbd00_3400, // ASM: str s0, [x0, #0x34]
        ],
        "void ns::Grid::Init(const ns::Box &, float)",
    );
    let (text, line) = printed(&p, METHOD);
    assert_eq!(
        line, "void ns::Grid::Init(ns::Grid *this, const ns::Box &a2, float a3)",
        "{text}"
    );
    let mut words = text.split(|c: char| !c.is_ascii_alphanumeric());
    assert!(!words.any(|w| w == "x0" || w == "x1"), "{text}");
    let a = Analysis::compute(&p);
    let fields = class_layout(&p, &a, &Overlay::default(), "ns::Grid")
        .map(|l| l.fields.into_keys().collect::<Vec<u64>>());
    assert_eq!(fields, Some(vec![0x30, 0x34]));
    let (text, _) = printed(&p, 0x1_0000);
    assert!(text.contains("ns::Grid::Init(a1, a1 + 16, 1.0f)"), "{text}");
}

/// The address an arm64 method writes its result at takes `x8` and none of
/// the declared places.
///
/// The header and a call list it after the object, one a prototype states
/// too, and the parameter past it keeps its class.
#[test]
fn an_arm64_result_pointer_moves_no_parameter() {
    use borer_engine::analysis::decompile::decompile_named;
    use borer_engine::analysis::protos::Proto;
    let p = arm64_method(
        &[
            0x9100_4001, // ASM: add x1, x0, #0x10
            0x9100_8008, // ASM: add x8, x0, #0x20
        ],
        &[
            0xb940_0829, // ASM: ldr w9, [x1, #0x8]
            0xb900_0109, // ASM: str w9, [x8]
            0xb900_3009, // ASM: str w9, [x0, #0x30]
        ],
        "ns::Text ns::Grid::Name(const ns::Box *)",
    );
    let (text, line) = printed(&p, METHOD);
    assert_eq!(
        line, "ns::Text ns::Grid::Name(ns::Grid *this, ns::Text *result, const ns::Box *a2)",
        "{text}"
    );
    let a = Analysis::compute(&p);
    let mut o = named_field("ns::Box", 8, "width");
    for stated in [None, Some("ns::Text (GridS *this, const ns::Box *)")] {
        if let Some(stated) = stated {
            let proto = Proto::parse(stated).expect("a prototype");
            o.prototypes.insert(METHOD, proto);
        }
        let text = decompile_named(&p, &a, &o, METHOD).unwrap_or_default();
        assert!(text.contains(" *this, ns::Text *result, const "), "{text}");
        assert!(text.contains("a2->width"), "{text}");
        let text = decompile_named(&p, &a, &o, 0x1_0000).unwrap_or_default();
        let call = "ns::Grid::Name(a1, a1 + 32, a1 + 16)";
        assert!(text.contains(call), "{text}");
    }
}

/// A class an arm64 PE function returns may take an argument register, so
/// the one past those it declares is no object.
///
/// Without such a class it is one.
#[test]
fn a_class_an_arm64_pe_returns_is_no_object() {
    let body = [0xb900_0001]; // ASM: str w1, [x0]
    for (signature, object) in [
        ("class ns::Text __cdecl ns::Make(int)", false),
        ("void __cdecl ns::Grid::Set(int)", true),
    ] {
        let mut p = arm64_method(&[], &body, signature);
        p.format = BinaryFormat::Pe;
        let (text, line) = printed(&p, METHOD);
        assert!(line.contains("ns::") && !line.contains("int a1"), "{text}");
        assert_eq!(line.contains("this"), object, "{text}");
    }
}

/// Returns an overlay that names one field of a class.
///
/// # Arguments
///
/// * `class` - The class.
/// * `off` - The field's offset in bytes.
/// * `name` - Its name.
fn named_field(class: &str, off: u64, name: &str) -> Overlay {
    let field = borer_engine::analysis::stated::Field {
        name: name.to_owned(),
        ty: None,
    };
    let mut o = Overlay::default();
    let fields = o.fields.entry(class.to_owned()).or_default();
    fields.insert(off, field);
    o
}

/// A class split over two registers leaves its own places untyped, and the
/// parameter after it stands one register later with its type and fields.
///
/// More registers than a split class and an object explain type nothing.
#[test]
fn a_split_class_moves_the_parameters_after_it() {
    use borer_engine::analysis::decompile::decompile_named;
    let signature = "bool ns::Parse(std::string_view, ns::Out *)";
    let named = named_field("ns::Out", 8, "size");
    let sysv = |store: &[u8], string: u8| {
        let mut code = store.to_vec();
        code.extend([0x8b, 0x07]); // ASM: mov eax,[rdi]
        code.extend([0x48, 0x8d, 0x0d, string, 0x0f, 0x00, 0x00]); // ASM: lea rcx,[0x140002000]
        code.push(0xc3); // ASM: ret
        let mut p = program64_with_data(&code, format!("{signature}\0").as_bytes());
        p.format = BinaryFormat::Elf;
        (p, 0x1_4000_1000)
    };
    let arm64 = |store: u32| {
        let body = [store, 0xb940_0000]; // ASM: ldr w0, [x0]
        (arm64_method(&[], &body, signature), METHOD)
    };
    for ((p, entry), count, typed) in [
        (sysv(&[0x89, 0x72, 0x08], 0xf4), 3, true), // ASM: mov [rdx+8],esi
        (sysv(&[0x44, 0x89, 0x42, 0x08], 0xf3), 5, false), // ASM: mov [rdx+8],r8d
        (arm64(0xb900_0841), 3, true),              // ASM: str w1, [x2, #0x8]
        (arm64(0xb900_0845), 6, false),             // ASM: str w5, [x2, #0x8]
    ] {
        let (text, line) = printed(&p, entry);
        assert!(line.starts_with("bool ns::Parse("), "{text}");
        assert!(!line.contains("string_view"), "{text}");
        assert_eq!(line.contains("ns::Out *a3)"), typed, "{text}");
        assert_eq!(line.contains("ns::Out"), typed, "{text}");
        assert_eq!(line.split(", ").count(), count, "{text}");
        let a = Analysis::compute(&p);
        let text = decompile_named(&p, &a, &named, entry).unwrap_or_default();
        assert_eq!(text.contains("a3->size"), typed, "{text}");
    }
}

/// A float after a split class on arm64 keeps its own register, and the
/// integer registers are listed before it.
#[test]
fn a_float_after_a_split_class_stays_a_float_on_arm64() {
    let body = [
        0xb900_0841, // ASM: str w1, [x2, #0x8]
        0xbd00_0c40, // ASM: str s0, [x2, #0xc]
        0xb940_0000, // ASM: ldr w0, [x0]
    ];
    let signature = "bool ns::Draw(std::string_view, ns::Out *, float)";
    let (text, line) = printed(&arm64_method(&[], &body, signature), METHOD);
    assert!(line.ends_with(", ns::Out *a3, float a4)"), "{text}");
    assert!(text.contains("= a4"), "{text}");
    assert!(!text.contains("= a3"), "{text}");
}

/// A System V method that reads one register past its object and its
/// parameters is passed the address of its result.
#[test]
fn a_method_that_reads_one_register_more_lists_its_result() {
    let code = [
        0x8b, 0x06, // ASM: mov eax,[rsi]
        0x01, 0xd0, // ASM: add eax,edx
        0x89, 0x07, // ASM: mov [rdi],eax
        0x48, 0x8d, 0x0d, 0xf3, 0x0f, 0x00, 0x00, // ASM: lea rcx,[0x140002000]
        0x48, 0x89, 0xf8, // ASM: mov rax,rdi
        0xc3, // ASM: ret
    ];
    let mut p = program64_with_data(&code, b"std::string ns::Grid::Name(ns::Mode) const\0");
    p.format = BinaryFormat::Elf;
    let (text, line) = printed(&p, 0x1_4000_1000);
    let list = "(ns::Grid *this, std::string *result, ns::Mode a3)";
    assert!(line.contains(list), "{text}");
}

/// The address of a class returned by value in the first register moves the
/// declared parameters one later.
///
/// More registers than a result and an object explain type nothing.
#[test]
fn a_result_in_the_first_register_moves_the_parameters() {
    let code = |store: u8| {
        [
            0x89, store, // ASM: mov [rdi],esi or mov [rdi],ecx
            0x48, 0x8d, 0x0d, 0xf7, 0x0f, 0x00, 0x00, // ASM: lea rcx,[rip+0xff7]
            0x48, 0x89, 0xf8, // ASM: mov rax,rdi
            0xc3, // ASM: ret
        ]
    };
    for (declared, name) in [("int", "int a"), ("const ns::Box *", "const ns::Box *a")] {
        for (store, count, typed) in [(0x37, 2, true), (0x0f, 4, false)] {
            let signature = format!("Text ns::Make({declared})\0");
            let mut p = program64_with_data(&code(store), signature.as_bytes());
            p.format = BinaryFormat::Elf;
            let (text, line) = printed(&p, 0x1_4000_1000);
            assert!(line.starts_with("Text ns::Make("), "{text}");
            assert!(!line.contains("this"), "{text}");
            assert_eq!(line.contains(&format!(", {name}2)")), typed, "{text}");
            assert_eq!(line.contains(name), typed, "{text}");
            assert_eq!(line.split(", ").count(), count, "{text}");
        }
    }
}

/// What a System V function hands back tells the address of its result from
/// an object and a parameter, one the code never reads included.
#[test]
fn a_function_that_hands_back_its_first_argument_lists_a_result() {
    let writes = [
        0xc7, 0x07, 0x01, 0x00, 0x00, 0x00, // ASM: mov dword [rdi],1
        0x48, 0x8d, 0x0d, 0xf3, 0x0f, 0x00, 0x00, // ASM: lea rcx,[0x140002000]
        0x48, 0x89, 0xf8, // ASM: mov rax,rdi
        0xc3, // ASM: ret
    ];
    let reads = [
        0x8b, 0x47, 0x08, // ASM: mov eax,[rdi+8]
        0x48, 0x8d, 0x0d, 0xf6, 0x0f, 0x00, 0x00, // ASM: lea rcx,[0x140002000]
        0xc3, // ASM: ret
    ];
    for (code, signature, list) in [
        (
            &writes[..],
            "static ns::Big ns::Factory::Make(int)",
            "(ns::Big *result, int a2)",
        ),
        (
            &writes[..],
            "std::string ns::Grid::TypeName()",
            "(std::string *result)",
        ),
        (
            &writes[..],
            "std::string ns::Grid::TypeName() const",
            "(ns::Grid *this, std::string *result)",
        ),
        (
            &reads[..],
            "ns::Mode ns::Grid::GetMode()",
            "(ns::Grid *this)",
        ),
    ] {
        let mut p = program64_with_data(code, format!("{signature}\0").as_bytes());
        p.format = BinaryFormat::Elf;
        let (text, line) = printed(&p, 0x1_4000_1000);
        assert!(line.contains(list), "{signature}: {text}");
    }
}

/// A method of a known class that never reads its object lists the address of
/// its result alone, which is what the first register holds.
#[test]
fn a_known_class_types_no_result_as_its_object() {
    let mut code = vec![
        0xe8, 0x0b, 0x00, 0x00, 0x00, // ASM: call 0x140001010
        0xe8, 0x16, 0x00, 0x00, 0x00, // ASM: call 0x140001020
        0xc3, // ASM: ret
    ];
    code.resize(0x10, 0xcc);
    code.extend([
        0xc6, 0x07, 0x01, // ASM: mov byte [rdi],1
        0x48, 0x8d, 0x0d, 0xe6, 0x0f, 0x00, 0x00, // ASM: lea rcx,[0x140002000]
        0x48, 0x89, 0xf8, // ASM: mov rax,rdi
        0xc3, // ASM: ret
    ]);
    code.resize(0x20, 0xcc);
    code.extend([
        0x48, 0x8d, 0x05, 0xd9, 0x10, 0x00, 0x00, // ASM: lea rax,[0x140002100]
        0x8b, 0x47, 0x08, // ASM: mov eax,[rdi+8]
        0xc3, // ASM: ret
    ]);
    let mut data = b"std::string ns::Grid::TypeName()\0".to_vec();
    data.resize(0x100, 0);
    data.extend(b"int ns::Draw(ns::Grid *)\0");
    let mut p = program64_with_data(&code, &data);
    p.format = BinaryFormat::Elf;
    let (text, line) = printed(&p, 0x1_4000_1010);
    assert!(line.contains("TypeName(std::string *result)"), "{text}");
    assert!(!line.contains("this"), "{text}");
}

/// A tail call leaves it open what a function hands back, so the registers it
/// reads place its declared parameter.
#[test]
fn a_tail_call_shows_no_result() {
    let mut code = vec![
        0xe8, 0x0b, 0x00, 0x00, 0x00, // ASM: call 0x140001010
        0xe8, 0x16, 0x00, 0x00, 0x00, // ASM: call 0x140001020
        0xc3, // ASM: ret
    ];
    code.resize(0x10, 0xcc);
    code.extend([
        0x8b, 0x3f, // ASM: mov edi,[rdi]
        0x4c, 0x8d, 0x15, 0xe7, 0x0f, 0x00, 0x00, // ASM: lea r10,[0x140002000]
        0xe9, 0x02, 0x00, 0x00, 0x00, // ASM: jmp 0x140001020
    ]);
    code.resize(0x20, 0xcc);
    code.extend([0x8d, 0x47, 0x01, 0xc3]); // ASM: lea eax,[rdi+1]; ret
    let mut p = program64_with_data(&code, b"static ns::Error ns::Load(const ns::Box *)\0");
    p.format = BinaryFormat::Elf;
    let a = Analysis::compute(&p);
    let handed = a.classes.hands_back.get(&0x1_4000_1010);
    assert_eq!(handed, Some(&HandedBack::Unknown));
    let (text, line) = printed(&p, 0x1_4000_1010);
    assert!(line.contains("Load(const ns::Box *a1"), "{text}");
    assert!(!line.contains("result"), "{text}");
}

/// A class returned through memory keeps its `result` when the declared class
/// came in vector registers or on the stack, which leaves `rdi` to it.
#[test]
fn a_class_in_no_integer_register_leaves_the_result_its_own() {
    let vectors = [
        0xf3, 0x0f, 0x11, 0x07, // ASM: movss [rdi],xmm0
        0xf3, 0x0f, 0x11, 0x4f, 0x04, // ASM: movss [rdi+4],xmm1
        0x48, 0x8d, 0x0d, 0xf0, 0x0f, 0x00, 0x00, // ASM: lea rcx,[0x140002000]
        0x48, 0x89, 0xf8, // ASM: mov rax,rdi
        0xc3, // ASM: ret
    ];
    let stack = [
        0x8b, 0x44, 0x24, 0x08, // ASM: mov eax,[rsp+8]
        0x89, 0x07, // ASM: mov [rdi],eax
        0x48, 0x8d, 0x0d, 0xf3, 0x0f, 0x00, 0x00, // ASM: lea rcx,[0x140002000]
        0x48, 0x89, 0xf8, // ASM: mov rax,rdi
        0xc3, // ASM: ret
    ];
    let frame = [
        0x55, // ASM: push rbp
        0x48, 0x89, 0xe5, // ASM: mov rbp,rsp
        0x8b, 0x45, 0x10, // ASM: mov eax,[rbp+0x10]
        0x89, 0x07, // ASM: mov [rdi],eax
        0x48, 0x8d, 0x0d, 0xf0, 0x0f, 0x00, 0x00, // ASM: lea rcx,[0x140002000]
        0x48, 0x89, 0xf8, // ASM: mov rax,rdi
        0x5d, // ASM: pop rbp
        0xc3, // ASM: ret
    ];
    for (code, signature) in [
        (
            &frame[..],
            "static ns::Mat4 ns::Mat4::Translate(ns::Offsets)",
        ),
        (
            &vectors[..],
            "static ns::Mat4 ns::Mat4::Translate(ns::Vec3)",
        ),
        (
            &stack[..],
            "static ns::Mat4 ns::Mat4::Translate(ns::Offsets)",
        ),
    ] {
        let mut p = program64_with_data(code, format!("{signature}\0").as_bytes());
        p.format = BinaryFormat::Elf;
        let (text, line) = printed(&p, 0x1_4000_1000);
        assert!(line.contains("Translate(ns::Mat4 *result"), "{text}");
        assert!(!line.contains("ns::Vec3"), "{text}");
        assert!(!line.contains("ns::Offsets"), "{text}");
    }
}

/// The address a prologue takes of the caller's stack to realign its own
/// frame is no argument read there, so the declared types keep their places.
#[test]
fn a_realigned_frame_shows_no_class_on_the_stack() {
    let code = [
        0x4c, 0x8d, 0x54, 0x24, 0x08, // ASM: lea r10,[rsp+8]
        0x48, 0x83, 0xe4, 0xe0, // ASM: and rsp,-0x20
        0x89, 0x3e, // ASM: mov [rsi],edi
        0x48, 0x8d, 0x0d, 0xee, 0x0f, 0x00, 0x00, // ASM: lea rcx,[0x140002000]
        0x49, 0x8d, 0x62, 0xf8, // ASM: lea rsp,[r10-8]
        0xc3, // ASM: ret
    ];
    let mut p = program64_with_data(&code, b"static void ns::Put(ns::Mode, ns::Out *)\0");
    p.format = BinaryFormat::Elf;
    let (text, line) = printed(&p, 0x1_4000_1000);
    assert!(line.contains("(ns::Mode a1, ns::Out *a2"), "{text}");
}

/// Returns a System V image of a method of `ns::Page` that calls
/// `ns::Grid::Load` at 0x140001100 with two of its fields.
///
/// # Arguments
///
/// * `load` - The callee's signature string.
fn page_calls_load(load: &str) -> Program {
    let mut code = vec![
        0x48, 0x8d, 0x77, 0x20, // ASM: lea rsi,[rdi+0x20]
        0x48, 0x83, 0xc7, 0x10, // ASM: add rdi,0x10
        0xe8, 0xf3, 0x00, 0x00, 0x00, // ASM: call 0x140001100
        0x48, 0x8d, 0x05, 0xec, 0x10, 0x00, 0x00, // ASM: lea rax,[0x140002100]
        0xc3, // ASM: ret
    ];
    code.resize(0x100, 0xcc);
    code.extend([
        0x8b, 0x46, 0x08, // ASM: mov eax,[rsi+8]
        0x89, 0x47, 0x30, // ASM: mov [rdi+0x30],eax
        0x48, 0x8d, 0x0d, 0xf3, 0x0e, 0x00, 0x00, // ASM: lea rcx,[0x140002000]
        0xc3, // ASM: ret
    ]);
    let mut data = format!("{load}\0").into_bytes();
    data.resize(0x100, 0);
    data.extend(b"ns::Grid *ns::Page::Paint() const\0");
    let mut p = program64_with_data(&code, &data);
    p.format = BinaryFormat::Elf;
    p
}

/// A System V method that reads its object and its declared parameters and
/// no more hands its result back in registers, so no `result` is listed.
#[test]
fn a_method_that_reads_no_result_pointer_lists_none() {
    for load in [
        "ns::Error ns::Grid::Load(const ns::Box *)",
        "ns::Error ns::Grid::Load(const ns::Box *) const",
    ] {
        let p = page_calls_load(load);
        let (text, line) = printed(&p, 0x1_4000_1100);
        let header = "ns::Error ns::Grid::Load(ns::Grid *this, const ns::Box *a2)";
        assert!(line.starts_with(header), "{text}");
        let (text, _) = printed(&p, 0x1_4000_1000);
        let call = "ns::Grid::Load((uintptr_t)this + 16, (uintptr_t)this + 32)";
        assert!(text.contains(call), "{text}");
    }
}

/// A field whose address a System V call passes takes the declared type of
/// its register, and none where a split class may stand.
#[test]
fn a_call_types_the_field_past_a_split_class_on_system_v() {
    let split = [
        0x48, 0x89, 0x37, // ASM: mov [rdi],rsi
        0x89, 0x57, 0x08, // ASM: mov [rdi+8],edx
        0x48, 0x8d, 0x05, 0xf3, 0x0e, 0x00, 0x00, // ASM: lea rax,[0x140002000]
        0xc3, // ASM: ret
    ];
    let plain = [
        0x89, 0x3e, // ASM: mov [rsi],edi
        0x48, 0x8d, 0x05, 0xf7, 0x0e, 0x00, 0x00, // ASM: lea rax,[0x140002000]
        0xc3, // ASM: ret
    ];
    for (callee, signature, typed) in [
        (
            &split[..],
            "bool ns::Parse(std::string_view, ns::Out *)",
            [None, Some("ns::Out")],
        ),
        (
            &plain[..],
            "bool ns::Parse(int, ns::Out *)",
            [Some("ns::Out"), None],
        ),
    ] {
        let mut code = vec![
            0x48, 0x8d, 0x77, 0x10, // ASM: lea rsi,[rdi+0x10]
            0x48, 0x8d, 0x57, 0x20, // ASM: lea rdx,[rdi+0x20]
            0xe8, 0xf3, 0x00, 0x00, 0x00, // ASM: call 0x140001100
            0xc3, // ASM: ret
        ];
        code.resize(0x100, 0xcc);
        code.extend(callee);
        let mut p = program64_with_data(&code, format!("{signature}\0").as_bytes());
        p.format = BinaryFormat::Elf;
        p.symbols.push(Symbol {
            name: "ns::Grid::Load".to_owned(),
            addr: 0x1_4000_1000,
            kind: SymbolKind::Local,
        });
        let a = Analysis::compute(&p);
        let got = [0x10, 0x20].map(|off| {
            let field = ("ns::Grid".to_owned(), off);
            a.classes.field_types.get(&field).map(String::as_str)
        });
        assert_eq!(got, typed, "{signature}");
    }
}

/// A call that passes a class in two registers types the local the declared
/// pointer receives, and none from the halves of the class.
///
/// Where the callee may take an object too, the pointer's place is open. One
/// that passes the address of its result first types the local after it.
#[test]
fn a_call_types_no_local_from_half_a_class_on_system_v() {
    use borer_engine::analysis::vtables::ClassInfo;
    let split = "static bool ns::Fill(std::shared_ptr<ns::Box> *, ns::Text)";
    let open = "bool ns::Fill(std::shared_ptr<ns::Box> *, ns::Text)";
    let hidden = "Text ns::Make(std::shared_ptr<ns::Box> *, int)";
    for (signature, local, typed) in [
        (split, 0x08, true),
        (split, 0x10, false),
        (open, 0x08, false),
        (hidden, 0x08, false),
        (hidden, 0x10, true),
    ] {
        let mut code = vec![
            0x48, 0x83, 0xec, 0x28, // ASM: sub rsp,0x28
            0x48, 0x8d, 0x7c, 0x24, 0x08, // ASM: lea rdi,[rsp+8]
            0x48, 0x8d, 0x74, 0x24, 0x10, // ASM: lea rsi,[rsp+0x10]
            0xba, 0x03, 0x00, 0x00, 0x00, // ASM: mov edx,3
            0xe8, 0xe8, 0x00, 0x00, 0x00, // ASM: call 0x140001100
            0x48, 0x8b, 0x7c, 0x24, local, // ASM: mov rdi,[rsp+local]
            0x48, 0x8b, 0x07, // ASM: mov rax,[rdi]
            0xff, 0x10, // ASM: call [rax]
            0xe8, 0xd9, 0x01, 0x00, 0x00, // ASM: call 0x140001200
            0x48, 0x83, 0xc4, 0x28, // ASM: add rsp,0x28
            0xc3, // ASM: ret
        ];
        code.resize(0x100, 0xcc);
        code.extend([
            0x48, 0x89, 0x37, // ASM: mov [rdi],rsi
            0x89, 0x57, 0x08, // ASM: mov [rdi+8],edx
            0x48, 0x8d, 0x0d, 0xf3, 0x0e, 0x00, 0x00, // ASM: lea rcx,[rip+0xef3]
            0x48, 0x89, 0xf8, // ASM: mov rax,rdi
            0xc3, // ASM: ret
        ]);
        code.resize(0x200, 0xcc);
        code.extend([0xff, 0x47, 0x10, 0xc3]); // ASM: inc dword [rdi+0x10]; ret
        let mut p = program64_with_data(&code, format!("{signature}\0").as_bytes());
        p.format = BinaryFormat::Elf;
        let mut a = Analysis::compute(&p);
        let info = ClassInfo {
            name: "ns::Box".to_owned(),
            slots: vec![0x1_4000_1200],
            ..ClassInfo::default()
        };
        a.classes.by_name.insert("ns::Box".to_owned(), info);
        let o = Overlay::default();
        let method = borer_engine::analysis::name_of(&a, &o, 0x1_4000_1200);
        let text = decompile(&p, &a, &o, 0x1_4000_1000).unwrap_or_default();
        assert_eq!(text.contains(&format!("->{method}(")), typed, "{text}");
    }
}

/// A class layout types the field whose address a declared pointer receives
/// and none from the halves of a class passed in two registers.
#[test]
fn a_class_layout_types_no_field_from_half_a_class_on_system_v() {
    use borer_engine::analysis::classes::class_layout;
    let mut code = vec![
        0x48, 0x8d, 0x05, 0xf9, 0x10, 0x00, 0x00, // ASM: lea rax,[0x140002100]
        0x48, 0x8d, 0x77, 0x10, // ASM: lea rsi,[rdi+0x10]
        0x48, 0x8d, 0x7f, 0x20, // ASM: lea rdi,[rdi+0x20]
        0xba, 0x03, 0x00, 0x00, 0x00, // ASM: mov edx,3
        0xe8, 0xe7, 0x00, 0x00, 0x00, // ASM: call 0x140001100
        0xc3, // ASM: ret
    ];
    code.resize(0x100, 0xcc);
    code.extend([
        0x48, 0x89, 0x37, // ASM: mov [rdi],rsi
        0x89, 0x57, 0x08, // ASM: mov [rdi+8],edx
        0x48, 0x8d, 0x05, 0xf3, 0x0e, 0x00, 0x00, // ASM: lea rax,[0x140002000]
        0xc3, // ASM: ret
    ]);
    let mut data = b"static bool ns::Fill(ns::Box *, ns::Text)\0".to_vec();
    data.resize(0x100, 0);
    data.extend(b"void ns::Grid::Draw()\0");
    let mut p = program64_with_data(&code, &data);
    p.format = BinaryFormat::Elf;
    let a = Analysis::compute(&p);
    let layout = class_layout(&p, &a, &Overlay::default(), "ns::Grid").expect("a layout");
    let types = |off: u64| -> Vec<&str> {
        let field = layout.fields.get(&off);
        let types = field.into_iter().flat_map(|f| &f.types);
        types.map(String::as_str).collect()
    };
    assert_eq!(types(0x20), ["ns::Box"]);
    assert!(types(0x10).is_empty(), "{:?}", types(0x10));
}

/// A class layout types the fields a method and its declared parameter
/// receive in order where the method reads no address of its result.
#[test]
fn a_class_layout_reads_no_result_a_method_does_not_take() {
    use borer_engine::analysis::classes::class_layout;
    let p = page_calls_load("ns::Error ns::Grid::Load(const ns::Box *) const");
    let a = Analysis::compute(&p);
    let layout = class_layout(&p, &a, &Overlay::default(), "ns::Page").expect("a layout");
    for (off, ty) in [(0x10, "ns::Grid"), (0x20, "ns::Box")] {
        let field = layout.fields.get(&off);
        let only = field.is_some_and(|f| f.types.iter().eq([ty]));
        assert!(only, "{off:#x}: {field:?}");
    }
}

/// A stated prototype that lists the hidden result and no `this` keeps the
/// declared class after the result, on Microsoft x64.
///
/// It guards the place that class has always had there, which reading a
/// stated `this` must not move.
#[test]
fn a_stated_result_keeps_the_declared_class_in_its_place() {
    use borer_engine::analysis::decompile::decompile_named;
    use borer_engine::analysis::protos::Proto;
    let code = [
        0x8b, 0x42, 0x08, // ASM: mov eax,[rdx+8]
        0x89, 0x01, // ASM: mov [rcx],eax
        0x4c, 0x8d, 0x15, 0xf4, 0x0f, 0x00, 0x00, // ASM: lea r10,[rip+0xff4]
        0xc3, // ASM: ret
    ];
    let signature = b"class ns::Text __cdecl ns::Make(const ns::Box *)\0";
    let p = program64_with_data(&code, signature);
    let a = Analysis::compute(&p);
    let entry = 0x1_4000_1000;
    let mut o = named_field("ns::Box", 8, "width");
    let stated = "ns::Text (ns::Text *result, const ns::Box *)";
    let proto = Proto::parse(stated).expect("a prototype");
    o.prototypes.insert(entry, proto);
    let text = decompile_named(&p, &a, &o, entry).unwrap_or_default();
    assert!(text.contains("a2->width"), "{text}");
}

/// Registers a signature does not explain prove no object and stay
/// parameters.
///
/// Two more than it declares say the string does not describe the code. A
/// result comes back through `x8`, so it explains neither, and the register
/// before a 16-byte value may be one it skips.
#[test]
fn undeclared_registers_are_no_object_on_arm64() {
    let sum = [0x8b01_0000]; // ASM: add x0, x0, x1
    let put = [
        0xf900_0043, // ASM: str x3, [x2]
        0xb900_0840, // ASM: str w0, [x2, #0x8]
    ];
    for (body, signature, count) in [
        (&sum[..], "void audio::Reset()", 2),
        (&sum[..], "ns::Text ns::Make()", 2),
        (&put[..], "void ns::Put(int, __int128)", 4),
    ] {
        let p = arm64_method(&[], body, signature);
        let (text, line) = printed(&p, METHOD);
        let open = signature.split_inclusive('(').next().unwrap_or_default();
        assert!(line.starts_with(open), "{text}");
        assert!(!line.contains("this"), "{text}");
        assert_eq!(line.split(", ").count(), count, "{text}");
    }
}

/// An arm64 method whose object nothing shows prints its declared parameter
/// first, so a class layout leaves that one untyped.
#[test]
fn a_class_layout_leaves_an_arm64_parameter_that_is_no_object() {
    use borer_engine::analysis::apply::from_class;
    use borer_engine::analysis::classes::ClassLayout;
    use std::collections::BTreeMap;
    let p = arm64_method(
        &[],
        &[0xb900_0801], // ASM: str w1, [x0, #0x8]
        "void ns::Grid::SetMode(ns::Mode)",
    );
    let a = Analysis::compute(&p);
    let mut layout = ClassLayout {
        name: "ns::Grid".to_owned(),
        methods: vec![METHOD],
        fields: BTreeMap::new(),
        labels: BTreeMap::new(),
        sampled: false,
    };
    layout.fields.entry(8).or_default().widths.insert(32);
    let plan = from_class(&p, &a, &Overlay::default(), &layout, "GridS").expect("a plan");
    assert!(plan.prototypes.is_empty(), "{:?}", plan.notes);
    let noted = |n: &String| n.contains("is not the object");
    assert!(plan.notes.iter().any(noted), "{:?}", plan.notes);
}

/// Asserts the name the asserting function takes on x64 and arm64.
///
/// # Arguments
///
/// * `last` - The text each assert passes in the function-name position.
/// * `name` - The name wanted.
fn names_it(last: &str, name: Option<&str>) {
    for (p, entry) in [(x64(last), 0x1000), (arm64(last), 0x1_0000)] {
        let a = Analysis::compute(&p);
        let got = a.function(entry).and_then(|f| f.name.as_deref());
        assert_eq!(got, name, "{last} at {entry:#x}");
    }
}

/// A signature in an anonymous namespace and one with a function type among
/// its parameters name their function, not the condition beside them.
#[test]
fn a_parenthesis_in_a_signature_keeps_its_name() {
    names_it(
        "void (anonymous namespace)::Load()",
        Some("(anonymous namespace)::Load"),
    );
    names_it(
        "void audio::Each(std::function<void (int)>)",
        Some("audio::Each"),
    );
}

/// A declaration that gives no name still says the condition beside it is
/// not the function's.
#[test]
fn a_declaration_without_a_name_stops_a_condition() {
    let long = format!(
        "void audio::Mix({}int)",
        "const audio::Source &, ".repeat(30)
    );
    for last in [
        "void Box<T>::Grow() [with T = int]",
        "void Box<int>::Grow() [T = int]",
        "auto audio::Load()::(anonymous class)::operator()(int) const",
        "audio::Load()::<lambda(int)>",
        "void audio::Load()::Local::Run()",
        "void Each(std::function<void (int)>)",
        "Item *Load(int)",
        "T Twice(T) [with T = int]",
        "audio::<lambda(int)>",
        "void (*audio::Get(int))(float)",
        long.as_str(),
    ] {
        names_it(last, None);
    }
}

/// A caller names a function of an anonymous namespace whole, and its text
/// agrees with the binary's calls.
#[test]
fn a_caller_spells_an_anonymous_namespace() {
    use borer_engine::analysis::decompile::traces::{Structure, check_structure};
    let p = reporters(&[&[0x3a0]]);
    let a = Analysis::compute(&p);
    let o = Overlay::default();
    let text = decompile(&p, &a, &o, 0x1000).expect("decompiles");
    assert!(text.contains("(anonymous namespace)::Load("), "{text}");
    assert_eq!(
        check_structure(&p, &a, &o, 0x1000, &text),
        Structure::Agrees,
        "{text}"
    );
}

/// A caller passes arguments to a function of an anonymous namespace and to
/// a call operator, and its text agrees with the binary's calls.
#[test]
fn a_caller_passes_arguments_to_a_parenthesized_name() {
    use borer_engine::analysis::decompile::traces::{Structure, check_structure};
    let main = |number: &[u8]| {
        let mut code = vec![0x48, 0x83, 0xec, 0x28]; // ASM: sub rsp,0x28
        code.extend(number);
        code.extend([0xe8, 0x12, 0x00, 0x00, 0x00]); // ASM: call 0x140001020
        code.extend([0x48, 0x83, 0xc4, 0x28, 0xc3]); // ASM: add rsp,0x28; ret
        code.resize(0x20, 0xcc);
        code.extend([0x48, 0x8d, 0x05, 0xd9, 0x0f, 0x00, 0x00]); // ASM: lea rax,[rip+0xfd9]
        code
    };
    let mut load = main(&[0xb9, 0x05, 0x00, 0x00, 0x00]); // ASM: mov ecx,5
    load.extend([0x89, 0xc8, 0xc3]); // ASM: mov eax,ecx; ret
    let mut less = main(&[0xba, 0x05, 0x00, 0x00, 0x00]); // ASM: mov edx,5
    less.extend([0x8b, 0x01, 0x01, 0xd0, 0xc3]); // ASM: mov eax,[rcx]; add eax,edx; ret
    for (code, signature, name) in [
        (
            load,
            "int audio::(anonymous namespace)::Load(int)",
            "audio::(anonymous namespace)::Load(",
        ),
        (
            less,
            "int audio::Less::operator()(int) const",
            "audio::Less::operator()(",
        ),
    ] {
        let p = program64_with_data(&code, format!("{signature}\0").as_bytes());
        let a = Analysis::compute(&p);
        let (o, entry) = (Overlay::default(), 0x1_4000_1000);
        let text = decompile(&p, &a, &o, entry).unwrap_or_default();
        let mut calls = text.lines().filter_map(|l| Some(l.split_once(name)?.1));
        assert!(calls.any(|passed| passed.contains("5)")), "{text}");
        assert_eq!(
            check_structure(&p, &a, &o, entry, &text),
            Structure::Agrees,
            "{text}"
        );
    }
}

/// The trace-like string at offset 0x260 of the data page.
///
/// A second candidate beside [`COND1`]; name words follow it,
/// `audio::Store` at 0x280, `audio::Load` at 0x2c0, `Load` at 0x300 and
/// `Store` at 0x320; full signatures follow, `void audio::Load()` at 0x340
/// and `void (anonymous namespace)::Load()` at 0x3a0, then prose that
/// spells a call at 0x400, 0x440 and 0x480.
const OTHER: &str = "audio::Load()";

/// Returns an x64 image whose `main` at 0x1000 calls one function per
/// entry of `funcs`, the k-th at 0x1100 + 0x40 k, each passing the
/// strings at its data offsets to the reporter one call each.
///
/// # Arguments
///
/// * `funcs` - Per function, the data-page offsets of the strings it passes.
fn reporters(funcs: &[&[u64]]) -> Program {
    let data = 0x2000u64;
    let mut bytes = vec![0xccu8; 0x1000];
    let mut main = Vec::new();
    for (k, offs) in (0u64..).zip(funcs) {
        let entry = 0x1100 + 0x40 * k;
        main.extend(rip(0x1000 + 5 * k, &[0xe8], entry)); // ASM: call function k
        let mut code = Vec::new();
        for off in *offs {
            let at = entry + from_usize(code.len());
            code.extend(rip(at, &[0x48, 0x8d, 0x0d], data + off)); // ASM: lea rcx, [string]
            code.extend(rip(at + 7, &[0xff, 0x15], data)); // ASM: call [reporter]
        }
        code.push(0xc3); // ASM: ret
        let at = usize::try_from(entry - 0x1000).unwrap_or(0);
        bytes[at..at + code.len()].copy_from_slice(&code);
    }
    main.push(0xc3); // ASM: ret
    bytes[..main.len()].copy_from_slice(&main);
    let mut page = strings(PRETTY);
    for (off, text) in [
        (0x260, OTHER),
        (0x280, "audio::Store"),
        (0x2c0, "audio::Load"),
        (0x300, "Load"),
        (0x320, "Store"),
        (0x340, "void audio::Load()"),
        (0x3a0, "void (anonymous namespace)::Load()"),
        (0x400, "Calling GetVersion()"),
        (0x440, "SELECT COUNT(*)"),
        (0x480, "Checking audio::IsValid(audio::Get())"),
    ] {
        page[off..off + text.len()].copy_from_slice(text.as_bytes());
    }
    bytes.extend(page);
    let mut p = Program::raw(
        bytes,
        Arch::X86_64,
        0,
        Some(0x1000),
        vec![
            Section::mapped(".text", 0x1000, 0, 0x1000, false, true),
            Section::mapped(".rdata", data, 0x1000, 0x1000, false, false),
        ],
    );
    p.symbols.push(Symbol {
        name: "libc!assert_fail".to_owned(),
        addr: data,
        kind: SymbolKind::Import,
    });
    p
}

/// Returns the names of the functions [`reporters`] placed.
///
/// # Arguments
///
/// * `funcs` - As [`reporters`] takes them.
fn names(funcs: &[&[u64]]) -> Vec<Option<String>> {
    let p = reporters(funcs);
    let a = Analysis::compute(&p);
    (0u64..)
        .take(funcs.len())
        .map(|k| a.function(0x1100 + 0x40 * k).and_then(|f| f.name.clone()))
        .collect()
}

/// Condition text two functions reference names neither; a full signature
/// beside a call-shaped string wins; two call-shaped strings name nothing.
#[test]
fn a_trace_names_only_the_one_function_with_no_better_evidence() {
    assert_eq!(names(&[&[0x140], &[0x140]]), [None, None]);
    assert_eq!(
        names(&[&[0x140, 0x200]]),
        [Some("audio::GetDefaultSourceArray".to_owned())]
    );
    assert_eq!(names(&[&[0x140, 0x260]]), [None]);
    assert_eq!(names(&[&[0x260]]), [Some("audio::Load".to_owned())]);
}

/// Prose that calls or counts something declares nothing, so the trace
/// beside it still names the function.
#[test]
fn prose_beside_a_trace_keeps_its_name() {
    for prose in [0x400, 0x440, 0x480] {
        let got = names(&[&[0x260, prose]]);
        assert_eq!(got, [Some("audio::Load".to_owned())], "{prose:#x}");
    }
}

/// A bare `__FUNCTION__`-style name or a `__func__`-style identifier that
/// differs from the trace blocks it, and one that agrees keeps it.
#[test]
fn a_bare_function_name_decides_a_trace() {
    assert_eq!(names(&[&[0x260, 0x280]]), [None]);
    assert_eq!(names(&[&[0x260, 0x2c0]]), [Some("audio::Load".to_owned())]);
    assert_eq!(names(&[&[0x280]]), [None]);
    assert_eq!(names(&[&[0x260, 0x320]]), [None]);
    assert_eq!(names(&[&[0x260, 0x300]]), [Some("audio::Load".to_owned())]);
}

/// A full signature of the trace's name anywhere proves the trace a call:
/// the trace names nothing and the signature's function takes the name
/// unnumbered, whichever comes first.
#[test]
fn a_full_signature_elsewhere_outranks_a_trace() {
    let load = Some("audio::Load".to_owned());
    assert_eq!(names(&[&[0x260], &[0x340]]), [None, load.clone()]);
    assert_eq!(names(&[&[0x340], &[0x260]]), [load, None]);
}

/// An exported pack leaves a trace name out and says so, so loading the
/// pack back names nothing for certain that the program only guessed.
#[test]
fn a_trace_name_stays_out_of_an_exported_pack() {
    use borer_engine::analysis::NameSource;
    use borer_engine::analysis::sigs::export_pack;
    use borer_engine::pack::{Pack, Packs};
    let p = reporters(&[&[0x260]]);
    let a = Analysis::compute(&p);
    let f = a.function(0x1100).expect("a function");
    assert_eq!(f.name_source, NameSource::Trace);
    let text = export_pack(&p, &a, &Overlay::default(), "probe", true);
    assert!(!text.contains("audio::Load"), "{text}");
    assert!(
        text.contains("# 1 names read from a trace string are left out"),
        "{text}"
    );
    let (pack, _) = Pack::parse(&text, "probe.borer").expect("the export reads");
    let b = Analysis::compute_with(&p, std::sync::Arc::new(Packs { packs: vec![pack] }));
    let f = b.function(0x1100).expect("a function");
    assert_eq!(f.name_source, NameSource::Trace);
}

/// The first bytes of a [`reporters`] function passing one string, its
/// displacements wildcarded.
const ONE_CALL: &str = "488D0D????????FF15????????C3";

/// The first bytes of a [`reporters`] function passing two strings.
const TWO_CALLS: &str = "488D0D????????FF15????????488D0D????????FF15????????C3";

/// Returns the analysis of `p` with a pack naming functions by their first
/// bytes loaded.
///
/// # Arguments
///
/// * `p` - The image.
/// * `lines` - Each function's first bytes and the name the pack gives it.
fn with_pack(p: &Program, lines: &[(&str, &str)]) -> Analysis {
    use borer_engine::pack::{Pack, Packs};
    let mut text = "pack probe 1\nabout names by first bytes\n\n[names]\n".to_owned();
    for (bytes, name) in lines {
        let _ = writeln!(text, "fn {bytes} {name}");
    }
    let pack = Pack::parse(&text, "probe.borer").map_or_else(|_| None, |(pack, _)| Some(pack));
    let packs = Packs {
        packs: pack.into_iter().collect(),
    };
    Analysis::compute_with(p, std::sync::Arc::new(packs))
}

/// A trace name is the weakest: a pack naming its function replaces it,
/// and a pack giving another function the trace's text removes it.
#[test]
fn a_later_name_outranks_a_trace() {
    use borer_engine::analysis::NameSource;
    let p = reporters(&[&[0x260]]);
    let a = with_pack(&p, &[(ONE_CALL, "audio::Real")]);
    let f = a.function(0x1100).expect("a function");
    assert_eq!(
        (f.name.as_deref(), f.name_source),
        (Some("audio::Real"), NameSource::Pack)
    );
    let p = reporters(&[&[0x260], &[0x2c0, 0x320]]);
    let a = with_pack(&p, &[(TWO_CALLS, "audio::Load")]);
    let names = |e: u64| a.function(e).and_then(|f| f.name.clone());
    assert_eq!(names(0x1140).as_deref(), Some("audio::Load"));
    assert_eq!(names(0x1100), None);
}

/// A symbol spelling the trace's text, at a data address or at another
/// function's entry, proves the trace a call: the trace names nothing.
#[test]
fn a_symbol_or_function_name_outranks_a_trace() {
    let symbol = |addr: u64| Symbol {
        name: "audio::Load".to_owned(),
        addr,
        kind: SymbolKind::Local,
    };
    let mut p = reporters(&[&[0x260]]);
    p.symbols.push(symbol(0x2400));
    let a = Analysis::compute(&p);
    assert_eq!(a.function(0x1100).and_then(|f| f.name.clone()), None);
    let mut p = reporters(&[&[0x260], &[0x320]]);
    p.symbols.push(symbol(0x1140));
    let a = Analysis::compute(&p);
    let names = |e: u64| a.function(e).and_then(|f| f.name.clone());
    assert_eq!(names(0x1140).as_deref(), Some("audio::Load"));
    assert_eq!(names(0x1100), None);
}
