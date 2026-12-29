//! Tests that run a call's text as ISO C: it passes what its callee takes, all of it set.
//!
//! Each fixture is a hand-assembled System V caller at 0x401000 and its
//! callee after it in a raw image, unless the test says otherwise. The
//! caller's text runs beside the binary as ISO C, as certify reads it
//! ([`iso_agrees`]), so an argument that reads a register no line sets
//! fails the run as it fails certify.

#![expect(
    clippy::missing_panics_doc,
    clippy::expect_used,
    reason = "assertions are the point of a test"
)]

use borer_engine::analysis::decompile::decompile;
use borer_engine::analysis::protos::Proto;
use borer_engine::analysis::render::{Verdict, calls_tsv, check_generated_iso};
use borer_engine::analysis::{Analysis, Overlay};
use borer_engine::program::{Arch, BinaryFormat, Program};

/// Builds a System V image of `code` at 0x401000, entered there.
///
/// # Arguments
///
/// * `code` - The bytes of `.text`, at most a page.
fn sysv(code: &[u8]) -> Program {
    let mut p = crate::raw::image(Arch::X86_64, code, &[]);
    p.format = BinaryFormat::Elf;
    p
}

/// Runs a function's text as ISO C beside the binary on eight inputs, as
/// certify does, and requires every run to agree.
///
/// # Arguments
///
/// * `p` - The program.
/// * `entry` - The function.
///
/// # Returns
///
/// The text, for the caller's own assertions.
#[expect(
    clippy::expect_used,
    reason = "a text that does not read has no useful recovery"
)]
pub(crate) fn iso_agrees(p: &Program, entry: u64) -> String {
    let a = Analysis::compute(p);
    let o = Overlay::default();
    let text = decompile(p, &a, &o, entry).unwrap_or_default();
    let rows = check_generated_iso(p, &a, &o, entry, 8, 1, 20_000).expect("the text reads");
    assert!(
        !rows.is_empty() && rows.iter().all(|(_, v)| *v == Verdict::Agrees),
        "{rows:?}\n{text}"
    );
    text
}

/// An epilogue releases its frame on its own path even when an
/// instruction that leaves the stack pointer alone sits among its pops.
///
/// In `add rsp, 0x20; mov eax, ebx; pop rbx; ret` the frame scan's walk
/// back from the `ret` stopped at the `mov`, so the `add` counted for the
/// code after it in the image, and the local at `[rsp+0x18]` there read as
/// the second stack argument: the callee took eight parameters, and its
/// caller passed `rsi` to `r9`, which nothing set.
#[test]
fn an_epilogue_steps_over_what_leaves_the_stack_alone() {
    let code = [
        0xbf, 0x05, 0x00, 0x00, 0x00, // ASM: mov edi,5
        0xe8, 0x06, 0x00, 0x00, 0x00, // ASM: call 0x401010
        0xc3, // ASM: ret
        0xcc, 0xcc, 0xcc, 0xcc, 0xcc, // ASM: int3 (padding)
        0x53, // ASM: push rbx
        0x48, 0x83, 0xec, 0x20, // ASM: sub rsp,0x20
        0x89, 0xfb, // ASM: mov ebx,edi
        0x85, 0xff, // ASM: test edi,edi
        0x74, 0x09, // ASM: je 0x401024
        0x48, 0x83, 0xc4, 0x20, // ASM: add rsp,0x20
        0x89, 0xd8, // ASM: mov eax,ebx
        0x5b, // ASM: pop rbx
        0xc3, // ASM: ret
        0xcc, // ASM: int3 (padding)
        0x89, 0x7c, 0x24, 0x18, // ASM: mov [rsp+0x18],edi
        0x8b, 0x44, 0x24, 0x18, // ASM: mov eax,[rsp+0x18]
        0x48, 0x83, 0xc4, 0x20, // ASM: add rsp,0x20
        0x5b, // ASM: pop rbx
        0xc3, // ASM: ret
    ];
    let p = sysv(&code);
    let a = Analysis::compute(&p);
    assert_eq!(a.function(0x401010).map(|f| f.stack_args), Some(0));
    let text = iso_agrees(&p, 0x401000);
    assert!(text.contains("sub_401010(5)"), "{text}");
}

/// A tail jump to a variadic function hands on no stack word of the
/// function jumping.
///
/// The variadic callee homes `rdx` to `r9` for `va_start` and takes the
/// address of its list's stack part, `[rsp+0x60]` over its 0x58-byte
/// frame, which its frame scan counts as one stack argument. The wrapper
/// that sets `esi` and `edx` and jumps to it was read as handing that word
/// on, so it took seven parameters and its caller passed `rsi` to `r9`,
/// which nothing set.
#[test]
fn a_tail_jump_to_a_variadic_function_hands_on_no_stack_word() {
    let code = [
        0xbf, 0x05, 0x00, 0x00, 0x00, // ASM: mov edi,5
        0xe8, 0x06, 0x00, 0x00, 0x00, // ASM: call 0x401010
        0xc3, // ASM: ret
        0xcc, 0xcc, 0xcc, 0xcc, 0xcc, // ASM: int3 (padding)
        0x89, 0xfe, // ASM: mov esi,edi
        0xba, 0x07, 0x00, 0x00, 0x00, // ASM: mov edx,7
        0x31, 0xc0, // ASM: xor eax,eax
        0xe9, 0x02, 0x00, 0x00, 0x00, // ASM: jmp 0x401020
        0xcc, 0xcc, // ASM: int3 (padding)
        0x48, 0x83, 0xec, 0x58, // ASM: sub rsp,0x58
        0x48, 0x89, 0x54, 0x24, 0x30, // ASM: mov [rsp+0x30],rdx
        0x48, 0x89, 0x4c, 0x24, 0x38, // ASM: mov [rsp+0x38],rcx
        0x4c, 0x89, 0x44, 0x24, 0x40, // ASM: mov [rsp+0x40],r8
        0x4c, 0x89, 0x4c, 0x24, 0x48, // ASM: mov [rsp+0x48],r9
        0x84, 0xc0, // ASM: test al,al
        0x48, 0x8d, 0x44, 0x24, 0x60, // ASM: lea rax,[rsp+0x60]
        0x8b, 0x44, 0x24, 0x30, // ASM: mov eax,[rsp+0x30]
        0x01, 0xf0, // ASM: add eax,esi
        0x48, 0x83, 0xc4, 0x58, // ASM: add rsp,0x58
        0xc3, // ASM: ret
    ];
    let text = iso_agrees(&sysv(&code), 0x401000);
    assert!(text.contains("sub_401010(5)"), "{text}");
}

/// A read far above the frame is no argument, not the 32nd one.
///
/// `or qword [rsp+0x1000], 0` over a 0x18-byte frame is a stack probe's
/// touch, 509 words above the return address: the frame scan counted it
/// as the last of 32 stack arguments, so the callee took 38 parameters and
/// its caller passed `rsi` to `r9`, which nothing set.
#[test]
fn a_read_far_above_the_frame_is_no_argument() {
    let code = [
        0xbf, 0x05, 0x00, 0x00, 0x00, // ASM: mov edi,5
        0xe8, 0x06, 0x00, 0x00, 0x00, // ASM: call 0x401010
        0xc3, // ASM: ret
        0xcc, 0xcc, 0xcc, 0xcc, 0xcc, // ASM: int3 (padding)
        0x48, 0x83, 0xec, 0x18, // ASM: sub rsp,0x18
        0x85, 0xff, // ASM: test edi,edi
        0x75, 0x09, // ASM: jne 0x401021
        0x48, 0x83, 0x8c, 0x24, 0x00, 0x10, 0x00, 0x00, 0x00, // ASM: or qword [rsp+0x1000],0
        0x89, 0xf8, // ASM: mov eax,edi
        0x48, 0x83, 0xc4, 0x18, // ASM: add rsp,0x18
        0xc3, // ASM: ret
    ];
    let p = sysv(&code);
    let a = Analysis::compute(&p);
    assert_eq!(a.function(0x401010).map(|f| f.stack_args), Some(0));
    let text = iso_agrees(&p, 0x401000);
    assert!(text.contains("sub_401010(5)"), "{text}");
}

/// A variadic function's register save area is no parameter read, so a
/// function calling it takes nothing through it.
///
/// The callee takes all six integer registers fixed and saves `xmm0` to
/// `xmm7` behind `test al, al`, the count of vector arguments its caller
/// filled, as GCC builds openssh's `sshlog`. Those stores read as the
/// eight vector registers handed on, so the function calling it took nine
/// parameters, and its own caller passed `xmm0` to `xmm7`, which nothing
/// set.
#[test]
fn a_variadic_callee_s_vector_save_area_is_no_parameter() {
    let mut code = vec![
        0xbf, 0x05, 0x00, 0x00, 0x00, // ASM: mov edi,5
        0xe8, 0x06, 0x00, 0x00, 0x00, // ASM: call 0x401010
        0xc3, // ASM: ret
        0xcc, 0xcc, 0xcc, 0xcc, 0xcc, // ASM: int3 (padding)
        0xbe, 0x01, 0x00, 0x00, 0x00, // ASM: mov esi,1
        0xba, 0x02, 0x00, 0x00, 0x00, // ASM: mov edx,2
        0xb9, 0x03, 0x00, 0x00, 0x00, // ASM: mov ecx,3
        0x41, 0xb8, 0x04, 0x00, 0x00, 0x00, // ASM: mov r8d,4
        0x41, 0xb9, 0x05, 0x00, 0x00, 0x00, // ASM: mov r9d,5
        0x31, 0xc0, // ASM: xor eax,eax
        0xe8, 0x0e, 0x00, 0x00, 0x00, // ASM: call 0x401040
        0xc3, // ASM: ret
    ];
    code.resize(0x40, 0xcc);
    code.extend_from_slice(&[
        0x48, 0x81, 0xec, 0xd8, 0x00, 0x00, 0x00, // ASM: sub rsp,0xd8
        0x84, 0xc0, // ASM: test al,al
        0x74, 0x37, // ASM: je 0x401082
        0x0f, 0x29, 0x44, 0x24, 0x50, // ASM: movaps [rsp+0x50],xmm0
        0x0f, 0x29, 0x4c, 0x24, 0x60, // ASM: movaps [rsp+0x60],xmm1
        0x0f, 0x29, 0x54, 0x24, 0x70, // ASM: movaps [rsp+0x70],xmm2
        0x0f, 0x29, 0x9c, 0x24, 0x80, 0x00, 0x00, 0x00, // ASM: movaps [rsp+0x80],xmm3
        0x0f, 0x29, 0xa4, 0x24, 0x90, 0x00, 0x00, 0x00, // ASM: movaps [rsp+0x90],xmm4
        0x0f, 0x29, 0xac, 0x24, 0xa0, 0x00, 0x00, 0x00, // ASM: movaps [rsp+0xa0],xmm5
        0x0f, 0x29, 0xb4, 0x24, 0xb0, 0x00, 0x00, 0x00, // ASM: movaps [rsp+0xb0],xmm6
        0x0f, 0x29, 0xbc, 0x24, 0xc0, 0x00, 0x00, 0x00, // ASM: movaps [rsp+0xc0],xmm7
        0x8d, 0x04, 0x37, // ASM: lea eax,[rdi+rsi]
        0x01, 0xd0, // ASM: add eax,edx
        0x01, 0xc8, // ASM: add eax,ecx
        0x44, 0x01, 0xc0, // ASM: add eax,r8d
        0x44, 0x01, 0xc8, // ASM: add eax,r9d
        0x48, 0x81, 0xc4, 0xd8, 0x00, 0x00, 0x00, // ASM: add rsp,0xd8
        0xc3, // ASM: ret
    ]);
    let text = iso_agrees(&sysv(&code), 0x401000);
    assert!(text.contains("sub_401010(5)"), "{text}");
}

/// A variadic function whose variable arguments are all integers saves no
/// vector half, and its integer save area is no parameter read either.
///
/// The callee takes two fixed arguments, saves `rdx` to `r9` and points
/// `va_start` at the list's stack part (`lea rax, [rsp+0x60]` over its
/// 0x58-byte frame), with no `test al, al` after, as GCC builds gnulib's
/// `rpl_fcntl`. The saves of `rcx`, `r8` and `r9` read as handed on, so the
/// function calling it took six parameters, and its own caller passed `rsi`
/// to `r9`, which nothing set.
#[test]
fn an_integer_save_area_is_no_parameter() {
    let mut code = vec![
        0xbf, 0x05, 0x00, 0x00, 0x00, // ASM: mov edi,5
        0xe8, 0x06, 0x00, 0x00, 0x00, // ASM: call 0x401010
        0xc3, // ASM: ret
        0xcc, 0xcc, 0xcc, 0xcc, 0xcc, // ASM: int3 (padding)
        0xbe, 0x02, 0x00, 0x00, 0x00, // ASM: mov esi,2
        0xba, 0x03, 0x00, 0x00, 0x00, // ASM: mov edx,3
        0x31, 0xc0, // ASM: xor eax,eax
        0xe8, 0x0f, 0x00, 0x00, 0x00, // ASM: call 0x401030
        0xc3, // ASM: ret
    ];
    code.resize(0x30, 0xcc);
    code.extend_from_slice(&[
        0x48, 0x83, 0xec, 0x58, // ASM: sub rsp,0x58
        0x48, 0x89, 0x54, 0x24, 0x30, // ASM: mov [rsp+0x30],rdx
        0x48, 0x89, 0x4c, 0x24, 0x38, // ASM: mov [rsp+0x38],rcx
        0x4c, 0x89, 0x44, 0x24, 0x40, // ASM: mov [rsp+0x40],r8
        0x4c, 0x89, 0x4c, 0x24, 0x48, // ASM: mov [rsp+0x48],r9
        0x48, 0x8d, 0x44, 0x24, 0x60, // ASM: lea rax,[rsp+0x60]
        0x48, 0x89, 0x44, 0x24, 0x08, // ASM: mov [rsp+8],rax
        0x48, 0x8d, 0x44, 0x24, 0x20, // ASM: lea rax,[rsp+0x20]
        0x48, 0x89, 0x44, 0x24, 0x10, // ASM: mov [rsp+0x10],rax
        0x8b, 0x44, 0x24, 0x30, // ASM: mov eax,[rsp+0x30]
        0x01, 0xf8, // ASM: add eax,edi
        0x01, 0xf0, // ASM: add eax,esi
        0x48, 0x83, 0xc4, 0x58, // ASM: add rsp,0x58
        0xc3, // ASM: ret
    ]);
    let text = iso_agrees(&sysv(&code), 0x401000);
    assert!(text.contains("sub_401010(5)"), "{text}");
}

/// A parameter its function only hands on is still its parameter at the
/// call: the register holds it, and the call passes it by its name.
///
/// bash's `sv_execignore(char *name)` jumps to `setup_exec_ignore` with
/// `rdi` untouched, and neither body reads it. Both signatures list the
/// parameter, as the debug information states it, but on System V the
/// entry named only the positions the body reads, so the call passed
/// `rdi`, which no line set, where `name` is.
#[test]
fn a_parameter_handed_on_untouched_is_passed_by_its_name() {
    use borer_engine::dwarf::{Extent, Parameter, Subprogram};
    use borer_engine::program::{Symbol, SymbolKind};
    let mut code = vec![
        0xe9, 0x0b, 0x00, 0x00, 0x00, // ASM: jmp 0x401010
    ];
    code.resize(0x10, 0xcc);
    code.extend_from_slice(&[
        0xb8, 0x01, 0x00, 0x00, 0x00, // ASM: mov eax,1
        0xc3, // ASM: ret
    ]);
    let mut p = sysv(&code);
    for (low_pc, name, param) in [
        (0x401000, "sv_execignore", "name"),
        (0x401010, "setup_exec_ignore", "varname"),
    ] {
        p.debug_functions.push(Subprogram {
            low_pc,
            name: name.to_owned(),
            extent: Extent::Whole,
            parameters: vec![Parameter {
                name: param.to_owned(),
                type_name: Some("char *".to_owned()),
            }],
            return_type: Some("int".to_owned()),
            locals: std::collections::BTreeMap::new(),
        });
        p.symbols.push(Symbol {
            name: name.to_owned(),
            addr: low_pc,
            kind: SymbolKind::Export,
        });
    }
    let text = iso_agrees(&p, 0x401000);
    assert!(text.contains("setup_exec_ignore(name)"), "{text}");
}

/// A callee whose arity nothing states takes no slot whose register
/// nothing set, whatever the call's block set after it.
///
/// The block stores `rdx` for a copy of its own and sets `rdi`, then calls
/// a callee whose body says nothing of its arity (one jump through a
/// pointer, as an import's thunk is). `rdx` set in the block bridged the
/// hole at `rsi`, and the call passed `rsi`, which nothing set (dpkg's
/// `MD5Init(var1, rsi, var1)`).
#[test]
fn a_hole_ends_the_list_of_a_callee_of_unknown_arity() {
    let mut code = vec![
        0x48, 0x89, 0xf8, // ASM: mov rax,rdi
        0x48, 0x8b, 0x17, // ASM: mov rdx,[rdi]
        0x48, 0x89, 0x57, 0x08, // ASM: mov [rdi+8],rdx
        0x48, 0x89, 0xc7, // ASM: mov rdi,rax
        0xe8, 0x02, 0x00, 0x00, 0x00, // ASM: call 0x401014
        0xc3, // ASM: ret
        0xcc, // ASM: int3 (padding)
        0xff, 0x25, 0xe6, 0x0f, 0x00, 0x00, // ASM: jmp qword [rip+0xfe6] (0x402000)
    ];
    code.resize(0x20, 0xcc);
    code.extend_from_slice(&[
        0xb8, 0x07, 0x00, 0x00, 0x00, // ASM: mov eax,7
        0xc3, // ASM: ret
    ]);
    let mut p = crate::raw::image(Arch::X86_64, &code, &0x0040_1020u64.to_le_bytes());
    p.format = BinaryFormat::Elf;
    let text = iso_agrees(&p, 0x401000);
    assert!(text.contains("sub_401014(a1)"), "{text}");
}

/// A register an earlier call only clobbered is no argument of a callee
/// whose arity nothing states either.
///
/// dpkg's `buffer_md5_init` calls `m_malloc` first, so `rsi` holds what
/// that call left, then stores `rdx` for a copy of its own and calls
/// `MD5Init` through its import stub. The clobbered `rsi` counted as set,
/// bridged to `rdx`, and the call read `MD5Init(var1, rsi, var1)`.
#[test]
fn a_register_an_earlier_call_left_is_no_argument_of_an_unknown_callee() {
    let mut code = vec![
        0x53, // ASM: push rbx
        0x48, 0x89, 0xfb, // ASM: mov rbx,rdi
        0xe8, 0x1f, 0x00, 0x00, 0x00, // ASM: call 0x401028
        0x48, 0x8b, 0x13, // ASM: mov rdx,[rbx]
        0x48, 0x89, 0x53, 0x08, // ASM: mov [rbx+8],rdx
        0x48, 0x89, 0xdf, // ASM: mov rdi,rbx
        0xe8, 0x08, 0x00, 0x00, 0x00, // ASM: call 0x401020
        0x5b, // ASM: pop rbx
        0xc3, // ASM: ret
    ];
    code.resize(0x20, 0xcc);
    code.extend_from_slice(&[
        0xff, 0x25, 0xda, 0x0f, 0x00, 0x00, // ASM: jmp qword [rip+0xfda] (0x402000)
        0xcc, 0xcc, // ASM: int3 (padding)
        0x31, 0xf6, // ASM: xor esi,esi
        0xb8, 0x01, 0x00, 0x00, 0x00, // ASM: mov eax,1
        0xc3, // ASM: ret
    ]);
    code.extend_from_slice(&[
        0xb8, 0x07, 0x00, 0x00, 0x00, // ASM: mov eax,7
        0xc3, // ASM: ret
    ]);
    let mut p = crate::raw::image(Arch::X86_64, &code, &0x0040_1030u64.to_le_bytes());
    p.format = BinaryFormat::Elf;
    let text = iso_agrees(&p, 0x401000);
    assert!(text.contains("sub_401020(a1)"), "{text}");
}

/// A frame taken in several steps places every read against all of them.
///
/// Under stack-clash probing a large frame is allocated a page at a time:
/// `sub rsp, 0x1000; or qword [rsp], 0; sub rsp, 0xb0`. The frame scan kept
/// only the first step, so the local at `[rsp+0x10a8]` (openssh's
/// `sshbuf_load_fd` keeps its canary there) read as stack argument 20, the
/// callee took 26 parameters, and its caller passed `rsi` to `r9`, which
/// nothing set.
#[test]
fn a_frame_taken_in_steps_is_one_frame() {
    let mut code = vec![
        0xbf, 0x05, 0x00, 0x00, 0x00, // ASM: mov edi,5
        0xe8, 0x06, 0x00, 0x00, 0x00, // ASM: call 0x401010
        0xc3, // ASM: ret
    ];
    code.resize(0x10, 0xcc);
    code.extend_from_slice(&[
        0x53, // ASM: push rbx
        0x48, 0x81, 0xec, 0x00, 0x10, 0x00, 0x00, // ASM: sub rsp,0x1000
        0x48, 0x83, 0x0c, 0x24, 0x00, // ASM: or qword [rsp],0
        0x48, 0x81, 0xec, 0xb0, 0x00, 0x00, 0x00, // ASM: sub rsp,0xb0
        0x48, 0x89, 0xbc, 0x24, 0xa8, 0x10, 0x00, 0x00, // ASM: mov [rsp+0x10a8],rdi
        0x8b, 0x84, 0x24, 0xa8, 0x10, 0x00, 0x00, // ASM: mov eax,[rsp+0x10a8]
        0x48, 0x81, 0xc4, 0xb0, 0x10, 0x00, 0x00, // ASM: add rsp,0x10b0
        0x5b, // ASM: pop rbx
        0xc3, // ASM: ret
    ]);
    let p = sysv(&code);
    let a = Analysis::compute(&p);
    assert_eq!(a.function(0x401010).map(|f| f.stack_args), Some(0));
    let text = iso_agrees(&p, 0x401000);
    assert!(text.contains("sub_401010(5)"), "{text}");
}

/// A variadic callee whose `va_start` follows its first call is still
/// variadic, so its saved register is no parameter of its callers.
///
/// gnulib's `open_safer` saves only `rdx`, tests `O_CREAT` and calls
/// `open`; `va_start` takes the list's two addresses only in the branch
/// that reads the mode, past that call, where the prologue scan had
/// stopped. The save of `rdx` read as handed on, so a function passing two
/// arguments took three, and its own caller passed `rsi` and `rdx`, which
/// nothing set (find's `save_cwd`).
#[test]
fn a_va_start_past_the_first_call_is_still_seen() {
    let mut code = vec![
        0xbf, 0x05, 0x00, 0x00, 0x00, // ASM: mov edi,5
        0xe8, 0x06, 0x00, 0x00, 0x00, // ASM: call 0x401010
        0xc3, // ASM: ret
    ];
    code.resize(0x10, 0xcc);
    code.extend_from_slice(&[
        0x53, // ASM: push rbx
        0xbe, 0x00, 0x00, 0x08, 0x00, // ASM: mov esi,0x80000
        0x31, 0xc0, // ASM: xor eax,eax
        0xe8, 0x13, 0x00, 0x00, 0x00, // ASM: call 0x401030
        0x5b, // ASM: pop rbx
        0xc3, // ASM: ret
    ]);
    code.resize(0x30, 0xcc);
    code.extend_from_slice(&[
        0x48, 0x83, 0xec, 0x58, // ASM: sub rsp,0x58
        0x48, 0x89, 0x54, 0x24, 0x30, // ASM: mov [rsp+0x30],rdx
        0x31, 0xd2, // ASM: xor edx,edx
        0x40, 0xf6, 0xc6, 0x40, // ASM: test sil,0x40
        0x75, 0x0a, // ASM: jne 0x40104b
        0xe8, 0x26, 0x00, 0x00, 0x00, // ASM: call 0x40106c
        0x48, 0x83, 0xc4, 0x58, // ASM: add rsp,0x58
        0xc3, // ASM: ret
        0x48, 0x8d, 0x44, 0x24, 0x60, // ASM: lea rax,[rsp+0x60]
        0xc7, 0x04, 0x24, 0x10, 0x00, 0x00, 0x00, // ASM: mov dword [rsp],0x10
        0x8b, 0x54, 0x24, 0x30, // ASM: mov edx,[rsp+0x30]
        0x48, 0x89, 0x44, 0x24, 0x08, // ASM: mov [rsp+8],rax
        0x48, 0x8d, 0x44, 0x24, 0x20, // ASM: lea rax,[rsp+0x20]
        0x48, 0x89, 0x44, 0x24, 0x10, // ASM: mov [rsp+0x10],rax
        0xeb, 0xd5, // ASM: jmp 0x401041
        0x89, 0xf8, // ASM: mov eax,edi
        0xc3, // ASM: ret
    ]);
    let text = iso_agrees(&sysv(&code), 0x401000);
    assert!(text.contains("sub_401010(5)"), "{text}");
}

/// A function that spills a parameter and takes a frame address after its
/// first call is no variadic function: it has no address of a list's stack
/// part, so the spilled `rdx` stays its third parameter.
#[test]
fn a_lone_lea_after_a_call_proves_no_variable_list() {
    let code = [
        0x48, 0x83, 0xec, 0x58, // ASM: sub rsp,0x58
        0x48, 0x89, 0x54, 0x24, 0x30, // ASM: mov [rsp+0x30],rdx
        0x31, 0xd2, // ASM: xor edx,edx
        0x40, 0xf6, 0xc6, 0x40, // ASM: test sil,0x40
        0x75, 0x0e, // ASM: jne 0x40101f
        0xe8, 0x15, 0x00, 0x00, 0x00, // ASM: call 0x40102b
        0x8b, 0x44, 0x24, 0x30, // ASM: mov eax,[rsp+0x30]
        0x48, 0x83, 0xc4, 0x58, // ASM: add rsp,0x58
        0xc3, // ASM: ret
        0x48, 0x8d, 0x44, 0x24, 0x20, // ASM: lea rax,[rsp+0x20]
        0x48, 0x89, 0x44, 0x24, 0x10, // ASM: mov [rsp+0x10],rax
        0xeb, 0xe6, // ASM: jmp 0x401011
        0x89, 0xf8, // ASM: mov eax,edi
        0xc3, // ASM: ret
    ];
    let p = sysv(&code);
    let text = crate::decompiled::decompiled(&p, 0x401000);
    let signature = text
        .lines()
        .find(|l| l.starts_with("// signature:"))
        .unwrap_or_default();
    assert!(
        signature.contains("a3)") && !signature.contains("..."),
        "{text}"
    );
}

/// A function that spills its parameters in register order and tests `al`
/// after its first call is no variadic function: it takes neither address
/// `va_start` takes, so `rdx` to `r9` stay its parameters.
///
/// openssh's `process_server_config_line_depth` spills `rdx`, `rcx`, `r8`
/// and `r9` side by side for want of registers and tests a character in
/// `al` after a call; read as a save area behind the vector count, it
/// took two fixed parameters and `...`, and its caller passed four.
#[test]
fn a_spill_in_order_and_a_test_of_al_prove_no_variable_list() {
    let mut code = vec![
        0x48, 0x83, 0xec, 0x38, // ASM: sub rsp,0x38
        0x48, 0x89, 0x14, 0x24, // ASM: mov [rsp],rdx
        0x48, 0x89, 0x4c, 0x24, 0x08, // ASM: mov [rsp+8],rcx
        0x4c, 0x89, 0x44, 0x24, 0x10, // ASM: mov [rsp+0x10],r8
        0x4c, 0x89, 0x4c, 0x24, 0x18, // ASM: mov [rsp+0x18],r9
        0xe8, 0x24, 0x00, 0x00, 0x00, // ASM: call 0x401040
        0x84, 0xc0, // ASM: test al,al
        0x74, 0x05, // ASM: je 0x401025
        0x48, 0x8b, 0x44, 0x24, 0x18, // ASM: mov rax,[rsp+0x18]
        0x48, 0x83, 0xc4, 0x38, // ASM: add rsp,0x38
        0xc3, // ASM: ret
    ];
    code.resize(0x40, 0xcc);
    code.extend_from_slice(&[
        0x89, 0xf8, // ASM: mov eax,edi
        0xc3, // ASM: ret
    ]);
    let p = sysv(&code);
    let text = crate::decompiled::decompiled(&p, 0x401000);
    let signature = text
        .lines()
        .find(|l| l.starts_with("// signature:"))
        .unwrap_or_default();
    assert!(
        signature.contains("a6)") && !signature.contains("..."),
        "{text}"
    );
}

/// A spill of `r8` and `r9` beside a parameter's address is no variable list.
///
/// The function spills both side by side and takes the address of its
/// seventh parameter; `va_start` takes the address of the save area's
/// start too, and nothing here does. Read as an integer save area behind
/// the list's stack part, the two stores and the `lea` made a
/// seven-parameter function `(a1, .., a4, ...)`.
#[test]
fn a_spill_beside_a_parameter_s_address_is_no_variable_list() {
    let code = [
        0x48, 0x83, 0xec, 0x38, // ASM: sub rsp,0x38
        0x4c, 0x89, 0x44, 0x24, 0x10, // ASM: mov [rsp+0x10],r8
        0x4c, 0x89, 0x4c, 0x24, 0x18, // ASM: mov [rsp+0x18],r9
        0x48, 0x8d, 0x44, 0x24, 0x40, // ASM: lea rax,[rsp+0x40]
        0x48, 0x89, 0x44, 0x24, 0x20, // ASM: mov [rsp+0x20],rax
        0x48, 0x8b, 0x44, 0x24, 0x18, // ASM: mov rax,[rsp+0x18]
        0x48, 0x83, 0xc4, 0x38, // ASM: add rsp,0x38
        0xc3, // ASM: ret
    ];
    let p = sysv(&code);
    let text = crate::decompiled::decompiled(&p, 0x401000);
    let signature = text
        .lines()
        .find(|l| l.starts_with("// signature:"))
        .unwrap_or_default();
    assert!(
        signature.contains("a7)") && !signature.contains("..."),
        "{text}"
    );
}

/// A callee that clears the local it is handed with `and dword [rcx], 0`
/// returns, though no line of the caller sets that local.
///
/// The instruction reads the word before it clears it, and as ISO C the
/// local is an object no byte of which is set, so the read faulted and the
/// text was said to differ from the binary. The image is a PE, whose first
/// argument is `rcx`. The callee calls another function because a small
/// leaf is printed inline and runs as C, not in the emulator.
#[test]
fn a_callee_clears_a_local_nothing_set() {
    let mut code = vec![
        0x48, 0x83, 0xec, 0x28, // ASM: sub rsp,0x28
        0x48, 0x8d, 0x4c, 0x24, 0x20, // ASM: lea rcx,[rsp+0x20]
        0xe8, 0x32, 0x00, 0x00, 0x00, // ASM: call 0x140001040
        0x8b, 0x44, 0x24, 0x20, // ASM: mov eax,[rsp+0x20]
        0x48, 0x83, 0xc4, 0x28, // ASM: add rsp,0x28
        0xc3, // ASM: ret
    ];
    code.resize(0x40, 0xcc);
    code.extend_from_slice(&[
        0x48, 0x83, 0xec, 0x28, // ASM: sub rsp,0x28
        0x83, 0x21, 0x00, // ASM: and dword [rcx],0
        0xe8, 0x14, 0x00, 0x00, 0x00, // ASM: call 0x140001060
        0x48, 0x83, 0xc4, 0x28, // ASM: add rsp,0x28
        0xc3, // ASM: ret
    ]);
    code.resize(0x60, 0xcc);
    code.extend_from_slice(&[
        0x31, 0xc0, // ASM: xor eax,eax
        0xc3, // ASM: ret
    ]);
    let text = iso_agrees(&crate::decompiled::program64(&code), 0x1_4000_1000);
    assert!(text.contains("sub_140001040("), "{text}");
}

/// Sets every System V argument register, from 0x140001000: the integers 1 to
/// 6 and the doubles of [`with_doubles`].
const FOURTEEN: [u8; 0x60] = [
    0xbf, 0x01, 0x00, 0x00, 0x00, // ASM: mov edi,1
    0xbe, 0x02, 0x00, 0x00, 0x00, // ASM: mov esi,2
    0xba, 0x03, 0x00, 0x00, 0x00, // ASM: mov edx,3
    0xb9, 0x04, 0x00, 0x00, 0x00, // ASM: mov ecx,4
    0x41, 0xb8, 0x05, 0x00, 0x00, 0x00, // ASM: mov r8d,5
    0x41, 0xb9, 0x06, 0x00, 0x00, 0x00, // ASM: mov r9d,6
    0xf2, 0x0f, 0x10, 0x05, 0xd8, 0x0f, 0x00, 0x00, // ASM: movsd xmm0,[0x140002000]
    0xf2, 0x0f, 0x10, 0x0d, 0xd8, 0x0f, 0x00, 0x00, // ASM: movsd xmm1,[0x140002008]
    0xf2, 0x0f, 0x10, 0x15, 0xd8, 0x0f, 0x00, 0x00, // ASM: movsd xmm2,[0x140002010]
    0xf2, 0x0f, 0x10, 0x1d, 0xd8, 0x0f, 0x00, 0x00, // ASM: movsd xmm3,[0x140002018]
    0xf2, 0x0f, 0x10, 0x25, 0xd8, 0x0f, 0x00, 0x00, // ASM: movsd xmm4,[0x140002020]
    0xf2, 0x0f, 0x10, 0x2d, 0xd8, 0x0f, 0x00, 0x00, // ASM: movsd xmm5,[0x140002028]
    0xf2, 0x0f, 0x10, 0x35, 0xd8, 0x0f, 0x00, 0x00, // ASM: movsd xmm6,[0x140002030]
    0xf2, 0x0f, 0x10, 0x3d, 0xd8, 0x0f, 0x00, 0x00, // ASM: movsd xmm7,[0x140002038]
];

/// Builds a System V image of `code` at 0x140001000, with the doubles 1.5 to
/// 8.5 from 0x140002000.
///
/// # Arguments
///
/// * `code` - The bytes of `.text`, at most a page.
fn with_doubles(code: &[u8]) -> Program {
    let data = [1.5f64, 2.5, 3.5, 4.5, 5.5, 6.5, 7.5, 8.5];
    let data = data.map(f64::to_le_bytes).concat();
    let mut p = crate::decompiled::program64_with_data(code, &data);
    p.format = BinaryFormat::Elf;
    p
}

/// A System V function of six integers and eight doubles takes all fourteen
/// in registers, and its caller hands it each one of its own.
///
/// The callee adds up the integers and folds the doubles with a different
/// step for each, so two of them taking each other's place shows.
#[test]
fn fourteen_register_arguments_each_keep_their_place() {
    let mut code = FOURTEEN.to_vec();
    code.extend([
        0xe8, 0x1b, 0x00, 0x00, 0x00, // ASM: call 0x140001080
        0xc3, // ASM: ret
    ]);
    code.resize(0x80, 0xcc);
    code.extend_from_slice(&[
        0x48, 0x01, 0xf7, // ASM: add rdi,rsi
        0x48, 0x01, 0xd7, // ASM: add rdi,rdx
        0x48, 0x01, 0xcf, // ASM: add rdi,rcx
        0x4c, 0x01, 0xc7, // ASM: add rdi,r8
        0x4c, 0x01, 0xcf, // ASM: add rdi,r9
        0xf2, 0x0f, 0x58, 0xc1, // ASM: addsd xmm0,xmm1
        0xf2, 0x0f, 0x5c, 0xc2, // ASM: subsd xmm0,xmm2
        0xf2, 0x0f, 0x59, 0xc3, // ASM: mulsd xmm0,xmm3
        0xf2, 0x0f, 0x58, 0xc4, // ASM: addsd xmm0,xmm4
        0xf2, 0x0f, 0x5c, 0xc5, // ASM: subsd xmm0,xmm5
        0xf2, 0x0f, 0x59, 0xc6, // ASM: mulsd xmm0,xmm6
        0xf2, 0x0f, 0x58, 0xc7, // ASM: addsd xmm0,xmm7
        0xf2, 0x48, 0x0f, 0x2a, 0xcf, // ASM: cvtsi2sd xmm1,rdi
        0xf2, 0x0f, 0x58, 0xc1, // ASM: addsd xmm0,xmm1
        0xc3, // ASM: ret
    ]);
    let p = with_doubles(&code);
    let caller = crate::decompiled::decompiled(&p, 0x1_4000_1000);
    assert!(
        caller.contains("sub_140001080(1, 2, 3, 4, 5, 6, 1.5, 2.5, 3.5, 4.5, 5.5, 6.5, 7.5, 8.5)"),
        "{caller}"
    );
    let callee = crate::decompiled::runs_agree(&p, 0x1_4000_1080);
    for position in 7..=14 {
        assert!(callee.contains(&format!("double a{position}")), "{callee}");
    }
}

/// A seventh integer follows the fourteen register arguments of a System V
/// call, on the stack, and none of the fifteen is lost.
#[test]
fn a_fifteenth_argument_follows_the_registers() {
    let mut code = FOURTEEN.to_vec();
    code.extend([
        0x48, 0x83, 0xec, 0x18, // ASM: sub rsp,0x18
        0xc7, 0x04, 0x24, 0x07, 0x00, 0x00, 0x00, // ASM: mov dword [rsp],7
        0xe8, 0x10, 0x00, 0x00, 0x00, // ASM: call 0x140001080
        0x48, 0x83, 0xc4, 0x18, // ASM: add rsp,0x18
        0xc3, // ASM: ret
    ]);
    code.resize(0x80, 0xcc);
    code.extend([
        0x48, 0x8b, 0x44, 0x24, 0x08, // ASM: mov rax,[rsp+8]
        0x4c, 0x01, 0xc8, // ASM: add rax,r9
        0xf2, 0x48, 0x0f, 0x2c, 0xcf, // ASM: cvttsd2si rcx,xmm7
        0x48, 0x01, 0xc8, // ASM: add rax,rcx
        0xc3, // ASM: ret
    ]);
    let p = with_doubles(&code);
    let caller = crate::decompiled::decompiled(&p, 0x1_4000_1000);
    let call = "sub_140001080(1, 2, 3, 4, 5, 6, 1.5, 2.5, 3.5, 4.5, 5.5, 6.5, 7.5, 8.5, 7)";
    assert!(caller.contains(call), "{caller}");
    let callee = crate::decompiled::runs_agree(&p, 0x1_4000_1080);
    assert!(callee.contains("double a14, "), "{callee}");
    assert!(callee.contains("a15 + a6"), "{callee}");
}

/// The first float of a System V function and its first stack word have a name
/// each: `xmm0` is the parameter after the six integers, `[rsp+8]` the one
/// after it.
#[test]
fn a_float_and_a_stack_word_have_their_own_names() {
    let mut p = crate::decompiled::program64(&[
        0x4c, 0x89, 0xc8, // ASM: mov rax,r9
        0x48, 0x03, 0x44, 0x24, 0x08, // ASM: add rax,[rsp+8]
        0xf2, 0x48, 0x0f, 0x2c, 0xc8, // ASM: cvttsd2si rcx,xmm0
        0x48, 0x01, 0xc8, // ASM: add rax,rcx
        0xc3, // ASM: ret
    ]);
    p.format = BinaryFormat::Elf;
    let text = crate::decompiled::runs_agree(&p, 0x1_4000_1000);
    assert!(text.contains("double a7, "), "{text}");
    assert!(text.contains("a6 + a8 + (int64_t)a7"), "{text}");
}

/// A ninth double is on the stack, after the eight in registers.
#[test]
fn a_ninth_double_is_the_first_stack_word() {
    let mut p = crate::decompiled::program64(&[
        0xf2, 0x0f, 0x58, 0x7c, 0x24, 0x08, // ASM: addsd xmm7,[rsp+8]
        0x0f, 0x28, 0xc7, // ASM: movaps xmm0,xmm7
        0xc3, // ASM: ret
    ]);
    p.format = BinaryFormat::Elf;
    let text = crate::decompiled::runs_agree(&p, 0x1_4000_1000);
    assert!(text.contains("a14 + a15"), "{text}");
}

/// The ninth of nine doubles is on the stack, and a call's row lists it right
/// after the eight in registers.
#[test]
fn a_row_lists_a_ninth_double_after_the_eighth() {
    let mut code = FOURTEEN.to_vec();
    code.extend([
        0x48, 0x83, 0xec, 0x18, // ASM: sub rsp,0x18
        0xf2, 0x0f, 0x11, 0x3c, 0x24, // ASM: movsd [rsp],xmm7
        0xe8, 0x12, 0x00, 0x00, 0x00, // ASM: call 0x140001080
        0x48, 0x83, 0xc4, 0x18, // ASM: add rsp,0x18
        0xc3, // ASM: ret
    ]);
    code.resize(0x80, 0xcc);
    code.extend([
        0xf2, 0x0f, 0x58, 0x7c, 0x24, 0x08, // ASM: addsd xmm7,[rsp+8]
        0x0f, 0x28, 0xc7, // ASM: movaps xmm0,xmm7
        0xc3, // ASM: ret
    ]);
    let p = with_doubles(&code);
    let mut o = Overlay::default();
    let declared = "double f(double a, double b, double c, double d, double e, double g, \
                    double h, double i, double j)";
    let proto = Proto::parse(declared).expect("a prototype");
    o.prototypes.insert(0x1_4000_1080, proto);
    let rows = calls_tsv(&p, &Analysis::compute(&p), &o, "0x140001080").expect("calls");
    assert!(
        rows.contains("(1.5, 2.5, 3.5, 4.5, 5.5, 6.5, 7.5, 8.5, "),
        "{rows}"
    );
    assert!(!rows.contains("8.5, ?"), "{rows}");
}

/// Doubles on the stack take no register from the ones after them, so a run
/// puts each where the function reads it: a structure of three passed by value,
/// and one after the double in `xmm0`.
#[test]
fn doubles_on_the_stack_leave_the_registers_alone() {
    let sums: [(&[u8], &str); 2] = [
        (
            &[
                0xf2, 0x0f, 0x10, 0x44, 0x24, 0x08, // ASM: movsd xmm0,[rsp+8]
                0xf2, 0x0f, 0x58, 0x44, 0x24, 0x10, // ASM: addsd xmm0,[rsp+0x10]
                0xf2, 0x0f, 0x58, 0x44, 0x24, 0x18, // ASM: addsd xmm0,[rsp+0x18]
                0xc3, // ASM: ret
            ],
            "a7 + a8 + a9",
        ),
        (
            &[
                0xf2, 0x0f, 0x58, 0x44, 0x24, 0x08, // ASM: addsd xmm0,[rsp+8]
                0xc3, // ASM: ret
            ],
            "a7 + a8",
        ),
    ];
    for (code, sum) in sums {
        let mut p = crate::decompiled::program64(code);
        p.format = BinaryFormat::Elf;
        let text = crate::decompiled::runs_agree(&p, 0x1_4000_1000);
        assert!(text.contains(sum), "{text}");
        assert!(text.contains("double a8"), "{text}");
    }
}

/// A System V declaration names its own places: the seventh integer is on the
/// stack before the double in `xmm0`, and a double before an integer leaves it
/// `rdi`.
#[test]
fn a_declared_float_leaves_the_other_parameters_their_places() {
    let sums: [(&str, &[u8], &str); 2] = [
        (
            "long f(long a, long b, long c, long d, long e, long g, long h, double x)",
            &[
                0x48, 0x8b, 0x44, 0x24, 0x08, // ASM: mov rax,[rsp+8]
                0xf2, 0x48, 0x0f, 0x2c, 0xc8, // ASM: cvttsd2si rcx,xmm0
                0x48, 0x01, 0xc8, // ASM: add rax,rcx
                0xc3, // ASM: ret
            ],
            "h + (int64_t)x",
        ),
        (
            "long f(double x, long a)",
            &[
                0xf2, 0x48, 0x0f, 0x2c, 0xc0, // ASM: cvttsd2si rax,xmm0
                0x48, 0x01, 0xf8, // ASM: add rax,rdi
                0xc3, // ASM: ret
            ],
            "(int64_t)x + a",
        ),
    ];
    for (declared, code, sum) in sums {
        let p = sysv(code);
        let mut o = Overlay::default();
        let proto = Proto::parse(declared).expect("a prototype");
        o.prototypes.insert(0x40_1000, proto);
        let text = decompile(&p, &Analysis::compute(&p), &o, 0x40_1000).unwrap_or_default();
        assert!(text.contains(sum), "{declared}\n{text}");
    }
}

/// A Microsoft x64 function whose only float is its ninth parameter still
/// runs: the float is in the fifth stack word.
#[test]
fn a_float_far_up_the_stack_runs() {
    let p = crate::decompiled::program64(&[
        0xf2, 0x0f, 0x10, 0x44, 0x24, 0x48, // ASM: movsd xmm0,[rsp+0x48]
        0xc3, // ASM: ret
    ]);
    let text = crate::decompiled::runs_agree(&p, 0x1_4000_1000);
    assert!(text.contains("double a9"), "{text}");
}
