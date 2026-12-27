//! What a variable keeps past a copy, a call, an exchange and a join: the class
//! it points at, or the frame address it holds.

use crate::values::overlaps::{lifted, ordered};
use crate::*;

/// Decompiles the function `code` opens with, given `Foo` and `Bar` to
/// resolve its virtual calls by.
///
/// A callee at 0x140001040 returns a `Foo *`, and a second result nothing
/// types in `rdx`. Slot 1 is 0x140001050 in
/// `Foo`'s vtable and 0x140001060 in `Bar`'s.
///
/// # Arguments
///
/// * `code` - The function, at most 0x40 bytes.
/// * `params` - `(position, class)` of each parameter that points at one.
fn with_foo_and_bar(code: &[u8], params: &[(u8, &str)]) -> String {
    use borer_engine::analysis::vtables::ClassInfo;
    let mut image = code.to_vec();
    image.resize(0x40, 0xcc);
    image.extend([0x48, 0x8b, 0x01, 0xc3]); // ASM: mov rax,[rcx]; ret
    image.resize(0x50, 0xcc);
    image.extend([0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3]); // ASM: mov eax,1; ret
    image.resize(0x60, 0xcc);
    image.extend([0xb8, 0x02, 0x00, 0x00, 0x00, 0xc3]); // ASM: mov eax,2; ret
    let p = program64(&image);
    let mut a = Analysis::compute(&p);
    for (name, method) in [("Foo", 0x1_4000_1050), ("Bar", 0x1_4000_1060)] {
        a.classes.by_name.insert(
            name.to_owned(),
            ClassInfo {
                name: name.to_owned(),
                slots: vec![0, method],
                ..ClassInfo::default()
            },
        );
    }
    for f in &mut a.functions {
        if f.entry == 0x1_4000_1040 {
            f.ret_hint = Some("Foo".to_owned());
            f.hands_back_rdx = true;
        } else if f.entry == 0x1_4000_1000 {
            f.param_hints = params.iter().map(|&(i, c)| (i, c.to_owned())).collect();
        }
    }
    decompile(&p, &a, &Overlay::default(), 0x1_4000_1000).unwrap_or_default()
}

/// A copy of a call's result keeps the result's class when the register
/// the result came in is given an object of another class.
///
/// `rcx` holds the `Foo` the callee returned while `rax` takes `a1`, a
/// `Bar`, so the call through `rcx` is `Foo`'s slot 1.
#[test]
fn a_copied_result_keeps_its_class_when_its_register_is_reused() {
    let code = [
        0x53, // ASM: push rbx
        0x48, 0x83, 0xec, 0x20, // ASM: sub rsp,0x20
        0x48, 0x8b, 0xd9, // ASM: mov rbx,rcx
        0xe8, 0x33, 0x00, 0x00, 0x00, // ASM: call 0x140001040
        0x48, 0x8b, 0xc8, // ASM: mov rcx,rax
        0x48, 0x8b, 0xc3, // ASM: mov rax,rbx
        0x48, 0x8b, 0x11, // ASM: mov rdx,[rcx]
        0xff, 0x52, 0x08, // ASM: call [rdx+8]
        0x48, 0x83, 0xc4, 0x20, // ASM: add rsp,0x20
        0x5b, // ASM: pop rbx
        0xc3, // ASM: ret
    ];
    let text = with_foo_and_bar(&code, &[(0, "Bar")]);
    assert!(text.contains("sub_140001050("), "{text}");
    assert!(!text.contains("sub_140001060("), "{text}");
}

/// A variable one arm gives an object of no known class has no class past
/// the join, though a call left a `Foo` in it before the branch.
///
/// `rax` is the `Foo` the callee returned or `a2`, which nothing types.
#[test]
fn a_result_one_arm_replaces_has_no_class_after_the_join() {
    let code = [
        0x53, // ASM: push rbx
        0x48, 0x83, 0xec, 0x20, // ASM: sub rsp,0x20
        0x48, 0x8b, 0xda, // ASM: mov rbx,rdx
        0xe8, 0x33, 0x00, 0x00, 0x00, // ASM: call 0x140001040
        0x48, 0x85, 0xdb, // ASM: test rbx,rbx
        0x74, 0x03, // ASM: je 0x140001015
        0x48, 0x8b, 0xc3, // ASM: mov rax,rbx
        0x48, 0x8b, 0xc8, // ASM: mov rcx,rax
        0x48, 0x8b, 0x10, // ASM: mov rdx,[rax]
        0xff, 0x52, 0x08, // ASM: call [rdx+8]
        0x48, 0x83, 0xc4, 0x20, // ASM: add rsp,0x20
        0x5b, // ASM: pop rbx
        0xc3, // ASM: ret
    ];
    let text = with_foo_and_bar(&code, &[]);
    assert!(text.contains("->vtable[1]("), "{text}");
    assert!(!text.contains("sub_140001050("), "{text}");
}

/// A variable nothing reads past a join keeps the object it had, whatever
/// an arm puts in its register: no statement assigns it, and a copy still
/// names it.
///
/// `rbx` is the `Foo` the callee returned, which the text calls `rax`, and
/// each arm leaves another value in the register: `a1`, a `Bar`, or null.
#[test]
fn a_register_nothing_reads_keeps_its_variables_class_after_the_join() {
    let code = [
        0x56, // ASM: push rsi
        0x53, // ASM: push rbx
        0x48, 0x83, 0xec, 0x28, // ASM: sub rsp,0x28
        0x48, 0x8b, 0xf1, // ASM: mov rsi,rcx
        0xe8, 0x32, 0x00, 0x00, 0x00, // ASM: call 0x140001040
        0x48, 0x8b, 0xd8, // ASM: mov rbx,rax
        0x48, 0x85, 0xf6, // ASM: test rsi,rsi
        0x74, 0x05, // ASM: je 0x14000101b
        0x48, 0x8b, 0xc6, // ASM: mov rax,rsi
        0xeb, 0x02, // ASM: jmp 0x14000101d
        0x33, 0xc0, // ASM: xor eax,eax
        0x48, 0x8b, 0xcb, // ASM: mov rcx,rbx
        0x48, 0x8b, 0x13, // ASM: mov rdx,[rbx]
        0xff, 0x52, 0x08, // ASM: call [rdx+8]
        0x48, 0x83, 0xc4, 0x28, // ASM: add rsp,0x28
        0x5b, // ASM: pop rbx
        0x5e, // ASM: pop rsi
        0xc3, // ASM: ret
    ];
    let text = with_foo_and_bar(&code, &[(0, "Bar")]);
    assert!(text.contains("sub_140001050("), "{text}");
    assert!(!text.contains("sub_140001060("), "{text}");
}

/// A number one arm leaves in a register nothing reads takes no class from
/// the variable of that name.
///
/// `rbx` is the `Foo` the callee returned, which the text calls `rax`, and
/// one arm leaves 1 in the register.
#[test]
fn a_number_in_a_register_nothing_reads_takes_no_class_after_the_join() {
    let code = [
        0x56, // ASM: push rsi
        0x53, // ASM: push rbx
        0x48, 0x83, 0xec, 0x28, // ASM: sub rsp,0x28
        0x48, 0x8b, 0xf1, // ASM: mov rsi,rcx
        0xe8, 0x32, 0x00, 0x00, 0x00, // ASM: call 0x140001040
        0x48, 0x8b, 0xd8, // ASM: mov rbx,rax
        0x48, 0x85, 0xf6, // ASM: test rsi,rsi
        0x74, 0x05, // ASM: je 0x14000101b
        0xb8, 0x01, 0x00, 0x00, 0x00, // ASM: mov eax,1
        0x48, 0x8b, 0xcb, // ASM: mov rcx,rbx
        0x48, 0x8b, 0x13, // ASM: mov rdx,[rbx]
        0xff, 0x52, 0x08, // ASM: call [rdx+8]
        0x48, 0x83, 0xc4, 0x28, // ASM: add rsp,0x28
        0x5b, // ASM: pop rbx
        0x5e, // ASM: pop rsi
        0xc3, // ASM: ret
    ];
    let text = with_foo_and_bar(&code, &[]);
    assert!(text.contains("sub_140001050("), "{text}");
    assert!(!text.contains("->vtable["), "{text}");
}

/// A variable each arm gives a different object of one class has that
/// class past the join.
///
/// `rax` is `a1` or `a2`, both a `Foo`.
#[test]
fn objects_of_one_class_from_both_arms_keep_it_after_the_join() {
    let code = [
        0x48, 0x83, 0xec, 0x28, // ASM: sub rsp,0x28
        0x48, 0x8b, 0xc1, // ASM: mov rax,rcx
        0x45, 0x85, 0xc0, // ASM: test r8d,r8d
        0x74, 0x03, // ASM: je 0x14000100f
        0x48, 0x8b, 0xc2, // ASM: mov rax,rdx
        0x48, 0x8b, 0xc8, // ASM: mov rcx,rax
        0x48, 0x8b, 0x10, // ASM: mov rdx,[rax]
        0xff, 0x52, 0x08, // ASM: call [rdx+8]
        0x48, 0x83, 0xc4, 0x28, // ASM: add rsp,0x28
        0xc3, // ASM: ret
    ];
    let text = with_foo_and_bar(&code, &[(0, "Foo"), (1, "Foo")]);
    assert!(text.contains("sub_140001050("), "{text}");
    assert!(!text.contains("->vtable["), "{text}");
}

/// A register an instruction writes with no modeled value has no class,
/// though a call left a `Foo` in it before.
///
/// The exchange puts the word at `a2`, which nothing types, in `rax`.
#[test]
fn a_result_an_exchange_replaces_has_no_class() {
    let code = [
        0x53, // ASM: push rbx
        0x48, 0x83, 0xec, 0x20, // ASM: sub rsp,0x20
        0x48, 0x8b, 0xda, // ASM: mov rbx,rdx
        0xe8, 0x33, 0x00, 0x00, 0x00, // ASM: call 0x140001040
        0xf0, 0x48, 0x0f, 0xc1, 0x03, // ASM: lock xadd [rbx],rax
        0x48, 0x8b, 0xc8, // ASM: mov rcx,rax
        0x48, 0x8b, 0x10, // ASM: mov rdx,[rax]
        0xff, 0x52, 0x08, // ASM: call [rdx+8]
        0x48, 0x83, 0xc4, 0x20, // ASM: add rsp,0x20
        0x5b, // ASM: pop rbx
        0xc3, // ASM: ret
    ];
    let text = with_foo_and_bar(&code, &[]);
    assert!(text.contains("->vtable[1]("), "{text}");
    assert!(!text.contains("sub_140001050("), "{text}");
}

/// A register a call hands a second result back in has no class, though
/// both arms before the call left a `Foo` in it.
///
/// `rdx` is `a1` or `a2`, then the callee's second result.
#[test]
fn a_second_result_has_no_class() {
    let code = [
        0x48, 0x83, 0xec, 0x28, // ASM: sub rsp,0x28
        0x45, 0x85, 0xc0, // ASM: test r8d,r8d
        0x74, 0x03, // ASM: je 0x14000100c
        0x48, 0x8b, 0xd1, // ASM: mov rdx,rcx
        0xe8, 0x2f, 0x00, 0x00, 0x00, // ASM: call 0x140001040
        0x48, 0x8b, 0xca, // ASM: mov rcx,rdx
        0x48, 0x8b, 0x02, // ASM: mov rax,[rdx]
        0xff, 0x50, 0x08, // ASM: call [rax+8]
        0x48, 0x83, 0xc4, 0x28, // ASM: add rsp,0x28
        0xc3, // ASM: ret
    ];
    let text = with_foo_and_bar(&code, &[(0, "Foo"), (1, "Foo")]);
    assert!(text.contains("->vtable[1]("), "{text}");
    assert!(!text.contains("sub_140001050("), "{text}");
}

/// A null one arm stores leaves a variable the class the other arm gives
/// it: `p = Make(); if (!ok) p = nullptr;`.
///
/// `rax` is the `Foo` the callee returned or null.
#[test]
fn a_null_from_one_arm_keeps_the_class_after_the_join() {
    let code = [
        0x53, // ASM: push rbx
        0x48, 0x83, 0xec, 0x20, // ASM: sub rsp,0x20
        0x48, 0x8b, 0xda, // ASM: mov rbx,rdx
        0xe8, 0x33, 0x00, 0x00, 0x00, // ASM: call 0x140001040
        0x48, 0x85, 0xdb, // ASM: test rbx,rbx
        0x74, 0x03, // ASM: je 0x140001015
        0x33, 0xc0, // ASM: xor eax,eax
        0x90, // ASM: nop
        0x48, 0x8b, 0xc8, // ASM: mov rcx,rax
        0x48, 0x8b, 0x10, // ASM: mov rdx,[rax]
        0xff, 0x52, 0x08, // ASM: call [rdx+8]
        0x48, 0x83, 0xc4, 0x20, // ASM: add rsp,0x20
        0x5b, // ASM: pop rbx
        0xc3, // ASM: ret
    ];
    let text = with_foo_and_bar(&code, &[]);
    assert!(text.contains("sub_140001050("), "{text}");
    assert!(!text.contains("->vtable["), "{text}");
}

/// A parameter register one arm leaves alone has the parameter's class
/// past the join where the other arm gives it an object of the same class,
/// and none where that object is of another.
///
/// `rcx` is `a1` or `a2`.
#[test]
fn an_untouched_parameter_keeps_its_class_after_the_join() {
    let code = [
        0x48, 0x83, 0xec, 0x28, // ASM: sub rsp,0x28
        0x45, 0x85, 0xc0, // ASM: test r8d,r8d
        0x74, 0x03, // ASM: je 0x14000100c
        0x48, 0x8b, 0xca, // ASM: mov rcx,rdx
        0x48, 0x8b, 0x01, // ASM: mov rax,[rcx]
        0xff, 0x50, 0x08, // ASM: call [rax+8]
        0x48, 0x83, 0xc4, 0x28, // ASM: add rsp,0x28
        0xc3, // ASM: ret
    ];
    let same = with_foo_and_bar(&code, &[(0, "Foo"), (1, "Foo")]);
    assert!(same.contains("sub_140001050("), "{same}");
    assert!(!same.contains("->vtable["), "{same}");
    let mixed = with_foo_and_bar(&code, &[(0, "Foo"), (1, "Bar")]);
    assert!(mixed.contains("->vtable[1]("), "{mixed}");
    assert!(!mixed.contains("sub_140001050("), "{mixed}");
    assert!(!mixed.contains("sub_140001060("), "{mixed}");
}

/// Decompiles the function `code` opens with, given the singleton
/// `App::World` at 0x10 of the TLS block and a callee at 0x140001040 whose
/// result nothing types.
///
/// # Arguments
///
/// * `code` - The function, at most 0x40 bytes.
fn with_tls_singleton(code: &[u8]) -> String {
    let mut image = code.to_vec();
    image.resize(0x40, 0xcc);
    image.extend([0x48, 0x8b, 0x01, 0xc3]); // ASM: mov rax,[rcx]; ret
    let p = program64(&image);
    let mut a = Analysis::compute(&p);
    a.classes.tls_slots.insert(0x10, "App::World".to_owned());
    decompile(&p, &a, &Overlay::default(), 0x1_4000_1000).unwrap_or_default()
}

/// A call's result is not the TLS block the register held before the call.
#[test]
fn a_call_result_is_not_the_tls_block_its_register_held() {
    let text = with_tls_singleton(&[
        0x48, 0x83, 0xec, 0x28, // ASM: sub rsp,0x28
        0x65, 0x48, 0x8b, 0x04, 0x25, 0x58, 0x00, 0x00, 0x00, // ASM: mov rax,gs:[0x58]
        0x48, 0x8b, 0x04, 0xc8, // ASM: mov rax,[rax+rcx*8]
        0xe8, 0x2a, 0x00, 0x00, 0x00, // ASM: call 0x140001040
        0x48, 0x8b, 0x40, 0x10, // ASM: mov rax,[rax+0x10]
        0x48, 0x83, 0xc4, 0x28, // ASM: add rsp,0x28
        0xc3, // ASM: ret
    ]);
    assert!(text.contains("sub_140001040("), "{text}");
    assert!(!text.contains("App::World"), "{text}");
}

/// A copy of a call's result does not become the TLS array when the
/// register the result came in is given the array.
///
/// `rcx` holds the result while `rax` takes the array, so the word at
/// `rcx + rdi * 8` is no TLS block.
#[test]
fn a_copied_result_is_not_the_tls_array_its_register_takes() {
    let text = with_tls_singleton(&[
        0x48, 0x83, 0xec, 0x28, // ASM: sub rsp,0x28
        0xe8, 0x37, 0x00, 0x00, 0x00, // ASM: call 0x140001040
        0x48, 0x8b, 0xc8, // ASM: mov rcx,rax
        0x65, 0x48, 0x8b, 0x04, 0x25, 0x58, 0x00, 0x00, 0x00, // ASM: mov rax,gs:[0x58]
        0x48, 0x8b, 0x0c, 0xf9, // ASM: mov rcx,[rcx+rdi*8]
        0x48, 0x8b, 0x41, 0x10, // ASM: mov rax,[rcx+0x10]
        0x48, 0x83, 0xc4, 0x28, // ASM: add rsp,0x28
        0xc3, // ASM: ret
    ]);
    assert!(text.contains("sub_140001040("), "{text}");
    assert!(!text.contains("App::World"), "{text}");
}

/// The TLS block read over the variable that held the TLS array is the
/// block once a statement assigns it.
///
/// Each store writes `rax` out, first as the array and then as
/// `rax = *(rax + rcx * 8)`, so the slot is read through the variable.
#[test]
fn a_tls_block_written_over_its_array_names_the_singleton() {
    let text = with_tls_singleton(&[
        0x65, 0x48, 0x8b, 0x04, 0x25, 0x58, 0x00, 0x00, 0x00, // ASM: mov rax,gs:[0x58]
        0x4c, 0x89, 0x02, // ASM: mov [rdx],r8
        0x48, 0x8b, 0x04, 0xc8, // ASM: mov rax,[rax+rcx*8]
        0x4c, 0x89, 0x42, 0x08, // ASM: mov [rdx+8],r8
        0x48, 0x8b, 0x40, 0x10, // ASM: mov rax,[rax+0x10]
        0xc3, // ASM: ret
    ]);
    assert!(text.contains("App::World"), "{text}");
}

/// The TLS block each arm leaves in a register nothing reads is not what
/// the variable of that name holds: a copy still names the object it had.
///
/// `rbx` is the callee's result, which the text calls `rax`, and each arm
/// reads the block into the register by another index.
#[test]
fn a_tls_block_in_a_register_nothing_reads_marks_no_variable_after_the_join() {
    let text = with_tls_singleton(&[
        0x53, // ASM: push rbx
        0x56, // ASM: push rsi
        0x57, // ASM: push rdi
        0x48, 0x83, 0xec, 0x20, // ASM: sub rsp,0x20
        0x48, 0x8b, 0xf1, // ASM: mov rsi,rcx
        0x48, 0x8b, 0xfa, // ASM: mov rdi,rdx
        0xe8, 0x2e, 0x00, 0x00, 0x00, // ASM: call 0x140001040
        0x48, 0x8b, 0xd8, // ASM: mov rbx,rax
        0x65, 0x48, 0x8b, 0x04, 0x25, 0x58, 0x00, 0x00, 0x00, // ASM: mov rax,gs:[0x58]
        0x48, 0x85, 0xf6, // ASM: test rsi,rsi
        0x74, 0x06, // ASM: je 0x140001029
        0x48, 0x8b, 0x04, 0xf0, // ASM: mov rax,[rax+rsi*8]
        0xeb, 0x04, // ASM: jmp 0x14000102d
        0x48, 0x8b, 0x04, 0xf8, // ASM: mov rax,[rax+rdi*8]
        0x48, 0x8b, 0x43, 0x10, // ASM: mov rax,[rbx+0x10]
        0x48, 0x83, 0xc4, 0x20, // ASM: add rsp,0x20
        0x5f, // ASM: pop rdi
        0x5e, // ASM: pop rsi
        0x5b, // ASM: pop rbx
        0xc3, // ASM: ret
    ]);
    assert!(text.contains("sub_140001040("), "{text}");
    assert!(!text.contains("App::World"), "{text}");
}

/// A variable is the TLS block past a join where each arm assigns it the
/// block, and is not where one arm assigns it something else.
///
/// The second function's `rax` is the block or `a2`.
#[test]
fn a_variable_is_the_tls_block_after_the_join_only_when_both_arms_assign_it() {
    let mut code = [
        0x65, 0x48, 0x8b, 0x04, 0x25, 0x58, 0x00, 0x00, 0x00, // ASM: mov rax,gs:[0x58]
        0x48, 0x85, 0xc9, // ASM: test rcx,rcx
        0x74, 0x06, // ASM: je 0x140001014
        0x48, 0x8b, 0x04, 0xc8, // ASM: mov rax,[rax+rcx*8]
        0xeb, 0x04, // ASM: jmp 0x140001018
        0x48, 0x8b, 0x04, 0xd0, // ASM: mov rax,[rax+rdx*8]
        0x48, 0x8b, 0x40, 0x10, // ASM: mov rax,[rax+0x10]
        0xc3, // ASM: ret
    ];
    let both = with_tls_singleton(&code);
    assert!(both.contains("App::World"), "{both}");
    code[0x14..0x18].copy_from_slice(&[0x48, 0x8b, 0xc2, 0x90]); // ASM: mov rax,rdx; nop
    let one = with_tls_singleton(&code);
    assert!(!one.contains("App::World"), "{one}");
}

/// A counting loop over a buffer of the frame whose address each path chose
/// is the `wcslen` it compiles from, as no store waits for its read.
#[test]
fn a_length_loop_over_a_held_frame_address_renders_as_a_call() {
    let text = decompiled(
        &program64(&[
            0x48, 0x83, 0xec, 0x78, // ASM: sub rsp,0x78
            0x48, 0x8d, 0x4c, 0x24, 0x20, // ASM: lea rcx,[rsp+0x20]
            0x48, 0x85, 0xd2, // ASM: test rdx,rdx
            0x74, 0x05, // ASM: je 0x140001013
            0x48, 0x8d, 0x4c, 0x24, 0x40, // ASM: lea rcx,[rsp+0x40]
            0x48, 0x83, 0xc8, 0xff, // ASM: or rax,-1
            0x48, 0xff, 0xc0, // ASM: inc rax
            0x66, 0x83, 0x3c, 0x41, 0x00, // ASM: cmp word [rcx+rax*2],0
            0x75, 0xf6, // ASM: jne 0x140001017
            0x48, 0x83, 0xc4, 0x78, // ASM: add rsp,0x78
            0xc3, // ASM: ret
        ]),
        0x1_4000_1000,
    );
    assert!(text.contains("wcslen("), "{text}");
    assert!(!text.contains("do {"), "{text}");
}

/// A store through such an address copies no operand first when nothing of
/// the frame is still to be written, though a register it reads has a later
/// value waiting.
#[test]
fn a_store_through_a_held_frame_address_copies_nothing_out() {
    let p = program64(&[
        0x48, 0x83, 0xec, 0x78, // ASM: sub rsp,0x78
        0x48, 0x8d, 0x44, 0x24, 0x20, // ASM: lea rax,[rsp+0x20]
        0x49, 0x89, 0xca, // ASM: mov r10,rcx
        0x48, 0x85, 0xd2, // ASM: test rdx,rdx
        0x74, 0x08, // ASM: je 0x140001019
        0x48, 0x8d, 0x44, 0x24, 0x40, // ASM: lea rax,[rsp+0x40]
        0x4d, 0x89, 0xc2, // ASM: mov r10,r8
        0x4d, 0x8d, 0x4a, 0x01, // ASM: lea r9,[r10+1]
        0x49, 0x89, 0xd2, // ASM: mov r10,rdx
        0x4c, 0x89, 0x08, // ASM: mov [rax],r9
        0x48, 0x8b, 0x00, // ASM: mov rax,[rax]
        0x4c, 0x01, 0xd0, // ASM: add rax,r10
        0x48, 0x83, 0xc4, 0x78, // ASM: add rsp,0x78
        0xc3, // ASM: ret
    ]);
    let text = lifted(&p, 0x1_4000_1000);
    assert!(text.contains("*(uint64_t*)rax = r10 + 1;"), "{text}");
    replays_clean(&p, &Analysis::compute(&p), &[0x1_4000_1000]);
}

/// A register each path gives another frame address reaches the lowest: a
/// store goes before a load through it.
#[test]
fn a_store_is_written_out_before_a_load_through_the_address_a_path_chose() {
    let p = program64(&[
        0x48, 0x83, 0xec, 0x28, // ASM: sub rsp,0x28
        0x48, 0x8d, 0x04, 0x24, // ASM: lea rax,[rsp]
        0x48, 0x85, 0xc9, // ASM: test rcx,rcx
        0x74, 0x05, // ASM: je 0x140001012
        0x48, 0x8d, 0x44, 0x24, 0x08, // ASM: lea rax,[rsp+8]
        0x48, 0x89, 0x54, 0x24, 0x08, // ASM: mov [rsp+8],rdx
        0x48, 0x8b, 0x00, // ASM: mov rax,[rax]
        0x48, 0x83, 0xc4, 0x28, // ASM: add rsp,0x28
        0xc3, // ASM: ret
    ]);
    ordered(&lifted(&p, 0x1_4000_1000), "local_18 = a2;", "return ");
    replays_clean(&p, &Analysis::compute(&p), &[0x1_4000_1000]);
}

/// A register one path gives a frame address and the other one read back
/// from a slot, which may be lower, reaches any slot: a store goes before a
/// load through it.
#[test]
fn a_store_is_written_out_before_a_load_through_an_address_a_path_reloaded() {
    let p = program64(&[
        0x48, 0x83, 0xec, 0x58, // ASM: sub rsp,0x58
        0x48, 0x8d, 0x44, 0x24, 0x10, // ASM: lea rax,[rsp+0x10]
        0x48, 0x89, 0x44, 0x24, 0x38, // ASM: mov [rsp+0x38],rax
        0x48, 0x85, 0xc9, // ASM: test rcx,rcx
        0x74, 0x0a, // ASM: je 0x14000101d
        0x48, 0x8d, 0x44, 0x24, 0x18, // ASM: lea rax,[rsp+0x18]
        0x48, 0x89, 0x44, 0x24, 0x38, // ASM: mov [rsp+0x38],rax
        0x48, 0x85, 0xd2, // ASM: test rdx,rdx
        0x74, 0x07, // ASM: je 0x140001029
        0x48, 0x8d, 0x44, 0x24, 0x40, // ASM: lea rax,[rsp+0x40]
        0xeb, 0x05, // ASM: jmp 0x14000102e
        0x48, 0x8b, 0x44, 0x24, 0x38, // ASM: mov rax,[rsp+0x38]
        0x4c, 0x89, 0x44, 0x24, 0x10, // ASM: mov [rsp+0x10],r8
        0x48, 0x8b, 0x00, // ASM: mov rax,[rax]
        0x48, 0x83, 0xc4, 0x58, // ASM: add rsp,0x58
        0xc3, // ASM: ret
    ]);
    ordered(&lifted(&p, 0x1_4000_1000), "local_40 = a3;", "return ");
    replays_clean(&p, &Analysis::compute(&p), &[0x1_4000_1000]);
}
