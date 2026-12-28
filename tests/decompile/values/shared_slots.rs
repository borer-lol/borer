//! Stack slots that share bytes: one object in the text where a store through
//! one is read through another, variables of their own where the space is
//! only reused.

use borer_engine::analysis::protos::{Var, VarKey};
use borer_engine::analysis::render::{Verdict, check_generated_iso};
use borer_engine::analysis::{Analysis, Overlay};
use borer_engine::program::Program;

use super::decompile;
use super::overlaps::holds_lines;
use crate::decompiled::{program64, runs_agree};
use crate::program32;

/// Spills its first argument into its home slot and adds the third to the
/// upper half three times.
const ADDS_TO_HOME: [u8; 25] = [
    0x48, 0x89, 0x4c, 0x24, 0x08, // ASM: mov [rsp+8],rcx
    0xb8, 0x03, 0x00, 0x00, 0x00, // ASM: mov eax,3
    0x44, 0x01, 0x44, 0x24, 0x0c, // ASM: add [rsp+0xc],r8d
    0xff, 0xc8, // ASM: dec eax
    0x75, 0xf7, // ASM: jne 0x14000100a
    0x48, 0x8b, 0x44, 0x24, 0x08, // ASM: mov rax,[rsp+8]
    0xc3, // ASM: ret
];

/// Requires a function's final text to agree with the binary as the machine
/// runs it and as ISO C, where two variables share no bytes.
///
/// # Arguments
///
/// * `p` - The program.
/// * `entry` - The function.
///
/// # Returns
///
/// The text.
///
/// # Panics
///
/// When a run differs, or none agrees.
fn agrees_as_iso_c(p: &Program, entry: u64) -> String {
    let text = runs_agree(p, entry);
    let (a, o) = (Analysis::compute(p), Overlay::default());
    let rows = check_generated_iso(p, &a, &o, entry, 64, 1, 20_000).unwrap_or_default();
    let differs = |v: &Verdict| matches!(v, Verdict::Differs(..));
    assert!(!rows.iter().any(|(_, v)| differs(v)), "{rows:?}\n{text}");
    assert!(
        rows.iter().any(|(_, v)| *v == Verdict::Agrees),
        "{rows:?}\n{text}"
    );
    text
}

/// A word rotated inside a qword is seen by the read of the whole.
#[test]
fn a_partial_write_is_seen_by_the_whole_read() {
    let code = [
        0x48, 0x83, 0xec, 0x10, // ASM: sub rsp,0x10
        0x48, 0x89, 0x54, 0x24, 0x08, // ASM: mov [rsp+8],rdx
        0x66, 0xc1, 0x44, 0x24, 0x0a, 0x05, // ASM: rol word [rsp+0xa],5
        0x48, 0x8b, 0x44, 0x24, 0x08, // ASM: mov rax,[rsp+8]
        0x48, 0x83, 0xc4, 0x10, // ASM: add rsp,0x10
        0xc3, // ASM: ret
    ];
    let text = agrees_as_iso_c(&program64(&code), 0x1_4000_1000);
    holds_lines(
        &text,
        &["uint64_t local_0;", "local_0 = a2;", "return local_0;"],
    );
    let store = "*(uint16_t*)((uint8_t*)&local_0 + 2) = rotl16(";
    assert!(text.contains(store), "{text}");
    assert!(!text.contains("overlaps"), "{text}");
}

/// A loop that adds to the upper half of a qword starts from the bytes the
/// store of the whole left there.
#[test]
fn a_loop_over_part_of_a_slot_reads_the_whole_store() {
    let code = [
        0x48, 0x83, 0xec, 0x10, // ASM: sub rsp,0x10
        0x48, 0x89, 0x0c, 0x24, // ASM: mov [rsp],rcx
        0x53, // ASM: push rbx
        0xbb, 0x02, 0x00, 0x00, 0x00, // ASM: mov ebx,2
        0x44, 0x01, 0x44, 0x24, 0x0c, // ASM: add [rsp+0xc],r8d
        0xff, 0xcb, // ASM: dec ebx
        0x75, 0xf7, // ASM: jne 0x14000100e
        0x5b, // ASM: pop rbx
        0x48, 0x8b, 0x04, 0x24, // ASM: mov rax,[rsp]
        0x48, 0x83, 0xc4, 0x10, // ASM: add rsp,0x10
        0xc3, // ASM: ret
    ];
    let text = agrees_as_iso_c(&program64(&code), 0x1_4000_1000);
    holds_lines(
        &text,
        &[
            "uint64_t local_8;",
            "local_8 = a1;",
            "*(uint32_t*)((uint8_t*)&local_8 + 4) += a3;",
            "return local_8;",
        ],
    );
}

/// A byte of a dword is a place in it.
#[test]
fn a_byte_in_a_dword_is_a_place_in_it() {
    let code = [
        0x48, 0x83, 0xec, 0x18, // ASM: sub rsp,0x18
        0x89, 0x4c, 0x24, 0x08, // ASM: mov [rsp+8],ecx
        0xb8, 0x03, 0x00, 0x00, 0x00, // ASM: mov eax,3
        0xf6, 0x54, 0x24, 0x09, // ASM: not byte [rsp+9]
        0xff, 0xc8, // ASM: dec eax
        0x75, 0xf8, // ASM: jne 0x14000100d
        0x8b, 0x44, 0x24, 0x08, // ASM: mov eax,[rsp+8]
        0x48, 0x83, 0xc4, 0x18, // ASM: add rsp,0x18
        0xc3, // ASM: ret
    ];
    let text = agrees_as_iso_c(&program64(&code), 0x1_4000_1000);
    holds_lines(
        &text,
        &[
            "uint32_t local_8;",
            "*(uint8_t*)((uint8_t*)&local_8 + 1) = ~*(uint8_t*)((uint8_t*)&local_8 + 1);",
            "return local_8;",
        ],
    );
}

/// Slots none of which holds the others are one array over them all.
#[test]
fn slots_that_overlap_in_part_are_one_array() {
    let code = [
        0x48, 0x83, 0xec, 0x18, // ASM: sub rsp,0x18
        0x89, 0x4c, 0x24, 0x08, // ASM: mov [rsp+8],ecx
        0x89, 0x54, 0x24, 0x0c, // ASM: mov [rsp+0xc],edx
        0xb8, 0x03, 0x00, 0x00, 0x00, // ASM: mov eax,3
        0x44, 0x01, 0x44, 0x24, 0x0a, // ASM: add [rsp+0xa],r8d
        0xff, 0xc8, // ASM: dec eax
        0x75, 0xf7, // ASM: jne 0x140001011
        0x8b, 0x44, 0x24, 0x08, // ASM: mov eax,[rsp+8]
        0x8b, 0x4c, 0x24, 0x0c, // ASM: mov ecx,[rsp+0xc]
        0x48, 0xc1, 0xe1, 0x20, // ASM: shl rcx,32
        0x48, 0x09, 0xc8, // ASM: or rax,rcx
        0x48, 0x83, 0xc4, 0x18, // ASM: add rsp,0x18
        0xc3, // ASM: ret
    ];
    let text = agrees_as_iso_c(&program64(&code), 0x1_4000_1000);
    holds_lines(
        &text,
        &["uint8_t local_8[8];", "*(uint32_t*)&local_8[2] += a3;"],
    );
}

/// The slots of a 32-bit function above the frame base are one variable too.
#[test]
fn a_byte_of_a_32_bit_slot_is_a_place_in_it() {
    let code = [
        0x83, 0xec, 0x08, // ASM: sub esp,8
        0x8b, 0x54, 0x24, 0x10, // ASM: mov edx,[esp+0x10]
        0x89, 0x54, 0x24, 0x04, // ASM: mov [esp+4],edx
        0xb8, 0x04, 0x00, 0x00, 0x00, // ASM: mov eax,4
        0x80, 0x4c, 0x24, 0x05, 0x07, // ASM: or byte [esp+5],7
        0x48, // ASM: dec eax
        0x75, 0xf8, // ASM: jne 0x401010
        0x8b, 0x44, 0x24, 0x04, // ASM: mov eax,[esp+4]
        0x83, 0xc4, 0x08, // ASM: add esp,8
        0xc3, // ASM: ret
    ];
    let text = agrees_as_iso_c(&program32(&code), 0x401_000);
    holds_lines(
        &text,
        &[
            "uint32_t var1, local_0;",
            "local_0 = a2;",
            "*(uint8_t*)((uint8_t*)&local_0 + 1) |= 7;",
            "return local_0;",
        ],
    );
}

/// A dword stored whole over a qword already read reuses the space, and
/// both stay variables of their own.
#[test]
fn a_reused_slot_stays_a_variable_of_its_own() {
    let code = [
        0x48, 0x83, 0xec, 0x18, // ASM: sub rsp,0x18
        0x48, 0x89, 0x4c, 0x24, 0x08, // ASM: mov [rsp+8],rcx
        0x4d, 0x85, 0xc0, // ASM: test r8,r8
        0x74, 0x05, // ASM: je 0x140001013
        0x48, 0x89, 0x54, 0x24, 0x08, // ASM: mov [rsp+8],rdx
        0x48, 0x8b, 0x44, 0x24, 0x08, // ASM: mov rax,[rsp+8]
        0x89, 0x54, 0x24, 0x0c, // ASM: mov [rsp+0xc],edx
        0x4d, 0x85, 0xc0, // ASM: test r8,r8
        0x74, 0x04, // ASM: je 0x140001025
        0x89, 0x4c, 0x24, 0x0c, // ASM: mov [rsp+0xc],ecx
        0x8b, 0x4c, 0x24, 0x0c, // ASM: mov ecx,[rsp+0xc]
        0x48, 0x01, 0xc8, // ASM: add rax,rcx
        0x48, 0x83, 0xc4, 0x18, // ASM: add rsp,0x18
        0xc3, // ASM: ret
    ];
    let text = agrees_as_iso_c(&program64(&code), 0x1_4000_1000);
    holds_lines(
        &text,
        &["// local_8 overlaps local_4", "// local_4 overlaps local_8"],
    );
    assert!(!text.contains("&local_8"), "{text}");
}

/// A float whose sign byte is cleared in the frame is handed back as its
/// bits, not as the number they spell.
#[test]
fn a_float_made_in_parts_is_returned_as_its_bits() {
    let code = [
        0x48, 0x83, 0xec, 0x18, // ASM: sub rsp,0x18
        0x89, 0x4c, 0x24, 0x08, // ASM: mov [rsp+8],ecx
        0x80, 0x64, 0x24, 0x0b, 0x7f, // ASM: and byte [rsp+0xb],0x7f
        0xf3, 0x0f, 0x10, 0x44, 0x24, 0x08, // ASM: movss xmm0,[rsp+8]
        0x48, 0x83, 0xc4, 0x18, // ASM: add rsp,0x18
        0xc3, // ASM: ret
    ];
    let text = agrees_as_iso_c(&program64(&code), 0x1_4000_1000);
    assert!(text.contains("float sub_140001000("), "{text}");
}

/// A counter over the upper half of a slot is set only where the loop runs,
/// as the slot is read after it.
#[test]
fn a_counter_in_part_of_a_slot_is_set_inside_its_guard() {
    let code = [
        0x48, 0x83, 0xec, 0x18, // ASM: sub rsp,0x18
        0x48, 0x89, 0x54, 0x24, 0x08, // ASM: mov [rsp+8],rdx
        0x85, 0xc9, // ASM: test ecx,ecx
        0x74, 0x13, // ASM: je 0x140001020
        0xc7, 0x44, 0x24, 0x0c, 0x00, 0x00, 0x00, 0x00, // ASM: mov dword [rsp+0xc],0
        0x83, 0x44, 0x24, 0x0c, 0x01, // ASM: add dword [rsp+0xc],1
        0x3b, 0x4c, 0x24, 0x0c, // ASM: cmp ecx,[rsp+0xc]
        0x75, 0xf5, // ASM: jne 0x140001015
        0x48, 0x8b, 0x44, 0x24, 0x08, // ASM: mov rax,[rsp+8]
        0x48, 0x83, 0xc4, 0x18, // ASM: add rsp,0x18
        0xc3, // ASM: ret
    ];
    agrees_as_iso_c(&program64(&code), 0x1_4000_1000);
}

/// A store of a whole slot stays before a read of its upper half.
#[test]
fn a_store_stays_before_a_read_of_part_of_it() {
    let code = [
        0x48, 0x83, 0xec, 0x18, // ASM: sub rsp,0x18
        0x48, 0x89, 0x54, 0x24, 0x08, // ASM: mov [rsp+8],rdx
        0x85, 0xc9, // ASM: test ecx,ecx
        0x74, 0x0c, // ASM: je 0x140001019
        0x8b, 0x44, 0x24, 0x0c, // ASM: mov eax,[rsp+0xc]
        0x41, 0x89, 0x01, // ASM: mov [r9],eax
        0x4c, 0x89, 0x44, 0x24, 0x08, // ASM: mov [rsp+8],r8
        0x48, 0x8b, 0x44, 0x24, 0x08, // ASM: mov rax,[rsp+8]
        0x48, 0x83, 0xc4, 0x18, // ASM: add rsp,0x18
        0xc3, // ASM: ret
    ];
    agrees_as_iso_c(&program64(&code), 0x1_4000_1000);
}

/// A slot the text only hands on by its address is a place in the slot
/// stored over it, so the callee reads what the store wrote.
#[test]
fn a_slot_named_only_by_its_address_is_a_place_in_the_one_over_it() {
    let mut code = vec![
        0x48, 0x81, 0xec, 0x88, 0x00, 0x00, 0x00, // ASM: sub rsp,0x88
        0x0f, 0x57, 0xc0, // ASM: xorps xmm0,xmm0
        0x0f, 0x11, 0x44, 0x24, 0x60, // ASM: movups [rsp+0x60],xmm0
        0x48, 0x8d, 0x4c, 0x24, 0x68, // ASM: lea rcx,[rsp+0x68]
        0xe8, 0x27, 0x00, 0x00, 0x00, // ASM: call 0x140001040
        0x48, 0x81, 0xc4, 0x88, 0x00, 0x00, 0x00, // ASM: add rsp,0x88
        0xc3, // ASM: ret
    ];
    code.resize(0x40, 0xcc);
    code.extend_from_slice(&[
        0x48, 0x8b, 0x01, // ASM: mov rax,[rcx]
        0xc3, // ASM: ret
    ]);
    let text = agrees_as_iso_c(&program64(&code), 0x1_4000_1000);
    assert!(text.contains("(uint8_t*)&local_20 + 8)"), "{text}");
    assert!(!text.contains("local_18"), "{text}");
}

/// A store to part of a home slot, or of one with a stated name, changes
/// nothing outside the function.
#[test]
fn a_store_to_part_of_a_home_or_named_slot_is_no_effect() {
    let p = program64(&ADDS_TO_HOME);
    let a = Analysis::compute(&p);
    let mut named = Overlay::default();
    let var = Var::parse("total").expect("a name");
    let vars = named.vars.entry(0x1_4000_1000).or_default();
    vars.insert(VarKey::Slot(8), var);
    for (overlay, name) in [(Overlay::default(), "home_0"), (named, "total")] {
        let text = decompile(&p, &a, &overlay, 0x1_4000_1000).expect("decompiles");
        let store = format!("*(uint32_t*)((uint8_t*)&{name} + 4) += a3;");
        holds_lines(&text, &[&store]);
        assert!(!text.contains("other store"), "{text}");
    }
}

/// A slot that reuses the space of one of two that mix stays a variable of
/// its own.
#[test]
fn a_reused_slot_stays_out_of_the_two_that_mix() {
    let code = [
        0x48, 0x83, 0xec, 0x18, // ASM: sub rsp,0x18
        0x48, 0x89, 0x4c, 0x24, 0x08, // ASM: mov [rsp+8],rcx
        0x4d, 0x85, 0xc0, // ASM: test r8,r8
        0x74, 0x05, // ASM: je 0x140001013
        0x48, 0x89, 0x54, 0x24, 0x0c, // ASM: mov [rsp+0xc],rdx
        0x48, 0x8b, 0x44, 0x24, 0x08, // ASM: mov rax,[rsp+8]
        0x44, 0x89, 0x44, 0x24, 0x10, // ASM: mov [rsp+0x10],r8d
        0x4d, 0x85, 0xc0, // ASM: test r8,r8
        0x74, 0x04, // ASM: je 0x140001026
        0x89, 0x4c, 0x24, 0x10, // ASM: mov [rsp+0x10],ecx
        0x8b, 0x4c, 0x24, 0x10, // ASM: mov ecx,[rsp+0x10]
        0x48, 0x01, 0xc8, // ASM: add rax,rcx
        0x48, 0x83, 0xc4, 0x18, // ASM: add rsp,0x18
        0xc3, // ASM: ret
    ];
    let text = agrees_as_iso_c(&program64(&code), 0x1_4000_1000);
    holds_lines(&text, &["uint8_t local_8[12];"]);
    assert!(!text.contains("local_8[8]"), "{text}");
}

/// An index added to the address of part of a slot steps by bytes, and the
/// read sees both stores.
#[test]
fn an_index_added_to_the_address_of_a_part_counts_bytes() {
    let code = [
        0x48, 0x83, 0xec, 0x18, // ASM: sub rsp,0x18
        0x48, 0x89, 0x54, 0x24, 0x08, // ASM: mov [rsp+8],rdx
        0x44, 0x89, 0x44, 0x24, 0x0c, // ASM: mov [rsp+0xc],r8d
        0x83, 0xe1, 0x03, // ASM: and ecx,3
        0x48, 0x8d, 0x44, 0x24, 0x0c, // ASM: lea rax,[rsp+0xc]
        0x48, 0x01, 0xc1, // ASM: add rcx,rax
        0x0f, 0xb6, 0x01, // ASM: movzx eax,byte [rcx]
        0x48, 0x83, 0xc4, 0x18, // ASM: add rsp,0x18
        0xc3, // ASM: ret
    ];
    let text = agrees_as_iso_c(&program64(&code), 0x1_4000_1000);
    let address = "(uintptr_t)((uint8_t*)&local_8 + 4)";
    assert!(text.contains(address), "{text}");
}

/// A string built from two stores that overlap is a `strcpy` into one array,
/// which the call after it is handed.
#[test]
fn a_string_built_from_stores_that_overlap_is_a_strcpy() {
    let mut code = vec![
        0x48, 0x83, 0xec, 0x38, // ASM: sub rsp,0x38
        0x48, 0xb8, 0x68, 0x65, 0x6c, 0x6c, 0x6f, 0x2c, 0x20, 0x77, // ASM: mov rax,"hello, w"
        0x48, 0x89, 0x44, 0x24, 0x20, // ASM: mov [rsp+0x20],rax
        0x48, 0xb8, 0x2c, 0x20, 0x77, 0x6f, 0x72, 0x6c, 0x64, 0x00, // ASM: mov rax,", world"
        0x48, 0x89, 0x44, 0x24, 0x25, // ASM: mov [rsp+0x25],rax
        0x48, 0x8d, 0x4c, 0x24, 0x20, // ASM: lea rcx,[rsp+0x20]
        0xe8, 0x14, 0x00, 0x00, 0x00, // ASM: call 0x140001040
        0x48, 0x83, 0xc4, 0x38, // ASM: add rsp,0x38
        0xc3, // ASM: ret
    ];
    code.resize(0x40, 0xcc);
    code.extend_from_slice(&[
        0x48, 0x8b, 0x01, // ASM: mov rax,[rcx]
        0xc3, // ASM: ret
    ]);
    let p = program64(&code);
    let a = Analysis::compute(&p);
    let text = decompile(&p, &a, &Overlay::default(), 0x1_4000_1000).expect("decompiles");
    holds_lines(
        &text,
        &[
            "char local_10[13];",
            "strcpy(local_10, \"hello, world\");",
            "return sub_140001040((uint64_t*)local_10);",
        ],
    );
}

/// Two dwords read as one qword are one array, though neither is as wide.
#[test]
fn slots_a_wider_read_spans_are_one_array() {
    let code = [
        0x48, 0x83, 0xec, 0x18, // ASM: sub rsp,0x18
        0x89, 0x4c, 0x24, 0x08, // ASM: mov [rsp+8],ecx
        0x89, 0x54, 0x24, 0x0c, // ASM: mov [rsp+0xc],edx
        0xb8, 0x03, 0x00, 0x00, 0x00, // ASM: mov eax,3
        0x44, 0x01, 0x44, 0x24, 0x0c, // ASM: add [rsp+0xc],r8d
        0xff, 0xc8, // ASM: dec eax
        0x75, 0xf7, // ASM: jne 0x140001011
        0x48, 0x8b, 0x44, 0x24, 0x08, // ASM: mov rax,[rsp+8]
        0x48, 0x83, 0xc4, 0x18, // ASM: add rsp,0x18
        0xc3, // ASM: ret
    ];
    let text = agrees_as_iso_c(&program64(&code), 0x1_4000_1000);
    holds_lines(
        &text,
        &[
            "uint8_t local_8[8];",
            "*(uint32_t*)&local_8[4] += a3;",
            "return *(uint64_t*)&local_8[0];",
        ],
    );
}

/// A name and a type stated for part of a slot are said in the header, where
/// no declaration can say them.
#[test]
fn a_name_stated_for_part_of_a_slot_is_said() {
    let p = program64(&ADDS_TO_HOME);
    let a = Analysis::compute(&p);
    for (stated, ty) in [("count", "uint32_t"), ("int32_t count", "int32_t")] {
        let mut named = Overlay::default();
        let vars = named.vars.entry(0x1_4000_1000).or_default();
        let part = Var::parse(stated).expect("a variable");
        vars.insert(VarKey::Slot(12), part);
        let text = decompile(&p, &a, &named, 0x1_4000_1000).expect("decompiles");
        let note = format!("// count is *({ty}*)((uint8_t*)&home_0 + 4)");
        holds_lines(&text, &[&note]);
    }
}
