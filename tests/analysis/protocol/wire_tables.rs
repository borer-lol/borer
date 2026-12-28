//! The two protocol tables, `encodes` and `schemas`, against the answer
//! each class gives when it is asked for alone.
//!
//! A table lists every class answering one virtual with a constant, with
//! what its writing or reading virtual puts on the wire. Helpers are
//! followed to a depth and no further, so a helper reached at the bottom
//! of one class's chain is read less far than the same helper reached at
//! the top of another's; what a table says of a class must not depend on
//! which classes it listed before it.
#![expect(
    clippy::missing_panics_doc,
    clippy::expect_used,
    reason = "assertions are the point of a test"
)]

use std::sync::Arc;

use borer_engine::analysis::attributes::catalog;
use borer_engine::analysis::encode::{
    compact_writes, encoding_for_class, encoding_of, encodings_tsv,
};
use borer_engine::analysis::protos::{Var, VarKey};
use borer_engine::analysis::schema::{compact_fields, schema_for_class, schemas_tsv};
use borer_engine::analysis::{Analysis, Overlay};
use borer_engine::pack::{Pack, Packs};
use borer_engine::program::{Arch, Program};
use iced_x86::code_asm::{
    CodeAssembler, dword_ptr, eax, qword_ptr, r8, r9, r9d, rax, rbx, rcx, rdi, rdx, rsp, xmm0,
    xmmword_ptr,
};

use crate::raw;

/// Entry of the start function calling every constructor.
const START: u64 = 0x40_1000;
/// The first constructor; each takes 0x10 bytes.
const CTORS: u64 = 0x40_1020;
/// The first constant virtual; each takes 8 bytes.
const IDS: u64 = 0x40_1050;
/// The stream accessor, `mov rax, rcx; ret`.
const ACCESSOR: u64 = 0x40_1070;
/// The primitive a chain ends in: one eight-byte store.
const PRIMITIVE: u64 = 0x40_1078;
/// The first class's wire virtual; each takes 0x40 bytes.
const WIRES: u64 = 0x40_1080;
/// The first helper of the chain; each takes 0x40 bytes.
const CHAIN: u64 = 0x40_1200;
/// The vtables of the three classes, which name them ([`CLASSES`]).
const TABLES: [u64; 3] = [0x40_2100, 0x40_2200, 0x40_2220];
/// The three classes, in the order a table reads them.
const CLASSES: [&str; 3] = ["class_402100", "class_402200", "class_402220"];
/// The helper each class's wire virtual enters the chain at: the first
/// and the last class at its top, the middle one three helpers down.
const ENTERS: [u64; 3] = [0, 3, 0];
/// A filter holding the last two classes: the one entering the chain low
/// comes first there, where the whole table lists it second.
const LAST_TWO: &str = "4022";

/// Which table an image is built for.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Wire {
    /// Writers: `helper(stream, member + 8)` on the stream an accessor
    /// handed out, down to a primitive storing the member.
    Encode,
    /// Readers: `helper(stream, out + 8)` down to a primitive storing
    /// through `out`.
    Decode,
}

/// Assembles one function at `ip`.
///
/// # Arguments
///
/// * `ip` - Where the function sits.
/// * `body` - Emits the instructions.
fn asm(ip: u64, body: impl FnOnce(&mut CodeAssembler)) -> Vec<u8> {
    let mut a = CodeAssembler::new(64).expect("64-bit assembler");
    body(&mut a);
    a.assemble(ip).expect("assembles")
}

/// Emits a class's wire virtual, `virt(this, stream)`.
///
/// The writer takes the stream from the accessor, hands `helper` the
/// member at `this + 0x10` and the primitive the one at `this + 0x18`; the
/// reader hands `helper` the stream and `this + 0x10`.
///
/// # Arguments
///
/// * `a` - The assembler.
/// * `wire` - Which shape.
/// * `helper` - Where the virtual enters the chain.
fn wire_virtual(a: &mut CodeAssembler, wire: Wire, helper: u64) {
    match wire {
        Wire::Encode => {
            a.push(rbx).expect("push");
            a.push(rdi).expect("push");
            a.sub(rsp, 0x28).expect("sub");
            a.mov(rbx, rcx).expect("mov");
            a.mov(rcx, rdx).expect("mov");
            a.call(ACCESSOR).expect("call");
            a.mov(rdi, rax).expect("mov");
            for (callee, member) in [(helper, 0x10), (PRIMITIVE, 0x18)] {
                a.lea(rdx, qword_ptr(rbx + member)).expect("lea");
                a.mov(rcx, rdi).expect("mov");
                a.call(callee).expect("call");
            }
            a.add(rsp, 0x28).expect("add");
            a.pop(rdi).expect("pop");
            a.pop(rbx).expect("pop");
        }
        Wire::Decode => {
            a.sub(rsp, 0x28).expect("sub");
            a.mov(rax, rcx).expect("mov");
            a.mov(rcx, rdx).expect("mov");
            a.lea(rdx, qword_ptr(rax + 0x10)).expect("lea");
            a.call(helper).expect("call");
            a.add(rsp, 0x28).expect("add");
        }
    }
    a.ret().expect("ret");
}

/// Emits one helper of the chain, `helper(stream, member)`, handing `next`
/// the stream and `member + 8`; the writer takes the stream from the
/// accessor first, as the virtual does.
///
/// # Arguments
///
/// * `a` - The assembler.
/// * `wire` - Which shape.
/// * `next` - The next helper, or the primitive.
fn helper(a: &mut CodeAssembler, wire: Wire, next: u64) {
    match wire {
        Wire::Encode => {
            a.push(rbx).expect("push");
            a.sub(rsp, 0x20).expect("sub");
            a.mov(rbx, rdx).expect("mov");
            a.call(ACCESSOR).expect("call");
            a.lea(rdx, qword_ptr(rbx + 8)).expect("lea");
            a.mov(rcx, rax).expect("mov");
            a.call(next).expect("call");
            a.add(rsp, 0x20).expect("add");
            a.pop(rbx).expect("pop");
        }
        Wire::Decode => {
            a.sub(rsp, 0x28).expect("sub");
            a.add(rdx, 8).expect("add");
            a.call(next).expect("call");
            a.add(rsp, 0x28).expect("add");
        }
    }
    a.ret().expect("ret");
}

/// Builds three classes whose wire virtuals enter one chain of helpers,
/// each helper handing the stream and its member, eight bytes on, to the
/// next and the last to a primitive.
///
/// Every class answers virtual 0 with a constant and has its wire virtual
/// in slot 1.
///
/// # Arguments
///
/// * `wire` - Which shape the virtuals and helpers have.
/// * `helpers` - How long the chain is.
fn program(wire: Wire, helpers: u64) -> Program {
    let mut code = vec![0xccu8; 0x1000];
    let mut put = |at: u64, bytes: &[u8]| {
        let off = usize::try_from(at - START).expect("an address in the page");
        let free = code[off..off + bytes.len()].iter().all(|&b| b == 0xcc);
        assert!(free, "{at:#x} is taken");
        code[off..off + bytes.len()].copy_from_slice(bytes);
    };
    let link = |k: u64| {
        if k < helpers {
            CHAIN + 0x40 * k
        } else {
            PRIMITIVE
        }
    };
    put(
        START,
        &asm(START, |a| {
            for i in 0..3 {
                a.call(CTORS + 0x10 * i).expect("call");
            }
            a.ret().expect("ret");
        }),
    );
    let mut data = vec![0u8; 0x300];
    for (i, (&table, &enters)) in (0u32..).zip(TABLES.iter().zip(&ENTERS)) {
        let n = u64::from(i);
        let (ctor, id, virt) = (CTORS + 0x10 * n, IDS + 8 * n, WIRES + 0x40 * n);
        put(
            ctor,
            &asm(ctor, |a| {
                a.mov(rax, table).expect("mov");
                a.mov(qword_ptr(rcx), rax).expect("mov");
                a.ret().expect("ret");
            }),
        );
        put(
            id,
            &asm(id, |a| {
                a.mov(eax, i + 1).expect("mov");
                a.ret().expect("ret");
            }),
        );
        put(virt, &asm(virt, |a| wire_virtual(a, wire, link(enters))));
        let at = usize::try_from(table - 0x40_2000).expect("offset");
        for (k, slot) in [id, virt].into_iter().enumerate() {
            data[at + 8 * k..at + 8 * k + 8].copy_from_slice(&slot.to_le_bytes());
        }
    }
    for k in 0..helpers {
        put(link(k), &asm(link(k), |a| helper(a, wire, link(k + 1))));
    }
    put(
        ACCESSOR,
        &asm(ACCESSOR, |a| {
            a.mov(rax, rcx).expect("mov");
            a.ret().expect("ret");
        }),
    );
    put(
        PRIMITIVE,
        &asm(PRIMITIVE, |a| {
            match wire {
                Wire::Encode => a.mov(qword_ptr(rcx + 8), rdx).expect("mov"),
                Wire::Decode => a.mov(qword_ptr(rdx), rcx).expect("mov"),
            }
            a.ret().expect("ret");
        }),
    );
    raw::image(Arch::X86_64, &code, &data)
}

/// The row of `class` in a table.
///
/// # Arguments
///
/// * `table` - The table.
/// * `class` - The class.
fn row<'t>(table: &'t str, class: &str) -> &'t str {
    table
        .lines()
        .find(|l| l.split('\t').nth(1) == Some(class))
        .expect("the table lists the class")
}

/// Asserts that every class's row is the one a table of its own gives it.
///
/// Each class must answer `want` when asked alone, and its row, in the
/// whole table and in the one of the last two classes, must be the row of
/// a table listing that class alone and end in that answer.
///
/// # Arguments
///
/// * `want` - What each class answers alone, as a row's last column
///   spells it.
/// * `alone` - Asks one class alone; nothing for a class with no answer.
/// * `table` - Renders the table under a filter.
fn rows_are_the_classes_own(
    want: [&str; 3],
    alone: impl Fn(&str) -> Option<String>,
    table: impl Fn(&str) -> String,
) {
    for filter in ["", LAST_TWO] {
        let listed = table(filter);
        for (class, want) in CLASSES.into_iter().zip(want) {
            if !class.contains(filter) {
                continue;
            }
            assert_eq!(alone(class).as_deref(), Some(want), "{class} alone");
            let got = row(&listed, class);
            assert_eq!(
                got,
                row(&table(class), class),
                "{class} under the filter {filter:?}:\n{listed}"
            );
            assert!(got.ends_with(&format!("\t{want}")), "{class}: {got}");
        }
    }
}

/// A class's row in `encodes` is what the class encodes when asked alone,
/// whichever classes the table lists before it.
///
/// The chain is nine helpers long and an encoder follows six: the classes
/// entering it at its top are cut short of the primitive and their member
/// is of no known kind, while the class entering three helpers down
/// reaches it. One context serving the whole table kept each helper as
/// the first class to reach it left it: listed after a class from the
/// top, the low class lost its `u64`, and listed before one, it lent
/// that class a chain twice as deep as an encoder follows.
#[test]
fn an_encodes_row_is_what_the_class_encodes_alone() {
    let p = program(Wire::Encode, 9);
    let a = Analysis::compute(&p);
    let mut o = Overlay::default();
    o.names
        .insert(ACCESSOR, "Core::Ptr<Net::Stream>::operator ->".to_owned());
    rows_are_the_classes_own(
        [
            "?@+0x10 u64@+0x18",
            "u64@+0x10 u64@+0x18",
            "?@+0x10 u64@+0x18",
        ],
        |class| encoding_for_class(&p, &a, &o, class).map(|(_, e)| compact_writes(&e.fields)),
        |filter| encodings_tsv(&p, &a, &o, 0, filter, 100),
    );
}

/// A class's row in `schemas` is what the class decodes when asked alone,
/// whichever classes the table lists before it.
///
/// The chain is ten readers long and a decoder follows eight: from the
/// top it reads seven members, 56 bytes, and from three readers down it
/// reaches the primitive, 64 bytes. One context serving the whole table
/// answered the low class with the 32 bytes the top class's cut left it,
/// or the top class with 88, past the depth a decoder follows.
#[test]
fn a_schemas_row_is_what_the_class_decodes_alone() {
    let p = program(Wire::Decode, 10);
    let a = Analysis::compute(&p);
    let o = Overlay::default();
    rows_are_the_classes_own(
        ["bytes56@+0x10", "bytes64@+0x10", "bytes56@+0x10"],
        |class| schema_for_class(&p, &a, &o, class).map(|(_, s)| compact_fields(&s.fields)),
        |filter| schemas_tsv(&p, &a, &o, 0, filter, 100),
    );
}

/// Returns what a function writes through its first argument's virtual, the
/// kind and the source of each write.
///
/// # Arguments
///
/// * `code` - The function.
/// * `overlay` - The names in force.
fn writes(code: &[u8], overlay: &Overlay) -> Vec<(String, String)> {
    let p = raw::image(Arch::X86_64, code, &[]);
    let a = Analysis::compute(&p);
    let encoding = encoding_of(&p, &a, overlay, START).expect("an encoder");
    let fields = encoding.fields.into_iter();
    fields.map(|w| (w.kind, w.source)).collect()
}

/// Clears sixteen bytes of its frame at once, stores a dword of its second
/// argument in the second dword and writes that one.
const CLEARED_BUFFER: [u8; 41] = [
    0x48, 0x83, 0xec, 0x48, // ASM: sub rsp,0x48
    0x0f, 0x57, 0xc0, // ASM: xorps xmm0,xmm0
    0x0f, 0x11, 0x44, 0x24, 0x20, // ASM: movups [rsp+0x20],xmm0
    0x8b, 0x42, 0x10, // ASM: mov eax,[rdx+0x10]
    0x89, 0x44, 0x24, 0x24, // ASM: mov [rsp+0x24],eax
    0x48, 0x8b, 0x01, // ASM: mov rax,[rcx]
    0x48, 0x8d, 0x54, 0x24, 0x24, // ASM: lea rdx,[rsp+0x24]
    0x41, 0xb8, 0x20, 0x00, 0x00, 0x00, // ASM: mov r8d,32
    0xff, 0x50, 0x08, // ASM: call [rax+8]
    0x48, 0x83, 0xc4, 0x48, // ASM: add rsp,0x48
    0xc3, // ASM: ret
];

/// A field of a buffer cleared by one wide store is written from the member
/// stored there, whatever the buffer is called.
#[test]
fn a_field_of_a_buffer_cleared_whole_keeps_its_source() {
    let want = [("u32".to_owned(), "a2+0x10".to_owned())];
    assert_eq!(writes(&CLEARED_BUFFER, &Overlay::default()), want);
    let mut named = Overlay::default();
    let vars = named.vars.entry(START).or_default();
    vars.insert(VarKey::Slot(-0x28), Var::parse("packet").expect("a name"));
    assert_eq!(writes(&CLEARED_BUFFER, &named), want);
}

/// A field of a buffer cleared by one wide store keeps its type too.
#[test]
fn a_float_of_a_buffer_cleared_whole_is_one() {
    let code = [
        0x48, 0x83, 0xec, 0x48, // ASM: sub rsp,0x48
        0x0f, 0x57, 0xc0, // ASM: xorps xmm0,xmm0
        0x0f, 0x11, 0x44, 0x24, 0x20, // ASM: movups [rsp+0x20],xmm0
        0xf3, 0x0f, 0x10, 0x42, 0x10, // ASM: movss xmm0,[rdx+0x10]
        0xf3, 0x0f, 0x11, 0x44, 0x24, 0x24, // ASM: movss [rsp+0x24],xmm0
        0x48, 0x8b, 0x01, // ASM: mov rax,[rcx]
        0x48, 0x8d, 0x54, 0x24, 0x24, // ASM: lea rdx,[rsp+0x24]
        0x41, 0xb8, 0x20, 0x00, 0x00, 0x00, // ASM: mov r8d,32
        0xff, 0x50, 0x08, // ASM: call [rax+8]
        0x48, 0x83, 0xc4, 0x48, // ASM: add rsp,0x48
        0xc3, // ASM: ret
    ];
    let want = [("f32".to_owned(), "a2+0x10".to_owned())];
    assert_eq!(writes(&code, &Overlay::default()), want);
}

/// A float keeps its type beside a part stated as a type the wire has no
/// kind for, which is declared first.
#[test]
fn a_part_of_a_stated_type_hides_no_float() {
    let code = [
        0x53, // ASM: push rbx
        0x48, 0x83, 0xec, 0x40, // ASM: sub rsp,0x40
        0x48, 0x89, 0xcb, // ASM: mov rbx,rcx
        0x0f, 0x57, 0xc0, // ASM: xorps xmm0,xmm0
        0x0f, 0x11, 0x44, 0x24, 0x20, // ASM: movups [rsp+0x20],xmm0
        0xf3, 0x0f, 0x10, 0x42, 0x10, // ASM: movss xmm0,[rdx+0x10]
        0xf3, 0x0f, 0x11, 0x44, 0x24, 0x24, // ASM: movss [rsp+0x24],xmm0
        0x8b, 0x42, 0x18, // ASM: mov eax,[rdx+0x18]
        0x89, 0x44, 0x24, 0x28, // ASM: mov [rsp+0x28],eax
        0x48, 0x8b, 0x03, // ASM: mov rax,[rbx]
        0x48, 0x8d, 0x54, 0x24, 0x24, // ASM: lea rdx,[rsp+0x24]
        0x41, 0xb8, 0x20, 0x00, 0x00, 0x00, // ASM: mov r8d,32
        0xff, 0x50, 0x08, // ASM: call [rax+8]
        0x48, 0x89, 0xd9, // ASM: mov rcx,rbx
        0x48, 0x8b, 0x03, // ASM: mov rax,[rbx]
        0x48, 0x8d, 0x54, 0x24, 0x28, // ASM: lea rdx,[rsp+0x28]
        0x41, 0xb8, 0x20, 0x00, 0x00, 0x00, // ASM: mov r8d,32
        0xff, 0x50, 0x08, // ASM: call [rax+8]
        0x48, 0x83, 0xc4, 0x40, // ASM: add rsp,0x40
        0x5b, // ASM: pop rbx
        0xc3, // ASM: ret
    ];
    let mut named = Overlay::default();
    let vars = named.vars.entry(START).or_default();
    let count = Var::parse("int count").expect("a variable");
    vars.insert(VarKey::Slot(-0x20), count);
    let want = [("f32", "a2+0x10"), ("u32", "a2+0x18")];
    let want = want.map(|(kind, source)| (kind.to_owned(), source.to_owned()));
    assert_eq!(writes(&code, &named), want);
}

/// Bytes of which a later store replaced some come from no one field, neither
/// the one stored first nor the one stored last.
#[test]
fn a_field_stored_over_in_part_has_no_one_source() {
    let code = [
        0x48, 0x83, 0xec, 0x48, // ASM: sub rsp,0x48
        0x48, 0x8b, 0x42, 0x10, // ASM: mov rax,[rdx+0x10]
        0x48, 0x89, 0x44, 0x24, 0x20, // ASM: mov [rsp+0x20],rax
        0x0f, 0xb7, 0x42, 0x40, // ASM: movzx eax,word [rdx+0x40]
        0x66, 0x89, 0x44, 0x24, 0x20, // ASM: mov [rsp+0x20],ax
        0x48, 0x8b, 0x01, // ASM: mov rax,[rcx]
        0x48, 0x8d, 0x54, 0x24, 0x20, // ASM: lea rdx,[rsp+0x20]
        0x41, 0xb8, 0x40, 0x00, 0x00, 0x00, // ASM: mov r8d,64
        0xff, 0x50, 0x08, // ASM: call [rax+8]
        0x48, 0x83, 0xc4, 0x48, // ASM: add rsp,0x48
        0xc3, // ASM: ret
    ];
    let want = [("u64".to_owned(), "?".to_owned())];
    assert_eq!(writes(&code, &Overlay::default()), want);
}

/// A buffer cleared by one wide store, filled field by field and written
/// whole is split into those fields.
#[test]
fn a_buffer_cleared_whole_and_written_whole_is_its_fields() {
    let code = [
        0x48, 0x83, 0xec, 0x48, // ASM: sub rsp,0x48
        0x0f, 0x57, 0xc0, // ASM: xorps xmm0,xmm0
        0x0f, 0x11, 0x44, 0x24, 0x20, // ASM: movups [rsp+0x20],xmm0
        0x8b, 0x42, 0x10, // ASM: mov eax,[rdx+0x10]
        0x89, 0x44, 0x24, 0x20, // ASM: mov [rsp+0x20],eax
        0x8b, 0x42, 0x18, // ASM: mov eax,[rdx+0x18]
        0x89, 0x44, 0x24, 0x24, // ASM: mov [rsp+0x24],eax
        0x48, 0x8b, 0x42, 0x20, // ASM: mov rax,[rdx+0x20]
        0x48, 0x89, 0x44, 0x24, 0x28, // ASM: mov [rsp+0x28],rax
        0x48, 0x8b, 0x01, // ASM: mov rax,[rcx]
        0x48, 0x8d, 0x54, 0x24, 0x20, // ASM: lea rdx,[rsp+0x20]
        0x41, 0xb8, 0x80, 0x00, 0x00, 0x00, // ASM: mov r8d,128
        0xff, 0x50, 0x08, // ASM: call [rax+8]
        0x48, 0x83, 0xc4, 0x48, // ASM: add rsp,0x48
        0xc3, // ASM: ret
    ];
    let field = |kind: &str, source: &str| (kind.to_owned(), source.to_owned());
    let want = [
        field("u32", "a2+0x10"),
        field("u32", "a2+0x18"),
        field("u64", "a2+0x20"),
    ];
    assert_eq!(writes(&code, &Overlay::default()), want);
}

/// An attribute whose code a merged stack slot holds is in the catalog.
///
/// Its definition is in writable data, as the registrar fills it in.
#[test]
fn an_attribute_code_in_a_merged_slot_is_read() {
    let (build, registrar, register) = (START + 0x80, START + 0xa0, START + 0xe0);
    let (definition, label) = (0x40_2080_u64, 0x40_2000_u64);
    let mut code = vec![0xccu8; 0x100];
    let mut put = |at: u64, bytes: &[u8]| {
        let off = usize::try_from(at - START).expect("an address in the page");
        code[off..off + bytes.len()].copy_from_slice(bytes);
    };
    put(
        START,
        &asm(START, |a| {
            a.sub(rsp, 0x68).expect("sub");
            a.xorps(xmm0, xmm0).expect("xorps");
            a.movups(xmmword_ptr(rsp + 0x30), xmm0).expect("movups");
            a.mov(dword_ptr(rsp + 0x34), 0x4155_4556).expect("mov");
            a.lea(rdx, qword_ptr(label)).expect("lea");
            a.lea(rcx, qword_ptr(rsp + 0x50)).expect("lea");
            a.call(build).expect("call");
            a.mov(qword_ptr(rsp + 0x20), 0).expect("mov");
            a.xor(r9d, r9d).expect("xor");
            a.lea(r8, qword_ptr(rsp + 0x34)).expect("lea");
            a.lea(rdx, qword_ptr(rsp + 0x50)).expect("lea");
            a.lea(rcx, qword_ptr(definition)).expect("lea");
            a.call(registrar).expect("call");
            a.add(rsp, 0x68).expect("add");
            a.ret().expect("ret");
        }),
    );
    put(
        build,
        &asm(build, |a| {
            a.mov(qword_ptr(rcx), rdx).expect("mov");
            a.ret().expect("ret");
        }),
    );
    put(
        registrar,
        &asm(registrar, |a| {
            a.mov(rax, qword_ptr(rsp + 0x28)).expect("mov");
            a.sub(rsp, 0x28).expect("sub");
            a.mov(qword_ptr(rcx + 0x20), rax).expect("mov");
            a.mov(qword_ptr(rcx + 0x8), rdx).expect("mov");
            a.mov(qword_ptr(rcx + 0x10), r8).expect("mov");
            a.mov(qword_ptr(rcx + 0x18), r9).expect("mov");
            a.mov(dword_ptr(rcx + 0x50), 8).expect("mov");
            a.call(register).expect("call");
            a.add(rsp, 0x28).expect("add");
            a.ret().expect("ret");
        }),
    );
    put(
        register,
        &asm(register, |a| {
            a.mov(eax, dword_ptr(rcx + 0x50)).expect("mov");
            a.ret().expect("ret");
        }),
    );
    let mut p = raw::image(Arch::X86_64, &code, b"AudioEvent\0");
    ".data".clone_into(&mut p.sections[1].name);
    p.sections[1].writable = true;
    let text = "pack game 1\n[attributes]\nregistrar Attr::Register\n";
    let pack = Pack::parse(text, "game.borer").expect("reads").0;
    let a = Analysis::compute_with(&p, Arc::new(Packs { packs: vec![pack] }));
    let mut named = Overlay::default();
    named.names.insert(register, "Attr::Register".to_owned());
    let attrs = catalog(&p, &a, &named).attrs;
    let found: Vec<(u32, &str)> = attrs.iter().map(|d| (d.code, d.name.as_str())).collect();
    assert_eq!(found, [(0x4155_4556, "AudioEvent")]);
}
