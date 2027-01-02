//! Go function values whose addresses are stored on the stack.

use crate::elfgen::{self, A, AX, EM_X86_64, ET_EXEC, PROGBITS, Sec};
use borer_engine::analysis::{Analysis, Overlay, decompile::decompile};
use borer_engine::program::Program;

/// Adjacent code pointers qualify as an anonymous vtable only outside
/// the function records of a confirmed Go image.
#[test]
fn go_function_records_keep_their_data_references() {
    let text = [
        0x48, 0x83, 0xec, 8, // ASM: sub rsp,8
        0x48, 0x8d, 0x05, 0xfd, 0x1f, 0, 0, // ASM: lea rax,[rip+0x1ffd] -> 0x3008
        0x48, 0x89, 0x04, 0x24, // ASM: mov [rsp],rax
        0x48, 0x83, 0xc4, 8,    // ASM: add rsp,8
        0xc3, // ASM: ret
        0xb8, 1, 0, 0, 0, 0xc3, // ASM: mov eax,1; ret
    ];
    let data: Vec<_> = [0u64, 0x1014, 0x1014]
        .into_iter()
        .flat_map(u64::to_le_bytes)
        .collect();
    for (name, go, vtable) in [
        (".go.func", true, false),
        (".go.func", false, true),
        (".rodata", true, true),
    ] {
        let mut sections = vec![
            Sec::new(".text", PROGBITS, AX, 0x1000, text.to_vec()),
            Sec::new(name, PROGBITS, A, 0x3000, data.clone()),
        ];
        if go {
            let table = elfgen::pclntab(&[(0, "main.save"), (0x14, "main.one")], 0x1a);
            sections.push(Sec::new(".gopclntab", PROGBITS, A, 0x2000, table));
        }
        let bytes = elfgen::build(ET_EXEC, EM_X86_64, 0x1000, &sections);
        let p = Program::from_bytes("values.elf".into(), bytes).expect("loads");
        assert_eq!(p.go.is_some(), go);
        let a = Analysis::compute(&p);
        assert!(a.xrefs.contains_key(&0x3008));
        assert_eq!(
            a.classes.vtables.contains_key(&0x3008),
            vtable,
            "{name} {go}"
        );
        let body = decompile(&p, &a, &Overlay::default(), 0x1000).expect("decompiles");
        assert_eq!(body.contains("::vftable"), vtable, "{body}");
    }
}
