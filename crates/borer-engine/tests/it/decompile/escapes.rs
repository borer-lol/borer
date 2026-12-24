//! Frame addresses handed to a call: the stores the callee may read are
//! written before it.

use borer_engine::analysis::Analysis;
use borer_engine::program::Arch;

use super::overlaps::{lifted, ordered};
use crate::decompiled::{program64, replays_clean};
use crate::raw;

/// An argument register that holds a frame address each path chose hands it
/// to the callee, though the block that calls gives it no value.
#[test]
fn a_store_is_written_out_before_a_call_given_the_address_a_path_chose() {
    let p = program64(&[
        0x48, 0x83, 0xec, 0x78, // ASM: sub rsp,0x78
        0x48, 0x8d, 0x4c, 0x24, 0x60, // ASM: lea rcx,[rsp+0x60]
        0x48, 0x85, 0xd2, // ASM: test rdx,rdx
        0x74, 0x05, // ASM: je 0x140001013
        0x48, 0x8d, 0x4c, 0x24, 0x68, // ASM: lea rcx,[rsp+0x68]
        0x4c, 0x89, 0x44, 0x24, 0x68, // ASM: mov [rsp+0x68],r8
        0xe8, 0x05, 0x00, 0x00, 0x00, // ASM: call 0x140001022
        0x48, 0x83, 0xc4, 0x78, // ASM: add rsp,0x78
        0xc3, // ASM: ret
        0x48, 0x8b, 0x01, // ASM: mov rax,[rcx]
        0xc3, // ASM: ret
    ]);
    let text = lifted(&p, 0x1_4000_1000);
    ordered(&text, "local_8 = a3;", "sub_140001022(");
    replays_clean(&p, &Analysis::compute(&p), &[0x1_4000_1000]);
    let code = [
        0x83, 0xec, 0x20, // ASM: sub esp,0x20
        0x8d, 0x4c, 0x24, 0x10, // ASM: lea ecx,[esp+0x10]
        0x83, 0x7c, 0x24, 0x24, 0x00, // ASM: cmp dword [esp+0x24],0
        0x74, 0x04, // ASM: je 0x401012
        0x8d, 0x4c, 0x24, 0x14, // ASM: lea ecx,[esp+0x14]
        0x8b, 0x44, 0x24, 0x28, // ASM: mov eax,[esp+0x28]
        0x89, 0x44, 0x24, 0x14, // ASM: mov [esp+0x14],eax
        0xe8, 0x04, 0x00, 0x00, 0x00, // ASM: call 0x401023
        0x83, 0xc4, 0x20, // ASM: add esp,0x20
        0xc3, // ASM: ret
        0x8b, 0x01, // ASM: mov eax,[ecx]
        0xc3, // ASM: ret
    ];
    let text = lifted(&raw::image(Arch::X86, &code, &[]), 0x40_1000);
    ordered(&text, "local_8 = a2;", "sub_401023(");
}
