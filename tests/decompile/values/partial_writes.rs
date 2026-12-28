//! What a byte or word write and a mask leave of a register, at its width.

use crate::*;

/// A mask in 32-bit code leaves a 32-bit value.
///
/// After `add ax,0x42`, `add ah,0x42`, `and eax,-16; mov ah,5` or `or
/// eax,-16` the `bswap eax` swaps the four bytes of `eax`, and `popcnt
/// eax,eax` counts its 32 bits. The mask once read `0xffffffffffff0000`:
/// that made the argument 64 bits wide, so the swap's low half was 0 and
/// the count 32 too high.
#[test]
fn a_partial_write_in_32_bit_code_keeps_the_width() {
    let swap = &[0x0f, 0xc8][..]; // ASM: bswap eax
    let count = &[0xf3, 0x0f, 0xb8, 0xc0][..]; // ASM: popcnt eax,eax
    for (change, read, kept) in [
        (
            &[0x66, 0x83, 0xc0, 0x42][..], // ASM: add ax,0x42
            swap,
            "return bswap((a3 & 0xffff0000) | ((a3 + 0x42) & 0xffff));",
        ),
        (
            &[0x80, 0xc4, 0x42][..], // ASM: add ah,0x42
            swap,
            "(a3 & 0xffff00ff) | ",
        ),
        (
            &[0x83, 0xe0, 0xf0, 0xb4, 0x05][..], // ASM: and eax,-16; mov ah,5
            swap,
            "(a3 & 0xffff00f0) | ",
        ),
        (
            &[0x83, 0xe0, 0xf0][..], // ASM: and eax,-16
            swap,
            "bswap(a3 & ~0xf)",
        ),
        (
            &[0x83, 0xc8, 0xf0][..], // ASM: or eax,-16
            swap,
            "bswap(a3 | 0xfffffff0)",
        ),
        (
            &[0x83, 0xc8, 0xf0][..], // ASM: or eax,-16
            count,
            "(a3 | 0xfffffff0)",
        ),
    ] {
        let mut code = vec![
            0x8b, 0x4c, 0x24, 0x04, // ASM: mov ecx,[esp+4]
            0x8b, 0x54, 0x24, 0x08, // ASM: mov edx,[esp+8]
            0x8b, 0x44, 0x24, 0x0c, // ASM: mov eax,[esp+0xc]
        ];
        code.extend_from_slice(change);
        code.extend_from_slice(read);
        code.push(0xc3); // ASM: ret
        let text = runs_agree(&program32(&code), 0x40_1000);
        assert!(text.contains(kept), "{text}");
    }
}

/// A variable a loop masks in place takes a 32-bit mask in 32-bit code.
///
/// `add eax,ecx; mov [edx],eax; xor ax,ax; dec ecx; jns` stores the sum,
/// then clears its low word for the next turn.
#[test]
fn a_mask_assigned_in_place_in_32_bit_code_is_32_bits() {
    let code = [
        0x8b, 0x44, 0x24, 0x04, // ASM: mov eax,[esp+4]
        0x8b, 0x4c, 0x24, 0x08, // ASM: mov ecx,[esp+8]
        0x8b, 0x54, 0x24, 0x0c, // ASM: mov edx,[esp+0xc]
        0x83, 0xe1, 0x07, // ASM: and ecx,7
        0x01, 0xc8, // ASM: add eax,ecx
        0x89, 0x02, // ASM: mov [edx],eax
        0x66, 0x31, 0xc0, // ASM: xor ax,ax
        0x49, // ASM: dec ecx
        0x79, 0xf6, // ASM: jns 0x40100f
        0xc3, // ASM: ret
    ];
    let text = runs_agree(&program32(&code), 0x40_1000);
    assert!(text.contains("0xffff0000"), "{text}");
    assert!(!text.contains("0xffffffffffff0000"), "{text}");
}

/// What a partial write keeps in 32-bit code is unsigned, so a signed
/// value under it still compares unsigned.
///
/// `movsx eax,word [ecx]; mov ax,[edx]; cmp eax,0x100; setb al` finds
/// `0xffff0005` above `0x100` for -1 and 5, where an `int` mask made both
/// sides signed and the text answered 1. `mov ah,[edx]` and `mov al,[edx]`
/// keep other bits of the same value.
#[test]
fn a_partial_write_over_a_signed_value_compares_unsigned() {
    for (load, kept) in [
        (
            &[0x66, 0x8b, 0x02][..], // ASM: mov ax,[edx]
            "& 0xffff0000) | ",
        ),
        (
            &[0x8a, 0x22][..], // ASM: mov ah,[edx]
            "& 0xffff00ff) | ",
        ),
        (
            &[0x8a, 0x02][..], // ASM: mov al,[edx]
            "& 0xffffff00) | ",
        ),
    ] {
        let mut code = vec![
            0x8b, 0x4c, 0x24, 0x04, // ASM: mov ecx,[esp+4]
            0x8b, 0x54, 0x24, 0x08, // ASM: mov edx,[esp+8]
            0x0f, 0xbf, 0x01, // ASM: movsx eax,word [ecx]
        ];
        code.extend_from_slice(load);
        code.extend_from_slice(&[
            0x3d, 0x00, 0x01, 0x00, 0x00, // ASM: cmp eax,0x100
            0x0f, 0x92, 0xc0, // ASM: setb al
            0x0f, 0xb6, 0xc0, // ASM: movzx eax,al
            0xc3, // ASM: ret
        ]);
        let text = runs_agree(&program32(&code), 0x40_1000);
        assert!(text.contains(kept), "{text}");
        assert!(!text.contains("(uint32_t)("), "{text}");
    }
}

/// A callee that sets only `al` leaves the caller's other 24 bits of `eax`,
/// kept by an unsigned 32-bit mask.
///
/// `mov eax,[esp+4]; push [esp+8]; call BYTESET; add esp,4; ret`, where
/// `BYTESET` loads a byte through its argument into `al`.
#[test]
fn a_narrow_callee_result_merges_into_the_callers_eax() {
    let mut code = vec![
        0x8b, 0x44, 0x24, 0x04, // ASM: mov eax,[esp+4]
        0xff, 0x74, 0x24, 0x08, // ASM: push dword [esp+8]
        0xe8, 0x13, 0x00, 0x00, 0x00, // ASM: call 0x401020
        0x83, 0xc4, 0x04, // ASM: add esp,4
        0xc3, // ASM: ret
    ];
    code.resize(0x20, 0xcc);
    code.extend_from_slice(&[
        0x8b, 0x4c, 0x24, 0x04, // ASM: mov ecx,[esp+4]
        0x8a, 0x01, // ASM: mov al,[ecx]
        0x88, 0x01, // ASM: mov [ecx],al
        0xc3, // ASM: ret
    ]);
    let text = runs_agree(&program32(&code), 0x40_1000);
    assert!(text.contains("(a1 & 0xffffff00) | ("), "{text}");
}

/// A signed value under a mask that prints as an `int` (`& ~0xf`) is cast
/// for an unsigned compare, and only there.
///
/// `movsx eax,word [ecx]; and eax,-16; cmp eax,0x100; setb al` finds
/// `0xfffffff0` above `0x100` for -1, where C compared `-16 < 0x100`. The
/// 64-bit form does the same, and so does the byte write `mov al,[rdx]`
/// over the sign-extended word. `sete` reads no sign, and a `movzx` value
/// has none.
#[test]
fn a_signed_value_under_a_clearing_mask_compares_unsigned() {
    let tail = |set: u8| [0x0f, set, 0xc0, 0x0f, 0xb6, 0xc0, 0xc3]; // ASM: setcc al; movzx eax,al; ret
    for (load, set, cast) in [
        (0xbf, 0x92, true),  // ASM: movsx eax,word [ecx] with setb
        (0xbf, 0x94, false), // ASM: movsx eax,word [ecx] with sete
        (0xb7, 0x92, false), // ASM: movzx eax,word [ecx] with setb
    ] {
        let mut code = vec![
            0x8b, 0x4c, 0x24, 0x04, // ASM: mov ecx,[esp+4]
            0x0f, load, 0x01, // ASM: movsx or movzx eax,word [ecx]
            0x83, 0xe0, 0xf0, // ASM: and eax,-16
            0x3d, 0x00, 0x01, 0x00, 0x00, // ASM: cmp eax,0x100
        ];
        code.extend_from_slice(&tail(set));
        let text = runs_agree(&program32(&code), 0x40_1000);
        assert_eq!(text.contains("(uint32_t)("), cast, "{text}");
    }
    for clear in [
        &[0x48, 0x83, 0xe0, 0xf0][..], // ASM: and rax,-16
        &[0x8a, 0x02][..],             // ASM: mov al,[rdx]
    ] {
        let mut code = vec![0x48, 0x0f, 0xbf, 0x01]; // ASM: movsx rax,word [rcx]
        code.extend_from_slice(clear);
        code.extend_from_slice(&[0x48, 0x3d, 0x00, 0x01, 0x00, 0x00]); // ASM: cmp rax,0x100
        code.extend_from_slice(&tail(0x92));
        let text = runs_agree(&program64(&code), 0x1_4000_1000);
        assert!(text.contains("(uint64_t)("), "{text}");
    }
}

/// An instruction that puts part of a vector in `eax` leaves a 32-bit
/// value too.
///
/// `pmovmskb eax,xmm0` or `pextrw eax,xmm0,3` before `mov al,5; bswap eax`
/// once kept a 64-bit mask, as a packed operation does, and the swap's low
/// half was 0.
#[test]
fn a_byte_written_over_a_vectors_mask_keeps_the_width() {
    for (gather, name) in [
        (&[0x66, 0x0f, 0xd7, 0xc0][..], "pmovmskb"), // ASM: pmovmskb eax,xmm0
        (&[0x66, 0x0f, 0xc5, 0xc0, 0x03][..], "pextrw"), // ASM: pextrw eax,xmm0,3
    ] {
        let mut code = vec![
            0x8b, 0x4c, 0x24, 0x04, // ASM: mov ecx,[esp+4]
            0x0f, 0x10, 0x01, // ASM: movups xmm0,[ecx]
        ];
        code.extend_from_slice(gather);
        code.extend_from_slice(&[
            0xb0, 0x05, // ASM: mov al,5
            0x0f, 0xc8, // ASM: bswap eax
            0xc3, // ASM: ret
        ]);
        let p = program32(&code);
        let a = Analysis::compute(&p);
        let text = decompile(&p, &a, &Overlay::default(), 0x401_000).unwrap_or_default();
        assert!(text.contains(name), "{text}");
        assert!(text.contains("& 0xffffff00) | 5)"), "{text}");
    }
}

/// A byte write defines only the lane later code reads.
///
/// The chain in `PC` renders as plain byte stores with no `rax` merge or
/// declaration, while `PW`, whose join reads `eax` after the byte writes,
/// keeps the `0x100` the upper bits carry.
#[test]
fn byte_writes_take_only_the_lane_that_is_read() {
    let pc = dc(0x16b0);
    assert!(pc.contains("*(uint8_t*)a2 = *(uint8_t*)a1;"), "{pc}");
    assert!(
        pc.contains("*(uint8_t*)(a2 + 1) = *(uint8_t*)(a1 + 1);"),
        "{pc}"
    );
    assert!(!pc.contains("rax"), "{pc}");
    let pw = dc(0x1690);
    assert!(pw.contains("0x100"), "{pw}");
}

/// A masked register the text never sets is an operand, so the text still
/// reads as C and a strict run names what is unset.
///
/// `mov rax,rcx; xor dl,dl; add eax,edx; ret` adds the caller's `rdx` with
/// its low byte cleared, `(rdx & ~0xff)`, which once opened a cast.
#[test]
fn a_masked_register_nothing_sets_reads_as_an_operand() {
    use borer_engine::analysis::render::{Verdict, check_generated_iso};
    let code = [
        0x48, 0x8b, 0xc1, // ASM: mov rax,rcx
        0x32, 0xd2, // ASM: xor dl,dl
        0x03, 0xc2, // ASM: add eax,edx
        0xc3, // ASM: ret
    ];
    let p = program64(&code);
    let text = decompiled(&p, 0x1_4000_1000);
    assert!(text.contains("(rdx & ~0xff)"), "{text}");
    let a = Analysis::compute(&p);
    let o = Overlay::default();
    let rows =
        check_generated_iso(&p, &a, &o, 0x1_4000_1000, 4, 1, 20_000).expect("the text reads");
    assert!(
        !rows.is_empty()
            && rows.iter().all(
                |(_, v)| matches!(v, Verdict::Differs(_, what) if what.contains("`rdx` is read"))
            ),
        "{text}\n{rows:?}"
    );
}
